/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/

module

public import Architect
public import Hironaka.Ch0.AnalyticSpaces
public import Hironaka.Statements
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.RingTheory.Flat.Basic

/-!
# Ch. 0 §1 (pp. 121–122): analytic K-covers and the category 𝔄(K/k); projective spaces and products as analytic spaces

> Let k be a subfield of K, where K denotes either C or R as above. Then, every preanalytic K-space (which is a K-local-ringed
> space) can be viewed in a canonical way as a k-local-ringed space whose structural morphism is obtained by composing that
> of the preanalytic K-space to Spec(K) and the morphism Spec(K) → Spec(k) associated with the inclusion homomorphism
> k → K. Given a k-local-ringed space X = (X, O_X), we first ask if there exists a pair (X̂, λ) of a preanalytic K-space X̂ and
> a k-morphism λ: X̂ → X, which satisfies the following universal mapping property:
> (*) If (X̂′, λ′) is any pair of a preanalytic K-space X̂′ and a k-morphism λ′: X̂′ → X, then there exists a unique K-morphism
> μ: X̂′ → X̂ such that λ′ = λ∘μ.
> If such a pair (X̂, λ) for X does exist, we ask if it satisfies the following conditions:
> (1) The morphism λ: X̂ → X is flat, i.e., O_{X̂,x̂} is O_{X,λ(x̂)}-flat for every point x̂ of X̂, and
> (2) at every point x̂ of X̂, there exists a local Kⁿ-coordination of X̂ such that the germs of the n coordinate functions at x̂
> belong to the image of the homomorphism O_{X,λ(x̂)} → O_{X̂,x̂} induced by the morphism λ.
> If a pair (X̂, λ) exists for a given X, which satisfies (*), then it is unique up to a K-isomorphism of X̂, and it will be
> called an analytic K-cover of X provided it satisfies (1) and (2) in addition to (*). Let us denote by 𝔄(K/k) the full
> subcategory of ℛ/k consisting of those k-local-ringed spaces which admit analytic K-covers. (pp. 121–122)

## What is formalized

`IsAnalyticCover` (the conditions (*), (1), (2) on a pair `(X̂, λ)`), `HasAnalyticCover` and `analyticCoverClass` (the category
`𝔄(K/k)`), `analyticCoverClassSelf` (`𝔄(K) = 𝔄(K/K)`).  Two notions that the paper uses in §§5–7 without defining them in §1
(they are not defined in the paper): complex/real projective space `ℙⁿ` as an analytic space (`IsAnalyticProjectiveSpace`: an
analytic K-cover of the algebraic projective space) and the product `S × P` of two analytic K-spaces (`AnalyticProduct`:
a product in the category `𝔄n/K`, with an analytic K-space as apex), with the analytic subspaces of `S × P`.

## Formalization notes (encoding)

* The subfield `k ⊆ K` is a field `k` with a ring homomorphism `ι : k →+* K`; `𝔄(K) = 𝔄(K/K)` is `ι = RingHom.id`.  The canonical
  `k`-structure of a `K`-local-ringed space is `restrictScalars ι` (composition with `Spec(K) → Spec(k)`).
* (*) quantifies over all preanalytic `K`-spaces in universe `0` (everything analytic lives in `LocallyRingedSpace.{0}`).
* (1) is flatness of the stalk map `O_{X,λ(x̂)} → O_{X̂,x̂}` (the module structure through `λ^♯`).
* (2) compares the germs `h^♯(germ zᵢ)` in the stalk of `X̂|U` with the image of `O_{X,λ(x̂)}` through the stalk isomorphism
  of the open restriction.
* "Unique up to a K-isomorphism" is a separate claim of the paper and is not part of the definition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

variable {K : Type} [RCLike K]

/-- `(X̂, λ)` is an analytic `K`-cover of the `k`-local-ringed space `X`: `X̂` is preanalytic, `(X̂, λ)` has the universal
property (*), and (1), (2) hold.

> (*) If (X̂′, λ′) is any pair of a preanalytic K-space X̂′ and a k-morphism λ′: X̂′ → X, then there exists a unique
> K-morphism μ: X̂′ → X̂ such that λ′ = λ∘μ. … (1) The morphism λ: X̂ → X is flat, i.e., O_{X̂,x̂} is O_{X,λ(x̂)}-flat for every
> point x̂ of X̂, and (2) at every point x̂ of X̂, there exists a local Kⁿ-coordination of X̂ such that the germs of the n
> coordinate functions at x̂ belong to the image of the homomorphism O_{X,λ(x̂)} → O_{X̂,x̂} induced by the morphism λ.
> … it will be called an analytic K-cover of X provided it satisfies (1) and (2) in addition to (*). (p. 122)

Definition (p. 122).  Formalization notes (encoding): `λ : (restrictScalars ι).obj X̂ ⟶ X` in `ℛ/k`; (*) is
`∃! μ, (restrictScalars ι).map μ ≫ λ = λ′` over all preanalytic `X̂′`; (1) is `Module.Flat` for the algebra structure
`λ^♯ : O_{X,λ(x̂)} → O_{X̂,x̂}`; (2) is `∃ n c, ∀ i, (germ of zᵢ∘h at x̂) ∈ image`, the comparison taking place in the stalk of
`X̂|U` (an isomorphic copy of the stalk of `X̂`). -/
@[blueprint "def:0.S1-analytic-cover"
  (statement := /-- Let $\mathbf k$ be a subfield of $\mathbf K$. Given a $\mathbf k$-local-ringed space $X$, a pair
    $(\hat X,\lambda)$ of a preanalytic $\mathbf K$-space $\hat X$ and a $\mathbf k$-morphism $\lambda\colon\hat X\to X$ is an
    \emph{analytic $\mathbf K$-cover} of $X$ if it satisfies (*) for every pair $(\hat X',\lambda')$ of a preanalytic
    $\mathbf K$-space and a $\mathbf k$-morphism there is a unique $\mathbf K$-morphism $\mu\colon\hat X'\to\hat X$ with
    $\lambda'=\lambda\circ\mu$, (1) $\lambda$ is flat, i.e., $O_{\hat X,\hat x}$ is $O_{X,\lambda(\hat x)}$-flat for every
    point $\hat x$, and (2) at every point $\hat x$ there is a local $\mathbf K^n$-coordination of $\hat X$ such that the
    germs of the $n$ coordinate functions at $\hat x$ belong to the image of $O_{X,\lambda(\hat x)}\to
    O_{\hat X,\hat x}$. (p.~122.) Formalization note (encoding): $\mathbf k$ is a field with a ring homomorphism
    $\iota\colon\mathbf k\to\mathbf K$. -/)
  (latexEnv := "definition")]
def IsAnalyticCover {k : Type} [Field k] (ι : k →+* K) (X : LRSOver k) (Xh : LRSOver K)
    (lam : (restrictScalars ι).obj Xh ⟶ X) : Prop :=
  IsPreanalyticSpace Xh ∧
  (∀ (Xh' : LRSOver K) (lam' : (restrictScalars ι).obj Xh' ⟶ X), IsPreanalyticSpace Xh' →
    ∃! mu : Xh' ⟶ Xh, (restrictScalars ι).map mu ≫ lam = lam') ∧
  (∀ xh : Xh.left,
    letI : Algebra (X.left.presheaf.stalk (lam.left.base xh)) (Xh.left.presheaf.stalk xh) :=
      (lam.left.stalkMap xh).hom.toAlgebra
    Module.Flat (X.left.presheaf.stalk (lam.left.base xh)) (Xh.left.presheaf.stalk xh)) ∧
  (∀ xh : Xh.left, ∃ (n : ℕ) (c : LocalCoordination Xh xh n), ∀ i : Fin n,
    ∃ y : X.left.presheaf.stalk (lam.left.base xh),
      ((Xh.left.ofRestrict c.U.isOpenEmbedding).stalkMap ⟨xh, c.mem⟩).hom ((lam.left.stalkMap xh).hom y) =
        c.coordGerm i)

/-- The `k`-local-ringed space `X` admits an analytic `K`-cover.

Definition (p. 122). -/
def HasAnalyticCover {k : Type} [Field k] (ι : k →+* K) (X : LRSOver k) : Prop :=
  ∃ (Xh : LRSOver K) (lam : (restrictScalars ι).obj Xh ⟶ X), IsAnalyticCover ι X Xh lam

/-- The category `𝔄(K/k)`: the full subcategory of `ℛ/k` of `k`-local-ringed spaces which admit analytic `K`-covers.

> Let us denote by 𝔄(K/k) the full subcategory of ℛ/k consisting of those k-local-ringed spaces which admit analytic K-covers.
> (p. 122)

Definition (p. 122). -/
@[blueprint "def:0.S1-analytic-cover-class"
  (statement := /-- Let us denote by $\mathcal A(\mathbf K/\mathbf k)$ the full subcategory of $\mathcal R/\mathbf k$ consisting of
    those $\mathbf k$-local-ringed spaces which admit analytic $\mathbf K$-covers. (p.~122.) Formalization note (encoding): the
    object property \texttt{HasAnalyticCover} on $\mathcal R/\mathbf k$, $\mathbf k$ a field with $\iota\colon\mathbf k\to\mathbf K$. -/)
  (latexEnv := "definition")]
def analyticCoverClass {k : Type} [Field k] (ι : k →+* K) : ObjectProperty (LRSOver k) :=
  HasAnalyticCover ι

/-- The category `𝔄(K) = 𝔄(K/K)` (the case `k = K`, `ι = RingHom.id`).

> We write 𝔄(K) for 𝔄(K/K). (p. 122)

Definition (p. 122). -/
@[blueprint "def:0.S1-analytic-cover-class-self"
  (statement := /-- We write $\mathcal A(\mathbf K)$ for $\mathcal A(\mathbf K/\mathbf K)$. (p.~122.) -/)
  (latexEnv := "definition")]
def analyticCoverClassSelf (K : Type) [RCLike K] : ObjectProperty (LRSOver K) :=
  analyticCoverClass (RingHom.id K)

/-! ### Projective space as an analytic space -/

section Projective

open MvPolynomial in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The algebraic projective space `ℙⁿ_K = Proj K[T₀, …, Tₙ]` as a `K`-local-ringed space: the project's `Proj` of the quotient
grading by the zero ideal (as in `IsProjectiveOver`), with the structure morphism `projStructure` to `Spec K`. -/
def projectiveSpaceOver (K : Type) [RCLike K] (n : ℕ) : LRSOver K :=
  Over.mk (projStructure (B := K) (n := n + 1)
    (⊥ : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) K))).toLRSHom

/-- `P` is the analytic `K`-space `ℙⁿ(K)`: `P` is an analytic `K`-cover of the algebraic projective space `ℙⁿ_K`
(`K = ℂ`: complex projective space; `K = ℝ`: real projective space).

Formalization note (encoding): not defined in §1; the paper uses `ℙⁿ(ℂ)` as an analytic space in §7.  Existence-style:
the pair `(P, λ)` with `λ : P ⟶ ℙⁿ_K` is an analytic `K`-cover (conditions (*), (1), (2) of p. 122); uniqueness up to `K`-isomorphism
follows from (*) and is not proved here. -/
@[blueprint "def:0.S1-analytic-projective-space"
  (statement := /-- The analytic $\mathbf K$-space $\mathbb P^n(\mathbf K)$ is an analytic $\mathbf K$-cover of the algebraic
    projective space $\mathbb P^n_{\mathbf K}=\operatorname{Proj}\mathbf K[T_0,\dots,T_n]$. Formalization note (encoding): not
    defined in \S1; existence-style, by the universal property (*) of p.~122. -/)
  (latexEnv := "definition")]
def IsAnalyticProjectiveSpace (P : LRSOver K) (n : ℕ) : Prop :=
  ∃ lam : (restrictScalars (RingHom.id K)).obj P ⟶ projectiveSpaceOver K n,
    IsAnalyticCover (RingHom.id K) (projectiveSpaceOver K n) P lam

end Projective

/-! ### Products of analytic spaces -/

/-- A product of two analytic `K`-spaces in the category `𝔄n/K`: `(Q, p₁, p₂)` with `Q` an analytic `K`-space such that
every pair of `K`-morphisms from an analytic `K`-space `T` to `S` and `P` factors uniquely through `Q`. -/
def IsAnalyticProductInAn {S P Q : LRSOver K} (p₁ : Q ⟶ S) (p₂ : Q ⟶ P) : Prop :=
  IsAnalyticSpace Q ∧ ∀ (T : LRSOver K), IsAnalyticSpace T → ∀ (f : T ⟶ S) (g : T ⟶ P),
    ∃! h : T ⟶ Q, h ≫ p₁ = f ∧ h ≫ p₂ = g

/-- A product `S × P` of two analytic `K`-spaces in the category `𝔄n/K`: an analytic `K`-space `Q` with two projections
such that every pair of `K`-morphisms from an analytic `K`-space factors uniquely through `Q`.

Formalization note (encoding): not defined in §1; the paper uses the product `S × P` "in 𝔄n/K" (p. 139) in §§5–7.
Existence-style: a bundled datum (apex, two projections, the universal property in the full subcategory `𝔄n/K`).  The
universal property is tested only against analytic `K`-spaces, as the paper's category is `𝔄n/K`: a product in the
category of all `K`-local-ringed spaces would be a stronger notion, which analytic spaces do not satisfy (for instance
`(ℂ², A_{ℂ²})` is not a product of two copies of `(ℂ, A_ℂ)` among all `ℂ`-local-ringed spaces).  That a product of analytic
spaces exists is a cited fact of the theory of analytic spaces, not stated here. -/
@[blueprint "def:0.S1-analytic-product"
  (statement := /-- The product $S\times P$ of two analytic $\mathbf K$-spaces in the category $\mathcal{A}n/\mathbf K$: an
    analytic $\mathbf K$-space $Q$ with $\mathbf K$-morphisms $p_1\colon Q\to S$, $p_2\colon Q\to P$ such that every pair of
    $\mathbf K$-morphisms from an analytic $\mathbf K$-space to $S$ and $P$ factors uniquely through $Q$. Formalization note
    (encoding): not defined in \S1; existence-style; the universal property is the one in $\mathcal{A}n/\mathbf K$. -/)
  (latexEnv := "definition")]
structure AnalyticProduct (S P : LRSOver K) where
  /-- The apex `S × P`. -/
  Q : LRSOver K
  /-- The first projection. -/
  fst : Q ⟶ S
  /-- The second projection. -/
  snd : Q ⟶ P
  /-- `(Q, fst, snd)` is a product in `𝔄n/K` (its apex is an analytic `K`-space). -/
  isProduct : IsAnalyticProductInAn fst snd

/-- An analytic subspace of the product `S × P` (an analytic subspace of its apex `Q`). -/
abbrev AnalyticProduct.Subspace {S P : LRSOver K} (π : AnalyticProduct S P) :=
  AnalyticSubspace π.Q

end Hironaka

end
