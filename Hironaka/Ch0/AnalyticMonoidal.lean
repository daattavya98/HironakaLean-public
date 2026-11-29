/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticCovers
public import Hironaka.Ch0.BlowingUpProjectiveClosed

/-!
# Ch. 0 §2 (pp. 125–130): the analytic categories, monoidal transformations and "projective"

The definitions of the analytic half of §2.  The paper's claims about them (assertion (c), the existence of blowing-up
in `𝓜*(𝔄n/K)` and `𝒥*(𝔄n/K)`, Chow's theorem, ...) are stated in later files; nothing is claimed here.

> Let K be either C or R, k a subfield of K, and 𝔄(K/k) the full subcategory of ℛ/k of those which admit analytic
> K-covers. (See § 1.) Let X be a k-local-ringed space in 𝔄(K/k) and (X̂, λ) an analytic K-cover of X. A sheaf of
> modules J on X will be said to be X-analytically coherent if λ*(J) is a coherent sheaf of modules on X̂.
> Accordingly, an (ℛ/k)-module (X, J) in 𝓜(𝔄(K/k)) will be said to be K-analytically coherent if J is so.
> (pp. 125–126)

## What is defined

* `analyticCoverModules ι` is `𝓜(𝔄(K/k))`, `IsAnalyticallyCoherentOn`, `analyticallyCoherentModules ι` the
  `K`-analytically coherent ones (assertion (c) concerns this category); `analyticCoherentModules K` is `𝓜*(𝔄n/K)`
  (p. 126) and `analyticCoherentIdeals K` is `𝒥*(𝔄n/K)` (p. 128).
* The local-ringed subspace `D` of `X` defined by a coherent sheaf of ideals (p. 129) is `AnalyticSubspace.toLRSOver`
  with `AnalyticSubspace.incl` (`Hironaka/Ch0/AnalyticSpaces.lean`).  `analyticSpaceOver K` is the property `ℛ′ = 𝔄n/K` of pairs (space, structural morphism) used by
  `IsMonoidalBlowingUp`.  `AnalyticMonoidalTransformation X J` is the monoidal transformation of the analytic `K`-space
  `X` with center the sheaf of ideals `J` (for a center `D`, `J` is `D.1`; for `D ∩ X`, `J` is the sum of the two
  sheaves of ideals).
* `IsProperAnalytic` ("proper" for morphisms of analytic spaces, p. 127).
* The first definition of "projective" for analytic `ℂ`-spaces (pp. 126–127), twice: literally (`IsProjectiveFirstAn`,
  `IsProjectiveSpaceFirstAn`) and in the closed-immersion reading (`IsProjectiveFirstAnClosed`,
  `IsProjectiveSpaceFirstAnClosed`), the twins of `IsProjectiveFirst`, `IsProjectiveSchemeFirst` and of
  `IsProjectiveFirstClosed`, `IsProjectiveSchemeFirstClosed`.

## Formalization notes (encodings)

* Analytic spaces are `LRSOver K = Over (specLRS K)`, `K : Type` with `[RCLike K]` (`K = ℝ` or `ℂ`), as in
  `Hironaka/Ch0/AnalyticSpaces.lean`; `k` is a field with a ring homomorphism `ι : k →+* K`.  All spaces live in
  `LocallyRingedSpace.{0}`, so the `§2` framework (`RModule`, `IsBlowingUp`, ...) is used at universe `0`.
* "`X`-analytically coherent": there is an analytic `K`-cover `(X̂, λ)` of `X` with `λ*(J)` coherent.  By (*) (p. 122)
  the cover is unique up to isomorphism, so this is equivalent to the same condition for every cover; that equivalence is
  tacit in the paper and is not used here.
* "coherent" is `RModule.IsCoherent` (finite presentation), Serre's coherence by Oka's theorem on analytic spaces (a
  cited background fact).
* `IsMonoidalBlowingUp` (`BlowingUpModules.lean`) is used with `S = Spec K` and `ℛ′ = 𝔄n/K`.
* Both readings of "projective" are the analytic twins of the algebraic declarations: the printed definition of p. 126
  (with the misprint `X | h⁻¹(T)` for `X̃ | h⁻¹(T)` corrected), `RestrictsToIso` for the literal reading and
  `RestrictsToClosedImmersion` for the reading "isomorphism onto a closed subspace"; the literal reading is far too narrow
  (an isomorphism onto `P(f_*J′)`) and both readings are formalized.  `T` ranges over compact subsets ("resp. compact").
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka

section Categories

variable {K : Type} [RCLike K] {k : Type} [Field k] (ι : k →+* K)

/-- The category `𝓜(𝔄(K/k))`: the `(ℛ/k)`-modules `(X, J)` with `X ∈ 𝔄(K/k)`.

> Let K be either C or R, k a subfield of K, and 𝔄(K/k) the full subcategory of ℛ/k of those which admit analytic
> K-covers. ... an (ℛ/k)-module (X, J) in 𝓜(𝔄(K/k)) ... (pp. 125–126)

Definition (p. 125).  Formalization note (encoding): `𝓜(ℛ′)` for a full subcategory `ℛ′` of `ℛ/k` is the object property
on `RModuleOver (specLRS k)` (see `RModuleOver`). -/
@[blueprint "def:0.S2-analytic-cover-modules"
  (statement := /-- Let $\mathbf K$ be either $\mathbf C$ or $\mathbf R$, $\mathbf k$ a subfield of $\mathbf K$, and
    $\mathcal A(\mathbf K/\mathbf k)$ the full subcategory of $\mathcal R/\mathbf k$ of those which admit analytic
    $\mathbf K$-covers. (p.~125.) Formalization note (encoding): $\mathcal M(\mathcal A(\mathbf K/\mathbf k))$ is the
    property of an $(\mathcal R/\mathbf k)$-module $(X,J)$ that $X\in\mathcal A(\mathbf K/\mathbf k)$. -/)
  (latexEnv := "definition")]
def analyticCoverModules : ObjectProperty (RModuleOver (specLRS k)) :=
  fun N => analyticCoverClass ι (Over.mk (Y := N.left.X) N.hom)

/-- A sheaf of modules `J` on the `k`-local-ringed space `X` is `X`-analytically coherent: for an analytic `K`-cover
`(X̂, λ)` of `X`, `λ*(J)` is a coherent sheaf of modules on `X̂`.

> Let X be a k-local-ringed space in 𝔄(K/k) and (X̂, λ) an analytic K-cover of X. A sheaf of modules J on X will be said
> to be X-analytically coherent if λ*(J) is a coherent sheaf of modules on X̂. (p. 125)

Definition (p. 125).  Formalization note (encoding): "an analytic `K`-cover" is read existentially: there is an
analytic `K`-cover `(X̂, λ)` of `X` with `λ*(J)` coherent; by the uniqueness of the cover up to isomorphism (p. 122) this is
equivalent to the same for every cover (tacit, not used).  `(X̂, λ)` is `Xh`, `lam : (restrictScalars ι).obj Xh ⟶ X`. -/
@[blueprint "def:0.S2-analytically-coherent"
  (statement := /-- Let $X$ be a $\mathbf k$-local-ringed space in $\mathcal A(\mathbf K/\mathbf k)$ and $(\hat X,\lambda)$ an
    analytic $\mathbf K$-cover of $X$. A sheaf of modules $J$ on $X$ will be said to be \emph{$X$-analytically coherent}
    if $\lambda^*(J)$ is a coherent sheaf of modules on $\hat X$. (p.~125.) Formalization note (encoding): there is an
    analytic $\mathbf K$-cover $(\hat X,\lambda)$ with $\lambda^*(J)$ coherent (by the uniqueness of the cover, p.~122,
    equivalent to every cover). -/)
  (latexEnv := "definition")]
def IsAnalyticallyCoherentOn (X : LRSOver k) (J : OModules X.left) : Prop :=
  ∃ (Xh : LRSOver K) (lam : (restrictScalars ι).obj Xh ⟶ X), IsAnalyticCover ι X Xh lam ∧
    (RModule.mk Xh.left ((OModules.pullback lam.left).obj J)).IsCoherent

/-- The category of `K`-analytically coherent `(ℛ/k)`-modules: the full subcategory of `𝓜(𝔄(K/k))` of the modules `(X, J)`
with `J` `X`-analytically coherent (the category of assertion (c)).

> Accordingly, an (ℛ/k)-module (X, J) in 𝓜(𝔄(K/k)) will be said to be K-analytically coherent if J is so. (pp. 125–126)

Definition (pp. 125–126). -/
@[blueprint "def:0.S2-analytically-coherent-modules"
  (statement := /-- Accordingly, an $(\mathcal R/\mathbf k)$-module $(X,J)$ in $\mathcal M(\mathcal A(\mathbf K/\mathbf k))$ will be
    said to be \emph{$\mathbf K$-analytically coherent} if $J$ is so. (pp.~125--126.) Formalization note (encoding):
    the property of objects of $\mathcal M(\mathcal A(\mathbf K/\mathbf k))$; the full subcategory of assertion (c). -/)
  (latexEnv := "definition")]
def analyticallyCoherentModules : ObjectProperty (RModuleOver (specLRS k)) :=
  fun N => analyticCoverModules ι N ∧ IsAnalyticallyCoherentOn ι (Over.mk (Y := N.left.X) N.hom) N.left.J

end Categories

section AnalyticOverK

variable (K : Type) [RCLike K]

/-- The category `𝓜*(𝔄n/K)`: the coherent `(ℛ/K)`-modules `(X, J)` with `X` an analytic `K`-space.

> Let us consider the case of k = K. Let 𝓜*(𝔄n/K) denoted [sic] the full subcategory of 𝓜(𝔄n/K) of those which are
> coherent. (p. 126)

Definition (p. 126).  The misprint "denoted" is kept in the quotation.  Formalization note (encoding): the object
property on `RModuleOver (specLRS K)`: `X` analytic (`IsAnalyticSpace`, with the structural morphism) and `J` coherent
(`RModule.IsCoherent`: finite presentation, Serre's coherence by Oka's theorem on analytic spaces). -/
@[blueprint "def:0.S2-coherent-analytic-modules"
  (statement := /-- Let us consider the case of $\mathbf k=\mathbf K$. Let $\mathcal M^*(\mathcal{A}n/\mathbf K)$ denoted [sic] the full
    subcategory of $\mathcal M(\mathcal{A}n/\mathbf K)$ of those which are coherent. (p.~126.) Formalization note
    (encoding): the object property ``$X$ is an analytic $\mathbf K$-space and $J$ is coherent'' on
    $\mathcal M(\mathcal R/\mathbf K)$; coherent means of finite presentation (equivalent to Serre's by Oka's theorem). -/)
  (latexEnv := "definition")]
def analyticCoherentModules : ObjectProperty (RModuleOver (specLRS K)) :=
  fun N => IsAnalyticSpace (Over.mk (Y := N.left.X) N.hom) ∧ N.left.IsCoherent

/-- The category `𝒥*(𝔄n/K)`: the coherent `(ℛ/K)`-ideals `(X, J)` with `X` an analytic `K`-space.

> Let us denote by 𝒥*(𝔄l/B) the full subcategry [sic] of 𝒥(𝔄l/B) of those which are coherent, and similarly by
> 𝒥*(𝔄n/K) the full subcategory of 𝒥(𝔄n/K) of those which are coherent. (p. 128)

Definition (p. 128).  Formalization note (encoding): as `analyticCoherentModules`, on `RIdealOver (specLRS K)`; "coherent" is
the coherence of the underlying `ℛ`-module. -/
@[blueprint "def:0.S2-coherent-analytic-ideals"
  (statement := /-- Let us denote by $\mathcal J^*(\mathcal{A}n/\mathbf K)$ the full subcategory of $\mathcal J(\mathcal{A}n/\mathbf K)$ of
    those which are coherent. (p.~128.) Formalization note (encoding): the object property ``$X$ is an analytic
    $\mathbf K$-space and $J$ is coherent'' on $\mathcal J(\mathcal R/\mathbf K)$. -/)
  (latexEnv := "definition")]
def analyticCoherentIdeals : ObjectProperty (RIdealOver (specLRS K)) :=
  fun N => IsAnalyticSpace (Over.mk (Y := N.left.X) N.hom) ∧ N.left.toRModule.IsCoherent

/-- The object `(X, J)` of `𝓜*(𝔄n/K)`, for an analytic `K`-space `X` and `J` coherent (encoding). -/
def analyticCoherentModule {X : LRSOver K} (hX : IsAnalyticSpace X) (J : OModules X.left)
    (hJ : (RModule.mk X.left J).IsCoherent) : (analyticCoherentModules K).FullSubcategory :=
  ⟨CostructuredArrow.mk (Y := RModule.mk X.left J) X.hom, hX, hJ⟩

/-- The property `ℛ′ = 𝔄n/K` of a pair (locally ringed space, structural morphism to `Spec K`), as used by
`IsMonoidalBlowingUp`: the space is an analytic `K`-space (p. 129). -/
def analyticSpaceOver (X : LocallyRingedSpace.{0}) (p : X ⟶ specLRS K) : Prop :=
  IsAnalyticSpace (Over.mk p)

variable {K}

/-- "Proper" for morphisms of analytic `K`-spaces: the preimage of every compact subset is compact.

> A projective morphism of algebraic B-schemes (resp. of analytic C-spaces) f: X′ → X is proper in the sense of
> Grothendieck (resp. in the sense that the preimage by f of every compact subset of the underlying topological space of
> X is compact in the underlying topological space of X′). (p. 127)

Definition (p. 127).  Formalization note (encoding): literal; this is `IsProperAn` of the underlying morphism of
locally ringed spaces (`Hironaka/Compat/Analytic/Vocabulary.lean`), not Mathlib's `IsProperMap`. -/
@[blueprint "def:0.S2-proper-analytic"
  (statement := /-- A morphism of analytic $\mathbf K$-spaces $f\colon X'\to X$ is \emph{proper} in the sense that the preimage by
    $f$ of every compact subset of the underlying topological space of $X$ is compact in the underlying topological
    space of $X'$. (p.~127.) -/)
  (latexEnv := "definition")]
def IsProperAnalytic {X' X : LRSOver K} (f : X' ⟶ X) : Prop := IsProperAn f.left

end AnalyticOverK

section Subspaces

variable {K : Type} [RCLike K]

/-- The monoidal transformation of the analytic `K`-space `X` with center the sheaf of ideals `J`.

> Assuming that we have ℛ′ with the property for 𝒥′, we can define a blowing-up (N, Φ) of (X, J) ∈ 𝒥′ in the category
> 𝒥′, where N = (P, I) and Φ = (f, φ), by the following universal mapping property:
> (1) P and f: P → X belong to ℛ′, and f⁻¹(J) is invertible, and
> (2) for every pair (P′, f′) of P′ and f′: P′ → X both belonging to ℛ′, if f′⁻¹(J) is invertible, there exists a unique
> g: P′ → P in ℛ′ such that f′ = f∘g. ... Given X and D, the pair (D, f) of D and a morphism f: P → X satisfying the
> conditions (1) and (2) for J will be called the monoidal transformation of X with center D, where J is the sheaf of
> ideals of D on X. (p. 129)

Definition (p. 129).  Formalization notes (encoding): the specialization `ℛ′ = 𝔄n/K` of `IsMonoidalBlowingUp`
(`BlowingUpModules.lean`, `S = Spec K`, `R' = analyticSpaceOver K`); the data is the pair `(P, f)` with `f` a `K`-morphism,
the center being the index `J` (as the paper's "(D, f)"; two centers give two transformations even when `f` is the same).
The center is a sheaf of ideals `J` on `X`, not necessarily of the form `D.1` for an `AnalyticSubspace D` (this lets the
center `D ∩ X`, defined by the sum of two sheaves of ideals, be used without proving that the sum is coherent).  For a
center `D`, use `AnalyticMonoidalTransformation X D.1`. -/
@[blueprint "def:0.S2-analytic-monoidal-transformation"
  (statement := /-- Given $X$ and $D$, the pair $(D,f)$ of $D$ and a morphism $f\colon P\to X$ satisfying the conditions (1) and (2)
    for $J$, i.e.\ $P$ and $f$ belong to $\mathcal{A}n/\mathbf K$, $f^{-1}(J)$ is invertible, and for every
    $f'\colon P'\to X$ in $\mathcal{A}n/\mathbf K$ with $f'^{-1}(J)$ invertible there is a unique $g\colon P'\to P$ in
    $\mathcal{A}n/\mathbf K$ with $f'=f\circ g$, will be called the \emph{monoidal transformation of $X$ with center $D$},
    where $J$ is the sheaf of ideals of $D$ on $X$. (p.~129.) Formalization note (encoding): $J$ is a sheaf of ideals
    on the analytic space $X$ (for a center $D$, its coherent ideal); the data is $(P,f)$. -/)
  (latexEnv := "definition")]
structure AnalyticMonoidalTransformation (X : LRSOver K) (J : IdealSheaf X.left) where
  /-- The analytic `K`-space `P`. -/
  P : LRSOver K
  /-- The morphism `f : P ⟶ X` over `Spec K`. -/
  f : P ⟶ X
  /-- (1) and (2) of p. 129 with `ℛ′ = 𝔄n/K`. -/
  isMonoidal : IsMonoidalBlowingUp (analyticSpaceOver K) J.toRIdeal X.hom P.hom f.left

/-- The monoidal transformation of the analytic `K`-space `X` with center the analytic subspace `D` (the sheaf of ideals of
`D` on `X` is `D.1`), p. 129. -/
abbrev AnalyticSubspace.MonoidalTransformation {X : LRSOver K} (D : AnalyticSubspace X) :=
  AnalyticMonoidalTransformation X D.1

end Subspaces

section Projective

/-- The object `(X, J)` of `𝓜*(𝔄n/ℂ)` (encoding), as `analyticCoherentModule`. -/
abbrev analyticCoherentModuleℂ {X : LRSOver ℂ} (hX : IsAnalyticSpace X) (J : OModules X.left)
    (hJ : (RModule.mk X.left J).IsCoherent) : (analyticCoherentModules ℂ).FullSubcategory :=
  analyticCoherentModule ℂ hX J hJ

/-- The canonical morphism `(f, φ) : (X′, J′) ⟶ (X, f_*(J′))` of `𝓜*(𝔄n/ℂ)`, where `φ : f^*(f_*(J′)) → J′` is the
canonical `f`-epimorphism (assumed epi) (p. 126, encoding; the analytic twin of `algebraicCoherentModuleMap`). -/
def analyticCoherentModuleMap {X' X : LRSOver ℂ} (hX' : IsAnalyticSpace X') (hX : IsAnalyticSpace X) (f : X' ⟶ X)
    (J' : OModules X'.left) (hJ' : (RModule.mk X'.left J').IsCoherent)
    (hfJ' : (RModule.mk X.left ((OModules.pushforward f.left).obj J')).IsCoherent)
    (hε : Epi ((OModules.pullbackPushforwardAdjunction f.left).counit.app J')) :
    analyticCoherentModule ℂ hX' J' hJ' ⟶ analyticCoherentModule ℂ hX ((OModules.pushforward f.left).obj J') hfJ' :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (⟨f.left, (OModules.pullbackPushforwardAdjunction f.left).counit.app J', hε⟩ :
      RModule.Hom (RModule.mk X'.left J') (RModule.mk X.left ((OModules.pushforward f.left).obj J')))
    (Over.w f))

/-- The morphism `f : X' → X` of analytic `ℂ`-spaces is projective, in the first definition (p. 126), read literally.

> Let f: X′ → X be a morphism of algebraic B-schemes (resp. analytic C-spaces). Suppose we have a coherent sheaf of
> O_{X′}-modules J′ on X′ such that the canonical homomorphism of f_*(J′) to J′ is an f-epimorphism. Suppose that f_*(J′)
> is coherent. ... Let (N′, Φ′) and (N, Φ) be the blowings-up of (X′, J′) and (X, f_*(J′)), respectively, in the category
> 𝓜*(𝔄l/B) (resp. in 𝓜*(𝔄n/C)). We then have a canonical morphism (f̃, φ̃): N′ → N such that Φ∘(f̃, φ̃) = (f, φ)∘Φ′ ...
> (p. 126)

> We say that f is projective if for every quasi-compact (resp. compact) subset T of the underlying topological space of
> X, we can find a coherent sheaf J′ on X′, as above, such that J′ | f⁻¹(T) is invertible on X′ | f⁻¹(T) and that f̃
> induces an isomorphism of X̃′ | (f∘h′)⁻¹(T) to X | h⁻¹(T). (p. 126)

Definition (p. 126), the analytic twin of `IsProjectiveFirst`: `ℛ′ = 𝔄n/ℂ`, `T` compact, the blowings-up taken in
`𝓜*(𝔄n/ℂ)` (`analyticCoherentModules ℂ`).  Formalization notes (encoding and deviations): the misprint `X | h⁻¹(T)` is read
`X̃ | h⁻¹(T)` (a tilde is missing); `J′`, the two blowings-up and `ψ = (f̃, φ̃)` are existentially quantified with
`ψ ≫ Φ = Φ′ ≫ (f, φ)`; the restrictions to non-open subsets are encoded stalkwise (`RestrictsToIso`); invertibility of
`J′|f⁻¹(T)` is invertibility at every point of `f⁻¹(T)` (equivalent for coherent `J′`).  Read literally this is far too
narrow (`f̃` is an isomorphism onto `P(f_*J′)`); see `IsProjectiveFirstAnClosed`, stated beside it. -/
@[blueprint "def:0.S2-projective-first-analytic"
  (statement := /-- Let $f\colon X'\to X$ be a morphism of analytic $\mathbf C$-spaces, $J'$ a coherent sheaf on $X'$ such that the
    canonical homomorphism of $f_*(J')$ to $J'$ is an $f$-epimorphism and $f_*(J')$ is coherent, and let $(N',\Phi')$,
    $(N,\Phi)$ be the blowings-up of $(X',J')$, $(X,f_*(J'))$ in $\mathcal M^*(\mathcal{A}n/\mathbf C)$, with canonical
    morphism $(\tilde f,\tilde\varphi)\colon N'\to N$ with $\Phi\circ(\tilde f,\tilde\varphi)=(f,\varphi)\circ\Phi'$
    (p.~126; summary). We say that $f$ is \emph{projective} if for every compact subset $\mathbf T$ of the underlying
    topological space of $X$, we can find a coherent sheaf $J'$ on $X'$, as above, such that $J'|f^{-1}(\mathbf T)$ is
    invertible on $X'|f^{-1}(\mathbf T)$ and that $\tilde f$ induces an isomorphism of
    $\tilde X'|(f\circ h')^{-1}(\mathbf T)$ to $\tilde X|h^{-1}(\mathbf T)$. (p.~126.) Formalization notes: the printed
    target $X|h^{-1}(\mathbf T)$ is read $\tilde X|h^{-1}(\mathbf T)$ (a tilde is missing); restrictions to non-open
    subsets are encoded stalkwise (homeomorphism of the subspaces and isomorphisms of stalks); the blowings-up and $J'$
    are existentially quantified. The literal reading is far too narrow; the closed-immersion reading is stated beside
    it. -/)
  (latexEnv := "definition")]
def IsProjectiveFirstAn {X' X : LRSOver ℂ} (hX' : IsAnalyticSpace X') (hX : IsAnalyticSpace X) (f : X' ⟶ X) : Prop :=
  ∀ T : Set X.left, IsCompact T →
    ∃ (J' : OModules X'.left) (hJ' : (RModule.mk X'.left J').IsCoherent)
      (hfJ' : (RModule.mk X.left ((OModules.pushforward f.left).obj J')).IsCoherent)
      (hε : Epi ((OModules.pullbackPushforwardAdjunction f.left).counit.app J')),
      (∀ x ∈ f.left.base ⁻¹' T, (RModule.mk X'.left J').IsInvertibleAt x) ∧
      ∃ (N' N : (analyticCoherentModules ℂ).FullSubcategory)
        (Φ' : N' ⟶ analyticCoherentModule ℂ hX' J' hJ')
        (Φ : N ⟶ analyticCoherentModule ℂ hX ((OModules.pushforward f.left).obj J') hfJ')
        (ψ : N' ⟶ N),
        IsBlowingUp ((analyticCoherentModules ℂ).ι ⋙ RModuleOver.forget _) Φ' ∧
        IsBlowingUp ((analyticCoherentModules ℂ).ι ⋙ RModuleOver.forget _) Φ ∧
        ψ ≫ Φ = Φ' ≫ analyticCoherentModuleMap hX' hX f J' hJ' hfJ' hε ∧
        RestrictsToIso ψ.hom.left.f ((Φ'.hom.left.f ≫ f.left).base ⁻¹' T) (Φ.hom.left.f.base ⁻¹' T)

/-- The morphism `f : X' → X` of analytic `ℂ`-spaces is projective, in the closed-immersion reading of the first
definition (p. 126).

> We say that f is projective if for every quasi-compact (resp. compact) subset T of the underlying topological space of
> X, we can find a coherent sheaf J′ on X′, as above, such that J′ | f⁻¹(T) is invertible on X′ | f⁻¹(T) and that f̃
> induces an isomorphism of X̃′ | (f∘h′)⁻¹(T) to X | h⁻¹(T). (p. 126)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`IsProjectiveFirstAn`), both readings are formalized; the literal reading is far too narrow (an isomorphism onto
`P(f_*J′)`).  Definition.  Formalization note: identical to `IsProjectiveFirstAn` except that `f̃` induces an isomorphism
onto a closed subspace, encoded by `RestrictsToClosedImmersion` in place of `RestrictsToIso`; the analytic twin of
`IsProjectiveFirstClosed`. -/
@[blueprint "def:0.S2-projective-first-analytic-closed"
  (statement := /-- We say that $f$ is \emph{projective} if for every compact subset $\mathbf T$ of the underlying topological space
    of $X$, we can find a coherent sheaf $J'$ on $X'$, as above, such that $J'|f^{-1}(\mathbf T)$ is invertible on
    $X'|f^{-1}(\mathbf T)$ and that $\tilde f$ induces an isomorphism of $\tilde X'|(f\circ h')^{-1}(\mathbf T)$ to
    $X|h^{-1}(\mathbf T)$ (p.~126; as printed, the target has no tilde: a tilde is missing, and the faithful reading is
    $\tilde X|h^{-1}(\mathbf T)$). Closed-immersion reading, stated beside the literal reading: $\tilde f$
    induces an isomorphism onto a closed subspace of $\tilde X|h^{-1}(\mathbf T)$. The literal reading is far too
    narrow (an isomorphism onto $P(f_*J')$). Definition. -/)
  (latexEnv := "definition")]
def IsProjectiveFirstAnClosed {X' X : LRSOver ℂ} (hX' : IsAnalyticSpace X') (hX : IsAnalyticSpace X)
    (f : X' ⟶ X) : Prop :=
  ∀ T : Set X.left, IsCompact T →
    ∃ (J' : OModules X'.left) (hJ' : (RModule.mk X'.left J').IsCoherent)
      (hfJ' : (RModule.mk X.left ((OModules.pushforward f.left).obj J')).IsCoherent)
      (hε : Epi ((OModules.pullbackPushforwardAdjunction f.left).counit.app J')),
      (∀ x ∈ f.left.base ⁻¹' T, (RModule.mk X'.left J').IsInvertibleAt x) ∧
      ∃ (N' N : (analyticCoherentModules ℂ).FullSubcategory)
        (Φ' : N' ⟶ analyticCoherentModule ℂ hX' J' hJ')
        (Φ : N ⟶ analyticCoherentModule ℂ hX ((OModules.pushforward f.left).obj J') hfJ')
        (ψ : N' ⟶ N),
        IsBlowingUp ((analyticCoherentModules ℂ).ι ⋙ RModuleOver.forget _) Φ' ∧
        IsBlowingUp ((analyticCoherentModules ℂ).ι ⋙ RModuleOver.forget _) Φ ∧
        ψ ≫ Φ = Φ' ≫ analyticCoherentModuleMap hX' hX f J' hJ' hfJ' hε ∧
        RestrictsToClosedImmersion ψ.hom.left.f ((Φ'.hom.left.f ≫ f.left).base ⁻¹' T) (Φ.hom.left.f.base ⁻¹' T)

/-- The analytic `ℂ`-space `X` is projective (first definition, literal reading): its structural morphism
`X ⟶ Spec ℂ` is projective.

> We say that an algebraic B-scheme (resp. an analytic C-space) X is projective if the structural morphism of X to
> Spec(B) (resp. to Spec(C)) is projective. (p. 126)

Definition (p. 126).  Formalization note (encoding): `Spec ℂ` is an analytic `ℂ`-space with the identity as structural
morphism (the point `(ℂ⁰, A_{ℂ⁰})`); as for `IsProjectiveSchemeFirst`, this is part of the statement, and the structural
morphism `X ⟶ Spec ℂ` is a morphism of `LRSOver ℂ` to the object `Over.mk (𝟙 (specLRS ℂ))`. -/
@[blueprint "def:0.S2-projective-space-first-analytic"
  (statement := /-- We say that an analytic $\mathbf C$-space $X$ is \emph{projective} if the structural morphism of $X$ to
    $\operatorname{Spec}(\mathbf C)$ is projective. (p.~126.) Formalization note (encoding): projectivity of morphisms is
    the first definition (p.~126), read literally; $\operatorname{Spec}(\mathbf C)$ is an analytic $\mathbf C$-space. -/)
  (latexEnv := "definition")]
def IsProjectiveSpaceFirstAn (X : LRSOver ℂ) (hX : IsAnalyticSpace X) : Prop :=
  ∃ hB : IsAnalyticSpace (Over.mk (𝟙 (specLRS ℂ))),
    IsProjectiveFirstAn hX hB (Over.homMk X.hom (Category.comp_id X.hom) : X ⟶ Over.mk (𝟙 (specLRS ℂ)))

/-- The analytic `ℂ`-space `X` is projective, in the closed-immersion reading of the first definition: its structural
morphism `X ⟶ Spec ℂ` is projective in that reading.

> We say that an algebraic B-scheme (resp. an analytic C-space) X is projective if the structural morphism of X to
> Spec(B) (resp. to Spec(C)) is projective. (p. 126)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`IsProjectiveSpaceFirstAn`), both readings are formalized; the literal reading is far too narrow.  Definition.  The
analytic twin of `IsProjectiveSchemeFirstClosed`. -/
@[blueprint "def:0.S2-projective-space-first-analytic-closed"
  (statement := /-- We say that an analytic $\mathbf C$-space $X$ is \emph{projective} if the structural morphism of $X$ to
    $\operatorname{Spec}(\mathbf C)$ is projective. (p.~126.) Closed-immersion reading, stated beside the literal
    reading: projectivity of morphisms is the closed-immersion reading of the first definition. Definition. -/)
  (latexEnv := "definition")]
def IsProjectiveSpaceFirstAnClosed (X : LRSOver ℂ) (hX : IsAnalyticSpace X) : Prop :=
  ∃ hB : IsAnalyticSpace (Over.mk (𝟙 (specLRS ℂ))),
    IsProjectiveFirstAnClosed hX hB (Over.homMk X.hom (Category.comp_id X.hom) : X ⟶ Over.mk (𝟙 (specLRS ℂ)))

end Projective

end Hironaka

end
