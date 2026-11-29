/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/

module

public import Architect
public import Hironaka.Ch0.AnalyticCovers
public import Hironaka.Ch0.Generalities
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Ch. 0 §1 (pp. 120–122): the claims about analytic spaces, as statements

The analytic part of §1 makes claims about the objects defined in `AnalyticSpaces.lean` and `AnalyticCovers.lean`.  Each is
stated here as a `def … : Prop`, exactly as printed, with its classification in the docstring: *cited* (the paper cites it),
*stated without proof* (the paper states it with neither argument nor citation), *deferred* (to the forthcoming papers [9],
[10]) or *argued* (the paper gives a derivation or names the results it follows from; not proved here).  None is proved here, and none is
assumed by a later statement unless the later statement takes it as an explicit hypothesis.

## Claims formalized

* p. 120: `AlphaIsoExists` (αₙ), `ComplexificationExists` (`X(C)` is a ℂ-local-ringed space), `ComplexificationLocalExtension`
  and `ComplexificationCoordination` (the two sentences on `h′∘(f|U) = αₙ∘h_C` and on local ℂⁿ-coordinations),
  `BruhatWhitney` (cited), `GrauertSteinNeighbourhoods` (cited; footnote 9).
* p. 121: `AnalyticRSpaceTheoremsAB` (footnote 10, argued), `SimpleIffOpenModel` (the Jacobian remark, argued),
  `GrauertEmbedding` (cited), `GrauertEmbeddingFailsForSingular`.
* p. 122: `UniversalCoverUnique`, `AlgebraicPreschemeHasAnalyticCover`, `CoverOfSchemeIsAnalytic`,
  `CoverAnalyticImpliesSchemeComplex`, `CoverAnalyticImpliesSchemeFailsReal`, `PreanalyticHasAnalyticCover`,
  `PreAlgebraicSubcategoryOfAnalyticK`, `SteinSpecIsAnalyticCover`, `AnalyticRSpecIsAnalyticCover`, `AnalyticCoverBaseChangeLift`,
  `AnalyticCoverIffBaseChange`.

## Misprints of the source

p. 121, the Jacobian remark: "where G is is an open subset" (quoted with [sic]).

## Formalization notes (encoding)

* Infrastructure for the statements (not claims): `LRSOver.restrictHom` (the inclusion `X|U ⟶ X|V` for `U ⊆ V`),
  `complexRealIncl` (`(Cⁿ, A_{Cⁿ})|Rⁿ ⟶ (Cⁿ, A_{Cⁿ})`), `ComplexificationRestriction` (`X(C)|U` as the complexification of
  `X|U` with an open immersion into `X(C)`), `ComplexExtension`, `specGamma` (`Spec Γ(X̂, O_X̂)` as a `K`-local-ringed space),
  `HasCoverUniversalProperty` (the property (*) of p. 122), `analyticBaseChange` (the product `X ×_{Spec k} Spec K`).
* "Irreducible" for an analytic space is analytic irreducibility (`IsAnalyticallyIrreducibleSpace`), which includes
  non-emptiness; Mathlib's `IrreducibleSpace` is never used (an analytic space is Hausdorff).  The empty space is therefore
  excluded from `GrauertEmbedding`, which the paper does not mention.
* The analytic cover of p. 122 and its universal property (*) quantify over `K`-local-ringed spaces in universe `0`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace Hironaka

/-! ### Infrastructure for the statements -/

/-- The inclusion of the restriction to an open subset of a locally ringed space is an open immersion (instance made
available for `Opens`). -/
instance isOpenImmersion_ofRestrict_opens (X : LocallyRingedSpace.{0}) (U : Opens X.toTopCat) :
    LocallyRingedSpace.IsOpenImmersion (X.ofRestrict U.isOpenEmbedding) :=
  LocallyRingedSpace.IsOpenImmersion.ofRestrict _ U.isOpenEmbedding

namespace LRSOver

variable {B : Type} [CommRing B]

/-- The inclusion `X|U ⟶ X|V` of the restrictions of a `B`-local-ringed space to open subsets `U ⊆ V`. -/
def restrictHom (X : LRSOver B) {U V : Opens X.left} (h : U ≤ V) : X.restrict U ⟶ X.restrict V :=
  have hsub : Set.range (X.left.ofRestrict U.isOpenEmbedding).base ⊆
      Set.range (X.left.ofRestrict V.isOpenEmbedding).base := by
    intro y hy
    obtain ⟨u, rfl⟩ := hy
    exact ⟨⟨u.1, h u.2⟩, rfl⟩
  Over.homMk
    (LocallyRingedSpace.IsOpenImmersion.lift (H := isOpenImmersion_ofRestrict_opens X.left V)
      (X.left.ofRestrict V.isOpenEmbedding) (X.left.ofRestrict U.isOpenEmbedding) hsub)
    (by
      have e := LocallyRingedSpace.IsOpenImmersion.lift_fac (H := isOpenImmersion_ofRestrict_opens X.left V)
        (X.left.ofRestrict V.isOpenEmbedding) (X.left.ofRestrict U.isOpenEmbedding) hsub
      exact (Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ X.hom) e))

end LRSOver

variable {K : Type} [RCLike K]

/-- The inclusion `(Cⁿ, A_{Cⁿ}) | Rⁿ ⟶ (Cⁿ, A_{Cⁿ})` as a `ℂ`-morphism. -/
def complexRealIncl (n : ℕ) : complexRealPoints n ⟶ analyticModel ℂ n :=
  Over.homMk ((analyticSpace ℂ n).ofRestrictSubset (Set.range (realToComplex n) : Set (analyticSpace ℂ n))) rfl

/-- `X(C)|U` as the complexification of `X|U` together with an open immersion `j` of `X(C)|U` into `X(C)` over the inclusion
`X|U ⊆ X`. -/
structure ComplexificationRestriction {X : LRSOver ℝ} (C : Complexification X) (U : Opens X.left) where
  /-- The complexification of `X|U`. -/
  CU : Complexification (X.restrict U)
  /-- The inclusion of `X(C)|U` into `X(C)`. -/
  j : CU.Z ⟶ C.Z
  /-- `j` is an open immersion. -/
  isOpenImmersion : LocallyRingedSpace.IsOpenImmersion j.left
  /-- `j` lies over the inclusion `X|U ⊆ X`. -/
  comm : j.left ≫ C.ρ = CU.ρ ≫ X.left.ofRestrict U.isOpenEmbedding

/-- The conclusion of the first sentence on p. 120: the `ℂ`-morphism `h′ : Y|U′ ⟶ (Cⁿ, A_{Cⁿ})` with
`h′ ∘ (f|U) = αₙ ∘ h_C` (`αₙ` followed by the inclusion `Cⁿ|Rⁿ ⊆ Cⁿ`), where `f|U : X(C)|U ⟶ Y|U′` is the factorization of
`j ≫ f` through the open `U′`. -/
def ComplexExtension {X : LRSOver ℝ} (C : Complexification X) (Y : LRSOver ℂ) (f : C.Z ⟶ Y) {U : Opens X.left}
    (R : ComplexificationRestriction C U) {n : ℕ} (A : AlphaIso n) (hC : R.CU.Z ⟶ A.C.Z) (U' : Opens Y.left)
    (h' : Y.restrict U' ⟶ analyticModel ℂ n) : Prop :=
  ∃ g : R.CU.Z ⟶ Y.restrict U', g.left ≫ Y.left.ofRestrict U'.isOpenEmbedding = (R.j ≫ f).left ∧
    g ≫ h' = hC ≫ A.α.hom ≫ complexRealIncl n

/-! ### Claims of p. 120 -/

/-- The natural `ℂ`-isomorphism `αₙ` exists, for every `n`.

> We have a natural C-isomorphism αₙ: (Rⁿ, A_{Rⁿ} ⊗_R C) → (Cⁿ, A_{Cⁿ}) | Rⁿ. (p. 120)

Stated without proof (p. 120); not proved here.  Formalization note (encoding): `AlphaIso n` is the datum of the
complexification of `(Rⁿ, A_{Rⁿ})`, the isomorphism and its pinning property (see the definition); the claim is its existence.
(Standard background: `A_{Rⁿ,x} ⊗_ℝ ℂ ≅ A_{Cⁿ,x}`, extension of convergent series to a complex neighbourhood.) -/
@[blueprint "prop:0.S1-alpha-n-exists"
  (statement := /-- We have a natural $\mathbf C$-isomorphism $\alpha_n\colon(\mathbf R^n,A_{\mathbf R^n}\otimes_{\mathbf R}\mathbf C)
    \to(\mathbf C^n,A_{\mathbf C^n})|\mathbf R^n$. (p.~120.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def AlphaIsoExists : Prop := ∀ n : ℕ, Nonempty (AlphaIso n)

/-- `(X, O_X ⊗_R C)` is a `ℂ`-local-ringed space: for every preanalytic `ℝ`-space `X` there is a complexification `(Z, ρ)`.

> Let X = (X, O_X) be a preanalytic R-space. Then (X, O_X ⊗_R C) is a C-local-ringed space, which will be denoted by X(C).
> (p. 120)

Stated without proof (p. 120); not proved here.  Formalization note (encoding): `X(C)` is the datum `(Z, ρ)` of
`IsComplexification`; the claim that `(X, O_X ⊗_ℝ ℂ)` is a local-ringed space is that such a `Z` exists. -/
@[blueprint "prop:0.S1-complexification-exists"
  (statement := /-- Let $X=(\mathbf X,O_X)$ be a preanalytic $\mathbf R$-space. Then $(\mathbf X,O_X\otimes_{\mathbf R}\mathbf C)$
    is a $\mathbf C$-local-ringed space, which will be denoted by $X(\mathbf C)$. (p.~120.) Not proved here: stated without
    proof. Formalization note (encoding): the claim is that a datum $(Z,\rho)$ with $Z$ a $\mathbf C$-local-ringed space
    and $O_{Z,z}\cong O_{X,\rho z}\otimes_{\mathbf R}\mathbf C$ exists. -/)
  (latexEnv := "proposition")]
def ComplexificationExists : Prop :=
  ∀ X : LRSOver ℝ, IsPreanalyticSpace X → Nonempty (Complexification X)

/-- The first sentence after the definition of a preanalytic complexification: the morphisms `h` to `(Rⁿ, A_{Rⁿ})` extend to
complex neighbourhoods.

> If (Y, f) is a pre-analytic complexification of an analytic R-space X, then for every point x of X there exists an open
> neighborhood U of x in the underlying topological space of X such that any R-morphism h of X | U to (Rⁿ, A_{Rⁿ}) induces a
> C-morphism h′ of Y | U′ to (Cⁿ, A_{Cⁿ}), where U′ is an open neighborhood of f(U) in the underlying topological space of Y,
> such that h′∘(f | U) = αₙ∘h_C, where h_C denotes the C-morphism, induced by h, from X(C) | U to (Rⁿ, A_{Rⁿ} ⊗_R C). (p. 120)

Stated without proof (p. 120); not proved here.  Formalization notes (encoding): `U` is chosen before `h` and `n`; `X(C)|U` is a
complexification of `X|U` with an open immersion into `X(C)` (`ComplexificationRestriction`); `h_C` is a `ℂ`-morphism with
`h_C ≫ ρₙ = ρ ≫ h` (`IsInducedComplexMorphism`), for every `αₙ` (`AlphaIso`); the conclusion is `ComplexExtension`. The
claim is stated for every such `αₙ`, which is stronger than for the chosen one only if `αₙ` were not unique (it is, by the
pinning property). -/
@[blueprint "prop:0.S1-complexification-extension"
  (statement := /-- If $(Y,f)$ is a pre-analytic complexification of an analytic $\mathbf R$-space $X$, then for every point
    $x$ of $X$ there exists an open neighborhood $U$ of $x$ such that any $\mathbf R$-morphism $h$ of $X|U$ to
    $(\mathbf R^n,A_{\mathbf R^n})$ induces a $\mathbf C$-morphism $h'$ of $Y|U'$ to $(\mathbf C^n,A_{\mathbf C^n})$, where $U'$
    is an open neighborhood of $f(U)$ in $Y$, such that $h'\circ(f|U)=\alpha_n\circ h_{\mathbf C}$. (p.~120.) Not proved
    here: stated without proof. -/)
  (latexEnv := "proposition")]
def ComplexificationLocalExtension : Prop :=
  ∀ (X : LRSOver ℝ), IsAnalyticSpace X → ∀ (C : Complexification X) (Y : LRSOver ℂ) (f : C.Z ⟶ Y),
    IsPreanalyticComplexification X C Y f → ∀ x : X.left, ∃ U : Opens X.left, x ∈ U ∧
      ∀ (R : ComplexificationRestriction C U) (n : ℕ) (h : X.restrict U ⟶ analyticModel ℝ n) (A : AlphaIso n)
        (hC : R.CU.Z ⟶ A.C.Z), IsInducedComplexMorphism R.CU h A hC →
          ∃ (U' : Opens Y.left) (h' : Y.restrict U' ⟶ analyticModel ℂ n), ComplexExtension C Y f R A hC U' h'

/-- Local `ℝⁿ`-coordinations of `X` extend to local `ℂⁿ`-coordinations of `Y`.

> If (U, h) is a local Rⁿ-coordination of X at x, then for a sufficiently small neighborhood U″ of f(U) in U′, the pair
> (U″, h′ | U″) is a local Cⁿ-coordination of Y at f(x). (p. 120)

Stated without proof (p. 120); not proved here.  Formalization notes (encoding): `(U, h)` is a `LocalCoordination X x n` `c`; `h′`,
`U′` are as in `ComplexificationLocalExtension` for `h = c.h` (data satisfying `ComplexExtension`); `f(x)` is `f(z)` for the
point `z` of `X(C)` with `ρ z = x` (`ρ` is a homeomorphism); "`h′|U″`" is `Y.restrictHom` followed by `h′`; "sufficiently small
neighborhood of `f(U)`" is an open `U″ ⊆ U′` containing the image of `X(C)|U`, that is `c'.U`. -/
@[blueprint "prop:0.S1-complexification-coordination"
  (statement := /-- If $(U,h)$ is a local $\mathbf R^n$-coordination of $X$ at $x$, then for a sufficiently small neighborhood
    $U''$ of $f(U)$ in $U'$, the pair $(U'',h'|U'')$ is a local $\mathbf C^n$-coordination of $Y$ at $f(x)$. (p.~120.) Not
    proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def ComplexificationCoordination : Prop :=
  ∀ (X : LRSOver ℝ), IsAnalyticSpace X → ∀ (C : Complexification X) (Y : LRSOver ℂ) (f : C.Z ⟶ Y),
    IsPreanalyticComplexification X C Y f → ∀ (x : X.left) (n : ℕ) (c : LocalCoordination X x n)
      (R : ComplexificationRestriction C c.U) (A : AlphaIso n) (hC : R.CU.Z ⟶ A.C.Z),
      IsInducedComplexMorphism R.CU c.h A hC → ∀ (U' : Opens Y.left) (h' : Y.restrict U' ⟶ analyticModel ℂ n),
        ComplexExtension C Y f R A hC U' h' → ∀ z : C.Z.left, C.ρ.base z = x →
          ∃ (c' : LocalCoordination Y (f.left.base z) n) (hle : c'.U ≤ U'),
            Set.range (R.j ≫ f).left.base ⊆ (c'.U : Set Y.left) ∧ c'.h = LRSOver.restrictHom Y hle ≫ h'

/-- The complexification theorem: every analytic `ℝ`-space admits an analytic complexification.

> Due to H. Whitney and F. Bruhat is the following complexification theorem: Every analytic R-space admits an analytic
> complexification.⁷ (p. 120)  Footnote 7: cf. Proposition 1 of Bruhat–Whitney [3]. Their proof is applicable to any analytic
> R-space which may have singularities. (cf. [9].)

Cited (Bruhat–Whitney [3], Proposition 1); not proved here.  The extension of the proof to analytic spaces with singularities is
deferred by the paper to [9] (footnote 7); the statement is as printed, for every analytic `ℝ`-space. -/
@[blueprint "thm:0.S1-bruhat-whitney"
  (statement := /-- Every analytic $\mathbf R$-space admits an analytic complexification. (Due to H. Whitney and F. Bruhat,
    Bruhat--Whitney [3], Prop.~1; their proof is applicable to analytic $\mathbf R$-spaces with singularities, cf.\ [9]; p.~120.) Not
    proved here: cited (and the extension to singular spaces deferred). -/)
  (latexEnv := "theorem")]
def BruhatWhitney : Prop :=
  ∀ X : LRSOver ℝ, IsAnalyticSpace X →
    ∃ (C : Complexification X) (Y : LRSOver ℂ) (f : C.Z ⟶ Y), IsAnalyticComplexification X C Y f

/-! ### Claims of p. 121 -/

/-- Grauert's theorem on Stein neighbourhoods.

> It is due to H. Grauert that, if (Y, f) is an analytic complexification of an analytic R-space X, there exists a fundamental
> system of neighborhoods of f(X) in the underlying topological space of Y such that the restrictions of Y to those
> neighborhoods are Stein spaces.⁹ (p. 121)  Footnote 9: cf. Grauert [5]. His proof can be easily modified and applied to a
> general analytic R-space.

Cited (Grauert [5]); not proved here.  The extension from manifolds to a general analytic `ℝ`-space ("can be easily
modified") is stated without proof.  Formalization note (encoding): "fundamental system of neighborhoods of `f(X)`" is that every
open set containing `f(X)` contains an open neighbourhood `W′` of `f(X)` with `Y|W′` a complex Stein space. -/
@[blueprint "thm:0.S1-grauert-stein"
  (statement := /-- If $(Y,f)$ is an analytic complexification of an analytic $\mathbf R$-space $X$, there exists a fundamental
    system of neighborhoods of $f(\mathbf X)$ in $Y$ such that the restrictions of $Y$ to those neighborhoods are Stein spaces.
    (Due to H.~Grauert, [5]; his proof applies to a general analytic $\mathbf R$-space; p.~121.) Not proved here:
    cited. -/)
  (latexEnv := "theorem")]
def GrauertSteinNeighbourhoods : Prop :=
  ∀ (X : LRSOver ℝ), IsAnalyticSpace X → ∀ (C : Complexification X) (Y : LRSOver ℂ) (f : C.Z ⟶ Y),
    IsAnalyticComplexification X C Y f → ∀ W : Opens Y.left, Set.range f.left.base ⊆ (W : Set Y.left) →
      ∃ W' : Opens Y.left, Set.range f.left.base ⊆ (W' : Set Y.left) ∧ W' ≤ W ∧ IsSteinSpace (Y.restrict W')

/-- Theorems A and B hold for every coherent sheaf of modules on an analytic `ℝ`-space.

> It follows that the Theorems A and B hold for every coherent sheaf of modules on an analytic R-space.¹⁰ (p. 121)
> Footnote 10: This fact may be proved as follows: We first prove it for a real number space, then for every restriction of an
> analytic R-space to a relatively compact open subset (using the fact that such a restriction admits a proper imbedding into a
> real number space by means of Narasimhan [16]), and finally for a general analytic R-space (which, by definition, can be
> expressed as a countable increasing union of relatively compact open subspaces).

Argued (a printed derivation: "it follows" from Grauert's theorem, with the three steps of footnote 10); proved along the three
steps of footnote 10 as `analyticRSpaceTheoremsAB_of_footnoteTen` (`Hironaka/Ch0/AnalyticTheoremsABReal.lean`), from explicit
hypotheses: step 1 (stated without proof in the footnote), Narasimhan's embedding (cited), five cited facts of the theory of
coherent analytic sheaves, and the passage to the union for `H¹`, which the footnote does not print.  Formalization note
(encoding): Theorems A and B are `SteinTheoremA` and `SteinTheoremB`, which are stated for any `K`-local-ringed space. -/
@[blueprint "prop:0.S1-theorems-ab-real"
  (statement := /-- It follows that the Theorems A and B hold for every coherent sheaf of modules on an analytic
    $\mathbf R$-space. (p.~121, footnote 10.) Argued in footnote~10; proved here along its three steps, from explicit
    hypotheses. -/)
  (proof := /-- Step~1, A and B for $(\mathbf R^n,A_{\mathbf R^n})$, is stated without proof in the footnote. Step~2: write $X$
    as the union of an increasing sequence of open subsets $U_n$ with compact closures (local compactness and countability at
    infinity); Theorem~B holds on each $X|U_n$ by Narasimhan's embedding. Step~3: with $\varprojlim^1\Gamma(U_n,F)=0$ (not
    printed), the cohomology of an increasing union gives $H^q(X,F)=0$ for $q>0$, and Theorem~A follows from
    Theorem~B. -/)
  (proofUses := ["prop:0.S1-theorems-ab-real-number-space", "prop:0.S1-theorems-ab-relatively-compact",
    "prop:0.S1-analytic-locally-compact", "prop:0.S1-cohomology-increasing-union", "prop:0.S1-exhaustion-lim-one",
    "prop:0.S1-theorem-b-implies-a"])
  (latexEnv := "proposition")]
def AnalyticRSpaceTheoremsAB : Prop :=
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → SteinTheoremA X ∧ SteinTheoremB X

/-- The Jacobian remark: simple points are those with a neighbourhood isomorphic to an open subset of `Kⁿ`.

> By means of jacobian criterion and the implicit function theorem, one can prove that x is a simple point of X if and only if
> there exists an open neighborhood U of x in X such that the restriction X | U is K-isomorphic to a local analytic K-space of
> the form (G, A_{Kⁿ} | G), where G is is [sic] an open subset of Kⁿ. (p. 121)

Argued (p. 121: "one can prove" by means of the Jacobian criterion and the implicit function theorem, which the sentence names;
the argument itself is not printed); not proved here.  Misprint: "is is" for "is" (read "where G is an open subset of Kⁿ").
Formalization note (encoding): `(G, A_{Kⁿ}|G)` is `analyticOpenOver n G` for an
arbitrary open `G ⊆ Kⁿ` (not necessarily connected), the space with `m = 0` generators, taken up to `K`-isomorphism. -/
@[blueprint "prop:0.S1-simple-iff-open-model"
  (statement := /-- By means of jacobian criterion and the implicit function theorem, one can prove that $x$ is a simple point of
    $X$ if and only if there exists an open neighborhood $U$ of $x$ in $X$ such that $X|U$ is $\mathbf K$-isomorphic to a
    local analytic $\mathbf K$-space of the form $(G,A_{\mathbf K^n}|G)$, where $G$ is is [sic] an open subset of $\mathbf K^n$.
    (p.~121.) Not proved here: argued in the paper (by the Jacobian criterion and the implicit function theorem). -/)
  (latexEnv := "proposition")]
def SimpleIffOpenModel (K : Type) [RCLike K] : Prop :=
  ∀ X : LRSOver K, IsPreanalyticSpace X → ∀ x : X.left,
    IsSimplePoint X x ↔ ∃ (U : Opens X.left) (_ : x ∈ U) (n : ℕ) (G : Opens (Kn K n)),
      Nonempty (X.restrict U ≅ analyticOpenOver n G)

/-- Grauert's embedding theorem for non-singular irreducible analytic `ℝ`-spaces.

> It was also proved by H. Grauert that every non-singular irreducible analytic R-space is R-isomorphic to a closed analytic
> subspace of (Rⁿ, A_{Rⁿ}), i.e., an analytic R-space of the form (S, (A_{Rⁿ}/I) | S) where I is a coherent sheaf of ideals in
> A_{Rⁿ} and S denotes the support of the quotient sheaf A_{Rⁿ}/I in Rⁿ.¹¹ (p. 121)  Footnote 11: cf. Grauert [15].

Cited (Grauert [15]); not proved here.  Formalization notes (encoding): "irreducible" is analytic irreducibility
(`IsAnalyticallyIrreducibleSpace`, never Mathlib's `IrreducibleSpace`), which includes non-emptiness; the closed analytic
subspace is an `AnalyticSubspace (analyticModel ℝ n)` and "R-isomorphic" is an isomorphism in `LRSOver ℝ`. -/
@[blueprint "thm:0.S1-grauert-embedding"
  (statement := /-- Every non-singular irreducible analytic $\mathbf R$-space is $\mathbf R$-isomorphic to a closed analytic
    subspace of $(\mathbf R^n,A_{\mathbf R^n})$, i.e., an analytic $\mathbf R$-space of the form
    $(S,(A_{\mathbf R^n}/I)|S)$ where $I$ is a coherent sheaf of ideals in $A_{\mathbf R^n}$ and $S$ denotes the support of the
    quotient sheaf. (Grauert [15]; p.~121.) Not proved here: cited. Formalization note (encoding): irreducible is
    analytic irreducibility. -/)
  (latexEnv := "theorem")]
def GrauertEmbedding : Prop :=
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → IsNonsingularSpace X → IsAnalyticallyIrreducibleSpace X.left →
    ∃ (n : ℕ) (D : AnalyticSubspace (analyticModel ℝ n)), Nonempty (X ≅ D.toLRSOver)

/-- The embedding of `GrauertEmbedding` fails in general for analytic `ℝ`-spaces with singularities.

> This is not true in general if it has singularities. (p. 121)

Stated without proof (p. 121); not proved here.  Formalization note (encoding): the negation of the universal statement for
irreducible analytic `ℝ`-spaces without the non-singularity hypothesis. -/
@[blueprint "prop:0.S1-embedding-fails"
  (statement := /-- This is not true in general if it has singularities. (p.~121.) Not proved here: stated without proof.
    Formalization note (encoding): there is an irreducible analytic $\mathbf R$-space, necessarily singular, that is not
    $\mathbf R$-isomorphic to a closed analytic subspace of any $(\mathbf R^n,A_{\mathbf R^n})$. -/)
  (latexEnv := "proposition")]
def GrauertEmbeddingFailsForSingular : Prop :=
  ¬ ∀ X : LRSOver ℝ, IsAnalyticSpace X → IsAnalyticallyIrreducibleSpace X.left →
    ∃ (n : ℕ) (D : AnalyticSubspace (analyticModel ℝ n)), Nonempty (X ≅ D.toLRSOver)

/-! ### Claims of p. 122 -/

/-- The universal mapping property (*) of a pair `(X̂, λ)`, as a conjunct of `IsAnalyticCover`. -/
def HasCoverUniversalProperty {k : Type} [Field k] (ι : k →+* K) (X : LRSOver k) (Xh : LRSOver K)
    (lam : (restrictScalars ι).obj Xh ⟶ X) : Prop :=
  IsPreanalyticSpace Xh ∧
  ∀ (Xh' : LRSOver K) (lam' : (restrictScalars ι).obj Xh' ⟶ X), IsPreanalyticSpace Xh' →
    ∃! mu : Xh' ⟶ Xh, (restrictScalars ι).map mu ≫ lam = lam'

/-- A pair with the universal property (*) is unique up to a `K`-isomorphism.

> If a pair (X̂, λ) exists for a given X, which satisfies (*), then it is unique up to a K-isomorphism of X̂, … (p. 122)

Stated without proof (p. 122); not proved here (a formal consequence of (*)).  Formalization note (encoding): for two pairs
with (*) there is a `K`-isomorphism `e : X̂ ≅ X̂′` compatible with the two morphisms to `X`. -/
@[blueprint "prop:0.S1-cover-unique"
  (statement := /-- If a pair $(\hat X,\lambda)$ exists for a given $X$, which satisfies (*), then it is unique up to a
    $\mathbf K$-isomorphism of $\hat X$. (p.~122.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def UniversalCoverUnique : Prop :=
  ∀ (K : Type) [RCLike K] (k : Type) [Field k] (ι : k →+* K) (X : LRSOver k) (Xh Xh' : LRSOver K)
    (lam : (restrictScalars ι).obj Xh ⟶ X) (lam' : (restrictScalars ι).obj Xh' ⟶ X),
    HasCoverUniversalProperty ι X Xh lam → HasCoverUniversalProperty ι X Xh' lam' →
      ∃ e : Xh ≅ Xh', (restrictScalars ι).map e.hom ≫ lam' = lam

/-- Every algebraic `k`-prescheme admits an analytic `K`-cover.

> We can prove that every algebraic k-prescheme admits an analytic K-cover, i.e., it belongs to 𝔄(K/k). (p. 122)

Stated without proof (p. 122: "We can prove"); not proved here.  The footnote 12 on p. 122 defers "some basic facts about
analytic C-covers" to [9]; whether it covers this sentence is not stated, and the Lean statement is the same either way.
Formalization note (encoding): an algebraic `k`-prescheme is an object of `LRSOver k` with `LocallyRingedSpace.IsAlgebraicPreschemeOver`
(a Mathlib scheme of finite type over `Spec k`, `k` noetherian). -/
@[blueprint "prop:0.S1-prescheme-cover"
  (statement := /-- We can prove that every algebraic $\mathbf k$-prescheme admits an analytic $\mathbf K$-cover, i.e., it belongs
    to $\mathcal A(\mathbf K/\mathbf k)$. (p.~122.) Not proved here: stated without proof (cf.\ footnote 12, deferred to
    [9]). -/)
  (latexEnv := "proposition")]
def AlgebraicPreschemeHasAnalyticCover : Prop :=
  ∀ (K : Type) [RCLike K] (k : Type) [Field k] (ι : k →+* K) (X : LRSOver k),
    LocallyRingedSpace.IsAlgebraicPreschemeOver k X.left X.hom → analyticCoverClass ι X

/-- The analytic cover of an algebraic `k`-scheme is an analytic `K`-space.

> Let X be an algebraic k-prescheme and (X̂, λ) the analytic K-cover of X. Then X̂ is an analytic K-space if X is an algebraic
> k-scheme. (p. 122)

Stated without proof (p. 122); not proved here. -/
@[blueprint "prop:0.S1-cover-of-scheme-analytic"
  (statement := /-- Let $X$ be an algebraic $\mathbf k$-prescheme and $(\hat X,\lambda)$ the analytic $\mathbf K$-cover of $X$.
    Then $\hat X$ is an analytic $\mathbf K$-space if $X$ is an algebraic $\mathbf k$-scheme. (p.~122.) Not proved here:
    stated without proof. -/)
  (latexEnv := "proposition")]
def CoverOfSchemeIsAnalytic : Prop :=
  ∀ (K : Type) [RCLike K] (k : Type) [Field k] (ι : k →+* K) (X : LRSOver k) (Xh : LRSOver K)
    (lam : (restrictScalars ι).obj Xh ⟶ X),
    LocallyRingedSpace.IsAlgebraicSchemeOver k X.left X.hom → IsAnalyticCover ι X Xh lam → IsAnalyticSpace Xh

/-- The converse holds for `K = ℂ`: if the analytic cover of an algebraic `k`-prescheme is an analytic `ℂ`-space, the
prescheme is a scheme.

> The converse is true if K = C, but not in general if K = R. (p. 122)

Stated without proof (p. 122); not proved here. -/
@[blueprint "prop:0.S1-cover-converse-complex"
  (statement := /-- The converse is true if $\mathbf K=\mathbf C$. (p.~122.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def CoverAnalyticImpliesSchemeComplex : Prop :=
  ∀ (k : Type) [Field k] (ι : k →+* ℂ) (X : LRSOver k) (Xh : LRSOver ℂ) (lam : (restrictScalars ι).obj Xh ⟶ X),
    LocallyRingedSpace.IsAlgebraicPreschemeOver k X.left X.hom → IsAnalyticCover ι X Xh lam → IsAnalyticSpace Xh →
      LocallyRingedSpace.IsAlgebraicSchemeOver k X.left X.hom

/-- The converse fails in general for `K = ℝ`: there are an algebraic `k`-prescheme that is not a scheme and an analytic
`ℝ`-cover that is an analytic space.

> The converse is true if K = C, but not in general if K = R. (p. 122)

Stated without proof (p. 122); not proved here.  Formalization note (encoding): the negation of the universal converse (as
`CoverAnalyticImpliesSchemeComplex`) for `K = ℝ`. -/
@[blueprint "prop:0.S1-cover-converse-real-fails"
  (statement := /-- The converse is not true in general if $\mathbf K=\mathbf R$. (p.~122.) Not proved here: stated without
    proof. -/)
  (latexEnv := "proposition")]
def CoverAnalyticImpliesSchemeFailsReal : Prop :=
  ¬ ∀ (k : Type) [Field k] (ι : k →+* ℝ) (X : LRSOver k) (Xh : LRSOver ℝ) (lam : (restrictScalars ι).obj Xh ⟶ X),
    LocallyRingedSpace.IsAlgebraicPreschemeOver k X.left X.hom → IsAnalyticCover ι X Xh lam → IsAnalyticSpace Xh →
      LocallyRingedSpace.IsAlgebraicSchemeOver k X.left X.hom

/-- Every preanalytic `K`-space belongs to `𝔄(K)`.

> We write 𝔄(K) for 𝔄(K/K). In this case, a trivial observation tells us that every preanalytic K-space belongs to 𝔄(K).
> (p. 122)

Stated without proof (p. 122: "a trivial observation"); not proved here (the space is its own cover). -/
@[blueprint "prop:0.S1-preanalytic-has-cover"
  (statement := /-- A trivial observation tells us that every preanalytic $\mathbf K$-space belongs to $\mathcal A(\mathbf K)$.
    (p.~122.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def PreanalyticHasAnalyticCover : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsPreanalyticSpace X → analyticCoverClassSelf K X

/-- The categories of preanalytic `K`-spaces and of algebraic `K`-preschemes are full subcategories of `𝔄(K)`: both kinds of
object belong to `𝔄(K)`.

> Thus pre-An/K and pre-Al/K are full subcategories of 𝔄(K). (p. 122)

Stated without proof (p. 122: "Thus"); not proved here (the first half is `PreanalyticHasAnalyticCover`, the second the case
`k = K` of `AlgebraicPreschemeHasAnalyticCover`).  Formalization note (encoding): both halves are stated, as a conjunction;
"full subcategory" is the statement that the objects belong to `𝔄(K)`. -/
@[blueprint "prop:0.S1-subcategories-of-an-k"
  (statement := /-- Thus pre-$\mathcal{A}n/\mathbf K$ and pre-$\mathcal{A}l/\mathbf K$ are full subcategories of
    $\mathcal A(\mathbf K)$. (p.~122.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def PreAlgebraicSubcategoryOfAnalyticK : Prop :=
  ∀ (K : Type) [RCLike K],
    (∀ X : LRSOver K, IsPreanalyticSpace X → analyticCoverClassSelf K X) ∧
    ∀ X : LRSOver K, LocallyRingedSpace.IsAlgebraicPreschemeOver K X.left X.hom → analyticCoverClassSelf K X

/-- `Spec Γ(X̂, O_X̂)` as a `K`-local-ringed space: the structural morphism is `Spec` of the `K`-algebra structure of the global
sections. -/
def specGamma (Xh : LRSOver K) : LRSOver K :=
  Over.mk (Spec.map Xh.algebraMapGamma).toLRSHom

/-- A complex Stein space is its own `Spec Γ`-cover.

> Let X̂ = (X̂, O_X̂) be a complex Stein space. Let X = Spec(Γ(X̂, O_X̂)) and let λ: X̂ → X be the canonical C-morphism. Then
> (X̂, λ) is an analytic C-cover of X. (p. 122)  "These two statements can be proved by means of Theorems A and B for coherent
> sheaf of modules, which hold for complex Stein spaces and analytic R-spaces.¹²" Footnote 12: Some basic facts about analytic
> C-covers will be presented and proved in a forthcoming paper [9].

Deferred to [9] (footnote 12, "basic facts about analytic C-covers"; the sentence also says it "can be proved by means of
Theorems A and B", so it is also an argued candidate; recorded as deferred); not proved here.  Formalization note (encoding): the
canonical `ℂ`-morphism `λ` is the unit of `Γ ⊣ Spec` (`lam.left = ΓSpec.locallyRingedSpaceAdjunction.unit.app X̂`). -/
@[blueprint "prop:0.S1-stein-spec-cover"
  (statement := /-- Let $\hat X$ be a complex Stein space, $X=\operatorname{Spec}(\Gamma(\hat{\mathbf X},O_{\hat X}))$ and
    $\lambda\colon\hat X\to X$ the canonical $\mathbf C$-morphism. Then $(\hat X,\lambda)$ is an analytic $\mathbf C$-cover of
    $X$. (p.~122.) Not proved here: deferred to [9] (footnote 12). -/)
  (latexEnv := "proposition")]
def SteinSpecIsAnalyticCover : Prop :=
  ∀ Xh : LRSOver ℂ, IsSteinSpace Xh →
    ∃ lam : (restrictScalars (RingHom.id ℂ)).obj Xh ⟶ specGamma Xh,
      lam.left = ΓSpec.locallyRingedSpaceAdjunction.unit.app Xh.left ∧
        IsAnalyticCover (RingHom.id ℂ) (specGamma Xh) Xh lam

/-- An analytic `ℝ`-space is its own `Spec Γ`-cover.

> Let Ŷ = (Ŷ, O_Ŷ) be any analytic R-space. Let Y = Spec(Γ(Ŷ, O_Ŷ)) and let μ: Ŷ → Y be the canonical morphism. Then (Ŷ, μ) is an
> analytic R-cover of Y. These two statements can be proved by means of Theorems A and B for coherent sheaf of modules, which
> hold for complex Stein spaces and analytic R-spaces.¹² (p. 122)

Deferred to [9] (footnote 12), as `SteinSpecIsAnalyticCover`; not proved here. -/
@[blueprint "prop:0.S1-analytic-r-spec-cover"
  (statement := /-- Let $\hat Y$ be any analytic $\mathbf R$-space, $Y=\operatorname{Spec}(\Gamma(\hat{\mathbf Y},O_{\hat Y}))$ and
    $\mu\colon\hat Y\to Y$ the canonical morphism. Then $(\hat Y,\mu)$ is an analytic $\mathbf R$-cover of $Y$. (p.~122.) Not
    proved here: deferred to [9] (footnote 12). -/)
  (latexEnv := "proposition")]
def AnalyticRSpecIsAnalyticCover : Prop :=
  ∀ Yh : LRSOver ℝ, IsAnalyticSpace Yh →
    ∃ mu : (restrictScalars (RingHom.id ℝ)).obj Yh ⟶ specGamma Yh,
      mu.left = ΓSpec.locallyRingedSpaceAdjunction.unit.app Yh.left ∧
        IsAnalyticCover (RingHom.id ℝ) (specGamma Yh) Yh mu

/-- The product `X_K = X ×_{Spec k} Spec K` of a scheme `X` over `Spec k` with `Spec K`, as a `K`-local-ringed space (the
product is taken in the category of preschemes, p. 122). -/
def analyticBaseChange {k : Type} [Field k] (ι : k →+* K) (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of k)) : LRSOver K :=
  Over.mk (pullback.snd p (Spec.map (CommRingCat.ofHom ι))).toLRSHom

/-- The unique `K`-morphism `λ′ : X̂ → X_K` induced by a `k`-morphism `λ : X̂ → X`.

> Let X be an algebraic k-prescheme and let X_K denote the product X ×_{Spec(k)} Spec(K) in the category pre-S/k, which can be
> viewed as an algebraic K-prescheme. Let (X̂, λ) be a pair of an analytic K-space X̂ and a k-morphism λ: X̂ → X. We then get a
> unique K-morphism λ′: X̂ → X_K which gives λ and the structural morphism of X̂ when followed by the projections of X_K to
> the factors. (p. 122)

Stated without proof (p. 122); not proved here.  The product of schemes is also the product in locally ringed spaces (a cited
standard fact), which is what makes `X̂` a test object.  Formalization note (encoding): `X` is a Mathlib scheme over `Spec k`
of finite type (`IsAlgebraicPreschemeOver`); `λ′` is a `K`-morphism with `λ′ ≫ pr₁ = λ` (`pr₂` is the structural morphism). -/
@[blueprint "prop:0.S1-base-change-lift"
  (statement := /-- Let $X$ be an algebraic $\mathbf k$-prescheme, $X_{\mathbf K}=X\times_{\operatorname{Spec}\mathbf k}
    \operatorname{Spec}\mathbf K$, and $(\hat X,\lambda)$ a pair of an analytic $\mathbf K$-space $\hat X$ and a
    $\mathbf k$-morphism $\lambda\colon\hat X\to X$. We then get a unique $\mathbf K$-morphism $\lambda'\colon\hat X\to
    X_{\mathbf K}$ which gives $\lambda$ and the structural morphism of $\hat X$ when followed by the projections. (p.~122.)
    Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def AnalyticCoverBaseChangeLift : Prop :=
  ∀ (K : Type) [RCLike K] (k : Type) [Field k] (ι : k →+* K) (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of k)),
    IsAlgebraicPreschemeOver p → ∀ (Xh : LRSOver K) (lam : (restrictScalars ι).obj Xh ⟶ Over.mk p.toLRSHom),
      IsAnalyticSpace Xh →
        ∃! lam' : Xh ⟶ analyticBaseChange ι X p,
          lam'.left ≫ (pullback.fst p (Spec.map (CommRingCat.ofHom ι))).toLRSHom = lam.left

/-- `(X̂, λ)` is an analytic `K`-cover of `X` iff `(X̂, λ′)` is one of `X_K`.

> We see that (X̂, λ) is an analytic K-cover of X if and only if (X̂, λ′) is such of X_K. (p. 122)

Stated without proof (p. 122: "We see"); not proved here.  Formalization note (encoding): `λ′` is any `K`-morphism with
`λ′ ≫ pr₁ = λ` (the one of `AnalyticCoverBaseChangeLift`) and `λ″ : (restrictScalars id).obj X̂ ⟶ X_K` is `λ′` as a morphism in `ℛ/K`
(same underlying morphism), a cover of `X_K` being taken over `K` (`ι = RingHom.id`). -/
@[blueprint "prop:0.S1-cover-iff-base-change"
  (statement := /-- We see that $(\hat X,\lambda)$ is an analytic $\mathbf K$-cover of $X$ if and only if $(\hat X,\lambda')$ is
    such of $X_{\mathbf K}$. (p.~122.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def AnalyticCoverIffBaseChange : Prop :=
  ∀ (K : Type) [RCLike K] (k : Type) [Field k] (ι : k →+* K) (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of k)),
    IsAlgebraicPreschemeOver p → ∀ (Xh : LRSOver K) (lam : (restrictScalars ι).obj Xh ⟶ Over.mk p.toLRSHom)
      (lam' : Xh ⟶ analyticBaseChange ι X p),
      IsAnalyticSpace Xh →
        lam'.left ≫ (pullback.fst p (Spec.map (CommRingCat.ofHom ι))).toLRSHom = lam.left →
        ∀ lam'' : (restrictScalars (RingHom.id K)).obj Xh ⟶ analyticBaseChange ι X p, lam''.left = lam'.left →
          (IsAnalyticCover ι (Over.mk p.toLRSHom) Xh lam ↔ IsAnalyticCover (RingHom.id K) (analyticBaseChange ι X p) Xh lam'')

end Hironaka

end
