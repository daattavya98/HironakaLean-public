/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticMainTheorems

/-!
# Ch. 0 §7 (pp. 153–154): the deduction of Corollary 3

> COROLLARY 3. Let X be a reduced analytic C-space of dimension 3. Let U be the set of simple points of X, which is an open
> dense subset of the underlying topological space of X. Then there exists a non-singular analytic C-space X′ with a
> modification f: X′ → X which is a proper morphism and induces an isomorphism of X′ | f⁻¹(U) to X | U.
>
> In fact, we first take the succession of modifications f_i: X_{i+1} → X_i, where i = 0, 1, 2, ⋯, and X = X_0, as follows:
> For even i, f_i is the normalization of X_i, and for odd i, f_i is the monoidal transformation whose center is the union
> of those reduced irreducible components of the singular locus of X_i which are not mapped to points by the composed
> morphism X_i → X. This sequence may be infinite, but it is always locally finite in the sense that every point of X has a
> neighborhood N such that the preimage of N in X_i is contained in the domain of definition of f_i⁻¹ for all but a finite
> number of i. Thus, in any case, we get a proper morphism g: X″ → X which is the inverse limit of the composed morphisms
> X_i → X for all i. What is more, every irreducible reduced component of the singular locus of X″ is mapped to a point of X
> by g. The proofs of these results are essentially the same as that of Theorem (a). Now, take any point x of X which is in
> the image of the singular locus of X″. We have only a discrete set of such points on X. There exists an open neighborhood
> of x, say S, such that S = X | S is a complex Stein space, and X″ | g⁻¹(S) can be imbedded in a product S × P with a
> complex projective space P in such a way that the projection S × P → S induces g | g⁻¹(S). We may assume that all the
> multiple points of X″ in g⁻¹(S) are mapped into x by g. We then apply main theorem I′ to (g | g⁻¹(S)): X″ | g⁻¹(S) → X | S.
> We can do this for all x as above simultaneously without affecting each other, and finally get a non-singular analytic
> C-space X′ with a proper morphism h: X′ → X″ which is a modification. The pair (X′, f) with f = g ∘ h has the property
> asserted in Corollary 3. (pp. 153–154)

`CorollaryThree` (`Hironaka/Ch0/AnalyticMainTheorems.lean`) is proved here along the printed derivation
(`corollaryThree_of_hypotheses`).  As everywhere in the project, the claims the paper states without proof enter as explicit
hypotheses, with the cited leaves that its unstated steps need; the steps between them are proved.

## The printed steps and their hypotheses

1. The sequence `f_i` exists (`exists_cor3Chain`, proved by recursion from the cited leaves `NormalizationExistsAn` and
   `Cor3MonoidalStepExists`: the normalization of a reduced space, and the monoidal transformation with the printed center).
2. It is locally finite: `Cor3SequenceLocallyFinite` (stated without proof).
3. "Thus" it has an inverse limit `g : X″ → X`, proper: `Cor3SequenceLimit` (stated without proof).
4. The components of the singular locus of `X″` go to points: `Cor3SingularComponentsOverPoints` (stated without proof).
5. Their images form a discrete set: `Cor3ImageOfSingularLocusDiscrete` (stated without proof).
6. A Stein neighbourhood `S` of each such `x` with `X″|g⁻¹(S)` imbedded in `S × P` over `S`: `Cor3LocalEmbedding` (stated
   without proof).
7. "We may assume" all multiple points of `X″` over `S` go to `x`: `Cor3ShrinkSteinNeighbourhood` (stated without proof).
8. Main Theorem I′ applied to `X″|g⁻¹(S) ⊆ S × P` at `x`: `MainTheoremIPrime` (stated; argued from Main Theorem I, not
   proved).  It needs `X″` reduced, used without being stated: the cited leaf `Cor3LimitReduced`.
9. "We can do this for all x as above simultaneously without affecting each other, and finally get" `h : X′ → X″`:
   `Cor3GlueLocalResolutions` (stated without proof).
10. "The pair (X′, f) with f = g ∘ h has the property asserted in Corollary 3": `Cor3CompositeHasProperty` (stated without
    proof).

## Formalization notes (encoding)

* The data found at a point `x` in steps 6–8 are bundled as `Cor3SteinChart` (step 6) and `Cor3LocalResolution` (steps 7 and
  8); step 9 takes one local resolution for each `x` and returns `h`.
* "Without affecting each other" is read as: `h` is an isomorphism over the complement of `g⁻¹` of the image of the singular
  locus; this is part of the conclusion of `Cor3GlueLocalResolutions` and a hypothesis of `Cor3CompositeHasProperty`.

## Steps not printed and proved here (gaps filled)

* The recursion that builds the sequence of step 1 (`exists_cor3Chain`).
* The passage from the reducedness of `X″` to that of the imbedded copy of `X″|g⁻¹(S)` in `S × P`, which Main Theorem I′
  needs (`Cor3SteinChart.isReduced_sub`).
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka

/-! ### The data found at a point (steps 6–8) -/

/-- The data of step 6 at a point `x` of `X` (p. 154): an open neighbourhood `S` of `x` with `X|S` a complex Stein space, a
complex projective space `P`, a product `S × P`, and an imbedding of `X″|g⁻¹(S)` onto an analytic subspace `T` of `S × P`
such that the projection `S × P → S` induces `g|g⁻¹(S)`.  The fields are those of `Cor3LocalEmbedding`. -/
structure Cor3SteinChart {X L : LRSOver ℂ} (g : L ⟶ X) (x : X.left) where
  /-- The open neighbourhood `S` of `x`. -/
  Sp : Opens X.left
  /-- `x ∈ S`. -/
  mem : x ∈ Sp
  /-- `X|S` is a complex Stein space. -/
  stein : IsSteinSpace (X.restrict Sp)
  /-- The complex projective space `P`. -/
  P : LRSOver ℂ
  /-- The dimension of `P`. -/
  m : ℕ
  /-- `P` is a complex projective space of dimension `m`. -/
  isProj : IsAnalyticProjectiveSpace P m
  /-- The product `S × P`. -/
  prod : AnalyticProduct (X.restrict Sp) P
  /-- The imbedding of `X″|g⁻¹(S)` into `S × P`. -/
  ι : L.left.restrict ((Opens.map g.left.base).obj Sp).isOpenEmbedding ⟶ prod.Q.left
  /-- The projection `S × P → S` induces `g|g⁻¹(S)`. -/
  ι_fst : ι ≫ prod.fst.left = restrictMapLift X.left L.left g.left Sp
  /-- The sheaf of ideals of the image. -/
  T : IdealSheaf prod.Q.left
  /-- The image is an analytic subspace. -/
  coherent : T.IsCoherent
  /-- `X″|g⁻¹(S)` is isomorphic to the image. -/
  e : L.left.restrict ((Opens.map g.left.base).obj Sp).isOpenEmbedding ≅ T.subspace
  /-- The isomorphism followed by the inclusion is the imbedding. -/
  e_comp : e.hom ≫ T.subspaceHom = ι

/-- The image of `X″|g⁻¹(S)` in `S × P`, as an analytic subspace. -/
def Cor3SteinChart.sub {X L : LRSOver ℂ} {g : L ⟶ X} {x : X.left} (c : Cor3SteinChart g x) :
    AnalyticSubspace c.prod.Q :=
  ⟨c.T, c.coherent⟩

/-- The data of steps 7 and 8 at a point `x` (p. 154): a chart of step 6 over which all the multiple points of `X″` are mapped
to `x` ("We may assume …"), and what Main Theorem I′ gives for the imbedded copy of `X″|g⁻¹(S)` at `x`: an open neighbourhood
`V` of the fibre over `x` and a finite succession of monoidal transformations of `V` with (a)–(d). -/
structure Cor3LocalResolution {X L : LRSOver ℂ} (g : L ⟶ X) (x : X.left) where
  /-- The chart of step 6. -/
  chart : Cor3SteinChart g x
  /-- All the multiple points of `X″` in `g⁻¹(S)` are mapped into `x` by `g`. -/
  multiple_over : ∀ y ∈ L.left.multiplePoints, g.left.base y ∈ chart.Sp → g.left.base y = x
  /-- The open neighbourhood `V` of Main Theorem I′. -/
  V : Opens chart.sub.toLRSOver.left
  /-- `V` contains the fibre over `x`. -/
  fibre_le : (chart.sub.incl ≫ chart.prod.fst).left.base ⁻¹' {(⟨x, chart.mem⟩ : (X.restrict chart.Sp).left)} ⊆
    (V : Set chart.sub.toLRSOver.left)
  /-- The number of steps. -/
  r : ℕ
  /-- The finite succession of monoidal transformations. -/
  Sc : AnalyticSuccession ℂ (Fin (r + 1))
  /-- `V_0 = V`. -/
  iso : Sc.obj ⊥ ≅ chart.sub.toLRSOver.restrict V
  /-- (a)–(d) of Main Theorem I′. -/
  strong : Sc.IsStrongResolution (Fin.last r)

/-! ### The hypotheses -/

/-- **The normalization of a reduced analytic `ℂ`-space exists** and is reduced.  Used without being stated by step 1 of the
deduction of Corollary 3 ("For even i, f_i is the normalization of X_i").

Cited leaf (the citations of §1, footnote 8, cover the theory of coherent analytic sheaves as a whole); not proved here.
Truth: Oka's normalization theorem (the integral closure of `O_X` in its sheaf of meromorphic functions is a coherent sheaf
of rings, and its analytic spectrum is a normal space, finite over `X` and isomorphic to `X` over the dense open set of normal
points); a normal space is reduced. -/
@[blueprint "prop:0.S7-normalization-exists"
  (statement := /-- Every reduced analytic $\mathbf C$-space has a normalization (a finite modification from a normal analytic
    $\mathbf C$-space), which is reduced. (Used tacitly in the proof of Corollary~3, p.~154.) Not proved here: a cited fact
    of the theory (Oka). -/)
  (latexEnv := "proposition")]
def NormalizationExistsAn : Prop :=
  ∀ Z : LRSOver ℂ, IsReducedAnalyticSpace Z →
    ∃ (Z' : LRSOver ℂ) (f : Z' ⟶ Z), IsReducedAnalyticSpace Z' ∧ IsNormalizationAn f

/-- **The monoidal transformation of the odd steps exists**: for a reduced analytic `ℂ`-space `Z` with a morphism `φ : Z → X`,
the union of those reduced irreducible components of the singular locus of `Z` which `φ` does not map to points is the zero set
of a reduced coherent sheaf of ideals `D`, and the monoidal transformation of `Z` with center `D` exists and is reduced.  Used
without being stated by step 1 of the deduction of Corollary 3 ("for odd i, f_i is the monoidal transformation whose center
is the union of those reduced irreducible components of the singular locus of X_i which are not mapped to points").

Cited leaf (the theory of coherent analytic sheaves, cited as a whole in §1); not proved here.  Truth: the singular
locus of a reduced analytic space is an analytic subset whose
irreducible components form a locally finite family, so the union of a subfamily is an analytic subset, whose reduced ideal is
coherent (Cartan–Oka); the monoidal transformation exists in `𝔄n/ℂ` (p. 128, `ExistenceOfBlowingUpAnalyticCoherentIdeals`, and
its local construction as the analytic `Proj` of `⊕ Dⁿ`); the blow-up of a reduced space is reduced (its Rees algebra is a
subring of `O[t]`). -/
@[blueprint "prop:0.S7-cor3-monoidal-step-exists"
  (statement := /-- For a reduced analytic $\mathbf C$-space $Z$ with a morphism $\varphi\colon Z\to X$, the union of those
    reduced irreducible components of the singular locus of $Z$ which are not mapped to points by $\varphi$ is the support of a
    reduced coherent sheaf of ideals $D$, and the monoidal transformation of $Z$ with center $D$ exists and is reduced. (Used
    tacitly in the proof of Corollary~3, p.~154.) Not proved here: a cited fact of the theory. -/)
  (latexEnv := "proposition")]
def Cor3MonoidalStepExists : Prop :=
  ∀ (X Z : LRSOver ℂ) (φ : Z ⟶ X), IsReducedAnalyticSpace Z →
    ∃ D : IdealSheaf Z.left, D.IsCoherent ∧ D.IsReduced ∧
      D.zeroSet = ⋃ C ∈ {C ∈ analyticIrreducibleComponents Z.left.multiplePoints |
        ¬ ∃ p : X.left, φ.left.base '' C ⊆ {p}}, C ∧
      ∃ (Z' : LRSOver ℂ) (f : Z' ⟶ Z), IsReducedAnalyticSpace Z' ∧ IsMonoidalWithAn D f

/-- **"We may assume that all the multiple points of X″ in g⁻¹(S) are mapped into x by g"** (p. 154): the neighbourhood `S`
of step 6 can be chosen so that, in addition, every multiple point of `X″` over `S` is mapped to `x`.

Stated without proof (p. 154; the reduction is not argued); assumed, as in the paper, as an explicit hypothesis of the
deduction of Corollary 3.  Formalization note (encoding): read as following from the discreteness just stated (step 5), which
is therefore a hypothesis, and from the existence of a chart of step 6; stated for the locally finite sequence.  Truth: by discreteness there is an open neighbourhood
of `x` meeting the image of the singular locus only in `x`; inside it and inside the `S` of step 6 there is a Stein open
neighbourhood `S′` of `x` (every point of an analytic space has a fundamental system of Stein neighbourhoods); the imbedding
restricts to `X″|g⁻¹(S′) → S′ × P`, an open subset of `S × P`. -/
@[blueprint "prop:0.S7-cor3-shrink"
  (statement := /-- If the points of $X$ in the image of the singular locus of $X''$ form a discrete set and $x$ is one of them
    which has a neighbourhood $\mathbf S$ as in \cref{prop:0.S7-cor3-local-embedding}, then $\mathbf S$ can be chosen so that,
    moreover, all the multiple points of $X''$ in $g^{-1}(\mathbf S)$ are mapped into $x$ by $g$. (p.~154: ``We may assume
    that \dots''.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def Cor3ShrinkSteinNeighbourhood : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i), IsInverseLimitOfChain S.Xs S.fs L π →
      DiscreteTopology ((π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints) →
      ∀ x ∈ (π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints, Nonempty (Cor3SteinChart (π 0 ≫ S.e.hom) x) →
        ∃ c : Cor3SteinChart (π 0 ≫ S.e.hom) x,
          ∀ y ∈ L.left.multiplePoints, (π 0 ≫ S.e.hom).left.base y ∈ c.Sp → (π 0 ≫ S.e.hom).left.base y = x

/-- **`X″` is reduced.**  Used without being stated in step 8 of the deduction of Corollary 3: Main Theorem I′ is applied to
`X″|g⁻¹(S)`, imbedded in `S × P`, and Main Theorem I′ is about reduced analytic subspaces.

Cited leaf (the theory of coherent analytic sheaves, cited as a whole in §1); not proved here.  Truth: `X` is reduced, a
normalization is normal and the monoidal transformation of a
reduced space is reduced, so every `X_i` is reduced; by the local finiteness, over a small open subset of `X` the morphisms
`f_i` are eventually isomorphisms and the inverse limit is isomorphic to the stable member. -/
@[blueprint "prop:0.S7-cor3-limit-reduced"
  (statement := /-- The inverse limit $X''$ of the locally finite sequence of Corollary~3 is reduced. (Used tacitly in the proof
    of Corollary~3, p.~154.) Not proved here: a cited fact of the theory. -/)
  (latexEnv := "proposition")]
def Cor3LimitReduced : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i),
      IsInverseLimitOfChain S.Xs S.fs L π → L.left.IsReduced

/-- **The gluing of the local resolutions** (p. 154): "We can do this for all x as above simultaneously without affecting each
other, and finally get a non-singular analytic C-space X′ with a proper morphism h: X′ → X″ which is a modification."  Given,
for every point `x` of `X` in the image of the singular locus of `X″`, a local resolution of steps 7 and 8, there is a
non-singular analytic `ℂ`-space `X′` with a proper modification `h : X′ → X″` which is an isomorphism over the complement of
`g⁻¹` of that image.

Stated without proof (p. 154); assumed, as in the paper, as an explicit hypothesis of the deduction of Corollary 3.
Formalization note (encoding): "without affecting each other" is read as the last conjunct; stated for the locally finite
sequence, whose limit `X″` is reduced (`Cor3LimitReduced`), both hypotheses here.  Truth: the centers of the
successions of Main Theorem I′ contain no simple point, and all multiple points over `S` lie over `x`, so inductively every
center lies over `x` and the composed morphism `V_r → V` is an isomorphism over `V` minus the fibre over `x`; the image of the
singular locus is closed (`g` is proper) and discrete, hence countable, so `X′` is obtained by gluing the `V_r` with `X″` minus
the fibres over these points along these isomorphisms; it is Hausdorff, countable at infinity and non-singular, and `h` is
proper (it is so over each member of an open cover of `X″`) and an isomorphism over a dense open subset. -/
@[blueprint "prop:0.S7-cor3-glue"
  (statement := /-- Given, for every point $x$ of $X$ in the image of the singular locus of $X''$, a neighbourhood $\mathbf S$ as in
    \cref{prop:0.S7-cor3-shrink} and the resolution of $X''|g^{-1}(\mathbf S)$ near the fibre over $x$ given by Main
    Theorem~I$'$, there is a non-singular analytic $\mathbf C$-space $X'$ with a proper morphism $h\colon X'\to X''$ which is a
    modification and an isomorphism over the complement of the fibres of $g$ over those points. (p.~154: ``We can do this
    for all $x$ as above simultaneously without affecting each other, and finally get \dots''.) Not proved here: stated without
    proof. -/)
  (latexEnv := "proposition")]
def Cor3GlueLocalResolutions : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i),
      IsInverseLimitOfChain S.Xs S.fs L π → IsAnalyticSpace L → IsProperAnalytic (π 0 ≫ S.e.hom) → L.left.IsReduced →
      (∀ x ∈ (π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints, Cor3LocalResolution (π 0 ≫ S.e.hom) x) →
        ∃ (X' : LRSOver ℂ) (h : X' ⟶ L), IsAnalyticSpace X' ∧ X'.left.IsNonsingular ∧ IsProperAnalytic h ∧
          (RationalSApplication.ofHom h).IsModification ∧
          RestrictsToIso h.left
            (h.left.base ⁻¹' ((π 0 ≫ S.e.hom).left.base ⁻¹' ((π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints)ᶜ))
            ((π 0 ≫ S.e.hom).left.base ⁻¹' ((π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints)ᶜ)

/-- **"The pair (X′, f) with f = g ∘ h has the property asserted in Corollary 3"** (p. 154): for `h` as obtained in step 9,
`f = g ∘ h` is a modification, a proper morphism, and induces an isomorphism of `X′|f⁻¹(U)` to `X|U`.

Stated without proof (p. 154); assumed, as in the paper, as an explicit hypothesis of the deduction of Corollary 3.
Formalization note (encoding): stated for the locally finite sequence, whose limit `X″` is reduced (both hypotheses here).
Truth: a composite of proper maps is proper; `g` is a modification (each `f_i` is one, and over a small open set `g` is a
finite composite of them); `g` is an isomorphism over `U` (normalizations and the monoidal transformations of the
odd steps, whose centers lie in the singular locus, are isomorphisms over the simple points, and the sequence is locally
finite), so no point of `U` is in the image of the singular locus of `X″`, and `h` is an isomorphism over `g⁻¹(U)`; the
exceptional sets of `g` and `h` are nowhere dense, so `f` is an isomorphism over a dense open subset of `X` with dense
preimage. -/
@[blueprint "prop:0.S7-cor3-composite"
  (statement := /-- If $h\colon X'\to X''$ is a proper modification from a non-singular analytic $\mathbf C$-space which is an
    isomorphism over the complement of the fibres of $g$ over the image of the singular locus of $X''$, then $f=g\circ h$ is a
    modification which is a proper morphism and induces an isomorphism of $X'|f^{-1}(\mathbf U)$ to $X|\mathbf U$. (p.~154:
    ``The pair $(X',f)$ with $f=g\circ h$ has the property asserted in Corollary~3''.) Not proved here: stated without
    proof. -/)
  (latexEnv := "proposition")]
def Cor3CompositeHasProperty : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i),
      IsInverseLimitOfChain S.Xs S.fs L π → IsAnalyticSpace L → IsProperAnalytic (π 0 ≫ S.e.hom) → L.left.IsReduced →
      ∀ (X' : LRSOver ℂ) (h : X' ⟶ L), IsAnalyticSpace X' → X'.left.IsNonsingular → IsProperAnalytic h →
        (RationalSApplication.ofHom h).IsModification →
        RestrictsToIso h.left
            (h.left.base ⁻¹' ((π 0 ≫ S.e.hom).left.base ⁻¹' ((π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints)ᶜ))
            ((π 0 ≫ S.e.hom).left.base ⁻¹' ((π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints)ᶜ) →
          (RationalSApplication.ofHom (h ≫ π 0 ≫ S.e.hom)).IsModification ∧ IsProperAnalytic (h ≫ π 0 ≫ S.e.hom) ∧
            RestrictsToIso (h ≫ π 0 ≫ S.e.hom).left
              ((h ≫ π 0 ≫ S.e.hom).left.base ⁻¹' {x | X.left.IsSimpleAt x}) {x | X.left.IsSimpleAt x}

/-! ### Steps not printed (gaps filled) -/

namespace Cor3Construction

/-- Gap filled (step 1 of the deduction of Corollary 3): a stage of the recursion, a reduced analytic space `Z` with a
morphism `φ : Z ⟶ X`. -/
structure Stage (X : LRSOver ℂ) where
  /-- The space `X_i`. -/
  Z : LRSOver ℂ
  /-- `X_i` is a reduced analytic space. -/
  red : IsReducedAnalyticSpace Z
  /-- The composed morphism `X_i → X`. -/
  φ : Z ⟶ X

/-- Gap filled (step 1 of the deduction of Corollary 3): the property of the step `f : X_{i+1} → X_i` from the stage `s`,
as printed (normalization for even `i`, the monoidal transformation with the printed center for odd `i`). -/
def Good {X : LRSOver ℂ} (i : ℕ) (s : Stage X) {Z' : LRSOver ℂ} (f : Z' ⟶ s.Z) : Prop :=
  (Even i → IsNormalizationAn f) ∧
    (Odd i → ∃ D : IdealSheaf s.Z.left, D.IsCoherent ∧ D.IsReduced ∧
      D.zeroSet = ⋃ C ∈ {C ∈ analyticIrreducibleComponents s.Z.left.multiplePoints |
        ¬ ∃ p : X.left, s.φ.left.base '' C ⊆ {p}}, C ∧
      IsMonoidalWithAn D f)

/-- Gap filled (step 1 of the deduction of Corollary 3): one step of the recursion, the next stage with the morphism `f`
(the composite to `X` being `f ≫ φ`). -/
structure StepData {X : LRSOver ℂ} (i : ℕ) (s : Stage X) where
  /-- The next stage. -/
  next : Stage X
  /-- The step `f_i : X_{i+1} → X_i`. -/
  f : next.Z ⟶ s.Z
  /-- The next composite is `f ≫ φ`. -/
  hφ : next.φ = f ≫ s.φ
  /-- The printed property of the step. -/
  good : Good i s f

/-- Gap filled (step 1 of the deduction of Corollary 3): each step of the sequence exists, by the normalization (even
`i`) or the monoidal transformation with the printed center (odd `i`). -/
theorem nonempty_stepData (hN : NormalizationExistsAn) (hM : Cor3MonoidalStepExists) {X : LRSOver ℂ} (i : ℕ)
    (s : Stage X) : Nonempty (StepData i s) := by
  by_cases h : Even i
  · obtain ⟨Z', f, hZ', hf⟩ := hN s.Z s.red
    exact ⟨⟨⟨Z', hZ', f ≫ s.φ⟩, f, rfl, fun _ => hf, fun ho => absurd h (Nat.not_even_iff_odd.mpr ho)⟩⟩
  · obtain ⟨D, hD1, hD2, hD3, Z', f, hZ', hf⟩ := hM X s.Z s.φ s.red
    exact ⟨⟨⟨Z', hZ', f ≫ s.φ⟩, f, rfl, fun he => absurd he h, fun _ => ⟨D, hD1, hD2, hD3, hf⟩⟩⟩

/-- Gap filled (step 1 of the deduction of Corollary 3): the chosen step. -/
def stepOf (hN : NormalizationExistsAn) (hM : Cor3MonoidalStepExists) {X : LRSOver ℂ} (i : ℕ) (s : Stage X) :
    StepData i s :=
  Classical.choice (nonempty_stepData hN hM i s)

/-- Gap filled (step 1 of the deduction of Corollary 3): the stages, by recursion on `ℕ`, starting from `X` itself. -/
def stage (hN : NormalizationExistsAn) (hM : Cor3MonoidalStepExists) (X : LRSOver ℂ) (hX : IsReducedAnalyticSpace X) :
    ℕ → Stage X
  | 0 => ⟨X, hX, 𝟙 X⟩
  | i + 1 => (stepOf hN hM i (stage hN hM X hX i)).next

/-- Gap filled (step 1 of the deduction of Corollary 3): the chain built from the stages. -/
def chain (hN : NormalizationExistsAn) (hM : Cor3MonoidalStepExists) (X : LRSOver ℂ) (hX : IsReducedAnalyticSpace X) :
    AnalyticChain X where
  Xs i := (stage hN hM X hX i).Z
  fs i := (stepOf hN hM i (stage hN hM X hX i)).f
  e := Iso.refl X
  isAnalytic i := (stage hN hM X hX i).red.1

/-- Gap filled (step 1 of the deduction of Corollary 3): the composed morphism `X_i → X` of the chain is the morphism
carried by the `i`-th stage. -/
theorem chain_toBase_comp (hN : NormalizationExistsAn) (hM : Cor3MonoidalStepExists) (X : LRSOver ℂ)
    (hX : IsReducedAnalyticSpace X) (i : ℕ) :
    (chain hN hM X hX).toBase i ≫ (chain hN hM X hX).e.hom = (stage hN hM X hX i).φ := by
  induction i with
  | zero => simp [AnalyticChain.toBase, chain, stage]
  | succ i ih =>
    simp only [AnalyticChain.toBase, Category.assoc, ih]
    exact ((stepOf hN hM i (stage hN hM X hX i)).hφ).symm

/-- Gap filled (step 8 of the deduction of Corollary 3): an isomorphism of locally ringed spaces transports reducedness
(the stalk maps of an isomorphism are isomorphisms, hence injective). -/
theorem isReduced_of_iso {A B : LocallyRingedSpace.{0}} (e : A ≅ B) (hA : A.IsReduced) : B.IsReduced := by
  intro y
  obtain ⟨z, rfl⟩ : ∃ z, e.hom.base z = y := ⟨e.inv.base y, by
    have := congr_arg (fun f : B ⟶ B => f.base y) e.inv_hom_id
    simp at this ⊢⟩
  have : LocallyRingedSpace.IsOpenImmersion e.hom := inferInstance
  have := hA z
  exact isReduced_of_injective (e.hom.stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap z)).1

end Cor3Construction

/-- Gap filled (step 1, "we first take the succession of modifications f_i … as follows"): a sequence of the shape of
Corollary 3 exists, built by recursion from the normalization (even steps) and the monoidal transformation with the printed
center (odd steps). -/
theorem exists_cor3Chain (hN : NormalizationExistsAn) (hM : Cor3MonoidalStepExists) (X : LRSOver ℂ)
    (hX : IsReducedAnalyticSpace X) : ∃ S : AnalyticChain X, S.IsCor3Shape := by
  refine ⟨Cor3Construction.chain hN hM X hX, fun i he => ?_, fun i ho => ?_⟩
  · exact ((Cor3Construction.stepOf hN hM i (Cor3Construction.stage hN hM X hX i)).good).1 he
  · obtain ⟨D, h1, h2, h3, h4⟩ :=
      ((Cor3Construction.stepOf hN hM i (Cor3Construction.stage hN hM X hX i)).good).2 ho
    refine ⟨D, h1, h2, ?_, h4⟩
    rw [Cor3Construction.chain_toBase_comp]
    exact h3

/-- A chart of step 6 from `Cor3LocalEmbedding` (the fields of its conclusion, bundled). -/
theorem nonempty_cor3SteinChart (h6 : Cor3LocalEmbedding) {X : LRSOver ℂ} (hX : IsReducedAnalyticSpace X)
    (hdim : X.left.dim = ((3 : ℕ) : WithBot ℕ∞)) (S : AnalyticChain X) (hS : S.IsCor3Shape)
    (hLF : S.IsLocallyFinitePreimage) (L : LRSOver ℂ)
    (π : ∀ i, L ⟶ S.Xs i) (hlim : IsInverseLimitOfChain S.Xs S.fs L π)
    {x : X.left} (hx : x ∈ (π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints) :
    Nonempty (Cor3SteinChart (π 0 ≫ S.e.hom) x) := by
  obtain ⟨Sp, mem, stein, P, m, isProj, prod, ι, ι_fst, T, coherent, e, e_comp⟩ := h6 X hX hdim S hS hLF L π hlim x hx
  exact ⟨⟨Sp, mem, stein, P, m, isProj, prod, ι, ι_fst, T, coherent, e, e_comp⟩⟩

/-- Gap filled (step 8): the imbedded copy of `X″|g⁻¹(S)` in `S × P` is reduced if `X″` is, since it is isomorphic to the
restriction of `X″` to an open subset, which has the same local rings. -/
theorem Cor3SteinChart.isReduced_sub {X L : LRSOver ℂ} {g : L ⟶ X} {x : X.left} (c : Cor3SteinChart g x)
    (hL : L.left.IsReduced) : c.sub.IsReduced := by
  have h1 : (L.left.restrict ((Opens.map g.left.base).obj c.Sp).isOpenEmbedding).IsReduced := by
    intro z
    have : ∀ w, _root_.IsReduced (L.left.presheaf.stalk w) := hL
    exact isReduced_of_injective (L.left.restrictStalkIso _ z).hom.hom
      (ConcreteCategory.bijective_of_isIso (L.left.restrictStalkIso _ z).hom).1
  exact Cor3Construction.isReduced_of_iso c.e h1

/-! ### The deduction -/

/-- **Corollary 3** (pp. 153–154), proved along the printed derivation.

Proved along the printed steps (see the module docstring).  Hypotheses: the claims of p. 154 stated without proof
(`Cor3SequenceLocallyFinite`, `Cor3SequenceLimit`, `Cor3SingularComponentsOverPoints`, `Cor3ImageOfSingularLocusDiscrete`,
`Cor3LocalEmbedding`, `Cor3ShrinkSteinNeighbourhood`, `Cor3GlueLocalResolutions`, `Cor3CompositeHasProperty`), Main Theorem I′
(`MainTheoremIPrime`, stated, not proved), and the cited leaves `NormalizationExistsAn`, `Cor3MonoidalStepExists`,
`Cor3LimitReduced`. -/
theorem corollaryThree_of_hypotheses (hN : NormalizationExistsAn) (hM : Cor3MonoidalStepExists)
    (h2 : Cor3SequenceLocallyFinite) (h3 : Cor3SequenceLimit) (h4 : Cor3SingularComponentsOverPoints)
    (h5 : Cor3ImageOfSingularLocusDiscrete) (h6 : Cor3LocalEmbedding) (h7 : Cor3ShrinkSteinNeighbourhood)
    (hred : Cor3LimitReduced) (hI : MainTheoremIPrime) (h9 : Cor3GlueLocalResolutions)
    (h10 : Cor3CompositeHasProperty) : CorollaryThree := by
  intro X hX hdim
  -- (1) the sequence
  obtain ⟨S, hS⟩ := exists_cor3Chain hN hM X hX
  -- (2) it is locally finite
  have hLF := h2 X hX hdim S hS
  -- (3) "Thus" the inverse limit `g : X″ → X`, proper
  obtain ⟨L, π, hlim, hLan, hprop⟩ := h3 X hX hdim S hS hLF
  -- (4) the components of the singular locus go to points; (5) their images form a discrete set
  have hdisc := h5 X hX hdim S hS L π hlim hLan hprop (h4 X hX hdim S hS hLF L π hlim)
  -- `X″` is reduced (used by Main Theorem I′)
  have hLred := hred X hX hdim S hS hLF L π hlim
  -- (6)–(8) at each point `x` of the image of the singular locus
  have hloc : ∀ x ∈ (π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints,
      Nonempty (Cor3LocalResolution (π 0 ≫ S.e.hom) x) := by
    intro x hx
    obtain ⟨c, hc⟩ := h7 X hX hdim S hS hLF L π hlim hdisc x hx (nonempty_cor3SteinChart h6 hX hdim S hS hLF L π hlim hx)
    obtain ⟨V, hV, r, Sc, e, hstrong⟩ :=
      hI (X.restrict c.Sp) c.P c.stein c.m c.isProj c.prod c.sub (c.isReduced_sub hLred) ⟨x, c.mem⟩
    exact ⟨⟨c, hc, V, hV, r, Sc, e, hstrong⟩⟩
  -- (9) glue
  obtain ⟨X', h, hX', hns, hhprop, hhmod, hiso⟩ :=
    h9 X hX hdim S hS hLF L π hlim hLan hprop hLred fun x hx => (hloc x hx).some
  -- (10) `f = g ∘ h` has the property
  obtain ⟨hmod, hfprop, hU⟩ := h10 X hX hdim S hS hLF L π hlim hLan hprop hLred X' h hX' hns hhprop hhmod hiso
  exact ⟨X', h ≫ π 0 ≫ S.e.hom, hX', hns, hmod, hfprop, hU⟩

end Hironaka

end
