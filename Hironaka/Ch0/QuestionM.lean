/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticSuccessions
public import Hironaka.Ch0.AnalyticKaehler
public import Hironaka.Ch0.AnalyticMainTheorems2
public import Hironaka.Ch0.AnalyticMonoidal
public import Hironaka.Ch0.AnalyticVocabulary
public import Hironaka.Ch0.AnalyticCovers
public import Hironaka.Ch0.AnalyticSpaces
public import Hironaka.Ch0.ZariskiSpace
public import Hironaka.Statements

/-!
# Ch. 0 §7 (pp. 159-160): Question (M), the Zariski spaces `ℨ₀(X)`, the compact 3-folds, the non-Kählerian modification

> Question (M). Let X be a reduced analytic C-space, and f: X → Y a proper meromorphic application of X to an analytic C-space
> Y. Can one find a projective morphism h: X′ → X, which is a modification and such that the meromorphic modification f ∘ h is
> a morphism? (p. 159)
>
> In § 6, we defined the Zariski space ℨ(X) of X with the canonical morphism h(X): ℨ(X) → X, as the projective limit of the
> reduced analytic C-spaces X′ with a proper modification f: X′ → X. By taking only those pairs (X′, f) subject to the
> condition that f are obtained by monoidal transformations of X with centers nowhere dense in X, we obtain another projective
> limit ℨ₀(X) with h₀(X): ℨ₀(X) → X. It is clear that we obtain the same limit (ℨ₀(X), h₀(X)) by taking those (X′, f) subject
> to a weaker condition that f are projective morphisms. Obviously, we have a canonical morphism t(X): ℨ(X) → ℨ₀(X) such that
> h(X) = h₀(X) ∘ t(X). The question (M) is equivalent to asking if t(X) is an isomorphism of local-ringed spaces. (p. 159)

## Formalization notes (encoding)

* **Projectivity**: the statements that say "projective morphism" are stated twice, with `ProjPred` instantiated by the
  literal first definition (`IsProjectiveFirstAn`) and the closed-immersion reading (`IsProjectiveFirstAnClosed`).
* **The subclass Zariski data** (`ZariskiSpaceDataOfAn`): the structure `ZariskiSpaceDataAn` of `Hironaka/Ch0/AnalyticVocabulary.lean`
  for a subclass `cls` of the pairs `(X′, f) ∈ 𝔐(X)`; `ZariskiSpaceDataAn` is the case of the full class.  The "monoidal"
  subclass (`monoidalClass`) consists of the pairs `(X′, f)` with `f` obtained by a (finite) succession of monoidal transformations
  of `X` with centers nowhere dense; the "projective" subclass (`projectiveClass`) of the pairs with `f` a projective morphism.
* "Independent `n` meromorphic functions" is: algebraically independent over `ℂ` in a field of meromorphic functions of `X`.
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section

namespace Hironaka

/-! ### Question (M) -/

/-- **Question (M)** (p. 159) restricted to the reduced analytic `ℂ`-spaces `X` satisfying `P`, for a given reading `proj` of
"projective morphism": for every proper meromorphic application `f : X ⤏ Y` to an analytic `ℂ`-space `Y` there is a projective
morphism `h : X′ → X` which is a modification (of reduced analytic spaces) such that the meromorphic modification `f ∘ h` is a
morphism. -/
def QuestionMFor (proj : ProjPred) (P : LRSOver ℂ → Prop) : Prop :=
  ∀ (X : LRSOver ℂ) (hX : IsReducedAnalyticSpace X), P X → ∀ Y : LRSOver ℂ, IsAnalyticSpace Y →
    ∀ f : MeromorphicApplication X Y, f.IsProperApplication →
      ∃ (X' : LRSOver ℂ) (hX' : IsReducedAnalyticSpace X') (h : X' ⟶ X), proj hX'.1 hX.1 h ∧
        (RationalSApplication.ofHom h).IsModification ∧
        ∃ g : MeromorphicApplication X' Y,
          RationalSApplication.IsComposite (RationalSApplication.ofHom h) f g ∧ g.IsMorphism

/-- **Question (M)** (p. 159), with the literal first definition of "projective morphism" (p. 126): the answer is affirmative.

> Question (M)²⁷. Let X be a reduced analytic C-space, and f: X → Y a proper meromorphic application of X to an analytic
> C-space Y. Can one find a projective morphism h: X′ → X, which is a modification and such that the meromorphic modification
> f ∘ h is a morphism? (p. 159; fn. 27: "This problem will be discussed in more detail and to larger extent in a forthcoming
> paper [10].")

A question: the `Prop` states that the answer is affirmative. -/
@[blueprint "def:0.S7-question-M"
  (statement := /-- \textbf{Question (M).} Let $X$ be a reduced analytic $\mathbf C$-space and $f\colon X\to Y$ a proper meromorphic
    application of $X$ to an analytic $\mathbf C$-space $Y$. Can one find a projective morphism $h\colon X'\to X$ which is a
    modification and such that the meromorphic modification $f\circ h$ is a morphism? (p.~159.) A question: the statement is
    that the answer is affirmative. Formalization note: ``projective'' is the literal first definition (p.~126). -/)
  (latexEnv := "definition")]
def QuestionM : Prop := QuestionMFor (fun hX' hX f => IsProjectiveFirstAn hX' hX f) (fun _ => True)

/-- **Question (M)** (p. 159), with the closed-immersion reading of "projective morphism". -/
@[blueprint "def:0.S7-question-M-closed"
  (statement := /-- Question (M) with the closed-immersion reading of ``projective morphism'' (p.~126), stated beside the literal
    reading \cref{def:0.S7-question-M}. A question. -/)
  (latexEnv := "definition")]
def QuestionMClosed : Prop := QuestionMFor (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f) (fun _ => True)

/-! ### The Zariski spaces `ℨ(X)` and `ℨ₀(X)` -/

/-- A datum `(ℨ, h)` as in `ZariskiSpaceDataAn`, for a subclass `cls` of the pairs `(X′, f) ∈ 𝔐(X)`: a locally ringed space with morphisms
`h(X′, f) : ℨ → X′` for `(X′, f)` in the subclass, having the property (i) of p. 146 for the pairs of the subclass. -/
@[blueprint "def:0.S7-zariski-space-data-of-an"
  (statement := /-- For a subclass of the class $\mathfrak M(X)$ of pairs $(X',f)$, a local-ringed space $\mathfrak Z$ with
    morphisms $h(X',f)\colon\mathfrak Z\to X'$ for the pairs of the subclass such that if $f_1^{-1}\circ f_2$ is a morphism then
    $h(X_1,f_1)=(f_1^{-1}\circ f_2)\circ h(X_2,f_2)$. (Property (i), p.~146, for the subclass.) Formalization note
    (encoding): not defined in the paper (p.~159: ``taking only those pairs''). -/)
  (latexEnv := "definition")]
structure ZariskiSpaceDataOfAn {X : LRSOver ℂ} (cls : ModificationClassAn X → Prop) where
  /-- The locally ringed space. -/
  Z : LocallyRingedSpace.{0}
  /-- The morphisms `h(X′, f)` for the pairs of the subclass. -/
  h : ∀ m : ModificationClassAn X, cls m → (Z ⟶ m.X'.left)
  /-- The property (i). -/
  h_comp : ∀ (m₁ m₂ : ModificationClassAn X) (h₁ : cls m₁) (h₂ : cls m₂) (φ : m₂.X' ⟶ m₁.X'),
    m₁.IsInvComp m₂ (RationalSApplication.ofHom φ) → h m₁ h₁ = h m₂ h₂ ≫ φ.left

/-- The datum `(ℨ, h)` has the property (ii) of p. 147 among the data of the subclass: it is terminal. -/
def ZariskiSpaceDataOfAn.IsUniversal {X : LRSOver ℂ} {cls : ModificationClassAn X → Prop} (Z : ZariskiSpaceDataOfAn cls) : Prop :=
  ∀ Z' : ZariskiSpaceDataOfAn cls, ∃! g : Z'.Z ⟶ Z.Z, ∀ (m : ModificationClassAn X) (hm : cls m), Z'.h m hm = g ≫ Z.h m hm

/-- The subclass `𝔐₀(X)`: the pairs `(X′, f)` with `f` obtained by a (finite) succession of monoidal transformations of `X` with
centers analytic subspaces (coherent sheaves of ideals) nowhere dense in the spaces (p. 159: "obtained by monoidal transformations of
X with centers nowhere dense in X"). -/
def monoidalClass (X : LRSOver ℂ) (m : ModificationClassAn X) : Prop :=
  ∃ (r : ℕ) (Sc : AnalyticSuccession ℂ (Fin (r + 1))) (e₀ : Sc.obj ⊥ ≅ X) (e₁ : Sc.obj (Fin.last r) ≅ m.X'),
    (∀ (a b : Fin (r + 1)) (h : a ⋖ b), (Sc.center h).IsCoherent ∧ interior (Sc.center h).zeroSet = ∅) ∧
    m.f = RationalSApplication.ofHom (e₁.inv ≫ Sc.toBase (Fin.last r) ≫ e₀.hom)

/-- The subclass of the pairs `(X′, f)` with `f` a projective morphism, for a given reading `proj` of "projective" (p. 159: "a
weaker condition that f are projective morphisms"). -/
def projectiveClass (proj : ProjPred) (X : LRSOver ℂ) (hX : IsAnalyticSpace X) (m : ModificationClassAn X) : Prop :=
  ∃ g : m.X' ⟶ X, m.f = RationalSApplication.ofHom g ∧ proj m.isReduced.1 hX g

/-- **The Zariski space `ℨ₀(X)` exists** (p. 159): "By taking only those pairs (X′, f) subject to the condition that f are obtained by
monoidal transformations of X with centers nowhere dense in X, we obtain another projective limit ℨ₀(X) with h₀(X)".
Stated without proof (the existence of the limit); not proved here. -/
@[blueprint "prop:0.S7-zariski-zero-exists"
  (statement := /-- For a reduced analytic $\mathbf C$-space $X$, taking only the pairs $(X',f)$ with $f$ obtained by monoidal
    transformations of $X$ with centers nowhere dense gives another projective limit $\mathfrak Z_0(X)$ with
    $h_0(X)\colon\mathfrak Z_0(X)\to X$. (p.~159.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def ExistsZariskiSpaceZero : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → ∃ Z : ZariskiSpaceDataOfAn (monoidalClass X), Z.IsUniversal

/-- **"The same limit by projective morphisms"** (p. 159), for a given reading `proj`: "It is clear that we obtain the same limit
(ℨ₀(X), h₀(X)) by taking those (X′, f) subject to a weaker condition that f are projective morphisms."  Formalization note (encoding):
the two universal data are isomorphic by an isomorphism compatible with the morphisms `h` on the pairs common to both classes. -/
def ZariskiSpaceZeroSameForProjectiveWith (proj : ProjPred) : Prop :=
  ∀ (X : LRSOver ℂ) (hX : IsReducedAnalyticSpace X) (Z₁ : ZariskiSpaceDataOfAn (monoidalClass X))
    (Z₂ : ZariskiSpaceDataOfAn (projectiveClass proj X hX.1)), Z₁.IsUniversal → Z₂.IsUniversal →
      ∃ e : Z₁.Z ≅ Z₂.Z, ∀ (m : ModificationClassAn X) (h₁ : monoidalClass X m) (h₂ : projectiveClass proj X hX.1 m),
        Z₁.h m h₁ = e.hom ≫ Z₂.h m h₂

/-- **The same limit by projective morphisms** (p. 159), literal first definition of "projective". Stated without proof ("It is
clear"); not proved here. -/
@[blueprint "prop:0.S7-zariski-zero-projective"
  (statement := /-- The limit $(\mathfrak Z_0(X),h_0(X))$ is the same when the pairs $(X',f)$ are taken subject to the weaker
    condition that $f$ are projective morphisms. (p.~159.) Not proved here: stated without proof (``It is clear''). Formalization
    note: ``projective'' is the literal first definition (p.~126). -/)
  (latexEnv := "proposition")]
def ZariskiSpaceZeroSameForProjective : Prop :=
  ZariskiSpaceZeroSameForProjectiveWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f)

/-- **The same limit by projective morphisms** (p. 159), closed-immersion reading. -/
@[blueprint "prop:0.S7-zariski-zero-projective-closed"
  (statement := /-- \cref{prop:0.S7-zariski-zero-projective} with the closed-immersion reading of ``projective morphism''.
    Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def ZariskiSpaceZeroSameForProjectiveClosed : Prop :=
  ZariskiSpaceZeroSameForProjectiveWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f)

/-- **The canonical morphism `t(X) : ℨ(X) → ℨ₀(X)`** (p. 159): "Obviously, we have a canonical morphism t(X): ℨ(X) → ℨ₀(X) such
that h(X) = h₀(X) ∘ t(X)."  For the universal data `ℨ(X)` and `ℨ₀(X)`, there is a unique morphism `t` with `h(X′, f) = t ∘ h₀(X′, f)`
for all pairs of the subclass (the case `(X′, f) = (X, id)` is `h(X) = h₀(X) ∘ t(X)`).  Stated without argument ("Obviously"); not
proved here. -/
@[blueprint "prop:0.S7-zariski-t"
  (statement := /-- There is a canonical morphism $t(X)\colon\mathfrak Z(X)\to\mathfrak Z_0(X)$ such that $h(X)=h_0(X)\circ t(X)$:
    a unique morphism $t$ with $h(X',f)=h_0(X',f)\circ t$ for the pairs of the subclass. (p.~159.) Not proved here: stated
    without argument (``Obviously''). -/)
  (latexEnv := "proposition")]
def ZariskiCanonicalMorphismT : Prop :=
  ∀ (X : LRSOver ℂ), IsReducedAnalyticSpace X → ∀ Z : ZariskiSpaceDataAn X, Z.IsUniversal →
    ∀ Z₀ : ZariskiSpaceDataOfAn (monoidalClass X), Z₀.IsUniversal →
      ∃! t : Z.Z ⟶ Z₀.Z, ∀ (m : ModificationClassAn X) (hm : monoidalClass X m), Z.h m = t ≫ Z₀.h m hm

/-- **Question (M) is equivalent to `t(X)` being an isomorphism** (p. 159), for a given reading `proj`: "The question (M) is
equivalent to asking if t(X) is an isomorphism of local-ringed spaces."  Formalization note (encoding): the equivalence is stated for
each reduced analytic `ℂ`-space `X` (Question (M) for that `X`, and `t(X)` is an isomorphism). -/
def QuestionMEquivalentToIsoTWith (proj : ProjPred) : Prop :=
  ∀ (X : LRSOver ℂ), IsReducedAnalyticSpace X →
    (QuestionMFor proj (fun X' => X' = X) ↔
      ∀ Z : ZariskiSpaceDataAn X, Z.IsUniversal →
        ∀ Z₀ : ZariskiSpaceDataOfAn (monoidalClass X), Z₀.IsUniversal → ∀ t : Z.Z ⟶ Z₀.Z,
          (∀ (m : ModificationClassAn X) (hm : monoidalClass X m), Z.h m = t ≫ Z₀.h m hm) → IsIso t)

/-- **Question (M) is equivalent to `t(X)` being an isomorphism** (p. 159), literal first definition of "projective". Stated without
argument; not proved here (the truth is the author's claim). -/
@[blueprint "prop:0.S7-question-M-equivalent"
  (statement := /-- The question (M) is equivalent to asking if $t(X)$ is an isomorphism of local-ringed spaces. (p.~159.) Not
    proved here: stated without argument. Formalization note: ``projective'' is the literal first definition (p.~126). -/)
  (latexEnv := "proposition")]
def QuestionMEquivalentToIsoT : Prop :=
  QuestionMEquivalentToIsoTWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f)

/-- **Question (M) is equivalent to `t(X)` being an isomorphism** (p. 159), closed-immersion reading. -/
@[blueprint "prop:0.S7-question-M-equivalent-closed"
  (statement := /-- \cref{prop:0.S7-question-M-equivalent} with the closed-immersion reading of ``projective morphism''. Not proved
    here: stated without argument. -/)
  (latexEnv := "proposition")]
def QuestionMEquivalentToIsoTClosed : Prop :=
  QuestionMEquivalentToIsoTWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f)

/-! ### The cases in which (M) is answered affirmatively (p. 159-160) -/

/-- The analytic `ℂ`-space `X` has `n` *independent meromorphic functions*: `n` algebraically independent elements (over `ℂ`) of a
field of meromorphic functions of `X`. -/
def HasIndependentMeromorphicFunctions (X : LRSOver ℂ) (n : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F), HasFieldOfMeromorphicFunctions X F ∧
    ∃ g : Fin n → F, AlgebraicIndependent ℂ g

/-- `X` is a *compact complex manifold* (p. 160: "a compact non-singular analytic C-space"). -/
def IsCompactComplexManifold (X : LRSOver ℂ) : Prop :=
  IsAnalyticSpace X ∧ X.left.IsNonsingular ∧ CompactSpace X.left

/-- **(M) is answered affirmatively for `dim(X) ≦ 3`** (p. 159), for a given reading `proj`. -/
def QuestionMDimLeThreeWith (proj : ProjPred) : Prop :=
  QuestionMFor proj (fun X => X.left.dim ≤ ((3 : ℕ) : WithBot ℕ∞))

/-- **(M) is answered affirmatively for `X` admitting a projective morphism to a complex Stein space** (p. 160), for a given reading
`proj` of "projective" (both in the hypothesis on `X` and in the conclusion). -/
def QuestionMProjectiveSteinWith (proj : ProjPred) : Prop :=
  QuestionMFor proj (fun X => ∃ hX : IsAnalyticSpace X, AdmitsProjectiveToStein proj X hX)

/-- **(M) is answered affirmatively for `X` compact, irreducible, with `n = dim(X)` independent meromorphic functions** (p. 160),
for a given reading `proj`. -/
def QuestionMMoishezonWith (proj : ProjPred) : Prop :=
  QuestionMFor proj (fun X => CompactSpace X.left ∧ IsAnalyticallyIrreducibleSpace X.left ∧
    ∃ n : ℕ, X.left.dim = (n : WithBot ℕ∞) ∧ HasIndependentMeromorphicFunctions X n)

/-- **(M) is answered affirmatively in three cases** (pp. 159-160): "In this manner, the question (M) is answered affirmatively for
an arbitrary X with dim(X) ≦ 3, for X which admits a projective morphism of itself to a complex Stein space, and for X which is
compact irreducible and has independent n meromorphic functions where n = dim(X).²⁸" (fn. 28: "For the proofs of these statements,
see [10].")

Deferred ([10], footnote 28); not proved here.  The literal first definition of "projective". -/
@[blueprint "prop:0.S7-question-M-cases"
  (statement := /-- The question (M) is answered affirmatively for an arbitrary $X$ with $\dim(X)\le3$, for $X$ which admits a
    projective morphism of itself to a complex Stein space, and for $X$ which is compact irreducible and has independent $n$
    meromorphic functions where $n=\dim(X)$. (pp.~159--160.) Not proved here: deferred ([10], footnote 28). Formalization note:
    ``projective'' is the literal first definition (p.~126). -/)
  (latexEnv := "proposition")]
def QuestionMCases : Prop :=
  QuestionMDimLeThreeWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f) ∧
  QuestionMProjectiveSteinWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f) ∧
  QuestionMMoishezonWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f)

/-- **(M) is answered affirmatively in three cases** (pp. 159-160), closed-immersion reading of "projective". -/
@[blueprint "prop:0.S7-question-M-cases-closed"
  (statement := /-- \cref{prop:0.S7-question-M-cases} with the closed-immersion reading of ``projective morphism''. Not proved
    here: deferred ([10]). -/)
  (latexEnv := "proposition")]
def QuestionMCasesClosed : Prop :=
  QuestionMDimLeThreeWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f) ∧
  QuestionMProjectiveSteinWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f) ∧
  QuestionMMoishezonWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f)

/-! ### The compact 3-folds (p. 160) -/

/-- **A compact complex 3-fold dominated by a Kähler manifold is a Kähler manifold after blow-ups** (p. 160).

> Let X be a compact complex manifold (i.e., a compact non-singular analytic C-space) of dimension 3. If X admits a proper
> modification of itself to a complex Kähler manifold …, then there exists a finite succession of monoidal transformations
> f_i: X_{i+1} → X_i with non-singular centers D_i, which are nowhere dense on X_i, where 0 ≦ i < r and X_0 = X, such that X_r is
> a complex Kähler manifold …. A complete proof of this statement will be given on another occasion. (p. 160)

Deferred ("on another occasion"); not proved here.  Formalization note (encoding): "admits a proper modification of itself to a
complex Kähler manifold" is a proper modification `X ⟶ K′` with `K′` a Kähler manifold (`IsKaehlerManifold`, defined in
`AnalyticKaehler.lean`). -/
@[blueprint "thm:0.S7-threefold-kaehler"
  (statement := /-- Let $X$ be a compact complex manifold of dimension $3$. If $X$ admits a proper modification of itself to a complex
    K\"ahler manifold, then there exists a finite succession of monoidal transformations $f_i\colon X_{i+1}\to X_i$ with
    non-singular centers nowhere dense on $X_i$, $X_0=X$, such that $X_r$ is a complex K\"ahler manifold. (p.~160.) Not proved
    here: deferred (``on another occasion''). -/)
  (latexEnv := "theorem")]
def CompactThreefoldKaehler : Prop :=
  ∀ X : LRSOver ℂ, IsCompactComplexManifold X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    (∃ (K' : LRSOver ℂ) (f : X ⟶ K'), IsKaehlerManifold K' ∧ IsProperAnalytic f ∧
      (RationalSApplication.ofHom f).IsModification) →
    ∃ (r : ℕ) (Sc : AnalyticSuccession ℂ (Fin (r + 1))) (_ : Sc.obj ⊥ ≅ X),
      (∀ (a b : Fin (r + 1)) (h : a ⋖ b), (Sc.center h).IsCoherent ∧ (Sc.center h).subspace.IsNonsingular ∧
        interior (Sc.center h).zeroSet = ∅) ∧ IsKaehlerManifold (Sc.obj (Fin.last r))

/-- **A compact complex 3-fold with three independent meromorphic functions is projective after blow-ups** (p. 160): the "(resp. X
has independent n meromorphic functions where n = dim(X))" half of the same statement, with the conclusion "X_r is a complex projective
manifold".  Deferred ("on another occasion"); not proved here. -/
@[blueprint "thm:0.S7-threefold-projective"
  (statement := /-- Let $X$ be a compact complex manifold of dimension $3$ with independent $n=3$ meromorphic functions. Then there
    exists a finite succession of monoidal transformations with non-singular centers nowhere dense, $X_0=X$, such that $X_r$ is a
    complex projective manifold. (p.~160.) Not proved here: deferred (``on another occasion''). -/)
  (latexEnv := "theorem")]
def CompactThreefoldProjective : Prop :=
  ∀ X : LRSOver ℂ, IsCompactComplexManifold X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    HasIndependentMeromorphicFunctions X 3 →
    ∃ (r : ℕ) (Sc : AnalyticSuccession ℂ (Fin (r + 1))) (_ : Sc.obj ⊥ ≅ X),
      (∀ (a b : Fin (r + 1)) (h : a ⋖ b), (Sc.center h).IsCoherent ∧ (Sc.center h).subspace.IsNonsingular ∧
        interior (Sc.center h).zeroSet = ∅) ∧ IsComplexProjectiveManifold (Sc.obj (Fin.last r))

/-! ### The non-Kählerian modification (p. 160) -/

/-- The germ `z` at `x′` is the pull-back by `f : X′ → X` of a *local meromorphic function on `X` at `x = f(x′)`*: there are germs
`a`, `b` of holomorphic functions at `x`, `b` a non-zero-divisor, with `f^♯(b) · z = f^♯(a)`, i.e. `z = a/b` composed with `f`. -/
def IsPullbackOfMeromorphicGerm {X' X : LRSOver ℂ} (f : X' ⟶ X) (x' : X'.left) (z : X'.left.presheaf.stalk x') : Prop :=
  ∃ a b : X.left.presheaf.stalk (f.left.base x'), b ∈ nonZeroDivisors (X.left.presheaf.stalk (f.left.base x')) ∧
    (f.left.stalkMap x').hom b * z = (f.left.stalkMap x').hom a

/-- There is a *local coordinate system of functions on `X′` at `x′` which are local meromorphic functions on `X` at `x = f(x′)`*: an open
local `ℂⁿ`-coordination of `X′` at `x′` whose coordinate germs are all pull-backs of local meromorphic functions of `X` at `f(x′)`. -/
def HasMeromorphicCoordinatesAt {X' X : LRSOver ℂ} (f : X' ⟶ X) (x' : X'.left) : Prop :=
  ∃ (n : ℕ) (c : LocalCoordination X' x' n), c.IsOpen ∧ ∀ i : Fin n, IsPullbackOfMeromorphicGerm f x' (c.coordAt x' c.mem i)

/-- **The non-Kählerian modification** (p. 160).

> We note here that, given any compact complex-analytic manifold X of dimension ≧ 3, there exists a morphism f: X′ → X such that X′
> is non-singular and non-kählerian, that f is a proper modification and that for some point x′ of X′ with x = f(x′), there exists no
> local coordinate system of functions on X′ at x′ which are local meromorphic functions on X at x. … Such an example of X′ with f
> is obtained as follows: … Then we see that f: X′ → X has the properties stated above. (p. 160)

Stated without proof ("It then can be easily seen", "Then we see"; the construction is printed but its properties are not argued);
not proved here.  Formalization note (encoding): `X′` is a non-singular analytic `ℂ`-space which is not Kähler
(`IsKaehlerManifold`), `f` is a proper modification, and for some `x′` there is no open local coordination of `X′` at `x′` whose
coordinate germs are pull-backs of local meromorphic functions of `X` (`HasMeromorphicCoordinatesAt`). -/
@[blueprint "prop:0.S7-non-kaehler-modification"
  (statement := /-- Given any compact complex-analytic manifold $X$ of dimension $\ge3$ there exists a morphism $f\colon X'\to X$
    with $X'$ non-singular and non-K\"ahlerian, $f$ a proper modification, and for some point $x'$ of $X'$ with $x=f(x')$ there
    is no local coordinate system of functions on $X'$ at $x'$ which are local meromorphic functions on $X$ at $x$. (p.~160.)
    Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def NonKaehlerModification : Prop :=
  ∀ X : LRSOver ℂ, IsCompactComplexManifold X → ((3 : ℕ) : WithBot ℕ∞) ≤ X.left.dim →
    ∃ (X' : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' ∧ X'.left.IsNonsingular ∧ ¬ IsKaehlerManifold X' ∧
      IsProperAnalytic f ∧ (RationalSApplication.ofHom f).IsModification ∧ ∃ x' : X'.left, ¬ HasMeromorphicCoordinatesAt f x'

/-- **"This last property of f implies that f is not projective"** (p. 160), for a given reading `proj` of "projective": if there is
a point `x′` of `X′` with no local coordinate system of functions that are local meromorphic functions on `X`, then `f` is not
projective. -/
def NoMeromorphicCoordinatesNotProjectiveWith (proj : ProjPred) : Prop :=
  ∀ (X' X : LRSOver ℂ) (hX' : IsAnalyticSpace X') (hX : IsAnalyticSpace X) (f : X' ⟶ X),
    (∃ x' : X'.left, ¬ HasMeromorphicCoordinatesAt f x') → ¬ proj hX' hX f

/-- **"This last property of f implies that f is not projective"** (p. 160), literal first definition of "projective".  Stated
without proof (parenthetical remark); not proved here. -/
@[blueprint "prop:0.S7-no-coordinates-not-projective"
  (statement := /-- If for some point $x'$ of $X'$ there is no local coordinate system of functions on $X'$ at $x'$ which are local
    meromorphic functions on $X$ at $x=f(x')$, then $f$ is not projective. (p.~160.) Not proved here: stated without proof.
    Formalization note: ``projective'' is the literal first definition (p.~126). -/)
  (latexEnv := "proposition")]
def NoMeromorphicCoordinatesNotProjective : Prop :=
  NoMeromorphicCoordinatesNotProjectiveWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f)

/-- **"This last property of f implies that f is not projective"** (p. 160), closed-immersion reading. -/
@[blueprint "prop:0.S7-no-coordinates-not-projective-closed"
  (statement := /-- \cref{prop:0.S7-no-coordinates-not-projective} with the closed-immersion reading of ``projective morphism''.
    Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def NoMeromorphicCoordinatesNotProjectiveClosed : Prop :=
  NoMeromorphicCoordinatesNotProjectiveWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f)

end Hironaka

end
