/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticSuccessions
public import Hironaka.Ch0.AnalyticMonoidal
public import Hironaka.Ch0.AnalyticVocabulary
public import Hironaka.Ch0.AnalyticCovers
public import Hironaka.Ch0.AnalyticSpaces
public import Hironaka.Ch0.ZariskiSpace
public import Hironaka.Statements

/-!
# Ch. 0 §7 (pp. 150-155): Theorem (a), the class 𝔅, Main Theorems I′, II′, the local Chow lemma, Corollaries 1-3

> THEOREM (a). Let X be a reduced algebraic B-scheme (or a reduced analytic C-space) of dimension 2, where B is a field of
> characteristic zero. We then take the sequence of modifications f_i: X_{i+1} → X_i (X = X_0, and i = 0, 1, 2, ⋯) such
> that for even i, f_i is the normalization of X_i; and for odd i, f_i is the monoidal transformation of X_i whose center is
> the singular locus of X_i (i.e., the reduced subscheme (or reduced analytic subspace) of X_i whose points are exactly the
> multiple points of X_i). Then the sequence is necessarily finite over any quasi-compact (or compact) subset W of the
> underlying topological space of X, i.e., if W_0 = W and W_{i+1} = f_i⁻¹(W_i) for all i, then X_i has no multiple points
> in W_i for some integer i. Thus the sequence is finite in the algebraic case, and in both cases we have the projective
> limit h: X′ → X of the system of modifications h_i: X_i → X such that X′ is a non-singular algebraic B-scheme (or, a
> non-singular analytic C-space) and h is a proper modification. (p. 150)

This module states the claims of pp. 150-155 that are not about successions over well-ordered sets (those are in
`Hironaka/Ch0/AnalyticMainTheorems2.lean`).  Everything is a `Prop` (a statement), none is proved.

## Formalization notes (encoding)

* **Sequences**: the printed "We then take the sequence" is read universally: the conclusions hold for every sequence of
  the printed shape (`AlgebraicChain.IsTheoremAShape`, `AnalyticChain.IsTheoremAShape`); `X = X_0` is a (K-)isomorphism
  `X_0 ≅ X`.  The "projective limit" is the elementary universal property of the inverse limit of the chain in
  `Scheme` (resp. `ℛ/ℂ`), `IsInverseLimitOfChain`.
* **Normalization** is `IsNormalization` / `IsNormalizationAn`, "the singular locus" is a reduced subspace whose points
  are the multiple points.
* **Projectivity**: every statement that says "projective morphism" is stated twice, with the literal first
  definition (p. 126, `IsProjectiveFirstAn`) and the closed-immersion reading (`IsProjectiveFirstAnClosed`), by a
  parameter `ProjPred`.
* **Dimensions and irreducibility** are those of the analytic foundations: the dimension is the supremum of the stalk
  dimensions, irreducibility is analytic irreducibility (never `IrreducibleSpace`).
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section

universe u

namespace Hironaka

/-! ### Inverse limits of chains, chains of modifications -/

/-- `(L, π)` is the inverse limit of the chain `⋯ → Xs 2 → Xs 1 → Xs 0` (`fs i : Xs (i+1) ⟶ Xs i`) in the category `C`: the
projections are compatible and have the universal property.  (The elementary form of `IsLimit` for the diagram
`ℕᵒᵖ ⥤ C`.) -/
def IsInverseLimitOfChain {C : Type*} [Category C] (Xs : ℕ → C) (fs : ∀ i, Xs (i + 1) ⟶ Xs i) (L : C)
    (π : ∀ i, L ⟶ Xs i) : Prop :=
  (∀ i, π (i + 1) ≫ fs i = π i) ∧
    ∀ (T : C) (g : ∀ i, T ⟶ Xs i), (∀ i, g (i + 1) ≫ fs i = g i) → ∃! φ : T ⟶ L, ∀ i, φ ≫ π i = g i

/-- The subsets `W_0 = W`, `W_{i+1} = f_i⁻¹(W_i)` of the underlying spaces of a chain `α i` (p. 150). -/
def chainPreimage {α : ℕ → Type*} (g : ∀ i, α (i + 1) → α i) (W₀ : Set (α 0)) : ∀ i, Set (α i)
  | 0 => W₀
  | i + 1 => g i ⁻¹' chainPreimage g W₀ i

/-- A chain of schemes `X = X_0 ← X_1 ← X_2 ← ⋯` (`X_0 ≅ X`). -/
structure AlgebraicChain (X : Scheme.{u}) where
  /-- The schemes `X_i`. -/
  Xs : ℕ → Scheme.{u}
  /-- The morphisms `f_i : X_{i+1} → X_i`. -/
  fs : ∀ i, Xs (i + 1) ⟶ Xs i
  /-- `X_0 = X`, as an isomorphism. -/
  e : Xs 0 ≅ X

/-- A chain of analytic `K`-spaces. -/
structure AnalyticChain {K : Type} [RCLike K] (X : LRSOver K) where
  /-- The spaces `X_i`. -/
  Xs : ℕ → LRSOver K
  /-- The morphisms `f_i : X_{i+1} → X_i`. -/
  fs : ∀ i, Xs (i + 1) ⟶ Xs i
  /-- `X_0 = X`, as an isomorphism. -/
  e : Xs 0 ≅ X
  /-- Every `X_i` is an analytic space. -/
  isAnalytic : ∀ i, IsAnalyticSpace (Xs i)

/-- The composite `h_i : X_i → X_0` of a chain of analytic spaces. -/
def AnalyticChain.toBase {K : Type} [RCLike K] {X : LRSOver K} (S : AnalyticChain X) : ∀ i, S.Xs i ⟶ S.Xs 0
  | 0 => 𝟙 _
  | i + 1 => S.fs i ≫ S.toBase i

namespace AlgebraicChain

variable {X : Scheme.{u}} (S : AlgebraicChain X)

/-- The shape of Theorem (a): for even `i`, `f_i` is the normalization of `X_i`; for odd `i`, `f_i` is the monoidal
transformation of `X_i` whose center is the singular locus (a reduced subscheme whose points are the multiple points). -/
def IsTheoremAShape : Prop :=
  (∀ i, Even i → IsNormalization (S.fs i)) ∧
    ∀ i, Odd i → ∃ D : Subscheme (S.Xs i), D.IsReduced ∧ D.pts = {x | ¬ (S.Xs i).IsSimpleAt x} ∧
      IsMonoidalMorphism D (S.fs i)

/-- `(L, π)` is *the resolving limit* of the chain: the projective limit of the system `h_i : X_i → X`, with `L` a
non-singular algebraic `B`-scheme and `h = π 0 ≫ e` a proper modification. -/
def IsResolvingLimit {B : Type u} [CommRing B] (pX : X ⟶ Spec (CommRingCat.of B)) (L : Scheme.{u})
    (π : ∀ i, L ⟶ S.Xs i) : Prop :=
  IsInverseLimitOfChain S.Xs S.fs L π ∧ L.IsNonsingular ∧ IsReducedAlgebraicBScheme (π 0 ≫ S.e.hom ≫ pX) ∧
    IsProperMorphism (π 0 ≫ S.e.hom) ∧ (π 0 ≫ S.e.hom).toRationalMap.IsModification

end AlgebraicChain

namespace AnalyticChain

variable {K : Type} [RCLike K] {X : LRSOver K} (S : AnalyticChain X)

/-- The shape of Theorem (a) for analytic spaces: for even `i`, `f_i` is the normalization of `X_i`; for odd `i`, `f_i` is
the monoidal transformation of `X_i` whose center is the singular locus (a reduced analytic subspace whose points are the
multiple points). -/
def IsTheoremAShape : Prop :=
  (∀ i, Even i → IsNormalizationAn (S.fs i)) ∧
    ∀ i, Odd i → ∃ D : IdealSheaf (S.Xs i).left, D.IsCoherent ∧ D.IsReduced ∧
      D.zeroSet = (S.Xs i).left.multiplePoints ∧ IsMonoidalWithAn D (S.fs i)

/-- `(L, π)` is *the resolving limit* of the chain of analytic spaces: the projective limit of the `h_i : X_i → X`, `L` a
non-singular analytic space and `h = π 0 ≫ e` a proper modification. -/
def IsResolvingLimit (L : LRSOver K) (π : ∀ i, L ⟶ S.Xs i) : Prop :=
  IsInverseLimitOfChain S.Xs S.fs L π ∧ IsAnalyticSpace L ∧ L.left.IsNonsingular ∧
    IsProperAnalytic (π 0 ≫ S.e.hom) ∧ (RationalSApplication.ofHom (π 0 ≫ S.e.hom)).IsModification

end AnalyticChain

/-! ### Theorem (a) (p. 150) -/

namespace TheoremA

/-- **Theorem (a), the algebraic case** (Zariski [23]), p. 150.

> Then the sequence is necessarily finite over any quasi-compact (or compact) subset W of the underlying topological space of X,
> i.e., if W_0 = W and W_{i+1} = f_i⁻¹(W_i) for all i, then X_i has no multiple points in W_i for some integer i. Thus the
> sequence is finite in the algebraic case, and in both cases we have the projective limit h: X′ → X of the system of
> modifications h_i: X_i → X such that X′ is a non-singular algebraic B-scheme (or, a non-singular analytic C-space) and h is a
> proper modification. (p. 150)

Cited (Zariski [23]); not proved here.  Formalization notes (encoding): see the module docstring; `X` has
dimension `2` (`Scheme.dim`); the finiteness over quasi-compact subsets is the first conjunct, the projective limit the
second. -/
@[blueprint "thm:0.S7-theorem-a-alg"
  (statement := /-- \textbf{Theorem (a)}, algebraic case. Let $X$ be a reduced algebraic $\mathbf B$-scheme of dimension~$2$, $\mathbf B$ a
    field of characteristic zero, $f_i\colon X_{i+1}\to X_i$ the sequence of modifications with $f_i$ the normalization for
    even $i$ and the monoidal transformation with center the singular locus for odd $i$. Then the sequence is finite over any
    quasi-compact subset $\mathbf W$ ($X_i$ has no multiple points in $\mathbf W_i$ for some $i$), and the projective limit
    $h\colon X'\to X$ of the $h_i\colon X_i\to X$ is a proper modification with $X'$ non-singular. (p.~150.)
    Not proved here: cited (Zariski [23]). Formalization notes: the sequence is quantified universally;
    normalization is a finite modification from a normal scheme. -/)
  (latexEnv := "theorem")]
def algebraic : Prop :=
  ∀ (B : Type u) [Field B] [CharZero B] (X : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B)),
    IsReducedAlgebraicBScheme pX → X.dim = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ S : AlgebraicChain X, S.IsTheoremAShape →
      (∀ W : Set X, IsCompact W →
        ∃ i, ∀ x ∈ chainPreimage (fun i x => (S.fs i).base x) (S.e.hom.base ⁻¹' W) i, (S.Xs i).IsSimpleAt x) ∧
      ∃ (L : Scheme.{u}) (π : ∀ i, L ⟶ S.Xs i), S.IsResolvingLimit pX L π

/-- **Theorem (a), the analytic case**, p. 150 ("The same proof can be carried out for complex-analytic surfaces").

Stated without proof (p. 150: "The same proof can be carried out"); not proved here.  Formalization notes (encoding): as for
`TheoremA.algebraic`, with analytic `ℂ`-spaces, compact subsets, the Oka normalization (`IsNormalizationAn`, a standard result of the theory of analytic spaces)
and the reduced analytic singular locus. -/
@[blueprint "thm:0.S7-theorem-a-an"
  (statement := /-- \textbf{Theorem (a)}, analytic case. Let $X$ be a reduced analytic $\mathbf C$-space of dimension~$2$ and
    $f_i\colon X_{i+1}\to X_i$ the sequence of modifications with $f_i$ the normalization for even $i$ and the monoidal
    transformation with center the singular locus for odd $i$. Then the sequence is finite over any compact subset, and
    the projective limit $h\colon X'\to X$ is a proper modification with $X'$ a non-singular analytic $\mathbf C$-space.
    (p.~150.) Not proved here: stated without proof (``the same proof can be carried out''). -/)
  (latexEnv := "theorem")]
def analytic : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsTheoremAShape →
      (∀ W : Set X.left, IsCompact W →
        ∃ i, ∀ x ∈ chainPreimage (fun i x => (S.fs i).left.base x) (S.e.hom.left.base ⁻¹' W) i,
          (S.Xs i).left.IsSimpleAt x) ∧
      ∃ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i), S.IsResolvingLimit L π

/-- **"Thus the sequence is finite in the algebraic case"** (p. 150): some `X_i` has no multiple points.  Argued from
the finiteness over quasi-compact `W` (take `W = X`, which is quasi-compact); proved here along the
printed argument from `TheoremA.algebraic`, in `Hironaka/Ch0/TheoremADeductions.lean`
(`TheoremA.algebraic_finite_of_algebraic`). -/
@[blueprint "prop:0.S7-theorem-a-alg-finite"
  (statement := /-- In the algebraic case of Theorem (a) the sequence is finite: some $X_i$ has no multiple points. (p.~150.)
    Argued from the finiteness over quasi-compact subsets. Proved from the algebraic case of Theorem~(a), taking $\mathbf W=X$,
    which is quasi-compact. -/)
  (latexEnv := "proposition")]
def algebraic_finite : Prop :=
  ∀ (B : Type u) [Field B] [CharZero B] (X : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B)),
    IsReducedAlgebraicBScheme pX → X.dim = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ S : AlgebraicChain X, S.IsTheoremAShape → ∃ i, (S.Xs i).IsNonsingular

/-- **The smallest modification, algebraic case** (p. 151): "according to Zariski's proof, at least when X admits a
morphism into a non-singular X_0 which is a modification, the morphism h: X′ → X obtained in Theorem (a) is the smallest
modification with non-singular X′ in the sense that, for any morphism h*: X* → X which is a modification with a
non-singular X*, there exists a unique morphism g: X* → X′ such that h* = h ∘ g."

Stated without proof (p. 151, attributed to Zariski's proof); not proved here (its truth is not checked).  The competitor `X*` is an
arbitrary scheme with a morphism to `X`.  Formalization note (encoding): the
extra hypothesis is a modification `X ⟶ X₀` (a morphism) with `X₀` non-singular. -/
@[blueprint "prop:0.S7-theorem-a-smallest"
  (statement := /-- If $X$ admits a morphism into a non-singular $X_0$ which is a modification, then the $h\colon X'\to X$ of Theorem~(a)
    is the smallest modification with non-singular $X'$: for every modification $h^*\colon X^*\to X$ with $X^*$ non-singular
    there is a unique $g\colon X^*\to X'$ with $h^*=h\circ g$. (p.~151.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def smallest : Prop :=
  ∀ (B : Type u) [Field B] [CharZero B] (X : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B)),
    IsReducedAlgebraicBScheme pX → X.dim = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ S : AlgebraicChain X, S.IsTheoremAShape → ∀ (L : Scheme.{u}) (π : ∀ i, L ⟶ S.Xs i), S.IsResolvingLimit pX L π →
      (∃ (X₀ : Scheme.{u}) (m : X ⟶ X₀), X₀.IsNonsingular ∧ m.toRationalMap.IsModification) →
      ∀ (Xst : Scheme.{u}) (hst : Xst ⟶ X), Xst.IsNonsingular → hst.toRationalMap.IsModification →
        ∃! g : Xst ⟶ L, g ≫ (π 0 ≫ S.e.hom) = hst

/-- **The smallest modification, analytic case** (p. 151), as `TheoremA.smallest` for reduced analytic `ℂ`-spaces. -/
@[blueprint "prop:0.S7-theorem-a-smallest-an"
  (statement := /-- The analytic case of \cref{prop:0.S7-theorem-a-smallest}. (p.~151.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def smallestAn : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsTheoremAShape → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i), S.IsResolvingLimit L π →
      (∃ (X₀ : LRSOver ℂ) (m : X ⟶ X₀), IsAnalyticSpace X₀ ∧ X₀.left.IsNonsingular ∧
        (RationalSApplication.ofHom m).IsModification) →
      ∀ (Xst : LRSOver ℂ) (hst : Xst ⟶ X), IsAnalyticSpace Xst → Xst.left.IsNonsingular →
        (RationalSApplication.ofHom hst).IsModification → ∃! g : Xst ⟶ L, g ≫ (π 0 ≫ S.e.hom) = hst

end TheoremA

/-- There is a smallest proper non-singular modification of every reduced algebraic `B`-scheme of dimension `n`: a proper
modification `h : X′ → X` with `X′` non-singular such that every modification `h* : X* → X` with `X*` non-singular
factors uniquely as `h ∘ g`. -/
def SmallestProperModification (n : ℕ) : Prop :=
  ∀ (B : Type u) [Field B] [CharZero B] (X : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B)),
    IsReducedAlgebraicBScheme pX → X.dim = (n : WithBot ℕ∞) →
    ∃ (X' : Scheme.{u}) (h : X' ⟶ X), X'.IsNonsingular ∧ IsProperMorphism h ∧ h.toRationalMap.IsModification ∧
      ∀ (Xst : Scheme.{u}) (hst : Xst ⟶ X), Xst.IsNonsingular → hst.toRationalMap.IsModification →
        ∃! g : Xst ⟶ X', g ≫ h = hst

/-- The analytic twin of `SmallestProperModification`. -/
def SmallestProperModificationAn (n : ℕ) : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = (n : WithBot ℕ∞) →
    ∃ (X' : LRSOver ℂ) (h : X' ⟶ X), IsAnalyticSpace X' ∧ X'.left.IsNonsingular ∧ IsProperAnalytic h ∧
      (RationalSApplication.ofHom h).IsModification ∧
      ∀ (Xst : LRSOver ℂ) (hst : Xst ⟶ X), IsAnalyticSpace Xst → Xst.left.IsNonsingular →
        (RationalSApplication.ofHom hst).IsModification → ∃! g : Xst ⟶ X', g ≫ h = hst

/-- **In dimension two there is always a smallest proper non-singular modification** (p. 151): "In the case of dim(X) = 2,
we have always the smallest modification h: X′ → X which is a proper morphism of a non-singular X′ to X".

Stated without proof (p. 151); not proved here.  Algebraic and analytic. -/
@[blueprint "prop:0.S7-smallest-dim-two"
  (statement := /-- In the case of $\dim(X)=2$ there is always a smallest modification $h\colon X'\to X$ which is a proper
    morphism of a non-singular $X'$ to $X$ (algebraic and analytic). (p.~151.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def SmallestModificationDimTwo : Prop := SmallestProperModification.{u} 2 ∧ SmallestProperModificationAn 2

/-- **This is no longer true for `dim(X) ≧ 3`** (p. 151): "while this is no longer true for dim(X) ≧ 3".

Stated without proof (p. 151); not proved here (checked by hand: the cone over `ℙ¹ × ℙ¹`, which has two small resolutions
that are not isomorphic over it; for `n > 3` take a product with `𝔸^{n-3}`).  Formalization note: for every `n ≥ 3` the
algebraic statement `SmallestProperModification n` fails, and so does the analytic one. -/
@[blueprint "prop:0.S7-smallest-fails-from-three"
  (statement := /-- For $\dim(X)\ge3$ there is no longer always a smallest modification which is a proper morphism of a
    non-singular $X'$ to $X$: for every $n\ge3$ the statement of \cref{prop:0.S7-smallest-dim-two} fails (algebraic and
    analytic). (p.~151.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def SmallestModificationFailsFromThree : Prop :=
  ∀ n : ℕ, 3 ≤ n → ¬ SmallestProperModification.{u} n ∧ ¬ SmallestProperModificationAn n

/-- **The singular locus of a normal surface is discrete** (p. 151): "Notice that the singular locus of a normal algebraic
B-scheme (or, a normal analytic C-space) of dimension two is a discrete set of points".

Stated without proof (p. 151); not proved here.  Formalization note: discrete as a subspace of the underlying space. -/
@[blueprint "prop:0.S7-normal-surface-sing-discrete"
  (statement := /-- The singular locus of a normal algebraic $\mathbf B$-scheme (or normal analytic $\mathbf C$-space) of dimension
    two is a discrete set of points. (p.~151.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def NormalSurfaceSingularLocusDiscrete : Prop :=
  (∀ (B : Type u) [Field B] [CharZero B] (X : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B)),
    IsReducedAlgebraicBScheme pX → X.toLocallyRingedSpace.IsNormalSpace → X.dim = ((2 : ℕ) : WithBot ℕ∞) →
      DiscreteTopology {x : X | ¬ X.IsSimpleAt x}) ∧
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.IsNormalSpace → X.left.dim = ((2 : ℕ) : WithBot ℕ∞) →
    DiscreteTopology X.left.multiplePoints

/-! ### The class 𝔅 (p. 151) -/

/-- The maximal ideal of `Γ(X, O_X)` of the sections vanishing at the point `x`: the inverse image of the maximal ideal of the
stalk. -/
def gammaMaxIdeal (X : LocallyRingedSpace.{0}) (x : X) : Ideal (X.presheaf.obj (op ⊤)) :=
  Ideal.comap (X.presheaf.germ ⊤ x trivial).hom (IsLocalRing.maximalIdeal (X.presheaf.stalk x))

instance gammaMaxIdeal_isPrime (X : LocallyRingedSpace.{0}) (x : X) : (gammaMaxIdeal X x).IsPrime :=
  Ideal.comap_isPrime _ _

/-- The local ring of `Spec(Γ(X, O_X))` at the point corresponding to `x` (p. 156: "the local ring of Spec(Γ(S, O_S)) at the
point corresponding to s"): the localization of `Γ(X, O_X)` at the maximal ideal of the sections vanishing at `x`. -/
@[blueprint "def:0.S7-gamma-local-ring"
  (statement := /-- For a point $x$ of a local-ringed space $X$, $\mathbf B_x$ is the local ring of
    $\operatorname{Spec}(\Gamma(X,\mathcal O_X))$ at the point corresponding to $x$: the localization of $\Gamma(X,\mathcal O_X)$
    at the maximal ideal of sections vanishing at $x$. (p.~156.) -/)
  (latexEnv := "definition")]
abbrev gammaLocalRing (X : LocallyRingedSpace.{0}) (x : X) : Type := Localization.AtPrime (gammaMaxIdeal X x)

/-- **The class 𝔅 contains the local rings of analytic spaces** (p. 151): "the class 𝔅 contains local rings of an arbitrary
K-analytic space (K is either C or R)".

Stated without proof (p. 151: "Here we simply remark"); not proved here.  The truth of condition (ii) of 𝔅 (an
excellence-type statement) is the author's claim. -/
@[blueprint "prop:0.S7-class-B-local-rings"
  (statement := /-- The class $\mathfrak B$ contains the local rings of an arbitrary $\mathbf K$-analytic space ($\mathbf K$
    either $\mathbf C$ or $\mathbf R$). (p.~151.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def AnalyticLocalRingsInClassB : Prop :=
  (∀ X : LRSOver ℂ, IsAnalyticSpace X → ∀ x : X.left, IsHironakaBase (X.left.presheaf.stalk x)) ∧
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → ∀ x : X.left, IsHironakaBase (X.left.presheaf.stalk x)

/-- **The class 𝔅 contains the localizations of `Γ(X, O_X)`** (p. 151): "localizations of the ring of analytic functions
Γ(X, O_X) with respect to the maximal ideals corresponding to the points of X where X = (X, O_X) is an arbitrary complex
Stein space or an arbitrary analytic R-space".

Stated without proof (p. 151); not proved here (noetherianity is checked by hand from Theorems A and B). -/
@[blueprint "prop:0.S7-class-B-gamma"
  (statement := /-- The class $\mathfrak B$ contains the localizations of $\Gamma(X,\mathcal O_X)$ with respect to the maximal ideals
    corresponding to the points of $X$, for an arbitrary complex Stein space or analytic $\mathbf R$-space $X$. (p.~151.)
    Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def GammaLocalizationInClassB : Prop :=
  (∀ X : LRSOver ℂ, IsSteinSpace X → ∀ x : X.left, IsHironakaBase (gammaLocalRing X.left x)) ∧
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → ∀ x : X.left, IsHironakaBase (gammaLocalRing X.left x)

/-- **The class 𝔅 contains the ring of germs of global meromorphic functions** (p. 151): "if V is an analytic subspace of a
product S × P, where S is a complex Stein space, then for every point x of V the class 𝔅 contains the subring of O_{V,x} which
consists of the holomorphic germs of global meromorphic functions on V".

Stated without proof (p. 151); not proved here.  Formalization note (encoding): a global meromorphic function on
`V` is a meromorphic family (`IsMeromorphicFamily`) on the space of `V`; the subring `R` is given by its membership. -/
@[blueprint "prop:0.S7-class-B-meromorphic"
  (statement := /-- If $V$ is an analytic subspace of a product $S\times P$, $S$ a complex Stein space, then for every point
    $x$ of $V$ the class $\mathfrak B$ contains the subring of $\mathcal O_{V,x}$ of the holomorphic germs of global
    meromorphic functions on $V$. (p.~151.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def MeromorphicGermRingInClassB : Prop :=
  ∀ (S P : LRSOver ℂ), IsSteinSpace S → ∀ (m : ℕ), IsAnalyticProjectiveSpace P m → ∀ π : AnalyticProduct S P,
    ∀ V : IdealSheaf π.Q.left, V.IsCoherent → ∀ x : V.subspace,
      ∀ R : Subring (V.subspace.presheaf.stalk x),
        (∀ a, a ∈ R ↔ ∃ μ : ∀ y : V.subspace, Localization (nonZeroDivisors (V.subspace.presheaf.stalk y)),
          IsMeromorphicFamily V.subspace μ ∧
            μ x = algebraMap (V.subspace.presheaf.stalk x) (Localization (nonZeroDivisors (V.subspace.presheaf.stalk x))) a) →
        ∃ _ : IsLocalRing R, IsHironakaBase R

/-! ### The local analytic main theorems I′, II′ (pp. 151-152) -/

namespace AnalyticSuccession

variable {K : Type} [RCLike K] {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ] (S : AnalyticSuccession K Λ)

/-- The conditions (a), (b), (c) of Main Theorem I′ for every step (the analytic version of `IsStrongResolution`, p. 152):
the center `D_i` is a non-singular analytic subspace, contains no simple point of `V_i`, and `V_i` is normally flat along
`D_i`; and the last space `V_r` is non-singular. -/
def IsStrongResolution (γ : Λ) : Prop :=
  (∀ (a b : Λ) (h : a ⋖ b), (S.center h).IsCoherent ∧ (S.center h).subspace.IsNonsingular ∧
      (∀ x ∈ (S.center h).zeroSet, ¬ (S.obj a).left.IsSimpleAt x) ∧
      ∀ x ∈ (S.center h).zeroSet, IdealSheaf.IsNormallyFlatSubAt ⊥ (S.center h) x) ∧
    (S.obj γ).left.IsNonsingular

/-- Condition (i) of Main Theorem II′ and II′(N): every center is non-singular and irreducible (analytically irreducible). -/
def HasNonsingularIrreducibleCenters : Prop :=
  ∀ (a b : Λ) (h : a ⋖ b), (S.center h).IsCoherent ∧ (S.center h).subspace.IsNonsingular ∧
    (S.center h).IsAnalyticallyIrreducible

/-- Condition (ii) of Main Theorem II′(N): for the weak transforms `J_λ`, `ν(J_{λy})` is a positive constant for `y ∈ D_λ`. -/
def NuConstantPositive (Js : S.WeakSystem) : Prop :=
  ∀ (a b : Λ) (h : a ⋖ b), ∃ d : ℕ, 0 < d ∧ ∀ y ∈ (S.center h).zeroSet, Ideal.nu ((Js.I a).stalkIdeal y) = d

/-- Condition (ii) of Main Theorem II′ (p. 152): `ν(I_{iy})` is constant for `y ∈ D_i`, positive and equal to its maximum for
all `y ∈ Y_i`. -/
def NuConstantPositiveMax (Js : S.WeakSystem) : Prop :=
  ∀ (a b : Λ) (h : a ⋖ b), ∃ d : ℕ, 0 < d ∧ (∀ y ∈ (S.center h).zeroSet, Ideal.nu ((Js.I a).stalkIdeal y) = d) ∧
    IsGreatest (Set.range fun y : (S.obj a).left => Ideal.nu ((Js.I a).stalkIdeal y)) (d : ℕ∞)

/-- Condition (iii) of Main Theorem II′ and II′(N): `E_λ` has only normal crossings with `D_λ`. -/
def BoundaryNormalCrossings (Es : S.BoundarySystem) : Prop :=
  ∀ (a b : Λ) (h : a ⋖ b), (Es.I a).HasOnlyNormalCrossingsWith (S.center h)

/-- Condition (iv) of Main Theorem II′ and II′(N) at the stage `γ`: `E_γ` has only normal crossings and `J_γ = O`. -/
def FinalTrivial (γ : Λ) (Js : S.WeakSystem) (Es : S.BoundarySystem) : Prop :=
  (Es.I γ).HasOnlyNormalCrossings ∧ Js.I γ = ⊤

end AnalyticSuccession

/-- **Main Theorem I′** (p. 151-152): the local-analytic analogue of the strong form of Main Theorem I.

> MAIN THEOREM I′. Let X be a reduced analytic subspace of S × P, where S is a complex Stein space and P is a complex
> projective space. Let x be a point of S. Then there exists an open neighborhood V of p⁻¹(x) in the underlying topological
> space of X, where p denotes the morphism X → S induced by the projection of S × P, such that the restriction V = X|V has
> the following property: There exists a finite succession of monoidal transformations f_i: V_{i+1} → V_i with centers
> D_i, where 0 ≦ i < r and V = V_0, such that: (a) the center D_i is non-singular; (b) D_i does not contain any simple
> point of V_i; (c) V_i is normally flat along D_i, for all i; and finally (d) V_r is non-singular. (pp. 151-152)

Argued (p. 151: "The main theorem I in the strong form with (a), (b), and (c) for a local ring B of an analytic C-space
implies immediately a local-analytic analogue"; the deduction is not printed); not proved here.  Formalization notes
(encoding): a finite succession is an `AnalyticSuccession` over `Fin (r + 1)`; "`V = V_0`" is a `ℂ`-isomorphism `V_0 ≅ X|V`; the
product is an `AnalyticProduct`, `P` is `IsAnalyticProjectiveSpace`; "(d) `V_r` is non-singular" is the last space. -/
@[blueprint "thm:0.S7-main-I-prime"
  (statement := /-- \textbf{Main Theorem I$'$.} Let $X$ be a reduced analytic subspace of $S\times P$, $S$ a complex Stein space and $P$
    a complex projective space, $x$ a point of $S$. Then there is an open neighborhood $\mathbf V$ of $p^{-1}(x)$ in $X$ such
    that $V=X|\mathbf V$ has a finite succession of monoidal transformations $f_i\colon V_{i+1}\to V_i$ with centers $D_i$
    such that (a) $D_i$ is non-singular; (b) $D_i$ does not contain any simple point of $V_i$; (c) $V_i$ is normally flat
    along $D_i$; (d) $V_r$ is non-singular. (pp.~151--152.) Not proved here: argued from Main Theorem I (the deduction is not
    printed). -/)
  (latexEnv := "theorem")]
def MainTheoremIPrime : Prop :=
  ∀ (S P : LRSOver ℂ), IsSteinSpace S → ∀ (m : ℕ), IsAnalyticProjectiveSpace P m → ∀ π : AnalyticProduct S P,
    ∀ X : AnalyticSubspace π.Q, X.IsReduced → ∀ x : S.left,
      ∃ V : Opens X.toLRSOver.left, (X.incl ≫ π.fst).left.base ⁻¹' {x} ⊆ (V : Set X.toLRSOver.left) ∧
        ∃ (r : ℕ) (Sc : AnalyticSuccession ℂ (Fin (r + 1))) (_ : Sc.obj ⊥ ≅ X.toLRSOver.restrict V),
          Sc.IsStrongResolution (Fin.last r)

/-- **Main Theorem II′** (p. 152): the local-analytic analogue of Main Theorem II.

> MAIN THEOREM II′. Let X, S × P, p be as in main theorem I′, J a coherent sheaf of non-zero ideals on X, and F a reduced
> analytic subspace of X. We assume that X is non-singular, and that F is everywhere of codimension one and has only normal
> crossings. Let x be a point of S. Then there exists an open neighborhood Y of p⁻¹(x) … There exists a finite succession of
> monoidal transformations f_i: Y_{i+1} → Y_i with centers D_i, where 0 ≦ i < r and Y = Y_0, such that: (i) D_i is
> non-singular and irreducible; (ii) if I_{i+1} is the weak transform of I_i by f_i for all i, where I_0 = J|Y, then ν(I_{iy})
> is constant for y ∈ D_i, positive and equal to its maximum for all y ∈ Y_i; (iii) if E_{i+1} denotes the reduced analytic
> subspace red(f_i⁻¹(E_i) ∪ f_i⁻¹(D_i)) of Y_{i+1} for all i, where E_0 is the restriction F|Y_0, then E_i has only normal
> crossings with D_i; and finally (iv) E_r has only normal crossings, and I_r = O_{Y_r}. (p. 152)

Argued (p. 152: "implies immediately", from Main Theorem II); not proved here.  Formalization notes (encoding): as for
`MainTheoremIPrime`; "coherent sheaf of non-zero ideals" is read stalkwise (every stalk `J_x ≠ 0`); the weak transform
and `red(f⁻¹(E) ∪ f⁻¹(D))` are the systems `WeakSystem`, `BoundarySystem`. -/
@[blueprint "thm:0.S7-main-II-prime"
  (statement := /-- \textbf{Main Theorem II$'$.} Let $X$, $S\times P$, $p$ be as in Main Theorem~I$'$, $J$ a coherent sheaf of
    non-zero ideals on $X$ and $F$ a reduced analytic subspace of $X$; $X$ non-singular, $F$ everywhere of codimension one with
    only normal crossings, $x$ a point of $S$. Then there is an open neighborhood $\mathbf Y$ of $p^{-1}(x)$ such that
    $Y=X|\mathbf Y$ has a finite succession of monoidal transformations $f_i\colon Y_{i+1}\to Y_i$ with centers $D_i$ such
    that (i) $D_i$ is non-singular and irreducible; (ii) if $I_{i+1}$ is the weak transform of $I_i$ by $f_i$,
    $I_0=J|Y$, then $\nu(I_{iy})$ is constant for $y\in D_i$, positive and equal to its maximum for all $y\in Y_i$;
    (iii) if $E_{i+1}=\operatorname{red}(f_i^{-1}(E_i)\cup f_i^{-1}(D_i))$, $E_0=F|Y_0$, then $E_i$ has only normal crossings
    with $D_i$; (iv) $E_r$ has only normal crossings and $I_r=\mathcal O_{Y_r}$. (p.~152.) Not proved here: argued from Main
    Theorem~II. -/)
  (latexEnv := "theorem")]
def MainTheoremIIPrime : Prop :=
  ∀ (S P : LRSOver ℂ), IsSteinSpace S → ∀ (m : ℕ), IsAnalyticProjectiveSpace P m → ∀ π : AnalyticProduct S P,
    ∀ X : AnalyticSubspace π.Q, X.IsReduced → IsNonsingularSpace X.toLRSOver →
      ∀ J : IdealSheaf X.toLRSOver.left, J.IsCoherent → (∀ y, J.stalkIdeal y ≠ ⊥) →
      ∀ F : IdealSheaf X.toLRSOver.left, F.IsCoherent → F.IsReduced → F.IsEverywhereOfCodim 1 → F.HasOnlyNormalCrossings →
      ∀ x : S.left,
        ∃ V : Opens X.toLRSOver.left, (X.incl ≫ π.fst).left.base ⁻¹' {x} ⊆ (V : Set X.toLRSOver.left) ∧
          ∃ (r : ℕ) (Sc : AnalyticSuccession ℂ (Fin (r + 1))) (e : Sc.obj ⊥ ≅ X.toLRSOver.restrict V)
            (Js : Sc.WeakSystem) (Es : Sc.BoundarySystem),
            Js.I ⊥ = (J.restrictOpen V).pullback e.hom.left ∧ Es.I ⊥ = (F.restrictOpen V).pullback e.hom.left ∧
            Sc.HasNonsingularIrreducibleCenters ∧ Sc.NuConstantPositiveMax Js ∧ Sc.BoundaryNormalCrossings Es ∧
            Sc.FinalTrivial (Fin.last r) Js Es

/-! ### Local Chow's lemma and Corollaries 1-3 (pp. 152-154) -/

/-- **Lemma 24 (Local Chow's Lemma)** (p. 152-153).

> LEMMA²⁴ (Local Chow's Lemma). Let f: X′ → X be a modification of reduced analytic C-spaces, which is a proper morphism.
> Let x be a point of X. Then there exists an open neighborhood Y of x in the underlying topological space of X, such that
> the restriction Y = X|Y has the following property: There exists an analytic subspace D of Y such that (i) the points of D
> are exactly those points of Y at which the meromorphic application f⁻¹ is not defined; and (ii) if h: Y′ → Y is the
> monoidal transformation of Y with center D, then the meromorphic application (f⁻¹|Y) ∘ h is a morphism of Y′ to X′.
> (pp. 152-153; footnote 24: "we shall give a proof of this lemma in a forthcoming paper [10]")

Deferred ([10], footnote 24); not proved here.  Formalization note (encoding): `f⁻¹` is any `RationalSApplication` which is an
inverse of the modification `f` (`IsInverseOf`); "(f⁻¹|Y) ∘ h" is the composite of `h` followed by the inclusion `Y ⊆ X` with
`f⁻¹`. -/
@[blueprint "lem:0.S7-local-chow"
  (statement := /-- \textbf{Lemma$^{24}$ (Local Chow's Lemma).} Let $f\colon X'\to X$ be a modification of reduced analytic
    $\mathbf C$-spaces which is a proper morphism, $x$ a point of $X$. Then there is an open neighborhood $\mathbf Y$ of $x$
    such that $Y=X|\mathbf Y$ has an analytic subspace $D$ such that (i) the points of $D$ are exactly the points of $Y$ at
    which the meromorphic application $f^{-1}$ is not defined, and (ii) if $h\colon Y'\to Y$ is the monoidal transformation
    of $Y$ with center $D$, then $(f^{-1}|Y)\circ h$ is a morphism of $Y'$ to $X'$. (pp.~152--153.) Not proved here: deferred
    ([10], footnote 24). -/)
  (latexEnv := "lemma")]
def LocalChowLemma : Prop :=
  ∀ (X' X : LRSOver ℂ), IsReducedAnalyticSpace X' → IsReducedAnalyticSpace X → ∀ f : X' ⟶ X,
    (RationalSApplication.ofHom f).IsModification → IsProperAnalytic f → ∀ x : X.left,
      ∃ Y : Opens X.left, x ∈ Y ∧ ∃ D : IdealSheaf (X.restrict Y).left, D.IsCoherent ∧
        (∀ finv : RationalSApplication X X', RationalSApplication.IsInverseOf finv (RationalSApplication.ofHom f) →
          ∀ y : (X.restrict Y).left, y ∈ D.zeroSet ↔
            finv.IsIndeterminacyPoint ((X.left.ofRestrict Y.isOpenEmbedding).base y)) ∧
        ∀ h : AnalyticMonoidalTransformation (X.restrict Y) D,
          ∀ finv : RationalSApplication X X', RationalSApplication.IsInverseOf finv (RationalSApplication.ofHom f) →
            ∃ g : RationalSApplication h.P X',
              RationalSApplication.IsComposite (RationalSApplication.ofHom (h.f ≫ overOfRestrict X Y)) finv g ∧ g.IsMorphism

/-- **Corollary 1** (p. 153).

> COROLLARY 1. Let f: X′ → X be a modification which is a proper morphism. Assume that there exists a unique point x of X
> at which f⁻¹ is not defined, and that f⁻¹(x) contains all the multiple points of X′. Then there exists a finite
> succession of monoidal transformations h_i: X_{i+1} → X_i with centers D_i, where 0 ≦ i < r and X = X_0, such that (i) D_i
> is non-singular, and every point of D_i is mapped to x by the composed morphism X_i → X; (ii) if h is the composed
> morphism X_r → X, then the meromorphic application f⁻¹ ∘ h: X_r → X′ is a morphism; (iii) X_r is non-singular; and (iv)
> red(h⁻¹(x)) is everywhere of codimension one and has only normal crossings. (p. 153)

Argued (p. 153: "Using this lemma, we can deduce the following corollary of the main theorems I′ and II′"); not proved here.
Formalization notes (encoding): the spaces are analytic `ℂ`-spaces (reducedness is not stated); `h⁻¹(x)` is the total
transform of the point `x` (the subspace with the ideal `I({x})` of the point, pulled back by `h`) and `red` its reduced
structure. -/
@[blueprint "cor:0.S7-corollary-one"
  (statement := /-- \textbf{Corollary 1.} Let $f\colon X'\to X$ be a modification of analytic $\mathbf C$-spaces which is a proper
    morphism, with a unique point $x$ of $X$ at which $f^{-1}$ is not defined and $f^{-1}(x)$ containing all the multiple
    points of $X'$. Then there is a finite succession of monoidal transformations $h_i\colon X_{i+1}\to X_i$ with centers
    $D_i$, $X=X_0$, such that (i) $D_i$ is non-singular and every point of $D_i$ is mapped to $x$; (ii) $f^{-1}\circ h$ is a
    morphism; (iii) $X_r$ is non-singular; (iv) $\operatorname{red}(h^{-1}(x))$ is everywhere of codimension one with only
    normal crossings. (p.~153.) Not proved here: argued from the local Chow lemma and Main Theorems~I$'$, II$'$. -/)
  (latexEnv := "corollary")]
def CorollaryOne : Prop :=
  ∀ (X' X : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' → IsAnalyticSpace X →
    (RationalSApplication.ofHom f).IsModification → IsProperAnalytic f → ∀ x : X.left,
      (∀ finv : RationalSApplication X X', RationalSApplication.IsInverseOf finv (RationalSApplication.ofHom f) →
        ∀ z : X.left, finv.IsIndeterminacyPoint z ↔ z = x) →
      (∀ y ∈ X'.left.multiplePoints, f.left.base y = x) →
      ∃ (r : ℕ) (Sc : AnalyticSuccession ℂ (Fin (r + 1))) (e : Sc.obj ⊥ ≅ X),
        (∀ (a b : Fin (r + 1)) (h : a ⋖ b), (Sc.center h).IsCoherent ∧ (Sc.center h).subspace.IsNonsingular ∧
          ∀ y ∈ (Sc.center h).zeroSet, (Sc.toBase a ≫ e.hom).left.base y = x) ∧
        (∀ finv : RationalSApplication X X', RationalSApplication.IsInverseOf finv (RationalSApplication.ofHom f) →
          ∃ g : RationalSApplication (Sc.obj (Fin.last r)) X',
            RationalSApplication.IsComposite (RationalSApplication.ofHom (Sc.toBase (Fin.last r) ≫ e.hom)) finv g ∧
              g.IsMorphism) ∧
        (Sc.obj (Fin.last r)).left.IsNonsingular ∧
        (IdealSheaf.red ((IdealSheaf.vanishingIdeal {x}).pullback (Sc.toBase (Fin.last r) ≫ e.hom).left)).IsEverywhereOfCodim 1 ∧
        (IdealSheaf.red ((IdealSheaf.vanishingIdeal {x}).pullback (Sc.toBase (Fin.last r) ≫ e.hom).left)).HasOnlyNormalCrossings

/-- **Corollary 2** (p. 153).

> COROLLARY 2.²⁶ Let f: X′ → X be a modification of analytic C-spaces which is a proper morphism. If both X and X′ are
> non-singular, then we have the vanishing of higher direct images R^q f(O_{X′}) for all q > 0. (p. 153)

Deferred (footnote 26: "For a detailed proof, see a forthcoming paper [10]"; the printed sketch, "in view of local Chow's
lemma and main theorem II′, the proof of Corollary 2 can be reduced to the case in which f is a monoidal transformation with
non-singular center", is not a proof); not proved here.  Formalization note (encoding): `R^q f_*(O_{X′})` is
`higherDirectImageAn`; reducedness is not stated (`X` and `X′` are non-singular, hence reduced), and "modification" is the definition
of p. 146. -/
@[blueprint "cor:0.S7-corollary-two"
  (statement := /-- \textbf{Corollary 2.} Let $f\colon X'\to X$ be a modification of analytic $\mathbf C$-spaces which is a proper
    morphism. If both $X$ and $X'$ are non-singular, then the higher direct images $R^qf(\mathcal O_{X'})$ vanish for all
    $q>0$. (p.~153.) Not proved here: deferred ([10], footnote 26). -/)
  (latexEnv := "corollary")]
def CorollaryTwo : Prop :=
  ∀ (X' X : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' → IsAnalyticSpace X →
    (RationalSApplication.ofHom f).IsModification → IsProperAnalytic f → X'.left.IsNonsingular → X.left.IsNonsingular →
      ∀ q : ℕ, 0 < q → IsZero (higherDirectImageAn f.left q)

/-- **"(Clearly, R⁰f(O_{X′}) = O_X.)"** (p. 153): the comorphism `O_X → f_*O_{X′}` is an isomorphism, under the hypotheses of
Corollary 2.  Stated without argument ("Clearly"); not proved here. -/
@[blueprint "prop:0.S7-corollary-two-zero"
  (statement := /-- Under the hypotheses of Corollary~2, $R^0f(\mathcal O_{X'})=\mathcal O_X$: the canonical map
    $\mathcal O_X\to f_*\mathcal O_{X'}$ is an isomorphism. (p.~153.) Not proved here: stated without argument
    (``Clearly''). -/)
  (latexEnv := "proposition")]
def CorollaryTwoZero : Prop :=
  ∀ (X' X : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' → IsAnalyticSpace X →
    (RationalSApplication.ofHom f).IsModification → IsProperAnalytic f → X'.left.IsNonsingular → X.left.IsNonsingular →
      IsIso (OModules.unitToPushforward f.left)

/-- **The monoidal case of Corollary 2** (p. 153): "In this case [f a monoidal transformation with non-singular center], the
assertion is known and can be given a direct proof."  Stated without proof ("is known"); not proved here.  The analytic
analogue of the cited `MonoidalTransformation.higherDirectImage_structureSheaf`; the center is nowhere dense (a modification). -/
@[blueprint "prop:0.S7-corollary-two-monoidal"
  (statement := /-- If $f\colon X'\to X$ is a monoidal transformation of a non-singular analytic $\mathbf C$-space $X$ with
    non-singular center nowhere dense in $X$, then $R^qf(\mathcal O_{X'})=0$ for $q>0$ and $f_*\mathcal O_{X'}=\mathcal O_X$.
    (p.~153.) Not proved here: stated without proof (``is known''). -/)
  (latexEnv := "proposition")]
def CorollaryTwoMonoidal : Prop :=
  ∀ (X : LRSOver ℂ), IsAnalyticSpace X → X.left.IsNonsingular → ∀ D : IdealSheaf X.left, D.IsCoherent →
    D.subspace.IsNonsingular → interior D.zeroSet = ∅ → ∀ M : AnalyticMonoidalTransformation X D,
      (∀ q : ℕ, 0 < q → IsZero (higherDirectImageAn M.f.left q)) ∧ IsIso (OModules.unitToPushforward M.f.left)

/-- **"The non-singularity assumption on both X and X′ is essential"** (p. 153): there are a modification proper morphism
with `X′` non-singular and `X` singular, and one with `X` non-singular and `X′` singular, for which the higher direct images
do not vanish.

Stated without proof (p. 153); not proved here (both are checked by hand: the cone over a plane cubic blown up at the vertex;
the blow-up of the plane with two points of the exceptional curve identified). -/
@[blueprint "prop:0.S7-corollary-two-essential"
  (statement := /-- In Corollary~2 the non-singularity assumption on both $X$ and $X'$ is essential: there are proper
    modifications of analytic $\mathbf C$-spaces with $X'$ non-singular and $X$ singular, and with $X$ non-singular and
    $X'$ singular, with $R^qf(\mathcal O_{X'})\ne0$ for some $q>0$. (p.~153.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def CorollaryTwoHypothesesEssential : Prop :=
  (∃ (X' X : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' ∧ IsAnalyticSpace X ∧
    (RationalSApplication.ofHom f).IsModification ∧ IsProperAnalytic f ∧ X'.left.IsNonsingular ∧ ¬ X.left.IsNonsingular ∧
      ∃ q : ℕ, 0 < q ∧ ¬ IsZero (higherDirectImageAn f.left q)) ∧
  ∃ (X' X : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' ∧ IsAnalyticSpace X ∧
    (RationalSApplication.ofHom f).IsModification ∧ IsProperAnalytic f ∧ X.left.IsNonsingular ∧ ¬ X'.left.IsNonsingular ∧
      ∃ q : ℕ, 0 < q ∧ ¬ IsZero (higherDirectImageAn f.left q)

/-! #### The sequence of Corollary 3 (p. 154) -/

namespace AnalyticChain

variable {X : LRSOver ℂ} (S : AnalyticChain X)

/-- The shape of the sequence of Corollary 3 (p. 154): for even `i`, `f_i` is the normalization of `X_i`; for odd `i`, `f_i` is
the monoidal transformation whose center is the union of those reduced irreducible components of the singular locus of
`X_i` which are not mapped to points by the composed morphism `X_i → X` (a reduced analytic subspace with that set of
points). -/
def IsCor3Shape : Prop :=
  (∀ i, Even i → IsNormalizationAn (S.fs i)) ∧
    ∀ i, Odd i → ∃ D : IdealSheaf (S.Xs i).left, D.IsCoherent ∧ D.IsReduced ∧
      D.zeroSet = ⋃ C ∈ {C ∈ analyticIrreducibleComponents (S.Xs i).left.multiplePoints |
        ¬ ∃ p : X.left, (S.toBase i ≫ S.e.hom).left.base '' C ⊆ {p}}, C ∧
      IsMonoidalWithAn D (S.fs i)

/-- The sequence of Corollary 3 is *locally finite* in the sense of p. 154: every point of `X` has a neighborhood `N` such
that the preimage of `N` in `X_i` is contained in the domain of definition of `f_i⁻¹` for all but finitely many `i`. -/
def IsLocallyFinitePreimage : Prop :=
  ∀ x : X.left, ∃ N ∈ 𝓝 x, {i : ℕ | ∃ finv : RationalSApplication (S.Xs i) (S.Xs (i + 1)),
    RationalSApplication.IsInverseOf finv (RationalSApplication.ofHom (S.fs i)) ∧
      ¬ ((S.toBase i ≫ S.e.hom).left.base ⁻¹' N ⊆ (finv.domain : Set (S.Xs i).left))}.Finite

end AnalyticChain

/-- **Corollary 3** (p. 153-154).

> COROLLARY 3. Let X be a reduced analytic C-space of dimension 3. Let U be the set of simple points of X, which is an open
> dense subset of the underlying topological space of X. Then there exists a non-singular analytic C-space X′ with a
> modification f: X′ → X which is a proper morphism and induces an isomorphism of X′ | f⁻¹(U) to X | U. (pp. 153-154)

Argued (p. 153: "combining Zariski's methed [sic] of proving Theorem (a) with the result in main theorem I′"; the derivation is
printed on p. 154); proved along that derivation as `corollaryThree_of_hypotheses` (`Hironaka/Ch0/AnalyticCorollaryThree.lean`),
from the claims of p. 154 that the paper states without proof, Main Theorem I′ (stated, not proved) and three cited facts of the
theory, all explicit hypotheses.  Misprint: "methed" for "method".  Formalization note (encoding): "induces an isomorphism of
`X′|f⁻¹(U)` to `X|U`" is `RestrictsToIso` (the restrictions to the open set `f⁻¹(U)` and `U`, encoded stalkwise). -/
@[blueprint "cor:0.S7-corollary-three"
  (statement := /-- \textbf{Corollary 3.} Let $X$ be a reduced analytic $\mathbf C$-space of dimension~$3$ and $U$ the set of its
    simple points. Then there is a non-singular analytic $\mathbf C$-space $X'$ with a modification $f\colon X'\to X$ which is
    a proper morphism and induces an isomorphism of $X'|f^{-1}(U)$ to $X|U$. (pp.~153--154.) Argued from Main Theorem~I$'$
    and the method of Theorem~(a); proved here along the printed derivation, from explicit hypotheses. -/)
  (proof := /-- Take the sequence of normalizations and monoidal transformations; it is locally finite, so it has an inverse
    limit $g\colon X''\to X$, proper. The components of the singular locus of $X''$ go to points, which form a discrete set.
    At each such point $x$ take a Stein neighbourhood $\mathbf S$ over which $X''$ imbeds in $S\times P$, shrunk so that all
    multiple points of $X''$ over $\mathbf S$ go to $x$; $X''$ is reduced, so Main Theorem~I$'$ applies to the imbedded copy
    at $x$. Glue the local resolutions into $h\colon X'\to X''$; then $f=g\circ h$ has the property. -/)
  (proofUses := ["prop:0.S7-normalization-exists", "prop:0.S7-cor3-monoidal-step-exists",
    "prop:0.S7-cor3-locally-finite", "prop:0.S7-cor3-limit", "prop:0.S7-cor3-sing-over-points",
    "prop:0.S7-cor3-image-discrete", "prop:0.S7-cor3-local-embedding", "prop:0.S7-cor3-shrink",
    "prop:0.S7-cor3-limit-reduced", "thm:0.S7-main-I-prime", "prop:0.S7-cor3-glue", "prop:0.S7-cor3-composite"])
  (latexEnv := "corollary")]
def CorollaryThree : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∃ (X' : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' ∧ X'.left.IsNonsingular ∧
      (RationalSApplication.ofHom f).IsModification ∧ IsProperAnalytic f ∧
      RestrictsToIso f.left (f.left.base ⁻¹' {x | X.left.IsSimpleAt x}) {x | X.left.IsSimpleAt x}

/-- **The sequence of Corollary 3 is locally finite** (p. 154), stated without proof ("The proofs of these results are
essentially the same as that of Theorem (a)"); an explicit hypothesis of the deduction of Corollary 3.  Truth (by hand, in
outline): after the first normalization the singular locus has dimension at most 1 in the 3-dimensional parts; over a compact
set it meets finitely many curves, each resolved transversally in finitely many steps as for surfaces (Zariski's method for
Theorem (a), footnote 26′), and the new singular curves over the finitely many special points are mapped to points, so they
are not centers.  This is the deepest of the hypotheses of the deduction. -/
@[blueprint "prop:0.S7-cor3-locally-finite"
  (statement := /-- The sequence of Corollary~3 is locally finite: every point of $X$ has a neighborhood $\mathbf N$ such that the
    preimage of $\mathbf N$ in $X_i$ is contained in the domain of definition of $f_i^{-1}$ for all but finitely many $i$.
    (p.~154.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def Cor3SequenceLocallyFinite : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage

/-- **The proper morphism `g` of Corollary 3** (p. 154): the sequence, being locally finite, has an inverse limit `X″` and
`g : X″ → X` is a proper morphism (an analytic space).  Stated without proof ("Thus, in any case, we get a proper morphism
g"); not proved here.  Formalization note (encoding): "Thus" is read as deriving the limit from the local finiteness just
stated, which is therefore a hypothesis here. -/
@[blueprint "prop:0.S7-cor3-limit"
  (statement := /-- The sequence of Corollary~3, being locally finite, has an inverse limit $X''$ (an analytic
    $\mathbf C$-space) and $g\colon X''\to X$ is a proper morphism. (p.~154.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def Cor3SequenceLimit : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage → ∃ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i),
      IsInverseLimitOfChain S.Xs S.fs L π ∧ IsAnalyticSpace L ∧ IsProperAnalytic (π 0 ≫ S.e.hom)

/-- **Every irreducible component of the singular locus of `X″` is mapped to a point** (p. 154), stated without proof.
Formalization note (encoding): stated, as the paper states it, for the locally finite sequence; the local finiteness is a
hypothesis here. -/
@[blueprint "prop:0.S7-cor3-sing-over-points"
  (statement := /-- Every irreducible reduced component of the singular locus of $X''$ is mapped to a point of $X$ by $g$.
    (p.~154.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def Cor3SingularComponentsOverPoints : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i), IsInverseLimitOfChain S.Xs S.fs L π →
      ∀ C ∈ analyticIrreducibleComponents L.left.multiplePoints, ∃ p : X.left, (π 0 ≫ S.e.hom).left.base '' C ⊆ {p}

/-- **The points of `X` in the image of the singular locus of `X″` form a discrete set** (p. 154): "We have only a discrete set
of such points on X."  Stated without proof; not proved here.  Formalization note (encoding): the sentence follows the
statement that every irreducible component of the singular locus of `X″` is mapped to a point by the proper morphism `g`,
and is read as derived from it; that statement, the properness of `g` and the analyticity of `X″` are therefore
hypotheses here. -/
@[blueprint "prop:0.S7-cor3-image-discrete"
  (statement := /-- If $X''$ is an analytic $\mathbf C$-space, $g$ is proper and every irreducible component of the singular
    locus of $X''$ is mapped to a point by $g$, then the points of $X$ which are in the image of the singular locus of $X''$
    form a discrete set. (p.~154.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def Cor3ImageOfSingularLocusDiscrete : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i), IsInverseLimitOfChain S.Xs S.fs L π →
      IsAnalyticSpace L → IsProperAnalytic (π 0 ≫ S.e.hom) →
      (∀ C ∈ analyticIrreducibleComponents L.left.multiplePoints, ∃ p : X.left, (π 0 ≫ S.e.hom).left.base '' C ⊆ {p}) →
      DiscreteTopology ((π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints)

/-- **A Stein neighborhood over which `g` embeds in `S × P`** (p. 154), stated without proof: for `x` in the image of the singular
locus there is an open neighborhood `S` of `x` such that `X|S` is a complex Stein space and `X″|g⁻¹(S)` can be imbedded in a
product `S × P` with a complex projective space `P` such that the projection induces `g|g⁻¹(S)`.  Formalization
note (encoding): stated for the locally finite sequence (a hypothesis here), as the paper states it after the local
finiteness. -/
@[blueprint "prop:0.S7-cor3-local-embedding"
  (statement := /-- For a point $x$ of $X$ in the image of the singular locus of $X''$ there is an open neighborhood $\mathbf S$
    of $x$ such that $S=X|\mathbf S$ is a complex Stein space and $X''|g^{-1}(\mathbf S)$ can be imbedded in a product
    $S\times P$ with a complex projective space $P$ in such a way that the projection induces $g|g^{-1}(\mathbf S)$.
    (p.~154.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def Cor3LocalEmbedding : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → X.left.dim = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ S : AnalyticChain X, S.IsCor3Shape → S.IsLocallyFinitePreimage → ∀ (L : LRSOver ℂ) (π : ∀ i, L ⟶ S.Xs i), IsInverseLimitOfChain S.Xs S.fs L π →
      ∀ x ∈ (π 0 ≫ S.e.hom).left.base '' L.left.multiplePoints,
        ∃ Sp : Opens X.left, x ∈ Sp ∧ IsSteinSpace (X.restrict Sp) ∧
          ∃ (P : LRSOver ℂ) (m : ℕ), IsAnalyticProjectiveSpace P m ∧ ∃ π' : AnalyticProduct (X.restrict Sp) P,
            ∃ ι : (L.left.restrict ((Opens.map (π 0 ≫ S.e.hom).left.base).obj Sp).isOpenEmbedding) ⟶ π'.Q.left,
              ι ≫ π'.fst.left = restrictMapLift X.left L.left (π 0 ≫ S.e.hom).left Sp ∧
              ∃ T : IdealSheaf π'.Q.left, T.IsCoherent ∧ ∃ e : (L.left.restrict
                ((Opens.map (π 0 ≫ S.e.hom).left.base).obj Sp).isOpenEmbedding) ≅ T.subspace, e.hom ≫ T.subspaceHom = ι

end Hironaka

end
