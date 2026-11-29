/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticMonoidal
public import Hironaka.Ch0.AnalyticVocabulary
public import Hironaka.Ch0.AnalyticCovers
public import Hironaka.Ch0.AnalyticSpaces
public import Hironaka.Ch0.AnalyticRationalApplication
public import Hironaka.Ch0.ZariskiSpace
public import Hironaka.Statements
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Order.SuccPred.Limit
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Ch. 0 §7 (pp. 150-160): the definitions that §7 needs

Section 7 of Ch. 0 uses notions that §§1-6 do not define: normalization, successions of monoidal transformations over a
well-ordered set (p. 155) with the systems of subspaces and ideals carried along them (pp. 155-156), the stalkwise
conventions of pp. 156, the strict and weak transforms of analytic subspaces and ideals, higher direct images of the
structure sheaf of an analytic space (Corollary 2, p. 153), and the vocabulary of Main Theorem I′(n) (simple points of a
subspace, normal flatness of one subspace along another).  This file contains these definitions, with the few tacit proofs
a definition needs, and no claim of the paper.

> Let Λ be a well-ordered set. We shall denote by 0 the smallest element of Λ, and by λ + 1 the successor of each λ ∈ Λ,
> whenever no ambiguity arises. By a succession of monoidal transformations {f_λ: X_{λ+1} → X_λ} for λ ∈ Λ, we shall
> mean that f_λ is a monoidal transformation of X_λ (with a certain center) for each λ ∈ Λ with λ + 1 ∈ Λ and that, for
> each λ ∈ Λ whose predecessor does not exist, X_λ is the projective limit of the system {f_μ: X_{μ+1} → X_μ, μ < λ}.
> According to this definition, we have a canonical morphism of X_λ to X_0 for each λ ∈ Λ. We say that a succession of
> monoidal transformations as above is locally finite, if every point of X_0 has a neighborhood N in the underlying
> topological space of X_0 such that the center of f_λ meets f̄_λ⁻¹(N) only a finite number of λ ∈ Λ, where f̄_λ denotes
> the canonical morphism of X_λ to X_0. (p. 155)

## Formalization notes (encoding)

* **Successions** (`AnalyticSuccession`): a functor `Λᵒᵖ ⥤ LRSOver K` (`Λ` a well-ordered set with a smallest element, as
  a preorder category), with a specified center at each covering pair `λ ⋖ λ+1` and the universal property of the limit at
  every limit stage.  The printed "whose predecessor does not exist" includes `λ = 0`, where the empty system has a point as
  limit; this degenerate case is read away: the limit stages are the `λ ≠ 0` with no predecessor (`Order.IsSuccLimit`).  The
  limit is taken in `ℛ/K` (locally ringed spaces over `Spec K`), as the elementary universal property.  A finite
  succession is a succession over `Fin (r + 1)`.  The paper's "`X(0) = X`" is encoded by a `K`-isomorphism `S.obj ⊥ ≅ X` at
  the places where it is used.
* **Transforms** are relations: the strict transform of a subspace `W` by a monoidal
  transformation `f` (`IsStrictTransformAn`) is a subspace `W'` of the monoidal transformation space which is the monoidal
  transformation of `W` with center `D ∩ W` (pp. 129-130); the weak transform of a sheaf of ideals `J` (`IsWeakTransformAn`) is the predicate form of
  `AnalyticMonoidalTransformation.weakTransform` (p. 142): `(f⁻¹(J) : P_E^m)` with `m` the generic value of `ν` along the center.
* **Systems** (`AnalyticSuccession.System`): a family of coherent sheaves of ideals `I_λ` on `X_λ` satisfying a step
  relation at each covering pair and, at a limit stage, the stalkwise limit convention of p. 156: near each point the
  canonical morphisms `X_λ → X_μ` are eventually isomorphisms on stalks and the stalk of `I_λ` corresponds to that of `I_μ`.
* **Higher direct images** (`higherDirectImageAn`): `R^q f_*(O_X)` is the `q`-th right derived functor of `f_*` applied to
  the structure sheaf, in `OModules Y` (the abelian category of sheaves of modules on a locally ringed space).
* **Normalization** (`IsNormalizationAn`, `IsNormalization`): a finite modification from a normal space.
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section

universe u

/-! ### Normal spaces, finite morphisms, normalization -/

namespace AlgebraicGeometry.LocallyRingedSpace

/-- A locally ringed space is *normal* if all its local rings are integrally closed domains.  Formalization note
(encoding): the paper uses "normal" (pp. 150-151, 154) without defining it; this is the standard notion for schemes and
for analytic spaces (the local rings of a normal analytic space are the normal local rings). -/
@[blueprint "def:0.S7-normal-space"
  (statement := /-- A local-ringed space is \emph{normal} if all its local rings are integrally closed domains.
    Formalization note (encoding): not defined in the paper. -/)
  (latexEnv := "definition")]
def IsNormalSpace (X : LocallyRingedSpace.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

end AlgebraicGeometry.LocallyRingedSpace

namespace Hironaka

/-- A morphism of locally ringed spaces (analytic spaces) is *finite* if it is proper and has finite fibres.  Formalization
note (encoding): the paper uses "finite morphism" (p. 151) without defining it; for analytic spaces this is the standard
characterization (a finite morphism is a proper morphism with finite fibres). -/
@[blueprint "def:0.S7-finite-morphism-an"
  (statement := /-- A morphism of analytic spaces is \emph{finite} if it is proper and has finite fibres. Formalization
    note (encoding): not defined in the paper. -/)
  (latexEnv := "definition")]
def IsFiniteMorphismAn {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) : Prop :=
  IsProperAn f ∧ ∀ y : Y, (f.base ⁻¹' {y}).Finite

variable {K : Type} [RCLike K]

/-- `f : X′ ⟶ X` is *a normalization* of the analytic `K`-space `X`: `X′` is normal, `f` is finite and a modification.
> … for even i, f_i is the normalization of X_i; … (p. 150)
Formalization note (encoding): the paper does not define the normalization of a (reduced) analytic space; for a reduced
space with locally finitely many components, a finite birational morphism from a normal space is the normalization (the
integral closure in the total ring of fractions), so this characterization determines `f` up to isomorphism over `X`
(a cited fact, not proved here).  "Birational" is the paper's "modification" (p. 146, `RationalSApplication.IsModification`). -/
@[blueprint "def:0.S7-normalization-an"
  (statement := /-- A morphism $f\colon X'\to X$ of analytic $\mathbf K$-spaces is \emph{a normalization} of $X$ if $X'$ is
    normal, $f$ is finite, and $f$ is a modification (p.~146). Formalization note (encoding): the normalization is not
    defined in the paper; a finite modification from a normal space. -/)
  (latexEnv := "definition")]
def IsNormalizationAn {X' X : LRSOver K} (f : X' ⟶ X) : Prop :=
  X'.left.IsNormalSpace ∧ IsFiniteMorphismAn f.left ∧ (RationalSApplication.ofHom f).IsModification

/-- `f : X′ ⟶ X` is *a normalization* of the scheme `X`: `X′` is normal, `f` is finite and a modification (the algebraic
twin of `IsNormalizationAn`). -/
@[blueprint "def:0.S7-normalization"
  (statement := /-- A morphism $f\colon X'\to X$ of schemes is \emph{a normalization} of $X$ if $X'$ is normal, $f$ is finite,
    and $f$ is a modification (p.~146). Formalization note (encoding): the normalization is not defined in the paper. -/)
  (latexEnv := "definition")]
def IsNormalization {X' X : Scheme.{u}} (f : X' ⟶ X) : Prop :=
  X'.toLocallyRingedSpace.IsNormalSpace ∧ IsFinite f ∧ f.toRationalMap.IsModification

/-! ### Monoidal transformations with a given morphism -/

/-- `f : P ⟶ X` is *the monoidal transformation of the analytic `K`-space `X` with center the sheaf of ideals `J`*: the
conditions (1) and (2) of p. 129 for the given morphism (the fields of `AnalyticMonoidalTransformation`, without the data
`P`, `f`). -/
@[blueprint "def:0.S7-is-monoidal-an"
  (statement := /-- A $\mathbf K$-morphism $f\colon P\to X$ of analytic $\mathbf K$-spaces is \emph{the monoidal transformation
    of $X$ with center} the sheaf of ideals $J$ if $f^{-1}(J)$ is invertible and every $f'\colon P'\to X$ with $f'^{-1}(J)$
    invertible factors uniquely through $f$ (p.~129). -/)
  (latexEnv := "definition")]
def IsMonoidalWithAn {X P : LRSOver K} (J : IdealSheaf X.left) (f : P ⟶ X) : Prop :=
  IsMonoidalBlowingUp (analyticSpaceOver K) J.toRIdeal X.hom P.hom f.left

/-- `f : X′ ⟶ X` is *the monoidal transformation of the scheme `X` with center `B`* (the fields of
`MonoidalTransformation X B`, for a given morphism). -/
def IsMonoidalMorphism {X' X : Scheme.{u}} (B : Subscheme X) (f : X' ⟶ X) : Prop :=
  (Subscheme.totalTransform f B).IsInvertibleIdeal ∧
    ∀ (X'' : Scheme.{u}) (f' : X'' ⟶ X), (Subscheme.totalTransform f' B).IsInvertibleIdeal →
      ∃! h : X'' ⟶ X', h ≫ f = f'

/-! ### The strict and the weak transform of analytic subspaces and ideals -/

/-- `W′` is the *strict transform* of the subspace `W` of `X` by the monoidal transformation `f : P ⟶ X` with center `J`:
the monoidal transformation of `W` with center `J ∩ W` is isomorphic to the subspace `W′` of `P`, compatibly with `f`.
> If g: Y′ → Y and f: X′ → X are the monoidal transformations of Y and X with center D and D ∩ X respectively, then there
> exists a unique isomorphism of X′ to an algebraic subscheme (resp. an analytic subspace) X″ of Y′ such that g induces f.
> (pp. 129-130)
Formalization note (encoding): a relation, as the existence claim `StrictTransformExistsAn` (`Hironaka/Ch0/AnalyticBlowingUpClaims.lean`) is a separate statement;
`J ∩ W` is the inverse image `J.pullback W.subspaceHom` of the center on the space of `W`. -/
@[blueprint "def:0.S7-strict-transform-an"
  (statement := /-- Let $f\colon P\to X$ be the monoidal transformation of the analytic space $X$ with center $J$. A sheaf of
    ideals $W'$ on $P$ defines the \emph{strict transform} of the subspace $W$ of $X$ if the monoidal transformation of $W$
    with center $J\cap W$ is isomorphic to the subspace $W'$ of $P$ compatibly with $f$ (pp.~129--130). -/)
  (latexEnv := "definition")]
def IsStrictTransformAn {X P : LRSOver K} (J : IdealSheaf X.left) (f : P ⟶ X) (W : IdealSheaf X.left)
    (W' : IdealSheaf P.left) : Prop :=
  ∃ (M : AnalyticMonoidalTransformation (IdealSheaf.subspaceOver X W) (J.pullback W.subspaceHom))
    (e : M.P ≅ IdealSheaf.subspaceOver P W'),
      e.hom ≫ Over.homMk W'.subspaceHom rfl ≫ f = M.f ≫ Over.homMk W.subspaceHom rfl

/-- `J′` is the *weak transform* of the sheaf of ideals `J` of `X` by the monoidal transformation `f : P ⟶ X` with center `D`: the
predicate form of `AnalyticMonoidalTransformation.weakTransform` (`def:0.5-weak-transform-an`, p. 142), for a given morphism `f`
and center `D`: `J′ = (f⁻¹(J) : P_E^m)` with `P_E` the ideal of `f⁻¹(D)` and `m = J.genericNu D` the generic value of `ν(J_x)` along
`D`.
> The sheaf of ideals on X′ obtained by this division will be called the weak transform of J by the monoidal transformation f. (p. 142)
Formalization note (encoding): a helper, not a second definition of the paper's weak transform; it is stated for the morphism
`f` of a succession step (whose monoidal transformation structure is given by `IsMonoidalWithAn`) instead of an
`AnalyticMonoidalTransformation` structure. -/
def IsWeakTransformAn {X P : LRSOver K} (D : IdealSheaf X.left) (f : P ⟶ X) (J : IdealSheaf X.left)
    (J' : IdealSheaf P.left) : Prop :=
  J' = (IdealSheaf.totalTransform f J).colon ((IdealSheaf.totalTransform f D).pow (J.genericNu D).toNat)

/-! ### Successions over a well-ordered set (p. 155) -/

/-- A *succession of monoidal transformations* `{f_λ : X_{λ+1} → X_λ}` of analytic `K`-spaces over the well-ordered set `Λ`
with smallest element `0 = ⊥` (p. 155): a functor `Λᵒᵖ ⥤ ℛ/K` whose values are analytic `K`-spaces, with a specified
center at each covering pair `λ ⋖ λ+1` of which the image is the monoidal transformation, and which takes each limit stage
(`Order.IsSuccLimit`: a nonzero element with no predecessor) to the limit of the previous stages (the elementary universal
property in `ℛ/K`).  This is the succession over a well-ordered set of p. 155; the finite succession of §§3-6 is
`FiniteAnalyticSuccession` (`Hironaka/Ch0/AnalyticEquimultiplicity.lean`), the paper has both.  Formalization note (encoding): see
the module docstring. -/
@[blueprint "def:0.S7-succession"
  (statement := /-- Let $\Lambda$ be a well-ordered set with smallest element $0$. A \emph{succession of monoidal
    transformations} $\{f_\lambda\colon X_{\lambda+1}\to X_\lambda\}$ for $\lambda\in\Lambda$ is a family of analytic spaces
    $X_\lambda$ with canonical morphisms $X_\lambda\to X_\mu$ ($\mu\le\lambda$) such that $f_\lambda$ is a monoidal
    transformation of $X_\lambda$ with a certain center for each $\lambda$ with $\lambda+1\in\Lambda$, and $X_\lambda$ is the
    projective limit of $\{f_\mu\colon X_{\mu+1}\to X_\mu,\ \mu<\lambda\}$ for each $\lambda\neq0$ whose predecessor does not
    exist. (p.~155.) Formalization note (encoding): a functor $\Lambda^{\mathrm{op}}\to\mathcal R/\mathbf K$; each center
    is an analytic subspace (its sheaf of ideals is coherent); the printed ``whose predecessor does not exist'' is read as
    excluding $\lambda=0$. -/)
  (latexEnv := "definition")]
structure AnalyticSuccession (K : Type) [RCLike K] (Λ : Type) [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ] where
  /-- The spaces `X_λ` with the canonical morphisms `X_λ → X_μ` for `μ ≤ λ`. -/
  X : Λᵒᵖ ⥤ LRSOver K
  /-- Every `X_λ` is an analytic `K`-space. -/
  isAnalytic : ∀ a : Λ, IsAnalyticSpace (X.obj (op a))
  /-- The center of `f_λ` for a covering pair `λ ⋖ λ + 1`. -/
  center : ∀ {a b : Λ}, a ⋖ b → IdealSheaf (X.obj (op a)).left
  /-- Each center is an analytic subspace: its sheaf of ideals is coherent. -/
  center_coherent : ∀ {a b : Λ} (h : a ⋖ b), (center h).IsCoherent
  /-- `f_λ` is the monoidal transformation of `X_λ` with this center. -/
  isMonoidal : ∀ {a b : Λ} (h : a ⋖ b), IsMonoidalWithAn (center h) (X.map (homOfLE h.le).op)
  /-- At a limit stage, `X_λ` is the projective limit of the earlier stages (the universal property in `ℛ/K`). -/
  isLimit : ∀ l : Λ, Order.IsSuccLimit l → ∀ (T : LRSOver K) (g : ∀ a : Λ, a < l → (T ⟶ X.obj (op a))),
    (∀ (a b : Λ) (hab : a ≤ b) (hb : b < l), g a (lt_of_le_of_lt hab hb) = g b hb ≫ X.map (homOfLE hab).op) →
      ∃! φ : T ⟶ X.obj (op l), ∀ (a : Λ) (ha : a < l), φ ≫ X.map (homOfLE ha.le).op = g a ha

namespace AnalyticSuccession

variable {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ] (S : AnalyticSuccession K Λ)

/-- The space `X_λ` of the succession. -/
abbrev obj (a : Λ) : LRSOver K := S.X.obj (op a)

/-- The canonical morphism `f̄_λ : X_λ → X_0` (p. 155). -/
def toBase (a : Λ) : S.obj a ⟶ S.obj ⊥ := S.X.map (homOfLE (bot_le : (⊥ : Λ) ≤ a)).op

/-- The *morphism of the step* `f_λ : X_{λ+1} → X_λ` of a covering pair. -/
def stepHom {a b : Λ} (h : a ⋖ b) : S.obj b ⟶ S.obj a := S.X.map (homOfLE h.le).op

/-- A succession is *locally finite* (p. 155): every point of `X_0` has a neighborhood `N` such that the center of `f_λ`
meets `f̄_λ⁻¹(N)` for only finitely many `λ`. -/
@[blueprint "def:0.S7-locally-finite"
  (statement := /-- A succession of monoidal transformations is \emph{locally finite} if every point of $X_0$ has a
    neighborhood $\mathbf N$ in the underlying topological space of $X_0$ such that the center of $f_\lambda$ meets
    $\bar f_\lambda^{-1}(\mathbf N)$ only a finite number of $\lambda\in\Lambda$, where $\bar f_\lambda$ is the canonical
    morphism of $X_\lambda$ to $X_0$. (p.~155.) -/)
  (latexEnv := "definition")]
def IsLocallyFinite : Prop :=
  ∀ x : (S.obj ⊥).left, ∃ N ∈ 𝓝 x,
    {a : Λ | ∃ (b : Λ) (h : a ⋖ b), ((S.center h).zeroSet ∩ ((S.toBase a).left.base ⁻¹' N)).Nonempty}.Finite

/-- A *system* carried along the succession by the step relation `step`: a family of coherent sheaves of ideals `I_λ` on
`X_λ` such that `I_{λ+1}` derives from `I_λ` by `step` at each covering pair, and, at each limit stage, `I_λ` is the
projective limit of the earlier `I_μ` in the stalkwise sense of p. 156: for every point `y` of `X_λ` there is `μ < λ` such
that for all `μ ≤ ν < λ` the canonical morphism `X_λ → X_ν` is an isomorphism on stalks at `y` and `(I_λ)_y` corresponds to
`(I_ν)_{y_ν}`.
> a sequence of sheaves of ideals J_λ on X_λ (or, analytic subspaces E_λ of X_λ) is uniquely determined by specifying the
> way of deriving J_{λ+1} from J_λ (or, E_{λ+1} from E_λ) for all λ ∈ Λ, in addition to a general agreement that, if λ
> has no predecessor, J_λ (or, E_λ) is the projective limit of J_{λ′} (or, E_{λ′}) for all λ′ < λ. (p. 156)
Formalization note (encoding): the "projective limit" of ideals along a locally finite succession is the stalkwise
convention above; the step relations are `strictStep`, `weakStep`, `boundaryStep`. -/
@[blueprint "def:0.S7-system"
  (statement := /-- A \emph{system} along a succession $\{f_\lambda\}$: sheaves of ideals $I_\lambda$ on $X_\lambda$ with $I_{\lambda+1}$
    derived from $I_\lambda$ by a given rule for all $\lambda$, and, if $\lambda$ has no predecessor, $I_\lambda$ the projective
    limit of $I_{\lambda'}$ for $\lambda'<\lambda$. (p.~156.) Formalization note (encoding): the limit convention is stalkwise:
    near every point the canonical morphisms are eventually isomorphisms on stalks and the stalks correspond. -/)
  (latexEnv := "definition")]
structure System (step : ∀ {a b : Λ}, a ⋖ b → IdealSheaf (S.obj a).left → IdealSheaf (S.obj b).left → Prop) where
  /-- The sheaves of ideals `I_λ`. -/
  I : ∀ a : Λ, IdealSheaf (S.obj a).left
  /-- Each `I_λ` is coherent (an analytic subspace, resp. a coherent sheaf of ideals). -/
  coherent : ∀ a : Λ, (I a).IsCoherent
  /-- `I_{λ+1}` derives from `I_λ` by the step relation. -/
  isStep : ∀ {a b : Λ} (h : a ⋖ b), step h (I a) (I b)
  /-- The limit convention at a limit stage. -/
  isLimit : ∀ l : Λ, Order.IsSuccLimit l → ∀ y : (S.obj l).left, ∃ a : Λ, a < l ∧ ∀ (b : Λ) (_ : a ≤ b) (hb : b < l),
    IsIso ((S.X.map (homOfLE hb.le).op).left.stalkMap y) ∧
      (I l).stalkIdeal y = Ideal.map ((S.X.map (homOfLE hb.le).op).left.stalkMap y).hom
        ((I b).stalkIdeal ((S.X.map (homOfLE hb.le).op).left.base y))

/-- The step relation of strict transforms of subspaces: `W_{λ+1}` is the strict transform of `W_λ` by `f_λ` with center
`D_λ`. -/
def strictStep {a b : Λ} (h : a ⋖ b) (W : IdealSheaf (S.obj a).left) (W' : IdealSheaf (S.obj b).left) : Prop :=
  IsStrictTransformAn (S.center h) (S.stepHom h) W W'

/-- The step relation of weak transforms of sheaves of ideals. -/
def weakStep {a b : Λ} (h : a ⋖ b) (J : IdealSheaf (S.obj a).left) (J' : IdealSheaf (S.obj b).left) : Prop :=
  IsWeakTransformAn (S.center h) (S.stepHom h) J J'

/-- The step relation of the boundary of Main Theorem II′(N): `E_{λ+1} = red(f_λ⁻¹(E_λ) ∪ f_λ⁻¹(D_λ))`
(p. 156, (iii)); the union of two subspaces has the intersection of their ideals. -/
def boundaryStep {a b : Λ} (h : a ⋖ b) (E : IdealSheaf (S.obj a).left) (E' : IdealSheaf (S.obj b).left) : Prop :=
  E' = IdealSheaf.red (IdealSheaf.union (E.pullback (S.stepHom h).left) ((S.center h).pullback (S.stepHom h).left))

/-- A system of strict transforms of subspaces (the families `W(λ)`, `V_i(λ)` of Main Theorem I′(n)). -/
abbrev StrictSystem := S.System S.strictStep

/-- A system of weak transforms of sheaves of ideals (the `J_λ` of Main Theorem II′(N)). -/
abbrev WeakSystem := S.System S.weakStep

/-- A system of boundaries (the `E_λ` of Main Theorem II′(N)). -/
abbrev BoundarySystem := S.System S.boundaryStep

end AnalyticSuccession

/-! ### Subspaces and points: the vocabulary of Main Theorem I′(n) -/

namespace IdealSheaf

variable {X : LocallyRingedSpace.{0}}

/-- The subspace defined by `A` is *contained in* the subspace defined by `B`: the ideal of `B` is contained in that of `A`
(p. 165 for schemes). -/
def IsSubspaceOf (A B : IdealSheaf X) : Prop := B ≤ A

/-- `x` is a *simple point of the subspace* `W` (defined by a sheaf of ideals): `x` is a point of `W` and a simple point of
the locally ringed space `W`. -/
def IsSimpleOnAt (W : IdealSheaf X) (x : X) : Prop :=
  ∃ x' : W.subspace, W.subspaceHom.base x' = x ∧ W.subspace.IsSimpleAt x'

/-- The subspace `V` is *normally flat along* the subspace `W` at `x` (as used in I(n), p. 174, and I′(n), p. 155: "`V_i(λ)`
are normally flat along `W(λ)`"): the space `V` is normally flat along `W ∩ V` at a point of `V` over `x`.  Formalization
note (encoding): `W ∩ V` is the inverse image of the ideal of `W` on `V`, as `Subscheme.IsNormallyFlatAlongAt'`; with
`V = ⊥` it is "`X` is normally flat along `W`". -/
def IsNormallyFlatSubAt (V W : IdealSheaf X) (x : X) : Prop :=
  ∃ x' : V.subspace, V.subspaceHom.base x' = x ∧ (W.pullback V.subspaceHom).IsNormallyFlatAlongAt x'

/-- `x` is a *resolved point* of `W` for the family `V` (I′(n), (ii) and (iv)): a simple point of `W` at which `X` and all
`V_i` are normally flat along `W`. -/
def IsResolvedAt {ι : Type} (V : ι → IdealSheaf X) (W : IdealSheaf X) (x : X) : Prop :=
  W.IsSimpleOnAt x ∧ IsNormallyFlatSubAt ⊥ W x ∧ ∀ i, IsNormallyFlatSubAt (V i) W x

/-- The restriction of a sheaf of ideals to an open subset `U` of `X` (the inverse image along `X|U ⟶ X`). -/
def restrictOpen (I : IdealSheaf X) (U : Opens X) : IdealSheaf (X.restrict U.isOpenEmbedding) :=
  I.pullback (X.ofRestrict U.isOpenEmbedding)

end IdealSheaf

/-! ### Higher direct images of the structure sheaf -/

/-- Sheaves of modules on a locally ringed space (universe `0`) have enough injectives (the instance for `SheafOfModules`,
transported to the project's `OModules`). -/
noncomputable instance enoughInjectives_oModules (X : LocallyRingedSpace.{0}) : EnoughInjectives (OModules X) :=
  inferInstanceAs (EnoughInjectives (SheafOfModules.{0} (ringCatSheaf X)))

/-- The direct image `f_*` of sheaves of modules is additive (a right adjoint). -/
instance additive_oModules_pushforward {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) :
    (OModules.pushforward f).Additive := by
  have : (OModules.pushforward f).IsRightAdjoint := (OModules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact Functor.additive_of_preserves_binary_products _

/-- The higher direct image `R^q f_*(O_X)` of the structure sheaf of the locally ringed space `X` by `f : X ⟶ Y`: the `q`-th
right derived functor of `f_*` at `O_X`.
> the vanishing of higher direct images R^q f(O_{X′}) for all q > 0. (Clearly, R⁰f(O_{X′}) = O_X.) (p. 153)
Formalization note (encoding): the paper uses `R^q f(O)` without defining it; this is the standard definition, in the abelian
category of sheaves of modules on `Y`. -/
@[blueprint "def:0.S7-higher-direct-image-an"
  (statement := /-- The \emph{higher direct image} $R^qf_*(\mathcal O_X)$ of the structure sheaf of a local-ringed space $X$ by a
    morphism $f\colon X\to Y$ is the $q$-th right derived functor of $f_*$ evaluated at $\mathcal O_X$, in the category of
    sheaves of $\mathcal O_Y$-modules. Formalization note (encoding): not defined in the paper. -/)
  (latexEnv := "definition")]
def higherDirectImageAn {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) (q : ℕ) : OModules Y :=
  ((OModules.pushforward f).rightDerived q).obj (OModules.unit X)

end Hironaka

end
