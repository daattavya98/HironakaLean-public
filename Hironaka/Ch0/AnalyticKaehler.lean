/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticSpaces
public import Hironaka.Ch0.AnalyticSpacesClaims
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Ch. 0 §7 (p. 160): Kähler manifolds

Section 7 uses "complex Kähler manifold" (p. 160: the compact complex 3-folds and the non-Kählerian modification) without
defining it, and neither Mathlib nor the project has the notion for analytic spaces.  This file defines it in the
coordinates of the paper (p. 120, local `Kⁿ`-coordinations).

> If X admits a proper modification of itself to a complex Kähler manifold (resp. X has independent n meromorphic
> functions where n = dim(X)), then there exists a finite succession of monoidal transformations … such that X_r is a
> complex Kähler manifold (resp. a complex projective manifold). (p. 160)

## Formalization notes (encoding)

* A *complex manifold* is a non-singular analytic `ℂ`-space (p. 160: "a compact non-singular analytic C-space").
* A *Kähler metric* on it (`KaehlerMetric`) is a Hermitian metric `h` whose coefficients in every local `ℂⁿ`-coordination
  `c` at a point (with `n` the dimension, i.e. `c` an *open coordination*: the image of the coordinate map is open) are a
  matrix function `H c : M → Matrix n n ℂ` such that (positivity) `H c y` is positive definite; (transformation law) for
  two open coordinations `c`, `c′` and a point `y` of both, `H c y = Jᵀ · H c′ y · J̄` for the Jacobian `J` of the change of
  coordinates at `y` (the matrix with `z′_a − z′_a(y) ≡ Σ_i J_{ai}(z_i − z_i(y))` modulo the square of the maximal ideal at
  `y`; this intrinsic form needs no transition functions); (smoothness) `H c` is the pull-back of a `C^∞` matrix function on
  the image of the coordinate map; and (the Kähler condition) `∂_k H_{i\bar j} = ∂_i H_{k\bar j}` on that image, where
  `∂_k = ½(∂/∂x_k − i ∂/∂y_k)`.  This is the closedness of the Kähler form `i Σ h_{i\bar j} dz_i ∧ dz̄_j`.
* The definition is existence-style (`IsKaehlerManifold`: some Kähler metric exists); it is the standard notion.  Mathlib has
  no differential forms on manifolds at the pinned version.
-/

@[expose] public section

open scoped Topology ComplexOrder
open TopologicalSpace Opposite CategoryTheory AlgebraicGeometry Topology

noncomputable section

namespace Hironaka

variable {M : LRSOver ℂ}

namespace LocalCoordination

variable {x : M.left} {n : ℕ}

/-- The coordinate vector `(z₁(y), …, zₙ(y)) ∈ ℂⁿ` of a point `y` of the domain of the coordination `c`. -/
def point (c : LocalCoordination M x n) (y : M.left) (hy : y ∈ c.U) : Fin n → ℂ :=
  (c.h.left.base ⟨y, hy⟩ : Fin n → ℂ)

/-- The germ at `y ∈ U` of the `i`-th coordinate function `zᵢ`, as an element of the stalk of `M` at `y` (the stalk of
`M|U` at `y` is canonically the stalk of `M` at `y`). -/
def coordAt (c : LocalCoordination M x n) (y : M.left) (hy : y ∈ c.U) (i : Fin n) : M.left.presheaf.stalk y :=
  haveI : LocallyRingedSpace.IsOpenImmersion (M.left.ofRestrict c.U.isOpenEmbedding) :=
    isOpenImmersion_ofRestrict_opens M.left c.U
  haveI : IsIso ((M.left.ofRestrict c.U.isOpenEmbedding).stalkMap ⟨y, hy⟩) :=
    LocallyRingedSpace.IsOpenImmersion.stalk_iso (M.left.ofRestrict c.U.isOpenEmbedding) ⟨y, hy⟩
  (inv ((M.left.ofRestrict c.U.isOpenEmbedding).stalkMap ⟨y, hy⟩)).hom
    ((c.h.left.stalkMap ⟨y, hy⟩).hom
      ((analyticSpace ℂ n).presheaf.germ ⊤ (c.h.left.base ⟨y, hy⟩) trivial (coord i)))

/-- The coordination `c` is *open*: the image of the coordinate map is an open subset of `ℂⁿ`, i.e. `n` is the dimension
of `M` at the points of `U` and `c` is a chart in the sense of manifolds. -/
def IsOpen (c : LocalCoordination M x n) : Prop :=
  _root_.IsOpen (Set.range fun y : c.U => c.point y.1 y.2)

end LocalCoordination

/-- `J` is a *Jacobian matrix* of the change of coordinates from `c` to `c′` at `y`: for every `a`,
`z′_a − z′_a(y) ≡ Σ_i J_{ai}(z_i − z_i(y))` modulo the square of the maximal ideal of `O_{M,y}`. -/
def IsJacobianAt {x x' : M.left} {n n' : ℕ} (c : LocalCoordination M x n) (c' : LocalCoordination M x' n')
    (y : M.left) (hy : y ∈ c.U) (hy' : y ∈ c'.U) (J : Matrix (Fin n') (Fin n) ℂ) : Prop :=
  ∀ a : Fin n',
    (c'.coordAt y hy' a - M.algebraMapStalk y (c'.point y hy' a)) -
      ∑ i : Fin n, M.algebraMapStalk y (J a i) * (c.coordAt y hy i - M.algebraMapStalk y (c.point y hy i)) ∈
        IsLocalRing.maximalIdeal (M.left.presheaf.stalk y) ^ 2

/-- A *Kähler metric* on the analytic `ℂ`-space `M`, in local `ℂⁿ`-coordinations (see the module docstring). -/
@[blueprint "def:0.S7-kaehler-metric"
  (statement := /-- A \emph{K\"ahler metric} on a non-singular analytic $\mathbf C$-space $M$ is a family of matrix functions
    $H_c=(h_{i\bar j})$, one for every local coordination $c$ at a point (with image open in $\mathbf C^n$), which are positive
    definite, transform under changes of coordinates by $H_c=J^{T}H_{c'}\bar J$ with $J$ the Jacobian, are $C^\infty$, and
    satisfy $\partial_kh_{i\bar j}=\partial_ih_{k\bar j}$. Formalization note (encoding): not defined in the paper. -/)
  (latexEnv := "definition")]
structure KaehlerMetric (M : LRSOver ℂ) where
  /-- The coefficient matrices `h_{i\bar j}` in the coordination `c`. -/
  H : ∀ {x : M.left} {n : ℕ}, LocalCoordination M x n → M.left → Matrix (Fin n) (Fin n) ℂ
  /-- Positivity. -/
  posDef : ∀ {x : M.left} {n : ℕ} (c : LocalCoordination M x n), c.IsOpen → ∀ (y : M.left) (_ : y ∈ c.U),
    (H c y).PosDef
  /-- The transformation law under a change of open coordinations. -/
  compat : ∀ {x x' : M.left} {n n' : ℕ} (c : LocalCoordination M x n) (c' : LocalCoordination M x' n'),
    c.IsOpen → c'.IsOpen → ∀ (y : M.left) (hy : y ∈ c.U) (hy' : y ∈ c'.U) (J : Matrix (Fin n') (Fin n) ℂ),
      IsJacobianAt c c' y hy hy' J →
        ∀ i j : Fin n, H c y i j = ∑ a : Fin n', ∑ b : Fin n', J a i * H c' y a b * (starRingEnd ℂ) (J b j)
  /-- Smoothness: `H c` is a `C^∞` matrix function of the coordinates. -/
  smooth : ∀ {x : M.left} {n : ℕ} (c : LocalCoordination M x n), c.IsOpen →
    ∃ Hbar : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ,
      (∀ i j, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => Hbar z i j) (Set.range fun y : c.U => c.point y.1 y.2)) ∧
      ∀ (y : M.left) (hy : y ∈ c.U), H c y = Hbar (c.point y hy)
  /-- The Kähler condition `∂_k h_{i\bar j} = ∂_i h_{k\bar j}`, with `∂_k = ½(∂/∂x_k − i ∂/∂y_k)`. -/
  closed : ∀ {x : M.left} {n : ℕ} (c : LocalCoordination M x n), c.IsOpen →
    ∀ (Hbar : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ),
      (∀ (y : M.left) (hy : y ∈ c.U), H c y = Hbar (c.point y hy)) →
      ∀ (y : M.left) (hy : y ∈ c.U) (i j k : Fin n),
        (1 / 2 : ℂ) * (fderiv ℝ (fun z => Hbar z i j) (c.point y hy) (Pi.single k 1) -
            Complex.I * fderiv ℝ (fun z => Hbar z i j) (c.point y hy) (Pi.single k Complex.I)) =
          (1 / 2 : ℂ) * (fderiv ℝ (fun z => Hbar z k j) (c.point y hy) (Pi.single i 1) -
            Complex.I * fderiv ℝ (fun z => Hbar z k j) (c.point y hy) (Pi.single i Complex.I))

/-- `M` is a *complex Kähler manifold*: a non-singular analytic `ℂ`-space with a Kähler metric. -/
@[blueprint "def:0.S7-kaehler-manifold"
  (statement := /-- A \emph{complex K\"ahler manifold} is a non-singular analytic $\mathbf C$-space which carries a K\"ahler
    metric (\cref{def:0.S7-kaehler-metric}). Formalization note (encoding): not defined in the paper (p.~160). -/)
  (latexEnv := "definition")]
def IsKaehlerManifold (M : LRSOver ℂ) : Prop :=
  IsAnalyticSpace M ∧ IsNonsingularSpace M ∧ Nonempty (KaehlerMetric M)

end Hironaka

end
