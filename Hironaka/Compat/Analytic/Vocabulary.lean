/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/

module

public import Hironaka.Compat.Analytic.Subspace
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Compatibility layer: vocabulary on locally ringed spaces shared by the analytic statements

The paper defines "simple", "multiple", "non-singular" points for preanalytic spaces and says the definitions "make sense for
arbitrary local-ringed spaces and they will be so meant throughout this paper" (p. 121).  Dimension (p. 163) is the supremum
of the Krull dimensions of the local rings.  This file gives these notions for an arbitrary locally ringed space, together
with analytic subsets, analytic irreducibility and irreducible components, and properness by compact preimages.

> A point x of a preanalytic K-space X = (X, O_X) will be said to be simple (resp. multiple) if the local ring O_{X,x} of
> x is regular (resp. not regular). Accordingly, X is said to be non-singular if it has no multiple points. This
> definition of the terms 'simple', 'multiple' 'non-singular' etc., makes sense for arbitrary local-ringed spaces and
> they will be so meant throughout this paper. (p. 121)

## Main definitions

* `LocallyRingedSpace.IsSimpleAt`, `multiplePoints`, `IsNonsingular`, `IsReduced` (all stalks reduced), `dimAt`, `dim`.
* `Hironaka.IsAnalyticSubset A`: `A` is the zero set of a coherent sheaf of ideals.
* `Hironaka.IsAnalyticallyIrreducible A`, `Hironaka.analyticIrreducibleComponents A`, `Hironaka.IsAnalyticallyIrreducibleSpace X`.
* `Hironaka.IsProperAn f`: the preimage of every compact set is compact.

## Formalization notes (encoding)

* The underlying space of an analytic space is Hausdorff.  Mathlib's `IrreducibleSpace` (only points are irreducible in a
  Hausdorff space) and the topological Krull dimension (it is `0`) are therefore not used.  Irreducibility is
  *analytic* irreducibility: a non-empty set `A` is analytically irreducible if whenever `A ⊆ B ∪ C` with `B`, `C`
  analytic subsets, then `A ⊆ B` or `A ⊆ C`.  For an analytic subset `A` this says that `A` is not the union of two proper
  analytic subsets (the intersection of analytic subsets with `A` being analytic: Cartan–Oka, a cited fact).
* Dimension is the supremum over the points of the Krull dimensions of the stalks, as `Scheme.dimAt` and `Scheme.dim` of
  `Hironaka/Statements.lean`; the supremum over the empty space is `⊥`.
* `IsSimpleAt` is Mathlib's `IsRegularLocalRing` of the stalk (a noetherian local ring), as the project's
  `Scheme.IsSimpleAt`, of which it is the generalization.
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory AlgebraicGeometry Topology

noncomputable section

namespace AlgebraicGeometry.LocallyRingedSpace

variable (X : LocallyRingedSpace.{0})

/-- `x` is a simple point of `X`: the local ring `O_{X,x}` is regular (p. 121; for any locally ringed space). -/
def IsSimpleAt (x : X) : Prop := IsRegularLocalRing (X.presheaf.stalk x)

/-- The set of multiple points of `X`: the points whose local ring is not regular (p. 121). -/
def multiplePoints : Set X := {x | ¬ X.IsSimpleAt x}

/-- `X` is non-singular: it has no multiple points (p. 121). -/
def IsNonsingular : Prop := ∀ x : X, X.IsSimpleAt x

/-- `X` is reduced: all its stalks are reduced rings. -/
def IsReduced : Prop := ∀ x : X, _root_.IsReduced (X.presheaf.stalk x)

/-- The dimension of `X` at `x`: the Krull dimension of the local ring `O_{X,x}` (as `Scheme.dimAt`, p. 163).  Never the
topological Krull dimension (an analytic space is Hausdorff). -/
def dimAt (x : X) : WithBot ℕ∞ := ringKrullDim (X.presheaf.stalk x)

/-- The dimension of `X`: the supremum of the dimensions at its points (as `Scheme.dim`, p. 163; `⊥` for the empty
space). -/
def dim : WithBot ℕ∞ := ⨆ x : X, X.dimAt x

end AlgebraicGeometry.LocallyRingedSpace

namespace Hironaka

variable {X : LocallyRingedSpace.{0}}

/-- An analytic subset of `X`: the zero set of a coherent sheaf of ideals. (Zero sets of sheaves of ideals that are not coherent are not called analytic.) -/
def IsAnalyticSubset (A : Set X) : Prop :=
  ∃ I : IdealSheaf X, I.IsCoherent ∧ I.zeroSet = A

/-- Analytic irreducibility of a set: non-empty, and contained in a union of two analytic subsets only if contained in
one of them.  For an analytic subset this is "not the union of two proper analytic subsets".  Formalization note
(encoding): Mathlib's `IsIrreducible` is not used (in a Hausdorff space only points are irreducible). -/
def IsAnalyticallyIrreducible (A : Set X) : Prop :=
  A.Nonempty ∧ ∀ B C : Set X, IsAnalyticSubset B → IsAnalyticSubset C → A ⊆ B ∪ C → A ⊆ B ∨ A ⊆ C

/-- The space `X` is analytically irreducible: non-empty and not the union of two analytic subsets each different from
`X`. -/
def IsAnalyticallyIrreducibleSpace (X : LocallyRingedSpace.{0}) : Prop :=
  IsAnalyticallyIrreducible (Set.univ : Set X)

/-- The irreducible components of an analytic subset `A`: the maximal analytically irreducible analytic subsets
contained in `A`. -/
def analyticIrreducibleComponents (A : Set X) : Set (Set X) :=
  {Z | Maximal (fun Z : Set X => IsAnalyticSubset Z ∧ Z ⊆ A ∧ IsAnalyticallyIrreducible Z) Z}

/-- The support (zero set) of a sheaf of ideals is analytically irreducible. -/
def IdealSheaf.IsAnalyticallyIrreducible (I : IdealSheaf X) : Prop :=
  Hironaka.IsAnalyticallyIrreducible I.zeroSet

/-- The support of an `ℛ`-ideal is analytically irreducible (the analytic subsets being those of its underlying space). -/
def RIdeal.IsAnalyticallyIrreducible (I : RIdeal.{0}) : Prop :=
  Hironaka.IsAnalyticallyIrreducible I.zeroSet

/-- A morphism of locally ringed spaces is proper in the sense of analytic spaces: the preimage of every compact set is
compact (the reading of "proper" for analytic spaces; the algebraic notion is Mathlib's `IsProper`). -/
def IsProperAn {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) : Prop :=
  ∀ T : Set Y, IsCompact T → IsCompact (f.base ⁻¹' T)

end Hironaka

end
