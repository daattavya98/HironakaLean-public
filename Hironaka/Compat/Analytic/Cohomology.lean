/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/

module

public import Hironaka.Ch0.BlowingUpModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian

/-!
# Compatibility layer: sheaf cohomology of sheaves of modules on a locally ringed space

Theorem B of Cartan and Serre (Ch. 0 §1, p. 120–121, in the definition of a complex Stein space) concerns the cohomology
groups `H^q(X, F)` of a coherent sheaf of modules `F`.  Mathlib's `Sheaf.H` is sheaf cohomology of a sheaf of abelian
groups (Ext from the constant sheaf `ℤ`); this file applies it to the underlying abelian sheaf of an `O_X`-module, for a
locally ringed space `X` in universe `0`.

* `Hironaka.cohomology X F q`: `H^q(X, F)`.
* The instance `IsGrothendieckAbelian` for sheaves of abelian groups on a topological space (obtained from
  `Mathlib.Topology.Sheaves.Abelian`) makes `HasExt` and `HasSheafify` available.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

/-- Sheaves of abelian groups on a topological space (universe `0`) form a Grothendieck abelian category; the instance
of `Mathlib.Topology.Sheaves.Abelian` transported to `Sheaf (Opens.grothendieckTopology Y)`.  It provides `HasExt.{0}`. -/
instance isGrothendieckAbelian_sheaf (Y : TopCat.{0}) :
    IsGrothendieckAbelian.{0} (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :=
  inferInstanceAs (IsGrothendieckAbelian (TopCat.Sheaf AddCommGrpCat.{0} Y))

/-- The cohomology `H^q(X, F)` of the sheaf of `O_X`-modules `F` on the locally ringed space `X`: Mathlib's sheaf
cohomology `Sheaf.H` of the underlying sheaf of abelian groups of `F`. -/
def cohomology (X : LocallyRingedSpace.{0}) (F : OModules X) (q : ℕ) : Type :=
  Sheaf.H ((SheafOfModules.toSheaf (ringCatSheaf X)).obj F) q

end Hironaka

end
