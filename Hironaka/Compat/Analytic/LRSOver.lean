/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/

module

public import Hironaka.Ch0.BlowingUpModules
public import Hironaka.Compat.Analytic.Model

/-!
# Compatibility layer: `B`-local-ringed spaces over a ring, restriction, restriction of scalars

Ch. 0 §1 (p. 119) writes `ℛ/B` for the category of local-ringed spaces over `Spec(B)`: a `B`-local-ringed space is a
local-ringed space with a specific structural morphism to `Spec(B)`, and a `B`-morphism is a morphism compatible with the
structural morphisms.

> If S is a local-ringed space, we denote by ℛ/S the category of local-ringed spaces over S. We write ℛ/B for ℛ/Spec(B),
> where B is any commutative ring with unity. We say that X is an S-local-ringed (resp. B-local-ringed) space, meaning
> that a specific morphism p: X → S (resp. X → Spec(B)) is given (no matter whether or not mentioned). (p. 119)

> Let k be a subfield of K, where K denotes either C or R as above. Then, every preanalytic K-space (which is a
> K-local-ringed space) can be viewed in a canonical way as a k-local-ringed space whose structural morphism is obtained
> by composing that of the preanalytic K-space to Spec(K) and the morphism Spec(K) → Spec(k) associated with the
> inclusion homomorphism k → K. (p. 121)

## Main definitions

* `Hironaka.LRSOver B`: `B`-local-ringed spaces, `Over (specLRS B)`; the `B`-morphisms are the morphisms of `Over`.
* `Hironaka.LRSOver.restrict X U`: the restriction `X|U` of a `B`-local-ringed space to an open subset.
* `Hironaka.LRSOver.algebraMapGamma`, `algebraMapStalk`: the `B`-algebra structure of the sections and of the stalks
  (derived from the structural morphism by the adjunction `Γ ⊣ Spec`).
* `Hironaka.restrictScalars ι`: a `K`-local-ringed space viewed as a `k`-local-ringed space along `ι : k →+* K`.
* `Hironaka.analyticModel K n`, `Hironaka.analyticOpenOver n G`: `(Kⁿ, A_{Kⁿ})` and `(G, A_G)` as `K`-local-ringed spaces.

## Formalization notes (encoding)

* A structural morphism is encoded as in the project's `RModuleOver`, `IsAlgebraicSchemeOver`, `IsProjectiveFirst`: a
  morphism `X ⟶ specLRS B` in `LocallyRingedSpace.{0}`.  The `B`-algebra structure of the sections is derived, not primary.
* The subfield `k ⊆ K` is a field `k` with a ring homomorphism `ι : k →+* K` (necessarily injective); `k = K` is
  `RingHom.id`.
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory AlgebraicGeometry Topology

noncomputable section

namespace Hironaka

/-- The category `ℛ/B` of `B`-local-ringed spaces (p. 119): local-ringed spaces with a structural morphism to `Spec(B)`;
`B`-morphisms are the morphisms of `Over`.  Formalization note (encoding): a structural morphism, as for `RModuleOver`. -/
abbrev LRSOver (B : Type) [CommRing B] := Over (specLRS B)

namespace LRSOver

variable {B : Type} [CommRing B]

/-- The restriction `X|U` of a `B`-local-ringed space to an open subset `U`, with the structural morphism
`X|U → X → Spec(B)`. -/
def restrict (X : LRSOver B) (U : Opens X.left) : LRSOver B :=
  Over.mk (X.left.ofRestrict U.isOpenEmbedding ≫ X.hom)

/-- The `B`-algebra structure of the ring of global sections: the ring homomorphism `B → Γ(X, O_X)` corresponding to the
structural morphism under `Γ ⊣ Spec`. -/
def algebraMapGamma (X : LRSOver B) : CommRingCat.of B ⟶ X.left.presheaf.obj (op ⊤) :=
  ((ΓSpec.locallyRingedSpaceAdjunction.homEquiv X.left (op (CommRingCat.of B))).symm X.hom).unop

/-- The `B`-algebra structure of the stalk `O_{X,x}`: `B → Γ(X, O_X) → O_{X,x}`. -/
def algebraMapStalk (X : LRSOver B) (x : X.left) : B →+* X.left.presheaf.stalk x :=
  (X.algebraMapGamma ≫ X.left.presheaf.germ ⊤ x trivial).hom

end LRSOver

/-- A `K`-local-ringed space viewed as a `k`-local-ringed space along `ι : k →+* K`: the structural morphism is composed
with `Spec(K) → Spec(k)` (p. 121).  Formalization note (encoding): the subfield `k ⊆ K` is a field with a ring
homomorphism `ι`; `ι = RingHom.id` is the case `k = K`. -/
def restrictScalars {k K : Type} [Field k] [CommRing K] (ι : k →+* K) : LRSOver K ⥤ LRSOver k :=
  Over.map (Spec.map (CommRingCat.ofHom ι)).toLRSHom

variable {K : Type} [RCLike K]

/-- `(Kⁿ, A_{Kⁿ})` as a `K`-local-ringed space. -/
def analyticModel (K : Type) [RCLike K] (n : ℕ) : LRSOver K := Over.mk (analyticStructure K n)

/-- `(G, A_G)` as a `K`-local-ringed space: the restriction of `(Kⁿ, A_{Kⁿ})` to the open subset `G`. -/
def analyticOpenOver (n : ℕ) (G : Opens (Kn K n)) : LRSOver K :=
  (analyticModel K n).restrict G

end Hironaka

end
