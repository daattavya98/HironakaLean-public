/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/

module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# Compatibility layer: the model `(Kⁿ, A_{Kⁿ})` of analytic spaces

Ch. 0 §1 (p. 119) takes the sheaf `A_{Kⁿ}` of germs of regular analytic `K`-functions on `Kⁿ` (`K = ℝ` or `ℂ`) as the
structure sheaf of the model space `(Kⁿ, A_{Kⁿ})`, and `A_G` for its restriction to an open set `G`.  Mathlib has no
analytic spaces; its sheaf of smooth functions of a manifold is fixed at order `∞`.  This file builds the sheaf of
`K`-analytic functions on `Kⁿ` directly, as a local-predicate subsheaf of the sheaf of `K`-valued functions, with the
ring structure of a subring of the functions, and proves that its stalks are local rings.

> Let us denote by K either the field of complex numbers C or that of real numbers R, in which the standard topology is
> given. Let Kⁿ denote the cartesian product of n-copies of the topological space K, and A_{Kⁿ} the sheaf of germs of
> regular analytic K-functions on Kⁿ, i.e., the sheaf of convergent power series rings A_{Kⁿ,x} = K{z₁ − x₁, …, zₙ − xₙ}
> on Kⁿ, where x = (x₁, …, xₙ) is a point of Kⁿ and (z₁, …, zₙ) the system of coordinate functions on Kⁿ. Let G be a
> connected open subset of Kⁿ and A_G the restriction of A_{Kⁿ} to G. Notice that G = (G, A_G) (in particular,
> (Kⁿ, A_{Kⁿ})) has a natural structure of K-local-ringed space. (p. 119)

## Main definitions

* `Hironaka.analyticSheaf K n`: the sheaf of commutative rings of `K`-analytic functions on `Kⁿ`;
  `Hironaka.analyticEval K n x` evaluates a germ at `x`.
* `Hironaka.analyticStalk_isLocalRing`: the stalks are local rings (a germ is a unit iff its value at `x` is non-zero).
* `Hironaka.analyticSpace K n`: `(Kⁿ, A_{Kⁿ})` as a locally ringed space (universe `0`), with its structure morphism
  `analyticStructure K n` to `Spec K` (the constant functions).
* `Hironaka.analyticOpen K n G`: `(G, A_G)`, the restriction of `analyticSpace K n` to an open `G` (Mathlib's
  `LocallyRingedSpace.restrict`).
* `Hironaka.coord i`: the coordinate function `zᵢ`.

## Formalization notes (encoding)

* The stalk is encoded as the ring of germs of functions that are analytic at the point (`AnalyticAt K`), the first of
  the two descriptions in the printed sentence.  The identification with the ring `K{z₁ − x₁, …, zₙ − xₙ}` of convergent
  power series (Taylor expansion) is not constructed; Mathlib has no multivariable convergent-series ring.
* "Notice that G has a natural structure of K-local-ringed space" is stated without argument in the paper.  It is
  needed to define the object as a `LocallyRingedSpace`, so the locality of the stalks is proved here, as infrastructure.
* All spaces are in universe `0` (`K : Type`, `K = ℝ` or `ℂ` through `RCLike K`).
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory AlgebraicGeometry Topology Filter Limits

noncomputable section

open scoped Classical

namespace Hironaka

variable (K : Type) [RCLike K] (n : ℕ)

/-- The topological space `Kⁿ = Fin n → K`. -/
abbrev Kn : TopCat.{0} := TopCat.of (Fin n → K)

variable {K n}

/-- The extension by zero to `Kⁿ` of a function defined on an open subset `U`. -/
def extZero {U : Opens (Kn K n)} (f : U → K) : (Fin n → K) → K :=
  fun y => if h : y ∈ U then f ⟨y, h⟩ else 0

lemma extZero_of_mem {U : Opens (Kn K n)} (f : U → K) {y : Fin n → K} (h : y ∈ U) :
    extZero f y = f ⟨y, h⟩ := by simp [extZero, h]

variable (K n)

/-- The local predicate "analytic at every point of the open set": `f : U → K` is a section of `A_{Kⁿ}` over `U` when
its extension by zero is `K`-analytic at every point of `U`. -/
def analyticPred : TopCat.LocalPredicate (fun _ : Kn K n => K) where
  pred {U} f := ∀ x : U, AnalyticAt K (extZero f) x
  res := by
    intro U V i f hf x
    have hUV : U ≤ V := leOfHom i
    refine ((hf ⟨x.1, hUV x.2⟩).congr ?_)
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [extZero_of_mem _ hy, extZero_of_mem _ (hUV hy)]
    rfl
  locality := by
    intro V f h x
    obtain ⟨U, hxU, i, hU⟩ := h x
    have hUV : U ≤ V := leOfHom i
    refine ((hU ⟨x.1, hxU⟩).congr ?_)
    filter_upwards [U.isOpen.mem_nhds hxU] with y hy
    rw [extZero_of_mem _ hy, extZero_of_mem _ (hUV hy)]
    rfl

/-- The sections of `A_{Kⁿ}` over `U` form a subring of the functions `U → K`. -/
def analyticSubring (U : Opens (Kn K n)) : Subring (U → K) where
  carrier := {f | ∀ x : U, AnalyticAt K (extZero f) x}
  one_mem' := by
    intro x
    refine (analyticAt_const (v := (1 : K))).congr ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [extZero_of_mem _ (by exact hy)]
    rfl
  mul_mem' := by
    intro f g hf hg x
    refine ((hf x).mul (hg x)).congr ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    show extZero f y * extZero g y = _
    rw [extZero_of_mem _ (by exact hy), extZero_of_mem _ (by exact hy), extZero_of_mem _ (by exact hy)]
    rfl
  zero_mem' := by
    intro x
    refine (analyticAt_const (v := (0 : K))).congr ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    rw [extZero_of_mem _ (by exact hy)]
    rfl
  add_mem' := by
    intro f g hf hg x
    refine ((hf x).add (hg x)).congr ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    show extZero f y + extZero g y = _
    rw [extZero_of_mem _ (by exact hy), extZero_of_mem _ (by exact hy), extZero_of_mem _ (by exact hy)]
    rfl
  neg_mem' := by
    intro f hf x
    refine ((hf x).neg).congr ?_
    filter_upwards [U.isOpen.mem_nhds x.2] with y hy
    show -extZero f y = _
    rw [extZero_of_mem _ (by exact hy), extZero_of_mem _ (by exact hy)]
    rfl

/-- Restriction of analytic sections to a smaller open set. -/
def analyticRes {U V : Opens (Kn K n)} (h : U ≤ V) :
    analyticSubring K n V →+* analyticSubring K n U where
  toFun f := ⟨fun x => f.1 (Opens.inclusion h x), (analyticPred K n).res (homOfLE h) f.1 f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The presheaf of commutative rings of `K`-analytic functions on `Kⁿ`. -/
def analyticPresheaf : TopCat.Presheaf CommRingCat.{0} (Kn K n) where
  obj U := CommRingCat.of (analyticSubring K n (unop U))
  map {_ _} i := CommRingCat.ofHom (analyticRes K n (leOfHom i.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The sheaf of commutative rings `A_{Kⁿ}` of `K`-analytic functions on `Kⁿ`: its sections over `U` are the functions
`U → K` that are analytic at every point (the sheaf condition is that of the local predicate). -/
def analyticSheaf : TopCat.Sheaf CommRingCat.{0} (Kn K n) where
  obj := analyticPresheaf K n
  property := by
    rw [CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ (CategoryTheory.forget CommRingCat)]
    exact (TopCat.subsheafToTypes (analyticPred K n)).property

/-- Evaluation at `x` of the sections over an open neighbourhood `U` of `x`. -/
def analyticEvalAt (x : Kn K n) (U : OpenNhds x) :
    (analyticPresheaf K n).obj (op U.1) ⟶ CommRingCat.of K :=
  CommRingCat.ofHom
    { toFun := fun f => f.1 ⟨x, U.2⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- Evaluation at `x` on the stalk of `A_{Kⁿ}` at `x` (the value at `x` of a germ), as a morphism of commutative rings. -/
def analyticEvalHom (x : Kn K n) : (analyticSheaf K n).presheaf.stalk x ⟶ CommRingCat.of K := by
  refine colimit.desc _ ⟨_, ⟨fun U ↦ ?_, ?_⟩⟩
  · apply analyticEvalAt
  · cat_disch

set_option backward.isDefEq.respectTransparency.types false in
@[simp, reassoc, elementwise] lemma ι_analyticEvalHom (x : Kn K n) (U) :
    colimit.ι ((OpenNhds.inclusion x).op ⋙ (analyticSheaf K n).presheaf) U ≫ analyticEvalHom K n x =
    analyticEvalAt K n x (unop U) :=
  colimit.ι_desc _ _

lemma analyticEvalHom_germ (U : Opens (Kn K n)) (x : Kn K n) (hx : x ∈ U)
    (f : (analyticSheaf K n).presheaf.obj (op U)) :
    analyticEvalHom K n x ((analyticSheaf K n).presheaf.germ U x hx f) = f.1 ⟨x, hx⟩ :=
  congr_arg (fun a ↦ a f) <| ι_analyticEvalHom K n x ⟨U, hx⟩

/-- The value at `x` of a germ of `A_{Kⁿ}` at `x`, as a ring homomorphism. -/
def analyticEval (x : Kn K n) : (analyticSheaf K n).presheaf.stalk x →+* K :=
  (analyticEvalHom K n x).hom

lemma analyticEval_germ (U : Opens (Kn K n)) (x : Kn K n) (hx : x ∈ U)
    (f : (analyticSheaf K n).presheaf.obj (op U)) :
    analyticEval K n x ((analyticSheaf K n).presheaf.germ U x hx f) = f.1 ⟨x, hx⟩ :=
  analyticEvalHom_germ K n U x hx f

lemma analyticEval_surjective (x : Kn K n) : Function.Surjective (analyticEval K n x) := by
  intro c
  let s : (analyticSheaf K n).presheaf.obj (op ⊤) :=
    ⟨fun _ => c, fun y => by
      refine (analyticAt_const (v := c)).congr ?_
      filter_upwards with z
      rw [extZero_of_mem _ (by simp)]⟩
  exact ⟨(analyticSheaf K n).presheaf.germ ⊤ x trivial s, analyticEval_germ K n ⊤ x trivial s⟩

instance (x : Kn K n) : Nontrivial ((analyticSheaf K n).presheaf.stalk x) :=
  (analyticEval_surjective K n x).nontrivial

/-- A germ of `A_{Kⁿ}` at `x` whose value at `x` is non-zero is a unit: a function analytic at `x` that does not
vanish at `x` has an analytic inverse near `x`. -/
lemma analyticStalk_isUnit_of_eval_ne (x : Kn K n) (f : (analyticSheaf K n).presheaf.stalk x)
    (hf : analyticEval K n x f ≠ 0) : IsUnit f := by
  let S := (analyticSheaf K n).presheaf
  obtain ⟨U, hxU, f, rfl⟩ := S.exists_germ_eq f
  rw [analyticEval_germ] at hf
  have hcont : ContinuousAt (extZero f.1) x := (f.2 ⟨x, hxU⟩).continuousAt
  have hx0 : extZero f.1 x ≠ 0 := by rwa [extZero_of_mem _ hxU]
  have H : ∀ᶠ y in 𝓝 x, extZero f.1 y ≠ 0 := hcont.eventually_ne hx0
  obtain ⟨t, ht, ht_open, hxt⟩ := eventually_nhds_iff.mp H
  let V : Opens (Kn K n) := ⟨t ∩ U, ht_open.inter U.isOpen⟩
  have hxV : x ∈ V := ⟨hxt, hxU⟩
  have hVU : V ≤ U := fun y hy => hy.2
  let g : (analyticSheaf K n).presheaf.obj (op V) :=
    ⟨fun y => (f.1 ⟨y.1, hVU y.2⟩)⁻¹, by
      intro y
      have hy0 : extZero f.1 y.1 ≠ 0 := ht y.1 y.2.1
      have := ((f.2 ⟨y.1, hVU y.2⟩).inv hy0)
      refine this.congr ?_
      filter_upwards [V.isOpen.mem_nhds y.2] with z hz
      rw [extZero_of_mem _ (by exact hz)]
      simp [extZero, hVU hz]⟩
  refine ⟨⟨S.germ V x hxV ((analyticSheaf K n).presheaf.map (homOfLE hVU).op f),
    S.germ V x hxV g, ?_, ?_⟩, ?_⟩
  · rw [← map_mul]
    convert RingHom.map_one _
    apply Subtype.ext
    funext y
    exact mul_inv_cancel₀ (by have := ht y.1 y.2.1; rwa [extZero_of_mem _ (hVU y.2)] at this)
  · rw [← map_mul]
    convert RingHom.map_one _
    apply Subtype.ext
    funext y
    exact inv_mul_cancel₀ (by have := ht y.1 y.2.1; rwa [extZero_of_mem _ (hVU y.2)] at this)
  · exact S.germ_res_apply (homOfLE hVU) x hxV f

/-- The non-units of the stalk are the kernel of the evaluation at `x`. -/
lemma analyticStalk_nonunits (x : Kn K n) :
    nonunits ((analyticSheaf K n).presheaf.stalk x) = RingHom.ker (analyticEval K n x) := by
  ext f
  rw [mem_nonunits_iff, SetLike.mem_coe, RingHom.mem_ker]
  constructor
  · intro hf
    by_contra h
    exact hf (analyticStalk_isUnit_of_eval_ne K n x f h)
  · intro h hu
    obtain ⟨u, rfl⟩ := hu
    have := congr_arg (analyticEval K n x) u.mul_inv
    rw [map_mul, map_one, h, zero_mul] at this
    exact zero_ne_one this

/-- The stalks of `A_{Kⁿ}` are local rings: this is the tacit step by which `(Kⁿ, A_{Kⁿ})` (and `(G, A_G)`) is a
local-ringed space (p. 119, "Notice that G = (G, A_G) … has a natural structure of K-local-ringed space"). -/
instance analyticStalk_isLocalRing (x : Kn K n) :
    IsLocalRing ((analyticSheaf K n).presheaf.stalk x) := by
  apply IsLocalRing.of_nonunits_add
  rw [analyticStalk_nonunits]
  intro f g
  exact Ideal.add_mem _

/-- `(Kⁿ, A_{Kⁿ})` as a locally ringed space (universe `0`; p. 119). -/
def analyticSpace : LocallyRingedSpace.{0} where
  carrier := Kn K n
  presheaf := analyticPresheaf K n
  IsSheaf := (analyticSheaf K n).property
  isLocalRing x := analyticStalk_isLocalRing K n x

/-- The structure morphism `(Kⁿ, A_{Kⁿ}) ⟶ Spec K` of the `K`-local-ringed space `(Kⁿ, A_{Kⁿ})`, given by the ring
homomorphism of `K` to the global sections (the constant functions). -/
def analyticStructure : analyticSpace K n ⟶ (Spec (CommRingCat.of K)).toLocallyRingedSpace :=
  (ΓSpec.locallyRingedSpaceAdjunction.homEquiv (analyticSpace K n) (op (CommRingCat.of K)))
    (CommRingCat.ofHom
      { toFun := fun c => (⟨fun _ => c, fun y => by
            refine (analyticAt_const (v := c)).congr ?_
            filter_upwards with z
            rw [extZero_of_mem _ (by simp)]⟩ : (analyticSheaf K n).presheaf.obj (op ⊤))
        map_one' := rfl
        map_mul' _ _ := rfl
        map_zero' := rfl
        map_add' _ _ := rfl }).op

/-- `(G, A_G)` for an open subset `G` of `Kⁿ`: the restriction of `A_{Kⁿ}` to `G` (p. 119, "`A_G` the restriction of
`A_{Kⁿ}` to `G`"), as Mathlib's restriction of a locally ringed space to an open subset. -/
def analyticOpen (G : Opens (Kn K n)) : LocallyRingedSpace.{0} :=
  (analyticSpace K n).restrict G.isOpenEmbedding

variable {K n}

/-- The coordinate function `zᵢ` on `Kⁿ`, a global section of `A_{Kⁿ}`. -/
def coord (i : Fin n) : (analyticSpace K n).presheaf.obj (op ⊤) :=
  ⟨fun y => (y : Fin n → K) i, fun y => by
    have : AnalyticAt K (fun z : Fin n → K => z i) y :=
      (ContinuousLinearMap.proj (R := K) (φ := fun _ : Fin n => K) i).analyticAt _
    refine this.congr ?_
    filter_upwards with z
    have h := extZero_of_mem (U := (⊤ : Opens (Kn K n))) (fun y => (y : Fin n → K) i) (y := z) trivial
    exact h.symm⟩

end Hironaka

end
