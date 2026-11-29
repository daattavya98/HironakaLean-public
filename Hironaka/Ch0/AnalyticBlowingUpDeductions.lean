/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticBlowingUpClaims
public import Hironaka.Ch0.BlowingUpClosed
public import Hironaka.Compat.OModulesRestrict
public import Hironaka.Compat.RModuleRestrict
public import Hironaka.Compat.InvertibleModules

/-!
# Ch. 0 §2 (pp. 126–128): the deductions of the analytic case

The paper derives, in single sentences, several statements about the analytic categories of `Hironaka/Ch0/AnalyticMonoidal.lean`
from others.  Each is proved here along the printed argument from the statement it names, which enters as an explicit
hypothesis (a `Prop` stated in `Hironaka/Ch0/AnalyticBlowingUpClaims.lean`, `Hironaka/Ch0/BlowingUpModules.lean` or, for
p. 128, in this file); nothing else is assumed.

> What we can then prove is that P admits an analytic K-cover, say (P̂, λ), and that the sheaf of modules λ*(I) on P̂ is
> coherent and invertible. (This is an immediate consequence of the assertion of (c), and conversely the assertion of (c)
> can be deduced from this.) ... We can thus establish the existence theorem of blowing-up in the category 𝓜*(𝔄n/K).
> (p. 126)

> A projective morphism of algebraic B-schemes (resp. of analytic C-spaces) f: X′ → X is proper in the sense of Grothendieck
> (resp. in the sense that the preimage by f of every compact subset of the underlying topological space of X is compact in
> the underlying topological space of X′). In particular, a projective analytic C-space X has a compact underlying
> topological space. (p. 127)

* `analyticBlowingUpHasCoherentInvertibleCover_of_closed`: assertion (c) `⟹` the printed case of the claim of p. 126 ("an
  immediate consequence of the assertion of (c)").
* `analyticallyCoherentClosedUnderBlowingUp_of_cover`: the general form of that claim `⟹` (c) ("conversely the assertion of
  (c) can be deduced from this").
* `existenceOfBlowingUpAnalyticCoherent_of_cover`: "We can thus establish the existence theorem of blowing-up in the category
  𝓜*(𝔄n/K)".
* `projectiveSpaceFirstAnIsCompact_of_proper`, `projectiveSpaceFirstAnClosedIsCompact_of_proper`: "In particular, a
  projective analytic C-space X has a compact underlying topological space", for the two readings of "projective".
* `existenceOfBlowingUpAnalyticCoherentIdeals_of_annihilator`: "We can easily deduce the existence theorem of blowing-up in
  the category … 𝒥*(𝔄n/K) from that in … 𝓜*(𝔄n/K)" (p. 128), from the step of the preceding paragraph restated for
  `𝒥*(𝔄n/K)` (`AnnihilatorConstructionIsBlowingUpAn`, stated without proof; assumed, as in the paper).

## Steps the paper does not print (gaps filled)

The following are proved in the helper declarations of `Hironaka.AnalyticBlowingUpDeductions`; they are not claims of the paper
and not hypotheses.

* The identity of an analytic `K`-space is an analytic `K`-cover of it (`isAnalyticCover_idCover`; from (*) of p. 122:
  condition (*) is the identity's universal property, (1) flatness holds because the stalk maps are bijective, and (2) holds
  because a local `Kⁿ`-coordination of the space is one for the cover).
* An object of `𝓜*(𝔄n/K)` is `K`-analytically coherent via the identity cover (`analyticCoherentModules_le`).
* An analytic `K`-cover composed with an isomorphism over `K` is an analytic `K`-cover (`IsAnalyticCover.comp_iso`).
* An isomorphism of `ℛ`-modules has an invertible `φ`-component (`RModule.isIso_φ_of_iso`), so coherence is transported along it
  (`isCoherent_pullback_comp_iso`).
* The inverse image of an invertible module is invertible (`isInvertible_pullback`; its ingredients: `f^*(O) ≅ O`, restriction
  to opens, and the passage between "invertible near a point" and an isomorphism `O ≅ J` over the restricted space).
* `Spec ℂ` is compact (a field has one prime) and the preimage of the whole space is the whole space.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka.AnalyticBlowingUpDeductions

open Hironaka Hironaka.OModules

section Invertible

variable {X : LocallyRingedSpace.{0}}

/-- Gap filled (p. 126, "the pull-back of an invertible module is invertible"): an isomorphism `O_X ≅ N` of sheaves of modules
gives a section of `N` over the whole space with the invertibility property (the image of `1`). -/
theorem isInvertibleSection_of_iso_unit {N : OModules X} (e : unit X ≅ N) :
    IsInvertibleSection N ⊤ ((e.hom.val.app (op ⊤)).hom (1 : (ringCatSheaf X).obj.obj (op ⊤))) := by
  intro V hV
  have key : (fun a : (ringCatSheaf X).obj.obj (op V) =>
      a • ((N.val.map (homOfLE hV).op).hom ((e.hom.val.app (op ⊤)).hom (1 : (ringCatSheaf X).obj.obj (op ⊤))))) =
      (e.hom.val.app (op V)).hom := by
    funext a
    have h1 := PresheafOfModules.naturality_apply e.hom.val (homOfLE hV).op
      (1 : (ringCatSheaf X).obj.obj (op ⊤))
    have h2 := (e.hom.val.app (op V)).hom.map_smul a
      (((unit X).val.map (homOfLE hV).op).hom (1 : (ringCatSheaf X).obj.obj (op ⊤)))
    have h3 : (((unit X).val.map (homOfLE hV).op).hom (1 : (ringCatSheaf X).obj.obj (op ⊤))) =
        (1 : (ringCatSheaf X).obj.obj (op V)) := map_one ((ringCatSheaf X).obj.map (homOfLE hV).op).hom
    rw [h3] at h2 h1
    rw [← h1]
    refine (h2.symm.trans ?_)
    congr 1
    exact mul_one a
  rw [key]
  have : IsIso (e.hom.val.app (op V)) :=
    inferInstanceAs (IsIso (((PresheafOfModules.evaluation _ (op V)).mapIso
      ((SheafOfModules.forget _).mapIso e)).hom))
  exact ConcreteCategory.bijective_of_isIso (e.hom.val.app (op V))

/-- Gap filled (p. 126): the global section of `N` induced by a section `t` over the whole space (its restrictions). -/
def globalSection (N : OModules X) (t : N.val.obj (op ⊤)) : N.sections :=
  PresheafOfModules.sectionsMk (fun V => N.val.map (homOfLE (le_top : V.unop ≤ ⊤)).op t)
    (fun V W f => by
      rw [← PresheafOfModules.map_comp_apply]
      rfl)

/-- Gap filled (p. 126): a section `t` of `N` over the whole space with the invertibility property gives an isomorphism
`O_X ≅ N` (`1 ↦ t`): the maps `a ↦ a • t|_V` are the components. -/
theorem isIso_unitHomEquiv_symm_globalSection (N : OModules X) (t : N.val.obj (op ⊤))
    (ht : IsInvertibleSection N ⊤ t) : IsIso (N.unitHomEquiv.symm (globalSection N t)) := by
  set f := N.unitHomEquiv.symm (globalSection N t) with hf
  rw [← isIso_iff_of_reflects_iso f (SheafOfModules.forget _)]
  have key : ∀ V, IsIso (f.val.app V) := fun V => by
    rw [ConcreteCategory.isIso_iff_bijective]
    have h : ⇑(ConcreteCategory.hom (f.val.app V)) =
        fun a : (ringCatSheaf X).obj.obj V =>
          a • ((N.val.map (homOfLE (le_top : V.unop ≤ ⊤)).op).hom t) := by
      funext a
      rfl
    rw [h]
    exact ht _ _
  let e := PresheafOfModules.isoMk (fun V => asIso (f.val.app V)) (fun V W g => f.val.naturality g)
  exact inferInstanceAs (IsIso e.hom)

set_option backward.isDefEq.respectTransparency false in
/-- Gap filled (p. 126): the converse of `OModules.IsInvertibleSection.restrict`.  If a section `t` of the restriction
`g^*F` of `F` along an open immersion `g` over an open set `V₀` has the invertibility property, so does `t`, as a
section of `F` over the image `g(V₀)`: every open `W ⊆ g(V₀)` is the image of an open `V ⊆ V₀`, and `O_X(g V) ≅ O_Y(V)`. -/
theorem isInvertibleSection_of_restrict {Y : LocallyRingedSpace.{0}} (g : Y ⟶ X)
    [LocallyRingedSpace.IsOpenImmersion g] (F : OModules X) {V0 : Opens Y}
    {t : F.val.obj (op ((opensFunctor g).obj V0))}
    (h : IsInvertibleSection ((restrictFunctor g).obj F) V0 t) :
    IsInvertibleSection F ((opensFunctor g).obj V0) t := by
  intro W hW
  obtain ⟨V, hV, rfl⟩ : ∃ V : Opens Y, V ≤ V0 ∧ (opensFunctor g).obj V = W := by
    refine ⟨(Opens.map g.base).obj W, ?_, ?_⟩
    · intro y hy
      obtain ⟨y', hy', e⟩ := hW hy
      have := (isOpenEmbedding_base g).injective e
      exact this ▸ hy'
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        obtain ⟨y', hy', e⟩ := hW hx
        have e' : g.base y' = x := e
        exact ⟨y', by change g.base y' ∈ W; rw [e']; exact hx, e⟩
  have key : (fun a : (ringCatSheaf Y).obj.obj (op V) =>
      a • (((restrictFunctor g).obj F).val.map (homOfLE hV).op).hom t) =
      (fun b : (ringCatSheaf X).obj.obj (op ((opensFunctor g).obj V)) =>
        b • (F.val.map (homOfLE hW).op).hom t) ∘
      (fun a => (SheafedSpace.IsOpenImmersion.invApp g.toShHom V).hom a) := by
    funext a
    change (show (ringCatSheaf X).obj.obj (op ((opensFunctor g).obj V)) from
      (SheafedSpace.IsOpenImmersion.invApp g.toShHom V).hom a) •
      (F.val.map ((opensFunctor g).map (homOfLE hV)).op).hom t = _
    have e : ((opensFunctor g).map (homOfLE hV)).op = (homOfLE hW).op := Subsingleton.elim _ _
    rw [e]
    rfl
  have hb : Function.Bijective (fun a : (ringCatSheaf Y).obj.obj (op V) =>
      a • (((restrictFunctor g).obj F).val.map (homOfLE hV).op).hom t) := h V hV
  rw [key] at hb
  exact (Function.Bijective.of_comp_iff _
    (ConcreteCategory.bijective_of_isIso (SheafedSpace.IsOpenImmersion.invApp g.toShHom V))).1 hb

/-- Gap filled (p. 126): a section over an open set equal to the whole space, with the invertibility property, gives an
isomorphism `O_X ≅ N`. -/
theorem nonempty_iso_unit_of_top {N : OModules X} {U' : Opens X} (hU : U' = ⊤) {t : N.val.obj (op U')}
    (ht : IsInvertibleSection N U' t) : Nonempty (unit X ≅ N) := by
  subst hU
  have := isIso_unitHomEquiv_symm_globalSection N t ht
  exact ⟨@asIso (SheafOfModules.{0} (ringCatSheaf X)) _ (SheafOfModules.unit _) N _ this⟩

set_option backward.isDefEq.respectTransparency false in
/-- Gap filled (p. 126): a section of `J` over `U` with the invertibility property gives an isomorphism of `O` with the
restriction of `J` on the restricted space `X|U`. -/
theorem exists_iso_restrict {J : OModules X} {U : Opens X} {s : J.val.obj (op U)}
    (hs : IsInvertibleSection J U s) :
    Nonempty (unit (X.restrict U.isOpenEmbedding) ≅ (pullback (X.ofRestrict U.isOpenEmbedding)).obj J) := by
  have h1 := (IsInvertibleSection.restrict (X.ofRestrict U.isOpenEmbedding) J hs).of_iso
    ((restrictFunctorIsoPullback (X.ofRestrict U.isOpenEmbedding)).app J)
  exact nonempty_iso_unit_of_top (eq_top_iff.2 fun x _ => x.2) h1

set_option backward.isDefEq.respectTransparency false in
/-- Gap filled (p. 126): if the restriction of `F` to `U` is isomorphic to `O` on `X|U`, `F` is invertible at every
point of `U`. -/
theorem isInvertibleAt_of_iso_restrict {F : OModules X} {U : Opens X} {x : X} (hx : x ∈ U)
    (e : unit (X.restrict U.isOpenEmbedding) ≅ (pullback (X.ofRestrict U.isOpenEmbedding)).obj F) :
    (RModule.mk X F).IsInvertibleAt x := by
  have e' : unit (X.restrict U.isOpenEmbedding) ≅ (restrictFunctor (X.ofRestrict U.isOpenEmbedding)).obj F :=
    e ≪≫ ((restrictFunctorIsoPullback (X.ofRestrict U.isOpenEmbedding)).app F).symm
  have h := isInvertibleSection_of_iso_unit e'
  have h' := isInvertibleSection_of_restrict (X.ofRestrict U.isOpenEmbedding) F h
  have hm : x ∈ (opensFunctor (X.ofRestrict U.isOpenEmbedding)).obj ⊤ := ⟨⟨x, hx⟩, trivial, rfl⟩
  exact ⟨_, hm, _, h'⟩

/-- Gap filled (p. 126): the functor `Opens.map f` is final (the poset of opens has a top element), which is what makes the
canonical map `f^*(O_Y) → O_X` an isomorphism. -/
instance finalMap {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) : (Opens.map f.base).Final := by
  apply Functor.final_of_exists_of_isFiltered
  · intro V; exact ⟨⊤, ⟨homOfLE le_top⟩⟩
  · intro V U s s'; exact ⟨U, 𝟙 _, Subsingleton.elim _ _⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Gap filled (p. 126): the canonical map `f^*(O_Y) → O_X` is an isomorphism. -/
instance isIso_pullbackUnitToUnit {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) :
    IsIso (OModules.pullbackUnitToUnit f) := by
  unfold OModules.pullbackUnitToUnit
  have : @IsIso (SheafOfModules.{0} (ringCatSheaf X)) _ _ _
      (SheafOfModules.pullbackObjUnitToUnit (ringCatSheafHom f)) := inferInstance
  exact this

/-- Gap filled (p. 126): the pull-back of an invertible module is invertible.

Around `x = f(y)` take `U` and a generating section; the restriction of `J` to `X|U` is isomorphic to `O`
(`exists_iso_restrict`), so the inverse image of that restriction under `f|` is isomorphic to `f|^*(O) ≅ O` on `Y|f⁻¹(U)`
(`isIso_pullbackUnitToUnit`), and the compatibility of inverse images with composition identifies it with the restriction of
`f^*J` (`isInvertibleAt_of_iso_restrict`). -/
theorem isInvertible_pullback {X Y : LocallyRingedSpace.{0}} (f : Y ⟶ X) (J : OModules X)
    (h : (RModule.mk X J).IsInvertible) : (RModule.mk Y ((pullback f).obj J)).IsInvertible := by
  intro y
  obtain ⟨U, hxU, s, hs⟩ := h (f.base y)
  obtain ⟨e1⟩ := exists_iso_restrict (J := J) (s := s) hs
  let g := X.ofRestrict U.isOpenEmbedding
  let g' := Y.ofRestrict ((Opens.map f.base).obj U).isOpenEmbedding
  let f' := LocallyRingedSpace.restrictHom f U
  have hrel : f' ≫ g = g' ≫ f := LocallyRingedSpace.restrictHom_ofRestrict f U
  have e2 : unit (Y.restrict ((Opens.map f.base).obj U).isOpenEmbedding) ≅
      (pullback g').obj ((pullback f).obj J) :=
    (asIso (pullbackUnitToUnit f')).symm ≪≫ (pullback f').mapIso e1 ≪≫ (pullbackComp f' g).app J ≪≫
      (pullbackCongr hrel).app J ≪≫ ((pullbackComp g' f).app J).symm
  exact isInvertibleAt_of_iso_restrict (F := (pullback f).obj J) (U := (Opens.map f.base).obj U) hxU e2

/-- Gap filled (p. 126): coherence of a sheaf of modules is invariant under isomorphism. -/
theorem isCoherent_of_iso {Z : LocallyRingedSpace.{0}} {J J' : OModules Z} (e : J ≅ J')
    (h : (RModule.mk Z J).IsCoherent) : (RModule.mk Z J').IsCoherent :=
  (SheafOfModules.isFinitePresentation (ringCatSheaf Z)).prop_of_iso e h

end Invertible

section Transport

open RModule

/-- Gap filled (p. 126): the composite `(g ≫ h).φ` of a morphism and its section is invertible. -/
theorem isIso_comp_φ {A B : RModule.{0}} (g : A ⟶ B) (h : B ⟶ A) (hgh : g ≫ h = 𝟙 A) :
    IsIso ((pullbackComp g.f h.f).inv.app A.J ≫ (pullback g.f).map h.φ ≫ g.φ) := by
  have := φ_eq_of_eq hgh
  have key : (pullbackComp g.f h.f).inv.app A.J ≫ (pullback g.f).map h.φ ≫ g.φ =
      (pullbackCongr (congrArg (fun c : A ⟶ A => c.f) hgh)).hom.app A.J ≫
        (pullbackId A.X).hom.app A.J := this
  rw [key]
  infer_instance

/-- Gap filled (p. 126): the `φ`-component of a morphism with a right inverse `h` (`g ≫ h = 𝟙`) is a split epimorphism. -/
theorem isSplitEpi_φ {A B : RModule.{0}} (g : A ⟶ B) (h : B ⟶ A) (hgh : g ≫ h = 𝟙 A) :
    IsSplitEpi g.φ := by
  have := isIso_comp_φ g h hgh
  set c := (pullbackComp g.f h.f).inv.app A.J ≫ (pullback g.f).map h.φ with hc
  have e : c ≫ g.φ = (pullbackComp g.f h.f).inv.app A.J ≫ (pullback g.f).map h.φ ≫ g.φ := by
    rw [hc, Category.assoc]
  rw [← e] at this
  exact ⟨⟨⟨inv (c ≫ g.φ) ≫ c, by simp⟩⟩⟩

/-- Gap filled (p. 126): the `φ`-component of an isomorphism of `ℛ`-modules is an isomorphism.

Both `e.hom.φ` and `e.inv.φ` are split epimorphisms (`isSplitEpi_φ`), and the composite `(pullback e.hom.f).map e.inv.φ`
(up to the canonical isomorphism) is a split epimorphism and split monomorphism, hence an isomorphism. -/
theorem isIso_φ_of_iso {A B : RModule.{0}} (e : A ≅ B) : IsIso e.hom.φ := by
  have h1 := isIso_comp_φ e.hom e.inv e.hom_inv_id
  have h2 : IsSplitEpi e.inv.φ := isSplitEpi_φ e.inv e.hom e.inv_hom_id
  set c := (pullbackComp e.hom.f e.inv.f).inv.app A.J ≫ (pullback e.hom.f).map e.inv.φ with hc
  have h1' : IsIso (c ≫ e.hom.φ) := by rw [hc, Category.assoc]; exact h1
  have hmono : IsSplitMono c := ⟨⟨⟨e.hom.φ ≫ inv (c ≫ e.hom.φ), by
    rw [← Category.assoc]; exact IsIso.hom_inv_id _⟩⟩⟩
  have hepi : IsSplitEpi c := by
    have : IsSplitEpi ((pullback e.hom.f).map e.inv.φ) := inferInstance
    rw [hc]
    infer_instance
  have : Epi c := inferInstance
  have hc' : IsIso c := isIso_of_epi_of_isSplitMono c
  exact IsIso.of_isIso_comp_left c e.hom.φ

/-- Gap filled (p. 126): if `e : A ≅ B` is an isomorphism of `ℛ`-modules and `g : Z ⟶ A.X` a morphism of spaces,
the inverse image of `B.J` along `g ≫ e.hom.f` is isomorphic to that of `A.J` along `g`. -/
def pullbackCompIso {A B : RModule.{0}} (e : A ≅ B) {Z : LocallyRingedSpace.{0}} (g : Z ⟶ A.X) :
    (pullback (g ≫ e.hom.f)).obj B.J ≅ (pullback g).obj A.J :=
  haveI := isIso_φ_of_iso e
  ((pullbackComp g e.hom.f).app B.J).symm ≪≫ (pullback g).mapIso (asIso e.hom.φ)

/-- Gap filled (p. 126): coherence of the inverse image is transported along an isomorphism of `ℛ`-modules. -/
theorem isCoherent_pullback_comp_iso {A B : RModule.{0}} (e : A ≅ B) {Z : LocallyRingedSpace.{0}} (g : Z ⟶ A.X)
    (h : (RModule.mk Z ((pullback g).obj A.J)).IsCoherent) :
    (RModule.mk Z ((pullback (g ≫ e.hom.f)).obj B.J)).IsCoherent :=
  isCoherent_of_iso (pullbackCompIso e g).symm h

end Transport

section Covers

variable {K : Type} [RCLike K]

/-- Gap filled (p. 126): an analytic `K`-cover composed with an isomorphism over `K` of its target is an analytic `K`-cover.

(*) is transported by composing with the inverse isomorphism; (1) and (2) hold because the stalk maps of the isomorphism are
bijective (a composite of a flat ring map with a bijection is flat, and a germ in the image of `O_{X,λ(x̂)}` is in the image of
`O_{X′,ελ(x̂)}`). -/
theorem IsAnalyticCover.comp_iso {k : Type} [Field k] (ι : k →+* K) {X X' : LRSOver k} {Xh : LRSOver K}
    {lam : (restrictScalars ι).obj Xh ⟶ X} (h : IsAnalyticCover ι X Xh lam) (ε : X ≅ X') :
    IsAnalyticCover ι X' Xh (lam ≫ ε.hom) := by
  obtain ⟨hpre, huniv, hflat, hcoord⟩ := h
  refine ⟨hpre, ?_, ?_, ?_⟩
  · intro Xh' lam' hXh'
    obtain ⟨μ, hμ, huniq⟩ := huniv Xh' (lam' ≫ ε.inv) hXh'
    refine ⟨μ, ?_, fun μ' hμ' => huniq μ' ?_⟩
    · show (restrictScalars ι).map μ ≫ lam ≫ ε.hom = lam'
      rw [← Category.assoc, hμ, Category.assoc, ε.inv_hom_id, Category.comp_id]
    · have : (restrictScalars ι).map μ' ≫ lam ≫ ε.hom = lam' := hμ'
      rw [← this]
      simp
  · intro xh
    have hσ : Function.Bijective (ε.hom.left.stalkMap (lam.left.base xh)).hom := by
      have : IsIso ε.hom.left := (Over.forget _).map_isIso ε.hom
      exact ConcreteCategory.bijective_of_isIso _
    have h1 := RingHom.Flat.comp (RingHom.Flat.of_bijective hσ) (hflat xh)
    have e : ((lam ≫ ε.hom).left.stalkMap xh).hom =
        (lam.left.stalkMap xh).hom.comp (ε.hom.left.stalkMap (lam.left.base xh)).hom := by
      have := LocallyRingedSpace.stalkMap_comp lam.left ε.hom.left xh
      exact congrArg (fun f => f.hom) this
    show RingHom.Flat ((lam ≫ ε.hom).left.stalkMap xh).hom
    rw [e]
    exact h1
  · intro xh
    obtain ⟨n, c, hc⟩ := hcoord xh
    refine ⟨n, c, fun i => ?_⟩
    obtain ⟨y₀, hy₀⟩ := hc i
    have hσ : Function.Bijective (ε.hom.left.stalkMap (lam.left.base xh)).hom := by
      have : IsIso ε.hom.left := (Over.forget _).map_isIso ε.hom
      exact ConcreteCategory.bijective_of_isIso _
    obtain ⟨y, hy⟩ := hσ.2 y₀
    refine ⟨y, ?_⟩
    have e : ((lam ≫ ε.hom).left.stalkMap xh).hom y =
        (lam.left.stalkMap xh).hom ((ε.hom.left.stalkMap (lam.left.base xh)).hom y) := by
      have := LocallyRingedSpace.stalkMap_comp lam.left ε.hom.left xh
      exact congrArg (fun f => f.hom y) this
    rw [e, hy]
    exact hy₀

/-- Gap filled (p. 122): the canonical `K`-morphism of the `K`-local-ringed space `X`, viewed over `K` along the identity
of `K`, to `X` itself: the identity of the underlying space. -/
theorem toLRSHom_ofHom_id : (Spec.map (CommRingCat.ofHom (RingHom.id K))).toLRSHom = 𝟙 (specLRS K) := by
  rw [show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id]
  rfl

/-- Gap filled (p. 122, "a trivial observation"): the identity of a `K`-space as a `K`-morphism
`(restrictScalars id).obj X ⟶ X` (`restrictScalars (RingHom.id K)` composes the structural morphism with the identity of
`Spec K`). -/
def idCover (X : LRSOver K) : (restrictScalars (RingHom.id K)).obj X ⟶ X :=
  Over.homMk (𝟙 X.left) (by
    show 𝟙 X.left ≫ X.hom = X.hom ≫ (Spec.map (CommRingCat.ofHom (RingHom.id K))).toLRSHom
    rw [toLRSHom_ofHom_id]
    simp)

/-- Gap filled (p. 126, "that the identity is an analytic `K`-cover follows from (*) of p. 122 at once"): the identity of an
analytic `K`-space `X` is an analytic `K`-cover of `X`.

(*) is the universal property of the identity (a `K`-morphism `X̂′ → X` over `K` is the same as a `k`-morphism with
`k = K`, and `μ = λ′`); (1) holds because the stalk maps of the identity are bijective, hence flat; (2) holds because a
local `Kⁿ`-coordination of `X` at `x̂` (condition (i) of p. 120, which `X` satisfies as a preanalytic space) has germs in the image
of the bijective stalk maps. -/
theorem isAnalyticCover_idCover {X : LRSOver K} (hX : IsAnalyticSpace X) :
    IsAnalyticCover (RingHom.id K) X X (idCover X) := by
  have hbij : ∀ xh : X.left, Function.Bijective ((idCover X).left.stalkMap xh).hom := fun xh => by
    have key : ∀ f : X.left ⟶ X.left, f = 𝟙 X.left → Function.Bijective (f.stalkMap xh).hom := by
      intro f hf
      subst hf
      rw [LocallyRingedSpace.stalkMap_id]
      exact Function.bijective_id
    exact key _ rfl
  refine ⟨hX.1, ?_, fun xh => RingHom.Flat.of_bijective (hbij xh), ?_⟩
  · intro Xh' lam' _
    have hw : lam'.left ≫ X.hom = Xh'.hom := by
      have : lam'.left ≫ X.hom = Xh'.hom ≫ (Spec.map (CommRingCat.ofHom (RingHom.id K))).toLRSHom :=
        Over.w lam'
      rw [toLRSHom_ofHom_id] at this
      simpa using this
    refine ⟨Over.homMk lam'.left hw, ?_, fun μ' hμ' => ?_⟩
    · apply Over.OverMorphism.ext
      show lam'.left ≫ 𝟙 X.left = lam'.left
      exact Category.comp_id _
    · apply Over.OverMorphism.ext
      have := congrArg (fun f => f.left) hμ'
      have h2 : μ'.left ≫ 𝟙 X.left = lam'.left := this
      rw [Category.comp_id] at h2
      exact h2
  · intro xh
    obtain ⟨U, hxU, hloc⟩ := hX.1.1 xh
    obtain ⟨n, G, hG, m, f, ⟨e⟩⟩ := hloc
    let c : LocalCoordination X xh n :=
      ⟨U, hxU, e.hom ≫ localAnalyticToModel n G f, ⟨G, hG, m, f, e, rfl⟩⟩
    refine ⟨n, c, fun i => ?_⟩
    have hb2 : Function.Bijective ((X.left.ofRestrict c.U.isOpenEmbedding).stalkMap ⟨xh, c.mem⟩).hom :=
      haveI := LocallyRingedSpace.ofRestrict_stalkMap_isIso X.left c.U.isOpenEmbedding ⟨xh, c.mem⟩
      ConcreteCategory.bijective_of_isIso
        ((X.left.ofRestrict c.U.isOpenEmbedding).stalkMap ⟨xh, c.mem⟩)
    obtain ⟨y, hy⟩ := (hb2.comp (hbij xh)).2 (c.coordGerm i)
    exact ⟨y, hy⟩

/-- Gap filled (p. 126): an object of `𝓜*(𝔄n/K)` is a `K`-analytically coherent module of `𝓜(𝔄(K/K))`, via the identity cover
(`isAnalyticCover_idCover`): `X` has an analytic `K`-cover, and `(id)^*J ≅ J` is coherent (`isCoherent_of_iso`). -/
theorem analyticCoherentModules_le (M : RModuleOver (specLRS K)) (h : analyticCoherentModules K M) :
    analyticallyCoherentModules (RingHom.id K) M := by
  obtain ⟨hX, hJ⟩ := h
  refine ⟨⟨_, idCover _, isAnalyticCover_idCover hX⟩, _, idCover _, isAnalyticCover_idCover hX, ?_⟩
  exact isCoherent_of_iso ((pullbackId M.left.X).app M.left.J).symm hJ

end Covers

end Hironaka.AnalyticBlowingUpDeductions

namespace Hironaka

open AnalyticBlowingUpDeductions

/-- Assertion (c) implies the printed case of the claim of p. 126 ("an immediate consequence of the assertion of (c)").

> Let us consider the case of k = K. ... Let M = (X, J) be an (ℛ/K)-module in 𝓜*(𝔄n/K). Let (N, Φ) be a blowing-up of M
> in 𝓜(ℛ), say N = (P, I) and Φ = (f, φ). We can view P in a natural way as a K-local-ringed space. What we can then prove
> is that P admits an analytic K-cover, say (P̂, λ), and that the sheaf of modules λ*(I) on P̂ is coherent and invertible.
> (This is an immediate consequence of the assertion of (c), and conversely the assertion of (c) can be deduced from
> this.) (p. 126)

The hypotheses are assertion (c) (`AnalyticallyCoherentClosedUnderBlowingUp`, "It can be proved", stated without proof) and
the uniqueness of blowing-ups (`BlowingUpUnique`, p. 123, stated without proof); the identity cover of an analytic space
(p. 122) is proved (`isAnalyticCover_idCover`).  Steps.  (1) Gap filled: the object `M` of `𝓜*(𝔄n/K)` lies in the category of (c)
for `k = K` (`analyticCoherentModules_le`: via the identity cover).  (2) By (c) there is a blowing-up `(P′, Φ′)` of `M` in that
category with `(T(P′), T(Φ′))` a blowing-up of `T(M)` in `𝓜(ℛ)`.  (3) By the uniqueness of blowing-ups, `T(P′) ≅ N` over `M`
(`e`).  (4) Gap filled: `P′` is `K`-analytically coherent, so it has an analytic `K`-cover `(P̂, λ)` with `λ*(I′)` coherent; the
isomorphism `e` is a `K`-isomorphism of the spaces (`Over.isoMk`), so `(P̂, λ ≫ e)` is an analytic `K`-cover of `P`
(`IsAnalyticCover.comp_iso`).  (5) Gap filled: `(λ ≫ e)*(I)` is isomorphic to `λ*(I′)` (the `φ`-component of `e` is an
isomorphism, `RModule.isIso_φ_of_iso`), hence coherent (`isCoherent_pullback_comp_iso`).  (6) Gap filled: `I` is invertible
(`N` is a blowing-up in `𝓜(ℛ)`) and the pull-back of an invertible module is invertible (`isInvertible_pullback`). -/
theorem analyticBlowingUpHasCoherentInvertibleCover_of_closed (K : Type) [RCLike K]
    (hc : AnalyticallyCoherentClosedUnderBlowingUp K) (hu : BlowingUpUnique.{0, 1, 0}) :
    AnalyticBlowingUpHasCoherentInvertibleCover K := by
  intro M N Φ hΦ
  -- (1)
  have hM' : analyticallyCoherentModules (RingHom.id K) M.obj :=
    analyticCoherentModules_le M.obj M.property
  -- (2)
  obtain ⟨P', Φ', -, hΦ'⟩ := hc K (RingHom.id K) ⟨M.obj, hM'⟩
  -- (3)
  obtain ⟨e, he⟩ := hu RModule.{0} (𝟭 RModule.{0}) M.obj.left P'.obj.left N Φ'.hom.left Φ hΦ' hΦ
  -- (4)
  obtain ⟨-, Ph, lam, hlam, hcoh⟩ := P'.property
  have hw : e.hom.f ≫ Φ.f ≫ M.obj.hom = P'.obj.hom := by
    have h1 : e.hom.f ≫ Φ.f = Φ'.hom.left.f := congrArg RModule.Hom.f he
    have h2 : Φ'.hom.left.f ≫ M.obj.hom = P'.obj.hom := CostructuredArrow.w Φ'.hom
    exact (Category.assoc _ _ _).symm.trans (by rw [h1]; exact h2)
  let eK : Over.mk (Y := P'.obj.left.X) P'.obj.hom ≅ Over.mk (Y := N.X) (Φ.f ≫ M.obj.hom) :=
    Over.isoMk (RModule.base.mapIso e) hw
  refine ⟨Ph, lam ≫ eK.hom, IsAnalyticCover.comp_iso (RingHom.id K) hlam eK, ?_, ?_⟩
  · -- (5)
    exact isCoherent_pullback_comp_iso e lam.left hcoh
  · -- (6)
    exact isInvertible_pullback (lam ≫ eK.hom).left N.J hΦ.invertible

/-- The general form of the claim of p. 126 implies assertion (c) ("conversely the assertion of (c) can be deduced from this").

> (This is an immediate consequence of the assertion of (c), and conversely the assertion of (c) can be deduced from
> this.) (p. 126)

The hypotheses are the general form of the claim (`AnalyticBlowingUpHasCoherentInvertibleCoverGeneral`: any `k`, any
`K`-analytically coherent module; stated without proof) and the basic existence theorem (`BasicExistenceOfBlowingUp`, p. 123).
Printed step: for `M ∈ 𝓜(𝔄(K/k))` `K`-analytically coherent, take a blowing-up `(N, Φ)` of `M` in `𝓜(ℛ)` (the basic existence
theorem); the claim gives an analytic `K`-cover `(P̂, λ)` of `N` with `λ*(I)` coherent and invertible; so `N`, with the structure
morphism `f ≫ p`, is a `K`-analytically coherent module (it lies in `𝓜(𝔄(K/k))` by the cover and `I` is `N`-analytically
coherent by the definition of p. 125); a blowing-up in `𝓜(ℛ)` of an object of a full subcategory, which lies in it, is a
blowing-up there (`BlowingUpClosed.isClosedUnderBlowingUp_of_prop_over`; gap filled: the structure morphism `f ≫ p`, as
in `BlowingUpDeductions.overObject`). -/
theorem analyticallyCoherentClosedUnderBlowingUp_of_cover (K : Type) [RCLike K]
    (hbasic : BasicExistenceOfBlowingUp.{0})
    (hgen : AnalyticBlowingUpHasCoherentInvertibleCoverGeneral K) :
    AnalyticallyCoherentClosedUnderBlowingUp K := by
  intro k _ ι
  refine BlowingUpClosed.isClosedUnderBlowingUp_of_prop_over hbasic (analyticallyCoherentModules ι) ?_
  intro M N Φ hM hΦ
  obtain ⟨Ph, lam, hlam, hcoh, -⟩ := hgen k ι ⟨M, hM⟩ N Φ hΦ
  exact ⟨⟨Ph, lam, hlam⟩, Ph, lam, hlam, hcoh⟩

/-- The existence theorem of blowing-up in `𝓜*(𝔄n/K)` ("We can thus establish the existence theorem of blowing-up in the
category 𝓜*(𝔄n/K)").

> We can thus establish the existence theorem of blowing-up in the category 𝓜*(𝔄n/K). (p. 126)

The hypotheses are the four statements the paper gives before this sentence: the basic existence theorem
(`BasicExistenceOfBlowingUp`, p. 123/125), the claim that `P` has an analytic `K`-cover with `λ*(I)` coherent and invertible
(`AnalyticBlowingUpHasCoherentInvertibleCover`), "It is easy to see that `P̂` is in fact an analytic `K`-space"
(`AnalyticBlowingUpCoverIsAnalytic`) and "(N̂, Ψ) ... is a blowing-up of M in the category 𝓜*(𝔄n/K)"
(`AnalyticCoverIsBlowingUpInStar`); each stated without proof.  Steps: given `M` in `𝓜*(𝔄n/K)`, take a blowing-up `(N, Φ)` of
`M` in `𝓜(ℛ)` (basic existence); take the cover `(P̂, λ)` with `λ*(I)` coherent; `P̂` is analytic; then `(N̂, Ψ)` is a
blowing-up of `M` in `𝓜*(𝔄n/K)`.  Gaps filled: `M` is regarded as an object of `𝓜(ℛ)` and `N̂` is an object of `𝓜*(𝔄n/K)`
(analytic by the second claim, coherent by the first), which is built into the statement of the last claim. -/
theorem existenceOfBlowingUpAnalyticCoherent_of_cover (K : Type) [RCLike K]
    (hbasic : BasicExistenceOfBlowingUp.{0})
    (hcover : AnalyticBlowingUpHasCoherentInvertibleCover K) (hP : AnalyticBlowingUpCoverIsAnalytic K)
    (hstar : AnalyticCoverIsBlowingUpInStar K) : ExistenceOfBlowingUpAnalyticCoherent K := by
  intro M
  obtain ⟨N, Φ, hΦ⟩ := hbasic M.obj.left
  obtain ⟨Ph, lam, hlam, hcoh, -⟩ := hcover M N Φ hΦ
  have hPh := hP M N Φ hΦ Ph lam hlam
  obtain ⟨Ψ, -, hΨ⟩ := hstar M N Φ hΦ Ph lam hlam hPh hcoh
  exact ⟨_, Ψ, hΨ⟩

/-- A projective analytic `ℂ`-space has a compact underlying topological space (literal reading of "projective").

> A projective morphism of algebraic B-schemes (resp. of analytic C-spaces) f: X′ → X is proper in the sense of Grothendieck
> (resp. in the sense that the preimage by f of every compact subset of the underlying topological space of X is compact in
> the underlying topological space of X′). In particular, a projective analytic C-space X has a compact underlying
> topological space. (p. 127)

The hypothesis is "projective ⇒ proper" (`ProjectiveFirstIsProperAn`, p. 127, stated without proof).  Steps: the structure
morphism `X ⟶ Spec ℂ` is projective (by the definition of a projective space), hence proper; `Spec ℂ` is compact (a field has
one prime ideal; gap filled: `PrimeSpectrum ℂ` is a compact space); the preimage of the compact set `Spec ℂ` is the whole
space `X`, which is therefore compact (gap filled). -/
theorem projectiveSpaceFirstAnIsCompact_of_proper (hproper : ProjectiveFirstIsProperAn) :
    ProjectiveSpaceFirstAnIsCompact := by
  intro X hX ⟨hB, hproj⟩
  have h := hproper X (Over.mk (𝟙 (specLRS ℂ))) hX hB _ hproj
  have hc : IsCompact (Set.univ : Set (specLRS ℂ)) :=
    isCompact_univ_iff.2 (inferInstanceAs (CompactSpace (PrimeSpectrum ℂ)))
  exact ⟨by simpa using h Set.univ hc⟩

/-- A projective analytic `ℂ`-space has a compact underlying topological space, in the closed-immersion reading of
"projective".

> In particular, a projective analytic C-space X has a compact underlying topological space. (p. 127)

The hypothesis is "projective ⇒ proper" for the closed-immersion reading (`ProjectiveFirstIsProperAnClosed`, stated without
proof); the steps are those of `projectiveSpaceFirstAnIsCompact_of_proper`. -/
theorem projectiveSpaceFirstAnClosedIsCompact_of_proper (hproper : ProjectiveFirstIsProperAnClosed) :
    ProjectiveSpaceFirstAnClosedIsCompact := by
  intro X hX ⟨hB, hproj⟩
  have h := hproper X (Over.mk (𝟙 (specLRS ℂ))) hX hB _ hproj
  have hc : IsCompact (Set.univ : Set (specLRS ℂ)) :=
    isCompact_univ_iff.2 (inferInstanceAs (CompactSpace (PrimeSpectrum ℂ)))
  exact ⟨by simpa using h Set.univ hc⟩

/-! ### The existence of blowing-up in `𝒥*(𝔄n/K)` (p. 128) -/

/-- The construction of p. 127, carried out on a blowing-up in `𝓜*(𝔄n/K)`, gives a blowing-up in `𝒥*(𝔄n/K)`.

> We can easily deduce the existence theorem of blowing-up in the category 𝒥*(𝔄l/B) (resp. 𝒥*(𝔄n/K)) from that in
> 𝓜*(𝔄l/B) (resp. 𝓜*(𝔄n/K)). (See the preceding paragraph where we deduce the existence theorem for 𝒥(ℛ/S) from that
> for 𝓜(ℛ/S).) (p. 128)

> It can be easily seen that (N′, Φ′) with N′ = (P′, I′) is a blowing-up of M in the category 𝒥(ℛ/S). (p. 127)

Stated without proof: the parenthesis of p. 128 refers to the preceding paragraph, whose step "It can be easily seen"
(p. 127, `AnnihilatorConstructionIsBlowingUp`) is here restated for `𝒥*(𝔄n/K)`; assumed, as in the paper.  It is not an
instance of the statement of p. 127, which starts from a blowing-up in `𝓜(ℛ/S)`: a blowing-up in `𝓜*(𝔄n/K)`, such as
`(P̂, λ*I)` of p. 126, is in general not one in `𝓜(ℛ)`.  Formalization note (encoding): `(N, Φ)` is a blowing-up of the
coherent ideal `M = (X, J)`, viewed as an object of `𝓜*(𝔄n/K)`, in `𝓜*(𝔄n/K)`; `(N′, Φ′)` is the construction of p. 127
(`AnnihilatorConstruction`); "a blowing-up of `M` in the category `𝒥*(𝔄n/K)`" includes that `N′` lies in `𝒥*(𝔄n/K)`.

Truth (checked by hand).  Write `N = (P, Ĩ)`, `Φ = (f, φ)`, `f = (f, θ)`.
* `N′` is in `𝒥*(𝔄n/K)`.  `O_P` is coherent (Oka for `ℂ`, Cartan for `ℝ`), so `θ(J)O_P` and each annihilator of `θ(J)ⁿ`
  are coherent; near each point the increasing chain of annihilators is stationary (noetherian stalks, and two coherent
  ideals with the same stalk at a point agree near it), so the union `H` is a coherent sheaf of ideals, and `P′` (the
  support of `O_P/H` with the restriction of `O_P/H`) is the analytic subspace of `P` defined by `H`, an analytic
  `K`-space.  Near a point of `P′`, `Ĩ` has one generator `e`, `φ(j ⊗ 1) = a_j e`, and some `a_{j₀}` is a unit (`φ` is
  onto); `θ(j′)a_j = θ(j)a_{j′}` (from `j′j = jj′` in `J`) gives `θ(J)O_P = θ(j₀)O_P`, and `θ(j₀)` is a non-zero-divisor
  modulo `H` (if `sθ(j₀)` kills `θ(J)ⁿ`, then `s` kills `θ(J)ⁿ⁺¹`).  So `I′` is invertible, hence coherent.
* The universal property.  Let `(Q, K_Q)` be in `𝒥*(𝔄n/K)` with `K_Q` invertible and `Φ″ : (Q, K_Q) → M`.  It is a
  morphism of `𝓜*(𝔄n/K)`, so it factors uniquely through `Φ` by some `χ`.  Locally `K_Q` is generated by a
  non-zero-divisor `u` of `χ♯(θ(J))O_Q`, so `χ♯(H)` is killed by a power of `u` and is zero; `χ` factors uniquely
  through the closed subspace `P′`, and the factorization is a morphism of ideals over `K`.  Uniqueness: a morphism of
  ideals into `N′`, followed by `P′ → P` and the isomorphism of `I′` with the restriction of `Ĩ` (the relation above),
  is a factorization through `Φ` in `𝓜*(𝔄n/K)`, and `P′ → P` is a monomorphism. -/
@[blueprint "prop:0.S2-annihilator-construction-blowing-up-analytic"
  (statement := /-- Let $M=(X,J)$ be in $\mathcal J^*(\mathcal{A}n/\mathbf K)$, let $(N,\Phi)$ be a blowing-up of $M$ in
    the category $\mathcal M^*(\mathcal{A}n/\mathbf K)$, and let $(N',\Phi')$ with $N'=(P',I')$ be the pair constructed
    from the annihilators of $\theta(J)^n$ (p.~127). Then $(N',\Phi')$ is a blowing-up of $M$ in the category
    $\mathcal J^*(\mathcal{A}n/\mathbf K)$. (p.~128: ``See the preceding paragraph where we deduce the existence theorem
    for $\mathcal J(\mathcal R/S)$ from that for $\mathcal M(\mathcal R/S)$''; p.~127: ``It can be easily seen that
    $(N',\Phi')$ with $N'=(P',I')$ is a blowing-up of $M$ in the category $\mathcal J(\mathcal R/S)$''.) Stated without
    proof, by reference to p.~127; assumed, as in the paper. Formalization note: the statement of p.~127
    (\cref{prop:0.S2-annihilator-construction-blowing-up}) starts from a blowing-up in $\mathcal M(\mathcal R/S)$ and does
    not apply here; this is its restatement for $\mathcal J^*(\mathcal{A}n/\mathbf K)$, membership of $N'$ included. -/)
  (latexEnv := "proposition")]
def AnnihilatorConstructionIsBlowingUpAn (K : Type) [RCLike K] : Prop :=
  ∀ (I : (analyticCoherentIdeals K).FullSubcategory) (N : (analyticCoherentModules K).FullSubcategory)
    (Φ : N ⟶ (⟨I.obj.asModuleOver, I.property⟩ : (analyticCoherentModules K).FullSubcategory)),
    IsBlowingUp ((analyticCoherentModules K).ι ⋙ RModuleOver.forget _) Φ →
      ∃ hP : analyticCoherentIdeals K (AnnihilatorConstruction.object I.obj N.obj Φ.hom),
        IsBlowingUp ((analyticCoherentIdeals K).ι ⋙ RIdealOver.toRModule _)
          (ObjectProperty.homMk (X := ⟨_, hP⟩) (Y := I) (AnnihilatorConstruction.hom I.obj N.obj Φ.hom))

/-- The existence theorem of blowing-up in `𝒥*(𝔄n/K)`, deduced from that in `𝓜*(𝔄n/K)` by the construction of p. 127.

> We can easily deduce the existence theorem of blowing-up in the category 𝒥*(𝔄l/B) (resp. 𝒥*(𝔄n/K)) from that in
> 𝓜*(𝔄l/B) (resp. 𝓜*(𝔄n/K)). (See the preceding paragraph where we deduce the existence theorem for 𝒥(ℛ/S) from that
> for 𝓜(ℛ/S).) (p. 128)

Argued in the paper; proved here along the printed argument, as the algebraic case
(`idealExistenceFromModules_of_annihilator`, p. 127).  The hypotheses are the existence theorem in `𝓜*(𝔄n/K)`
(`ExistenceOfBlowingUpAnalyticCoherent`) and the step of the preceding paragraph, restated for `𝒥*(𝔄n/K)`
(`AnnihilatorConstructionIsBlowingUpAn`, stated without proof; assumed, as in the paper).  Printed steps: (1) a coherent
ideal `M` is an object of `𝓜*(𝔄n/K)`; (2) it has a blowing-up `(N, Φ)` there; (3) the construction of the preceding
paragraph gives `(N′, Φ′)`, a blowing-up of `M` in `𝒥*(𝔄n/K)`. -/
theorem existenceOfBlowingUpAnalyticCoherentIdeals_of_annihilator (K : Type) [RCLike K]
    (hex : ExistenceOfBlowingUpAnalyticCoherent K) (hann : AnnihilatorConstructionIsBlowingUpAn K) :
    ExistenceOfBlowingUpAnalyticCoherentIdeals K := by
  intro I
  -- (1) `I` is an object of `𝓜*(𝔄n/K)`.
  let M : (analyticCoherentModules K).FullSubcategory := ⟨I.obj.asModuleOver, I.property⟩
  -- (2) a blowing-up `(N, Φ)` of `M` in `𝓜*(𝔄n/K)`.
  obtain ⟨N, Φ, hΦ⟩ := hex M
  -- (3) the construction of the preceding paragraph (p. 127) gives a blowing-up of `I` in `𝒥*(𝔄n/K)`.
  obtain ⟨hP, h⟩ := hann I N Φ hΦ
  exact ⟨_, _, h⟩

end Hironaka

end
