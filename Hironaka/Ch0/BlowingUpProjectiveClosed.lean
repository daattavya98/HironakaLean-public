/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Hironaka.Ch0.BlowingUpModules
public import Architect

/-!
# Ch. 0 §2 (pp. 126–127): the first definition of "projective", closed-immersion reading

> We say that f is projective if for every quasi-compact (resp. compact) subset T of the underlying topological space
> of X, we can find a coherent sheaf J′ on X′, as above, such that J′ | f⁻¹(T) is invertible on X′ | f⁻¹(T) and that
> f̃ induces an isomorphism of X̃′ | (f∘h′)⁻¹(T) to X | h⁻¹(T). (p. 126)

`Hironaka/Ch0/BlowingUpModules.lean` formalizes this definition literally (`IsProjectiveFirst`, with the missing tilde
restored).  Read literally it is far too narrow: `f̃ : X̃′ → X̃` is required to be an isomorphism onto `X̃ = P(f_*J′)`
(Grothendieck's observation, p. 124), so that over a field only the projective spaces `P(V)` are projective, and an
elliptic curve over `ℂ` is not.  The reading that fits the paper's use of the notion is that `f̃` induces an
isomorphism *onto a closed subspace* of `X̃ | h⁻¹(T)`, i.e. a closed immersion (a very ample `J′` gives one).  This
file states that reading beside the literal one: each declaration is the twin of a declaration of
`BlowingUpModules.lean`, identical except for the condition on `f̃`.  Nothing is proved here.

## The encoding of "an isomorphism onto a closed subspace" over non-open subsets

`RestrictsToClosedImmersion g A A'` is `RestrictsToIso g A A'` with the two conditions weakened to the corresponding
closed-immersion conditions: `g` maps `A` into `A'`, the restriction `A → A'` is a closed embedding (a homeomorphism onto a
*closed* subset of `A'`, for the subspace topologies) instead of a homeomorphism onto `A'`, and `g_x : O_{Q, g x} → O_{P, x}`
is *surjective* for every `x ∈ A` instead of bijective.  The stalk of the restriction `O_P|A` at `x ∈ A` is `O_{P,x}`,
so these are the usual two conditions for a closed immersion of the restrictions (a closed embedding of spaces and a
sheaf map `O_{Q|A'} → g_*O_{P|A}` that is surjective on stalks), as for `RestrictsToIso`.  The literal reading is
the special case in which the image is all of `A'` and the stalk maps are isomorphisms.

## Misprints and encodings

The misprint `X | h⁻¹(T)` for `X̃ | h⁻¹(T)` and all the encodings of the originals (existential blowings-up, `IsCompact` for
"quasi-compact", invertibility at every point of `f⁻¹(T)`) are unchanged.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

universe u

/-- `g : P ⟶ Q` induces an isomorphism of the restriction of `P` to `A` onto a closed subspace of the restriction of `Q`
to `A'`.

Formalization note (encoding): the closed-immersion analogue of `RestrictsToIso` for subsets that need not be open:
`g` maps `A` into `A'`, the restriction `A → A'` is a closed embedding (a homeomorphism onto a closed subset of `A'`),
and `g_x : O_{Q, g x} → O_{P, x}` is surjective for every `x ∈ A`.  It differs from `RestrictsToIso` in exactly
two places: closed embedding instead of homeomorphism, and surjective instead of bijective stalk maps. -/
def RestrictsToClosedImmersion {P Q : LocallyRingedSpace.{u}} (g : P ⟶ Q) (A : Set P) (A' : Set Q) : Prop :=
  ∃ h : Set.MapsTo g.base A A',
    Topology.IsClosedEmbedding (h.restrict g.base A A') ∧ ∀ x ∈ A, Function.Surjective (g.stalkMap x).hom

/-- The morphism `f : X' → X` of algebraic `B`-schemes is projective, in the closed-immersion reading of the first
definition (p. 126).

> We say that f is projective if for every quasi-compact (resp. compact) subset T of the underlying topological space
> of X, we can find a coherent sheaf J′ on X′, as above, such that J′ | f⁻¹(T) is invertible on X′ | f⁻¹(T) and that
> f̃ induces an isomorphism of X̃′ | (f∘h′)⁻¹(T) to X | h⁻¹(T). (p. 126)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`IsProjectiveFirst`); both readings are formalized. The literal reading is far too narrow (an isomorphism onto `P(f_*J′)`).
Classification of the original: definition.  Formalization notes: identical to `IsProjectiveFirst` except that `f̃`
induces an isomorphism onto a closed subspace, encoded by `RestrictsToClosedImmersion` (closed embedding of the
restrictions to `(f∘h′)⁻¹(T)` into the restriction to `h⁻¹(T)`, and surjective stalk maps) in place of
`RestrictsToIso`. -/
@[blueprint "def:0.S2-projective-first-closed"
  (statement := /-- We say that $f$ is \emph{projective} if for every quasi-compact subset $\mathbf T$ of the underlying topological
    space of $X$, we can find a coherent sheaf $J'$ on $X'$, as above, such that $J'|f^{-1}(\mathbf T)$ is invertible on
    $X'|f^{-1}(\mathbf T)$ and that $\tilde f$ induces an isomorphism of $\tilde X'|(f\circ h')^{-1}(\mathbf T)$ to
    $X|h^{-1}(\mathbf T)$ (p.~126; as printed, the target has no tilde: a tilde is missing, and the faithful reading is
    $\tilde X|h^{-1}(\mathbf T)$). Closed-immersion reading, stated beside the literal reading: $\tilde f$
    induces an isomorphism onto a closed subspace of $\tilde X|h^{-1}(\mathbf T)$ (a closed embedding of the
    restrictions with surjective stalk maps). The literal reading is far too narrow (an isomorphism onto
    $P(f_*J')$). Definition. -/)
  (latexEnv := "definition")]
def IsProjectiveFirstClosed (B : Type u) [CommRing B] {X' X : LocallyRingedSpace.{u}}
    (p' : X' ⟶ specLRS B) (p : X ⟶ specLRS B) (hX' : LocallyRingedSpace.IsAlgebraicSchemeOver B X' p')
    (hX : LocallyRingedSpace.IsAlgebraicSchemeOver B X p) (f : X' ⟶ X) (hf : f ≫ p = p') : Prop :=
  ∀ T : Set X, IsCompact T →
    ∃ (J' : OModules X') (hJ' : (RModule.mk X' J').IsCoherent)
      (hfJ' : (RModule.mk X ((OModules.pushforward f).obj J')).IsCoherent)
      (hε : Epi ((OModules.pullbackPushforwardAdjunction f).counit.app J')),
      (∀ x ∈ f.base ⁻¹' T, (RModule.mk X' J').IsInvertibleAt x) ∧
      ∃ (N' N : (algebraicCoherentModules B).FullSubcategory)
        (Φ' : N' ⟶ algebraicCoherentModule B p' hX' J' hJ')
        (Φ : N ⟶ algebraicCoherentModule B p hX ((OModules.pushforward f).obj J') hfJ')
        (ψ : N' ⟶ N),
        IsBlowingUp ((algebraicCoherentModules B).ι ⋙ RModuleOver.forget _) Φ' ∧
        IsBlowingUp ((algebraicCoherentModules B).ι ⋙ RModuleOver.forget _) Φ ∧
        ψ ≫ Φ = Φ' ≫ algebraicCoherentModuleMap B p' p hX' hX f hf J' hJ' hfJ' hε ∧
        RestrictsToClosedImmersion ψ.hom.left.f ((Φ'.hom.left.f ≫ f).base ⁻¹' T) (Φ.hom.left.f.base ⁻¹' T)

/-- The case `T = X` of `IsProjectiveFirstClosed`: `J′` is invertible, `f̃` is a closed immersion and `h′` is an
isomorphism.

> As is easily seen, if f is a morphism of algebraic B-schemes, then we have only to consider the case in which T is
> the underlying topological space of X so that J′ is required to be invertible and that f̃ (and h′) is required to
> be an isomorphism. (p. 126)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`IsProjectiveFirstReduced`); both readings are formalized. The literal reading is far too narrow (an isomorphism onto
`P(f_*J′)`).  Classification of the original: definition.  Formalization note (encoding): as for
`IsProjectiveFirstReduced`, with "`f̃` is an isomorphism" replaced by "`f̃` is an isomorphism onto a closed subspace"
(`RestrictsToClosedImmersion` on the whole spaces); `h′` stays an isomorphism ("(and h′)" is read as for the literal
reading: the blowing-up of an invertible module is an isomorphism). -/
@[blueprint "def:0.S2-projective-first-reduced-closed"
  (statement := /-- \dots{} we have only to consider the case in which $\mathbf T$ is the underlying topological space of $X$ so that
    $J'$ is required to be invertible and that $\tilde f$ (and $h'$) is required to be an isomorphism. (p.~126.)
    Closed-immersion reading, stated beside the literal reading: $\tilde f$ is an isomorphism onto a closed subspace
    (a closed immersion) and $h'$ is an isomorphism. The literal reading is far too narrow (an isomorphism onto
    $P(f_*J')$). Definition. -/)
  (latexEnv := "definition")]
def IsProjectiveFirstReducedClosed (B : Type u) [CommRing B] {X' X : LocallyRingedSpace.{u}}
    (p' : X' ⟶ specLRS B) (p : X ⟶ specLRS B) (hX' : LocallyRingedSpace.IsAlgebraicSchemeOver B X' p')
    (hX : LocallyRingedSpace.IsAlgebraicSchemeOver B X p) (f : X' ⟶ X) (hf : f ≫ p = p') : Prop :=
  ∃ (J' : OModules X') (hJ' : (RModule.mk X' J').IsCoherent)
    (hfJ' : (RModule.mk X ((OModules.pushforward f).obj J')).IsCoherent)
    (hε : Epi ((OModules.pullbackPushforwardAdjunction f).counit.app J')),
    (RModule.mk X' J').IsInvertible ∧
    ∃ (N' N : (algebraicCoherentModules B).FullSubcategory)
      (Φ' : N' ⟶ algebraicCoherentModule B p' hX' J' hJ')
      (Φ : N ⟶ algebraicCoherentModule B p hX ((OModules.pushforward f).obj J') hfJ')
      (ψ : N' ⟶ N),
      IsBlowingUp ((algebraicCoherentModules B).ι ⋙ RModuleOver.forget _) Φ' ∧
      IsBlowingUp ((algebraicCoherentModules B).ι ⋙ RModuleOver.forget _) Φ ∧
      ψ ≫ Φ = Φ' ≫ algebraicCoherentModuleMap B p' p hX' hX f hf J' hJ' hfJ' hε ∧
      RestrictsToClosedImmersion ψ.hom.left.f Set.univ Set.univ ∧ IsIso Φ'.hom.left.f

/-- For morphisms of algebraic `B`-schemes it suffices to consider `T = X`, in the closed-immersion reading.

> As is easily seen, if f is a morphism of algebraic B-schemes, then we have only to consider the case in which T is
> the underlying topological space of X so that J′ is required to be invertible and that f̃ (and h′) is required to
> be an isomorphism. (p. 126)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`ProjectiveFirstReduction`); both readings are formalized. The literal reading is far too narrow (an isomorphism onto
`P(f_*J′)`).  Classification of the original: stated without proof ("As is easily seen", p. 126); not proved here. -/
@[blueprint "prop:0.S2-projective-first-reduction-closed"
  (statement := /-- As is easily seen, if $f$ is a morphism of algebraic $\mathbf B$-schemes, then we have only to consider the case in
    which $\mathbf T$ is the underlying topological space of $X$ so that $J'$ is required to be invertible and that
    $\tilde f$ (and $h'$) is required to be an isomorphism. (p.~126.) Closed-immersion reading, stated beside the
    literal reading: the equivalence of the closed-immersion definition of projective with its case
    $\mathbf T=X$. Not proved here: stated without argument. -/)
  (latexEnv := "proposition")]
def ProjectiveFirstReductionClosed : Prop :=
  ∀ (B : Type u) [CommRing B] (X' X : LocallyRingedSpace.{u}) (p' : X' ⟶ specLRS B)
    (p : X ⟶ specLRS B) (hX' : LocallyRingedSpace.IsAlgebraicSchemeOver B X' p') (hX : LocallyRingedSpace.IsAlgebraicSchemeOver B X p)
    (f : X' ⟶ X) (hf : f ≫ p = p'),
    IsProjectiveFirstClosed B p' p hX' hX f hf ↔ IsProjectiveFirstReducedClosed B p' p hX' hX f hf

/-- The algebraic `B`-scheme `(X, p)` is projective (closed-immersion reading of the first definition): its structural
morphism `p : X ⟶ Spec B` is projective.

> We say that an algebraic B-scheme (resp. an analytic C-space) X is projective if the structural morphism of X to
> Spec(B) (resp. to Spec(C)) is projective. (p. 126)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`IsProjectiveSchemeFirst`); both readings are formalized. The literal reading is far too narrow (an isomorphism onto
`P(f_*J′)`).  Classification of the original: definition.  Formalization note (encoding): `Spec B` is an algebraic
`B`-scheme (`B` noetherian), with the identity as structure morphism, as for `IsProjectiveSchemeFirst`. -/
@[blueprint "def:0.S2-projective-scheme-first-closed"
  (statement := /-- We say that an algebraic $\mathbf B$-scheme $X$ is \emph{projective} if the structural morphism of $X$ to
    $\operatorname{Spec}(\mathbf B)$ is projective. (p.~126.) Closed-immersion reading, stated beside the literal
    reading: projectivity of morphisms is the closed-immersion reading of the first definition. Definition. -/)
  (latexEnv := "definition")]
def IsProjectiveSchemeFirstClosed (B : Type u) [CommRing B] {X : LocallyRingedSpace.{u}}
    (p : X ⟶ specLRS B) (hX : LocallyRingedSpace.IsAlgebraicSchemeOver B X p) : Prop :=
  ∃ hB : LocallyRingedSpace.IsAlgebraicSchemeOver B (specLRS B) (𝟙 _),
    IsProjectiveFirstClosed B p (𝟙 _) hX hB p (Category.comp_id p)

/-- A projective morphism of algebraic `B`-schemes is proper in the sense of Grothendieck, in the closed-immersion
reading.

> A projective morphism of algebraic B-schemes ... f: X′ → X is proper in the sense of Grothendieck ... (pp. 126–127)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`ProjectiveFirstIsProper`); both readings are formalized. The literal reading is far too narrow (an isomorphism onto
`P(f_*J′)`).  Classification of the original: stated without proof (pp. 126–127, no argument or citation); not proved
here.  Formalization note: as for `ProjectiveFirstIsProper`, for Mathlib schemes and Mathlib's `IsProper`. -/
@[blueprint "prop:0.S2-projective-first-proper-closed"
  (statement := /-- A projective morphism of algebraic $\mathbf B$-schemes $f\colon X'\to X$ is \emph{proper} in the sense of
    Grothendieck. (pp.~126--127.) Closed-immersion reading, stated beside the literal reading: for the closed-immersion
    reading of the first definition of projective morphism. Not proved here: stated without argument or
    citation. -/)
  (latexEnv := "proposition")]
def ProjectiveFirstIsProperClosed : Prop :=
  ∀ (B : Type u) [CommRing B] (X' X : Scheme.{u}) (p' : X' ⟶ Spec (CommRingCat.of B))
    (p : X ⟶ Spec (CommRingCat.of B))
    (hX' : LocallyRingedSpace.IsAlgebraicSchemeOver B X'.toLocallyRingedSpace p'.toLRSHom)
    (hX : LocallyRingedSpace.IsAlgebraicSchemeOver B X.toLocallyRingedSpace p.toLRSHom) (f : X' ⟶ X) (hf : f ≫ p = p'),
    IsProjectiveFirstClosed B p'.toLRSHom p.toLRSHom hX' hX f.toLRSHom
      (by exact congrArg Scheme.Hom.toLRSHom hf) → IsProper f

end Hironaka

end
