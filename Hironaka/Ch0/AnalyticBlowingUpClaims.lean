/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticMonoidal

/-!
# Ch. 0 §2 (pp. 125–130): the analytic claims

The claims the paper makes about the analytic categories of `Hironaka/Ch0/AnalyticMonoidal.lean`, each a `def … : Prop` with
its classification in its docstring (the conventions of the algebraic statements).  Nothing is proved here.

* Assertion (c) (p. 126) and the claim "What we can then prove ..." in its printed form (`k = K`, `X` analytic) and in the
  general form to which (c) is equivalent (`AnalyticBlowingUpHasCoherentInvertibleCoverGeneral`; deviation: the printed
  parenthetical "conversely the assertion of (c) can be deduced from this" does not follow from the printed case, whose scope is
  `k = K`, `X` analytic, `J` coherent); "It is easy to see" that `P̂` is analytic and that `(N̂, Ψ)` is a blowing-up in
  `𝓜*(𝔄n/K)`; the existence theorem in `𝓜*(𝔄n/K)` (argued in the paper; only the statement is given) and in `𝒥*(𝔄n/K)` (statement
  only).
* Grauert's direct image theorem (footnote 14′, cited), "projective ⇒ proper", "a projective analytic `ℂ`-space is compact" and
  Chow's theorem (footnote 14″, cited), each for the literal reading of "projective" and, beside it, for the closed-immersion
  reading (`…Closed`): both readings are formalized.
* The analytic claims of p. 129: the inverse image of a coherent ideal is coherent, the local-ringed subspace defined by a coherent
  ideal is analytic, and the existence of the strict transform (pp. 129–130).
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka

section Claims

variable (K : Type) [RCLike K]

/-- A `k`-local-ringed space `P` with a sheaf of modules `I` admits an analytic `K`-cover `(P̂, λ)` such that `λ*(I)` is
coherent and invertible (the conclusion of p. 126, "What we can then prove ...").

Formalization note (encoding): "admits an analytic `K`-cover, say `(P̂, λ)`, and ... `λ*(I)` is coherent and
invertible" is read existentially (by the uniqueness of the cover, p. 122, equivalent to every cover); "invertible" is
`RModule.IsInvertible`. -/
def HasCoherentInvertibleCover {k : Type} [Field k] (ι : k →+* K) (P : LRSOver k) (I : OModules P.left) : Prop :=
  ∃ (Ph : LRSOver K) (lam : (restrictScalars ι).obj Ph ⟶ P), IsAnalyticCover ι P Ph lam ∧
    (RModule.mk Ph.left ((OModules.pullback lam.left).obj I)).IsCoherent ∧
    (RModule.mk Ph.left ((OModules.pullback lam.left).obj I)).IsInvertible

/-- Assertion (c): the `K`-analytically coherent modules are closed under blowing-up in `𝓜(ℛ)`.

> It can be proved that the following category (with an obvious functor to 𝓜(ℛ)) is closed under blowing-up in 𝓜(ℛ):
> (c) The full subcategory of 𝓜(𝔄(K/k)) of those which are K-analytically coherent. (p. 126)

Stated without proof (p. 126, "It can be proved"; no argument or citation); not proved here.  The deduction of (c) from the
general form of the next claim, which the paper states ("conversely the assertion of (c) can be deduced from this"), is proved
as `analyticallyCoherentClosedUnderBlowingUp_of_cover` (`Hironaka/Ch0/AnalyticBlowingUpDeductions.lean`).  Formalization note
(encoding): for every subfield `k` of `K` (a field `k` with `ι : k →+* K`), the functor is the obvious one, the inclusion
followed by `RModuleOver.forget`. -/
@[blueprint "prop:0.S2-closed-analytic-coherent"
  (statement := /-- It can be proved that the following category (with an obvious functor to $\mathcal M(\mathcal R)$) is closed
    under blowing-up in $\mathcal M(\mathcal R)$: (c) The full subcategory of $\mathcal M(\mathcal A(\mathbf K/\mathbf k))$ of
    those which are $\mathbf K$-analytically coherent. (p.~126.) Not proved here: stated without proof; its deduction from
    the general form of the next claim (``conversely the assertion of (c) can be deduced from this'') is proved. -/)
  (proof := /-- Let $\mathbf k\subseteq\mathbf K$ and let $M$ in $\mathcal M(\mathcal A(\mathbf K/\mathbf k))$ be
    $\mathbf K$-analytically coherent. By the basic existence theorem (\cref{thm:0.S2-basic-existence}) $M$ has a blowing-up
    $(N,\Phi)$ in $\mathcal M(\mathcal R)$, $N=(P,I)$. By the general form of the claim of p.~126
    (\cref{prop:0.S2-analytic-blowing-up-cover-general}, stated without proof, assumed) $P$ has an analytic $\mathbf K$-cover
    $(\hat P,\lambda)$ with $\lambda^*(I)$ coherent and invertible; so $N$, with the structure morphism $f\circ p$
    (\textbf{gap filled}), is a $\mathbf K$-analytically coherent module of $\mathcal M(\mathcal A(\mathbf K/\mathbf k))$.
    A blowing-up in $\mathcal M(\mathcal R)$ of an object of a full subcategory that lies in it is a blowing-up there.
    (Lean: \texttt{analyticallyCoherentClosedUnderBlowingUp\_of\_cover}.) -/)
  (proofUses := ["thm:0.S2-basic-existence", "prop:0.S2-analytic-blowing-up-cover-general",
    "def:0.S2-analytically-coherent-modules"])
  (latexEnv := "proposition")]
def AnalyticallyCoherentClosedUnderBlowingUp : Prop :=
  ∀ (k : Type) [Field k] (ι : k →+* K),
    IsClosedUnderBlowingUp ((analyticallyCoherentModules ι).ι ⋙ RModuleOver.forget (specLRS k))

/-- The blowing-up in `𝓜(ℛ)` of a `K`-analytically coherent module has a cover with coherent invertible `λ*(I)`: the
general form of the claim of p. 126, equivalent to (c) by the paper's parenthetical remark.

> What we can then prove is that P admits an analytic K-cover, say (P̂, λ), and that the sheaf of modules λ*(I) on P̂ is
> coherent and invertible. (This is an immediate consequence of the assertion of (c), and conversely the assertion of (c)
> can be deduced from this.) (p. 126)

Stated without proof (p. 126, "What we can then prove"); not proved here.  Deviation (scope gap): the paper prints the claim
for `k = K`, `X` an analytic `K`-space and `J` coherent (`AnalyticBlowingUpHasCoherentInvertibleCover`), but its
parenthetical says that (c), which concerns every `k` and every `X ∈ 𝔄(K/k)`, can be deduced from it.  That deduction is
not available from the printed case; the form needed is this one (any `k`, any `K`-analytically coherent `M`), and (c)
unfolds to it.  The deduction of (c) from this statement ("can be deduced") is proved as
`analyticallyCoherentClosedUnderBlowingUp_of_cover` (`Hironaka/Ch0/AnalyticBlowingUpDeductions.lean`). -/
@[blueprint "prop:0.S2-analytic-blowing-up-cover-general"
  (statement := /-- Let $M=(X,J)$ be a $\mathbf K$-analytically coherent $(\mathcal R/\mathbf k)$-module and $(N,\Phi)$ a blowing-up of
    $M$ in $\mathcal M(\mathcal R)$, $N=(P,I)$. What we can then prove is that $P$ admits an analytic $\mathbf K$-cover,
    say $(\hat P,\lambda)$, and that the sheaf of modules $\lambda^*(I)$ on $\hat P$ is coherent and invertible.
    (p.~126.) Formalization note: the general form (every $\mathbf k$, every $M$ in $\mathcal M(\mathcal A(\mathbf K/\mathbf k))$
    which is $\mathbf K$-analytically coherent), to which (c) is equivalent; the printed case is $\mathbf k=\mathbf K$,
    $X$ analytic, $J$ coherent. Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def AnalyticBlowingUpHasCoherentInvertibleCoverGeneral : Prop :=
  ∀ (k : Type) [Field k] (ι : k →+* K) (M : (analyticallyCoherentModules ι).FullSubcategory)
    (N : RModule.{0}) (Φ : N ⟶ (RModuleOver.forget (specLRS k)).obj M.obj),
    IsBlowingUp (𝟭 RModule.{0}) Φ →
      HasCoherentInvertibleCover K ι (Over.mk (Y := N.X) (Φ.f ≫ M.obj.hom)) N.J

/-- The blowing-up in `𝓜(ℛ)` of a coherent module on an analytic `K`-space has a cover with coherent invertible `λ*(I)`.

> Let us consider the case of k = K. ... Let M = (X, J) be an (ℛ/K)-module in 𝓜*(𝔄n/K). Let (N, Φ) be a blowing-up of M
> in 𝓜(ℛ), say N = (P, I) and Φ = (f, φ). We can view P in a natural way as a K-local-ringed space. What we can then prove
> is that P admits an analytic K-cover, say (P̂, λ), and that the sheaf of modules λ*(I) on P̂ is coherent and invertible.
> (This is an immediate consequence of the assertion of (c), and conversely the assertion of (c) can be deduced from
> this.) (p. 126)

Argued in the paper ("an immediate consequence of the assertion of (c)", p. 126, the claim names its input (c)); proved here
along the printed argument, from (c) and the uniqueness of blowing-ups, as
`analyticBlowingUpHasCoherentInvertibleCover_of_closed` (`Hironaka/Ch0/AnalyticBlowingUpDeductions.lean`).  Formalization
note (encoding): the structural morphism of `P` is `f ≫ p` (the natural `K`-local-ringed structure); the cover is read
existentially. -/
@[blueprint "prop:0.S2-analytic-blowing-up-cover"
  (statement := /-- Let us consider the case of $\mathbf k=\mathbf K$. Let $M=(X,J)$ be an $(\mathcal R/\mathbf K)$-module in
    $\mathcal M^*(\mathcal{A}n/\mathbf K)$. Let $(N,\Phi)$ be a blowing-up of $M$ in $\mathcal M(\mathcal R)$, say $N=(P,I)$
    and $\Phi=(f,\varphi)$. We can view $P$ in a natural way as a $\mathbf K$-local-ringed space. What we can then prove is
    that $P$ admits an analytic $\mathbf K$-cover, say $(\hat P,\lambda)$, and that the sheaf of modules $\lambda^*(I)$ on
    $\hat P$ is coherent and invertible. (This is an immediate consequence of the assertion of (c), and conversely the
    assertion of (c) can be deduced from this.) (p.~126.) Argued in the paper (``an immediate consequence of the assertion of
    (c)''; the claim names its input); proved here along the printed argument. -/)
  (proof := /-- Let $M=(X,J)$ in $\mathcal M^*(\mathcal{A}n/\mathbf K)$ and $(N,\Phi)$ a blowing-up of $M$ in
    $\mathcal M(\mathcal R)$. \textbf{Gap filled}: $M$ is $\mathbf K$-analytically coherent via the identity cover of the
    analytic space $X$ (the identity is an analytic $\mathbf K$-cover by (*) of p.~122). By (c)
    (\cref{prop:0.S2-closed-analytic-coherent}) $M$ has a blowing-up $(P',\Phi')$ in the category of (c) such that
    $(T(P'),T(\Phi'))$ is a blowing-up of $M$ in $\mathcal M(\mathcal R)$; by the uniqueness of blowing-ups
    (\cref{prop:0.S2-blowing-up-unique}) $T(P')\cong N$ over $M$. As $P'$ is $\mathbf K$-analytically coherent it has an
    analytic $\mathbf K$-cover $(\hat P,\lambda)$ with $\lambda^*$ of its sheaf coherent; \textbf{gaps filled}: composing
    with the isomorphism gives an analytic $\mathbf K$-cover of $P$, coherence and invertibility are transported along the
    isomorphism, and the pull-back of the invertible module $I$ is invertible. (Lean:
    \texttt{analyticBlowingUpHasCoherentInvertibleCover\_of\_closed}.) -/)
  (proofUses := ["prop:0.S2-closed-analytic-coherent", "prop:0.S2-blowing-up-unique"])
  (latexEnv := "proposition")]
def AnalyticBlowingUpHasCoherentInvertibleCover : Prop :=
  ∀ (M : (analyticCoherentModules K).FullSubcategory) (N : RModule.{0}) (Φ : N ⟶ M.obj.left),
    IsBlowingUp (𝟭 RModule.{0}) Φ →
      HasCoherentInvertibleCover K (RingHom.id K) (Over.mk (Y := N.X) (Φ.f ≫ M.obj.hom)) N.J

/-- "`P̂` is in fact an analytic `K`-space".

> It is easy to see that P̂ is in fact an analytic K-space, ... (p. 126)

Stated without proof (p. 126, "It is easy to see"); not proved here.  Formalization note: in the situation of p. 126, any
analytic `K`-cover `(P̂, λ)` of `P` has `P̂` an analytic `K`-space (a preanalytic `K`-space by definition of a cover; the
new condition is Hausdorff). -/
@[blueprint "prop:0.S2-analytic-cover-is-analytic"
  (statement := /-- It is easy to see that $\hat P$ is in fact an \emph{analytic} $\mathbf K$-space. (p.~126.) Formalization note:
    for an analytic $\mathbf K$-cover $(\hat P,\lambda)$ of the space $P$ of a blowing-up $(N,\Phi)$ in
    $\mathcal M(\mathcal R)$ of an object of $\mathcal M^*(\mathcal{A}n/\mathbf K)$. Not proved here: stated without
    proof. -/)
  (latexEnv := "proposition")]
def AnalyticBlowingUpCoverIsAnalytic : Prop :=
  ∀ (M : (analyticCoherentModules K).FullSubcategory) (N : RModule.{0}) (Φ : N ⟶ M.obj.left),
    IsBlowingUp (𝟭 RModule.{0}) Φ →
      ∀ (Ph : LRSOver K) (lam : (restrictScalars (RingHom.id K)).obj Ph ⟶ Over.mk (Y := N.X) (Φ.f ≫ M.obj.hom)),
        IsAnalyticCover (RingHom.id K) (Over.mk (Y := N.X) (Φ.f ≫ M.obj.hom)) Ph lam → IsAnalyticSpace Ph

/-- `(N̂, Ψ)` is a blowing-up of `M` in `𝓜*(𝔄n/K)`.

> ... and that if ψ denotes the canonical λ-homomorphism of I to λ*(I), then (N̂, Ψ) with N̂ = (P̂, λ*(I)) and with
> Ψ = (f∘λ, ψ∘φ) is a blowing-up of M in the category 𝓜*(𝔄n/K). (p. 126)

Stated without proof (p. 126, "It is easy to see"); not proved here.  Formalization note (encoding): `Ψ = (f∘λ, ψ∘φ)` is
the composite in `𝓜(ℛ)` of `(λ, id) : (P̂, λ*(I)) ⟶ (P, I)` (the `λ`-epimorphism `λ*(I) → λ*(I)` is the identity) and `Φ`,
so `Ψ` is required to be a morphism of `𝓜*(𝔄n/K)` whose underlying morphism of `ℛ`-modules is that composite.  For `N̂` to be an
object the statement assumes that `P̂` is analytic (the previous claim, `AnalyticBlowingUpCoverIsAnalytic`) and `λ*(I)` is
coherent (`AnalyticBlowingUpHasCoherentInvertibleCover`). -/
@[blueprint "prop:0.S2-analytic-cover-blowing-up"
  (statement := /-- Let $(\hat P,\lambda)$ be an analytic $\mathbf K$-cover of the space $P$ of a blowing-up $(N,\Phi)$,
    $N=(P,I)$, in $\mathcal M(\mathcal R)$ of an object $M$ of $\mathcal M^*(\mathcal{A}n/\mathbf K)$, with $\hat P$ analytic
    and $\lambda^*(I)$ coherent. If $\psi$ denotes the canonical $\lambda$-homomorphism of $I$ to $\lambda^*(I)$, then
    $(\hat N,\Psi)$ with $\hat N=(\hat P,\lambda^*(I))$ and with $\Psi=(f\circ\lambda,\psi\circ\varphi)$ is a blowing-up
    of $M$ in the category $\mathcal M^*(\mathcal{A}n/\mathbf K)$. (p.~126.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def AnalyticCoverIsBlowingUpInStar : Prop :=
  ∀ (M : (analyticCoherentModules K).FullSubcategory) (N : RModule.{0}) (Φ : N ⟶ M.obj.left),
    IsBlowingUp (𝟭 RModule.{0}) Φ →
      ∀ (Ph : LRSOver K) (lam : (restrictScalars (RingHom.id K)).obj Ph ⟶ Over.mk (Y := N.X) (Φ.f ≫ M.obj.hom)),
        IsAnalyticCover (RingHom.id K) (Over.mk (Y := N.X) (Φ.f ≫ M.obj.hom)) Ph lam →
          ∀ (hP : IsAnalyticSpace Ph)
            (hI : (RModule.mk Ph.left ((OModules.pullback lam.left).obj N.J)).IsCoherent),
            ∃ Ψ : analyticCoherentModule K hP ((OModules.pullback lam.left).obj N.J) hI ⟶ M,
              Ψ.hom.left = (⟨lam.left, 𝟙 ((OModules.pullback lam.left).obj N.J), by
                  show Epi (𝟙 ((OModules.pullback lam.left).obj N.J)); infer_instance⟩ :
                RModule.Hom (RModule.mk Ph.left ((OModules.pullback lam.left).obj N.J)) N) ≫ Φ ∧
              IsBlowingUp ((analyticCoherentModules K).ι ⋙ RModuleOver.forget _) Ψ

/-- The existence theorem of blowing-up in `𝓜*(𝔄n/K)`.

> We can thus establish the existence theorem of blowing-up in the category 𝓜*(𝔄n/K). (p. 126)

Argued in the paper ("thus", from the claims above: `AnalyticBlowingUpHasCoherentInvertibleCover`,
`AnalyticBlowingUpCoverIsAnalytic`, `AnalyticCoverIsBlowingUpInStar` and the basic existence theorem); proved here as
`existenceOfBlowingUpAnalyticCoherent_of_cover` (`Hironaka/Ch0/AnalyticBlowingUpDeductions.lean`). -/
@[blueprint "prop:0.S2-existence-analytic-coherent"
  (statement := /-- We can thus establish the existence theorem of blowing-up in the category
    $\mathcal M^*(\mathcal{A}n/\mathbf K)$. (p.~126.) Argued in the paper; proved here along the printed argument. -/)
  (proof := /-- Let $M$ in $\mathcal M^*(\mathcal{A}n/\mathbf K)$. By the basic existence theorem
    (\cref{thm:0.S2-basic-existence}) it has a blowing-up $(N,\Phi)$ in $\mathcal M(\mathcal R)$. By
    \cref{prop:0.S2-analytic-blowing-up-cover} $N$ has an analytic $\mathbf K$-cover $(\hat P,\lambda)$ with $\lambda^*(I)$
    coherent and invertible; $\hat P$ is analytic (\cref{prop:0.S2-analytic-cover-is-analytic}); and
    $(\hat N,\Psi)$ is a blowing-up of $M$ in $\mathcal M^*(\mathcal{A}n/\mathbf K)$
    (\cref{prop:0.S2-analytic-cover-blowing-up}). (Lean: \texttt{existenceOfBlowingUpAnalyticCoherent\_of\_cover}.) -/)
  (proofUses := ["thm:0.S2-basic-existence", "prop:0.S2-analytic-blowing-up-cover",
    "prop:0.S2-analytic-cover-is-analytic", "prop:0.S2-analytic-cover-blowing-up"])
  (latexEnv := "proposition")]
def ExistenceOfBlowingUpAnalyticCoherent : Prop :=
  ∀ M : (analyticCoherentModules K).FullSubcategory,
    HasBlowingUp ((analyticCoherentModules K).ι ⋙ RModuleOver.forget _) M

/-- The existence theorem of blowing-up in `𝒥*(𝔄n/K)`.

> We can easily deduce the existence theorem of blowing-up in the category 𝒥*(𝔄l/B) (resp. 𝒥*(𝔄n/K)) from that in
> 𝓜*(𝔄l/B) (resp. 𝓜*(𝔄n/K)). (See the preceding paragraph where we deduce the existence theorem for 𝒥(ℛ/S) from that for
> 𝓜(ℛ/S).) (p. 128)

Argued by reference to the preceding paragraph; proved here along the printed argument as
`existenceOfBlowingUpAnalyticCoherentIdeals_of_annihilator` (`Hironaka/Ch0/AnalyticBlowingUpDeductions.lean`).  The step of
the preceding paragraph (p. 127) does not apply as stated (the blowing-up of `𝓜*(𝔄n/K)`, `(P̂, λ*I)`, is not a blowing-up in
`𝓜(ℛ)`, and the construction of p. 127 applied to `(P, I)` gives a non-analytic `P′`), and the printed membership sentence of
p. 128 is for `𝔄l/B` only; the paper's reference is read as restating that step for `𝒥*(𝔄n/K)`
(`AnnihilatorConstructionIsBlowingUpAn`, stated without proof; assumed, as in the paper). -/
@[blueprint "prop:0.S2-existence-analytic-coherent-ideals"
  (statement := /-- We can easily deduce the existence theorem of blowing-up in the category $\mathcal J^*(\mathcal{A}n/\mathbf K)$
    from that in $\mathcal M^*(\mathcal{A}n/\mathbf K)$. (p.~128.) Argued in the paper; proved here along the printed
    argument. -/)
  (proof := /-- A coherent ideal $M$ is an object of $\mathcal M^*(\mathcal{A}n/\mathbf K)$, so it has a blowing-up $(N,\Phi)$
    there (\cref{prop:0.S2-existence-analytic-coherent}). The construction of the preceding paragraph (p.~127) gives
    $(N',\Phi')$, a blowing-up of $M$ in $\mathcal J^*(\mathcal{A}n/\mathbf K)$
    (\cref{prop:0.S2-annihilator-construction-blowing-up-analytic}: the step ``It can be easily seen'' of p.~127, restated
    for $\mathcal J^*(\mathcal{A}n/\mathbf K)$ by the reference of p.~128; stated without proof, assumed as in the paper).
    (Lean: \texttt{existenceOfBlowingUpAnalyticCoherentIdeals\_of\_annihilator}.) -/)
  (proofUses := ["prop:0.S2-existence-analytic-coherent", "prop:0.S2-annihilator-construction-blowing-up-analytic",
    "def:0.S2-annihilator-hom", "def:0.S2-coherent-analytic-ideals"])
  (latexEnv := "proposition")]
def ExistenceOfBlowingUpAnalyticCoherentIdeals : Prop :=
  ∀ I : (analyticCoherentIdeals K).FullSubcategory,
    HasBlowingUp ((analyticCoherentIdeals K).ι ⋙ RIdealOver.toRModule _) I

/-- The inverse image of a coherent ideal of an analytic `K`-space under a morphism of analytic `K`-spaces is coherent:
the property of `𝒥*(𝔄n/K)` assumed on p. 129.

> Suppose we have a subcategory ℛ′ of ℛ (or of ℛ/S) such that every (X, J) ∈ 𝒥′ has X ∈ ℛ′ and that, if f: X′ → X belongs
> to ℛ′, then the canonical morphism (f, φ): (X′, f⁻¹(J)) → (X, J) belongs to 𝒥′. For instance, the categories 𝒥*(𝔄l/B) and
> 𝒥*(𝔄n/K) have this property. (p. 129)

Stated without argument (p. 129, "For instance"); not proved here.  The analytic twin of `CoherentIdealInverseImageCoherent`. -/
@[blueprint "prop:0.S2-coherent-ideals-inverse-image-analytic"
  (statement := /-- For instance, the category $\mathcal J^*(\mathcal{A}n/\mathbf K)$ has this property: if $(X,J)$ is a coherent
    ideal on an analytic $\mathbf K$-space and $f\colon X'\to X$ is a morphism of analytic $\mathbf K$-spaces, then
    $f^{-1}(J)$ is coherent. (p.~129.) Not proved here: stated without argument. -/)
  (latexEnv := "proposition")]
def CoherentIdealInverseImageCoherentAn : Prop :=
  ∀ (I : RIdealOver (specLRS K)), analyticCoherentIdeals K I →
    ∀ (X' : LRSOver K), IsAnalyticSpace X' →
      ∀ f : X' ⟶ Over.mk (Y := I.left.X) I.hom, (I.left.pullbackIdeal f.left).toRModule.IsCoherent

/-- The local-ringed subspace defined by a coherent sheaf of ideals on an analytic `K`-space is an analytic `K`-space.

> J is a coherent sheaf of ideals on X and determines a local-ringed subspace D = (D, O_D) of X, where D is the support of
> O_X/J and O_D is the restriction (O_X/J) | D, such that D belongs to the same ℛ′. (p. 129)

Stated without proof (p. 129, "such that D belongs to the same ℛ′"); not proved here.  Formalization note (encoding): an
analytic subspace is a coherent sheaf of ideals (`AnalyticSubspace`), `D` is `AnalyticSubspace.toLRSOver`; the "one to one
correspondence" of the next sentence is built into this encoding, and its converse direction (every analytic local-ringed
subspace comes from a coherent ideal) is not stated. -/
@[blueprint "prop:0.S2-analytic-subspace-is-analytic"
  (statement := /-- $J$ is a coherent sheaf of ideals on the analytic $\mathbf K$-space $X$ and determines a local-ringed subspace
    $D=(\mathbf D,O_D)$ of $X$, where $\mathbf D$ is the support of $O_X/J$ and $O_D$ is the restriction $(O_X/J)|\mathbf D$,
    such that $D$ belongs to $\mathcal{A}n/\mathbf K$. (p.~129.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def AnalyticSubspaceIsAnalytic : Prop :=
  ∀ (X : LRSOver K), IsAnalyticSpace X → ∀ D : AnalyticSubspace X, IsAnalyticSpace D.toLRSOver

/-- The strict transform exists: the monoidal transformation of `X` with center `D ∩ X` identifies uniquely with an analytic
subspace of the monoidal transformation of `Y` with center `D`.

> Let Y be an algebraic B-scheme (resp. an analytic K-space), X and D algebraic subschemes (resp. analytic subspaces) of Y.
> If g: Y′ → Y and f: X′ → X are the monoidal transformations of Y and X with center D and D ∩ X respectively, then there
> exists a unique isomorphism of X′ to an algebraic subscheme (resp. an analytic subspace) X″ of Y′ such that g induces f.
> (pp. 129–130)

Stated without proof (pp. 129–130); not proved here (the algebraic half is proved in `Hironaka/Ch0/Blowup.lean`,
`nonempty_monoidalTransformation_strictTransform`, through the strict transform of p. 167).  Formalization notes
(encoding): `X` and `D` are coherent sheaves of ideals on the analytic space `Y`; `X` is assumed to be an analytic
`K`-space (the previous claim); the center `D ∩ X` of `f` is the ideal of `D ∩ X` on `X`, i.e. the inverse image
`D.1.pullback X.incl.left` (the sheaf of ideals `(J_D + J_X)/J_X`); "unique isomorphism of `X′` to an analytic subspace `X″`
of `Y′` such that `g` induces `f`" is a unique `K`-morphism `h : X′ ⟶ Y′` that is an isomorphism onto an analytic subspace
`X″` and satisfies `h ≫ g = f ≫ (X ↪ Y)`. -/
@[blueprint "prop:0.S2-strict-transform-exists-analytic"
  (statement := /-- Let $Y$ be an analytic $\mathbf K$-space, $X$ and $D$ analytic subspaces of $Y$. If $g\colon Y'\to Y$ and
    $f\colon X'\to X$ are the monoidal transformations of $Y$ and $X$ with center $D$ and $D\cap X$ respectively, then
    there exists a unique isomorphism of $X'$ to an analytic subspace $X''$ of $Y'$ such that $g$ induces $f$.
    (pp.~129--130.) Formalization note: the statement assumes, in addition, that $X$ (the subspace of $Y$) is an
    analytic $\mathbf K$-space, which the paper takes for granted (it is the claim that the space defined by a coherent
    sheaf of ideals is analytic, p.~129); the center $D\cap X$ of $f$ is the inverse image on $X$ of the ideal of $D$.
    Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def StrictTransformExistsAn : Prop :=
  ∀ (Y : LRSOver K), IsAnalyticSpace Y → ∀ (X D : AnalyticSubspace Y), IsAnalyticSpace X.toLRSOver →
    ∀ (g : AnalyticMonoidalTransformation Y D.1)
      (f : AnalyticMonoidalTransformation X.toLRSOver (D.1.pullback X.incl.left)),
      ∃! h : f.P ⟶ g.P,
        (∃ (X'' : AnalyticSubspace g.P) (e : f.P ≅ X''.toLRSOver), e.hom ≫ X''.incl = h) ∧
          h ≫ g.f = f.f ≫ X.incl

/-- The sheaf of ideals of the strict transform `X″` on `Y′` is the union of the kernels of `O_{Y′} → Hom(g⁻¹(J)ⁿ, O_{Y′}/g⁻¹(I))`:
the analytic case.

> If J denotes the sheaf of ideals of D on Y and I that of X on Y, then the sheaf of ideals of the above X″ on Y′ is obtained as
> the union of the kernels of the canonical homomorphisms O_{Y′} → Hom (g⁻¹(J)ⁿ, O_{Y′}/g⁻¹(I)) (defined by multiplication modulo
> g⁻¹(I)) for all positive integers n, where Hom denotes the sheaf of germs of O_{Y′}-homomorphisms. This fact is an immediate
> consequence of the universal mapping properties (1) and (2). (p. 130)

Argued in the paper ("an immediate consequence of the universal mapping properties (1) and (2)"); not proved here.  The algebraic
half is proved, for the strict transform of p. 167, as `Subscheme.strictTransform_stalkIdeal` (`Hironaka/Ch0/Blowup.lean`).
Formalization notes (encoding): the data are those of `StrictTransformExistsAn` (`X″` an analytic subspace of `Y′` with an
isomorphism `e : X′ ≅ X″` such that `h = e ≫ (X″ ↪ Y′)` and `g` induces `f`); the statement is made for every such `X″`.  As in
the algebraic half, the union of the kernels is read on stalks: the stalk at `y` of the kernel of `O_{Y′} → Hom(g⁻¹(J)ⁿ,
O_{Y′}/g⁻¹(I))` is the colon ideal `(g⁻¹(I)_y : g⁻¹(J)_yⁿ)` (`g⁻¹(J)ⁿ` is coherent, so `Hom` commutes with stalks), and `g⁻¹(·)`
is the inverse-image ideal `IdealSheaf.pullback`.

Truth (checked by hand, for `K = ℝ` and `K = ℂ`).  Write `I′ = g⁻¹(I)`, `J′ = g⁻¹(J)`, `S = ⋃ₙ (I′ : J′ⁿ)`, `T` the ideal of `X″`.
`J′` is invertible, so locally `J′ = (t)` with `t` a non-zero-divisor.  (a) `S ⊆ T`: `g` induces `f`, so `I′ ⊆ T`; the inverse
image of `J` on `X″ ≅ X′` is invertible, so `t` is a non-zero-divisor modulo `T`, and `stⁿ ∈ I′ ⊆ T` gives `s ∈ T`.  (b) `T ⊆ S`:
`S` is coherent (the chain `(I′ : tⁿ)` of coherent ideals is locally stationary: noetherian stalks, and if `(I′ : tⁿ⁰) =
(I′ : tⁿ⁰⁺¹)` near a point then all later terms agree there), so it defines an analytic subspace `Z` of `Y′` (p. 129); `Z` lies in
`g⁻¹(X)` (`I′ ⊆ S`), and `t` is a non-zero-divisor modulo `S`, so the inverse image of `J` on `Z` is invertible.  By (1) and (2)
for `f`, `Z → X` factors through `X′ ≅ X″`; the two morphisms `Z → Y′` (the inclusion, and the factorization followed by
`X″ ↪ Y′`) agree after `g`, so they are equal by the uniqueness in (2) for `g`; hence `Z ⊆ X″`, that is `T ⊆ S`.  No
Nullstellensatz is used, so the argument holds over `ℝ`. -/
@[blueprint "prop:0.S2-strict-transform-ideal-analytic"
  (statement := /-- Let $Y$ be an analytic $\mathbf K$-space, $X$ and $D$ analytic subspaces of $Y$, $g\colon Y'\to Y$ and
    $f\colon X'\to X$ the monoidal transformations with centers $D$ and $D\cap X$, and $X''$ the analytic subspace of $Y'$ to which
    $X'$ is identified. If $J$ denotes the sheaf of ideals of $D$ on $Y$ and $I$ that of $X$ on $Y$, then the sheaf of ideals of
    $X''$ on $Y'$ is obtained as the union of the kernels of the canonical homomorphisms
    $O_{Y'}\to\mathrm{Hom}(g^{-1}(J)^n,O_{Y'}/g^{-1}(I))$ for all positive integers $n$. This fact is an immediate consequence of
    the universal mapping properties (1) and (2). (p.~130.) Formalization note: read on stalks, the ideal of $X''$ is
    $\bigcup_n\big(g^{-1}(I):g^{-1}(J)^n\big)$, as in the algebraic half (\cref{lem:strict-transform-saturation}). Not proved
    here: argued in the paper. -/)
  (latexEnv := "proposition")]
def StrictTransformIdealAn : Prop :=
  ∀ (Y : LRSOver K), IsAnalyticSpace Y → ∀ (X D : AnalyticSubspace Y), IsAnalyticSpace X.toLRSOver →
    ∀ (g : AnalyticMonoidalTransformation Y D.1)
      (f : AnalyticMonoidalTransformation X.toLRSOver (D.1.pullback X.incl.left))
      (h : f.P ⟶ g.P) (X'' : AnalyticSubspace g.P) (e : f.P ≅ X''.toLRSOver),
      e.hom ≫ X''.incl = h → h ≫ g.f = f.f ≫ X.incl →
        ∀ y : g.P.left, X''.1.stalkIdeal y =
          ⨆ n : ℕ, ((X.1.pullback g.f.left).stalkIdeal y).colon
            ((((D.1.pullback g.f.left).stalkIdeal y) ^ (n + 1) : Ideal _) : Set _)

end Claims

section ProjectiveClaims

/-- The direct image of a coherent sheaf under a proper morphism of analytic `ℂ`-spaces is coherent (Grauert).

> (The coherency of f_*(J′) follows that of J′ if f is proper.)^{14′} (p. 126)

> ^{14′} cf. Ein Theorem der analytischen Garbentheorie und die Modulräume Komplexer Structuren, by H. Grauert, Publ. Math. de
> l'Institut des Hautes Études Scientifiques, No. 5. (p. 126)

Cited (footnote 14′, p. 126: Grauert's direct image theorem; the analytic half, the algebraic half is
`CoherentDirectImageOfProper`); not proved here.  Formalization note: `f` is a morphism of analytic `ℂ`-spaces, proper in the
sense of p. 127 (`IsProperAnalytic`); coherence is finite presentation (Oka). -/
@[blueprint "prop:0.S2-coherent-direct-image-analytic"
  (statement := /-- (The coherency of $f_*(J')$ follows that of $J'$ if $f$ is proper.) (p.~126, footnote $14'$.) Formalization note:
    for morphisms of analytic $\mathbf C$-spaces; Grauert's direct image theorem. Not proved here: cited
    (footnote $14'$). -/)
  (latexEnv := "proposition")]
def CoherentDirectImageOfProperAn : Prop :=
  ∀ (X' X : LRSOver ℂ), IsAnalyticSpace X' → IsAnalyticSpace X → ∀ f : X' ⟶ X, IsProperAnalytic f →
    ∀ J' : OModules X'.left, (RModule.mk X'.left J').IsCoherent →
      (RModule.mk X.left ((OModules.pushforward f.left).obj J')).IsCoherent

/-- A projective morphism of analytic `ℂ`-spaces is proper (first definition, literal reading).

> A projective morphism of algebraic B-schemes (resp. of analytic C-spaces) f: X′ → X is proper in the sense of Grothendieck
> (resp. in the sense that the preimage by f of every compact subset of the underlying topological space of X is compact in
> the underlying topological space of X′). (p. 127)

Stated without proof (p. 127, no argument or citation); not proved here.  The analytic twin of `ProjectiveFirstIsProper`, for
the literal reading `IsProjectiveFirstAn`; the closed-immersion reading is `ProjectiveFirstIsProperAnClosed`. -/
@[blueprint "prop:0.S2-projective-first-proper-analytic"
  (statement := /-- A projective morphism of analytic $\mathbf C$-spaces $f\colon X'\to X$ is proper in the sense that the preimage by
    $f$ of every compact subset of the underlying topological space of $X$ is compact in that of $X'$. (p.~127.)
    Literal reading of the first definition of projective. Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def ProjectiveFirstIsProperAn : Prop :=
  ∀ (X' X : LRSOver ℂ) (hX' : IsAnalyticSpace X') (hX : IsAnalyticSpace X) (f : X' ⟶ X),
    IsProjectiveFirstAn hX' hX f → IsProperAnalytic f

/-- A projective morphism of analytic `ℂ`-spaces is proper, in the closed-immersion reading of the first definition.

> A projective morphism of algebraic B-schemes (resp. of analytic C-spaces) f: X′ → X is proper ... (resp. in the sense that
> the preimage by f of every compact subset of the underlying topological space of X is compact in the underlying topological
> space of X′). (p. 127)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`ProjectiveFirstIsProperAn`), both readings are formalized.  Stated without proof; not proved here. -/
@[blueprint "prop:0.S2-projective-first-proper-analytic-closed"
  (statement := /-- A projective morphism of analytic $\mathbf C$-spaces $f\colon X'\to X$ is proper in the sense that the preimage by
    $f$ of every compact subset of $X$ is compact in $X'$. (p.~127.) Closed-immersion reading of the first definition of
    projective, stated beside the literal reading. Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def ProjectiveFirstIsProperAnClosed : Prop :=
  ∀ (X' X : LRSOver ℂ) (hX' : IsAnalyticSpace X') (hX : IsAnalyticSpace X) (f : X' ⟶ X),
    IsProjectiveFirstAnClosed hX' hX f → IsProperAnalytic f

/-- A projective analytic `ℂ`-space (first definition, literal reading) has a compact underlying topological space.

> In particular, a projective analytic C-space X has a compact underlying topological space. (p. 127)

Argued in the paper ("In particular", from the previous claim `ProjectiveFirstIsProperAn` applied to the structural morphism
and the compact set `Spec ℂ`); proved here as `projectiveSpaceFirstAnIsCompact_of_proper`
(`Hironaka/Ch0/AnalyticBlowingUpDeductions.lean`). -/
@[blueprint "prop:0.S2-projective-analytic-compact"
  (statement := /-- In particular, a projective analytic $\mathbf C$-space $X$ has a compact underlying topological space.
    (p.~127.) Literal reading of the first definition of projective. Argued in the paper; proved here. -/)
  (proof := /-- The structural morphism $X\to\operatorname{Spec}(\mathbf C)$ is projective, hence proper
    (\cref{prop:0.S2-projective-first-proper-analytic}); $\operatorname{Spec}(\mathbf C)$ is one point, hence compact
    (\textbf{gap filled}); its preimage is $X$. (Lean: \texttt{projectiveSpaceFirstAnIsCompact\_of\_proper}.) -/)
  (proofUses := ["prop:0.S2-projective-first-proper-analytic", "def:0.S2-projective-space-first-analytic"])
  (latexEnv := "proposition")]
def ProjectiveSpaceFirstAnIsCompact : Prop :=
  ∀ (X : LRSOver ℂ) (hX : IsAnalyticSpace X), IsProjectiveSpaceFirstAn X hX → CompactSpace X.left

/-- A projective analytic `ℂ`-space has a compact underlying topological space, in the closed-immersion reading.

> In particular, a projective analytic C-space X has a compact underlying topological space. (p. 127)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading
(`ProjectiveSpaceFirstAnIsCompact`), both readings are formalized.  Argued in the paper ("In particular"); proved here as
`projectiveSpaceFirstAnClosedIsCompact_of_proper` (`Hironaka/Ch0/AnalyticBlowingUpDeductions.lean`). -/
@[blueprint "prop:0.S2-projective-analytic-compact-closed"
  (statement := /-- In particular, a projective analytic $\mathbf C$-space $X$ has a compact underlying topological space.
    (p.~127.) Closed-immersion reading of the first definition of projective, stated beside the literal reading.
    Argued in the paper; proved here. -/)
  (proof := /-- As for the literal reading: the structural morphism is projective in the closed-immersion reading, hence proper
    (\cref{prop:0.S2-projective-first-proper-analytic-closed}); $\operatorname{Spec}(\mathbf C)$ is compact; its preimage is
    $X$. (Lean: \texttt{projectiveSpaceFirstAnClosedIsCompact\_of\_proper}.) -/)
  (proofUses := ["prop:0.S2-projective-first-proper-analytic-closed",
    "def:0.S2-projective-space-first-analytic-closed"])
  (latexEnv := "proposition")]
def ProjectiveSpaceFirstAnClosedIsCompact : Prop :=
  ∀ (X : LRSOver ℂ) (hX : IsAnalyticSpace X), IsProjectiveSpaceFirstAnClosed X hX → CompactSpace X.left

/-- `(X, λ)` is an algebraic `ℂ`-scheme with a `ℂ`-morphism `λ` from the analytic `ℂ`-space `X̂` such that `(X̂, λ)` is an analytic
`ℂ`-cover of `X` (the data of Chow's theorem). -/
def IsAlgebraicCoverOf (Xh : LRSOver ℂ) (X : LRSOver ℂ) (lam : (restrictScalars (RingHom.id ℂ)).obj Xh ⟶ X) : Prop :=
  LocallyRingedSpace.IsAlgebraicSchemeOver ℂ X.left X.hom ∧ IsAnalyticCover (RingHom.id ℂ) X Xh lam

/-- Chow's theorem, for the literal reading of "projective".

> It is known as Chow's theorem that, given any projective analytic C-space X̂, one can find a unique algebraic C-scheme X
> with a C-morphism λ: X̂ → X such that (X̂, λ) is an analytic C-cover of X.^{14″} (p. 127)

> ^{14″} This formulation of Chow's theorem is due to Serre [21]. (cf. On compact complex analytic varieties, by W. L. Chow,
> Amer. J. Math., 71 (1949), 893–914.) (p. 127)

Cited (Chow, in the formulation of Serre, footnote 14″, p. 127); not proved here.  Formalization note (encoding):
"unique" is read as unique up to a unique isomorphism over `ℂ` commuting with `λ`: for any two pairs `(X, λ)`, `(X₂, λ₂)` there
is exactly one isomorphism `e : X ⟶ X₂` of `ℂ`-local-ringed spaces with `λ ≫ e = λ₂`.  Stated for the literal reading
`IsProjectiveSpaceFirstAn`; the closed-immersion reading is `ChowTheoremClosed`. -/
@[blueprint "thm:0.S2-chow"
  (statement := /-- It is known as Chow's theorem that, given any projective analytic $\mathbf C$-space $\hat X$, one can find a
    unique algebraic $\mathbf C$-scheme $X$ with a $\mathbf C$-morphism $\lambda\colon\hat X\to X$ such that
    $(\hat X,\lambda)$ is an analytic $\mathbf C$-cover of $X$. (p.~127, footnote $14''$: Serre, Chow.) Formalization
    note: unique up to a unique isomorphism commuting with $\lambda$; literal reading of the first definition of
    projective. Not proved here: cited. -/)
  (latexEnv := "theorem")]
def ChowTheorem : Prop :=
  ∀ (Xh : LRSOver ℂ) (hXh : IsAnalyticSpace Xh), IsProjectiveSpaceFirstAn Xh hXh →
    ∃ (X : LRSOver ℂ) (lam : (restrictScalars (RingHom.id ℂ)).obj Xh ⟶ X), IsAlgebraicCoverOf Xh X lam ∧
      ∀ (X₂ : LRSOver ℂ) (lam₂ : (restrictScalars (RingHom.id ℂ)).obj Xh ⟶ X₂), IsAlgebraicCoverOf Xh X₂ lam₂ →
        ∃! e : X ⟶ X₂, IsIso e ∧ lam ≫ e = lam₂

/-- Chow's theorem, for the closed-immersion reading of "projective".

> It is known as Chow's theorem that, given any projective analytic C-space X̂, one can find a unique algebraic C-scheme X
> with a C-morphism λ: X̂ → X such that (X̂, λ) is an analytic C-cover of X.^{14″} (p. 127)

Closed-immersion reading of the first definition of "projective" (p. 126), stated beside the literal reading (`ChowTheorem`),
both readings are formalized.  Cited (Chow, Serre, footnote 14″); not proved here; "unique" as for `ChowTheorem`. -/
@[blueprint "thm:0.S2-chow-closed"
  (statement := /-- It is known as Chow's theorem that, given any projective analytic $\mathbf C$-space $\hat X$, one can find a
    unique algebraic $\mathbf C$-scheme $X$ with a $\mathbf C$-morphism $\lambda\colon\hat X\to X$ such that
    $(\hat X,\lambda)$ is an analytic $\mathbf C$-cover of $X$. (p.~127, footnote $14''$.) Closed-immersion reading of
    the first definition of projective, stated beside the literal reading. Not proved here: cited. -/)
  (latexEnv := "theorem")]
def ChowTheoremClosed : Prop :=
  ∀ (Xh : LRSOver ℂ) (hXh : IsAnalyticSpace Xh), IsProjectiveSpaceFirstAnClosed Xh hXh →
    ∃ (X : LRSOver ℂ) (lam : (restrictScalars (RingHom.id ℂ)).obj Xh ⟶ X), IsAlgebraicCoverOf Xh X lam ∧
      ∀ (X₂ : LRSOver ℂ) (lam₂ : (restrictScalars (RingHom.id ℂ)).obj Xh ⟶ X₂), IsAlgebraicCoverOf Xh X₂ lam₂ →
        ∃! e : X ⟶ X₂, IsIso e ∧ lam ≫ e = lam₂

end ProjectiveClaims

end Hironaka

end
