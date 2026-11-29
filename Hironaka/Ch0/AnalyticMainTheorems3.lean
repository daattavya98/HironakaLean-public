/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticSuccessions
public import Hironaka.Ch0.AnalyticMainTheorems
public import Hironaka.Ch0.AnalyticMainTheorems2
public import Hironaka.Ch0.AnalyticMonoidal
public import Hironaka.Ch0.AnalyticVocabulary
public import Hironaka.Ch0.AnalyticCovers
public import Hironaka.Ch0.AnalyticSpaces
public import Hironaka.Ch0.AnalyticSpacesClaims
public import Hironaka.Ch0.AnalyticZariskiSpace
public import Hironaka.Ch0.ZariskiSpace
public import Hironaka.Statements
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Ch. 0 §7 (pp. 149, 156-158): the algebraization `X_(s)`, the key fact, transform systems, the theorem of p. 149

> Let p: X → S be a projective morphism of an analytic C-space X to a complex Stein space S = (S, O_S). Let s be a point of S,
> and B_s the local ring of Spec(Γ(S, O_S)) at the point corresponding to s. … Since p is projective, we have a projective
> B_s-scheme X_(s) and a canonical morphism c_s: X_s → X_(s), where X_s is the restriction of X to p⁻¹(s), such that (1) c_s
> induces a bijection of the set of points of X_s to the the [sic] set of those points of X_(s) which are closed and mapped to the
> closed point of Spec(B_s); and (2) if x is any point of X_s, and if y = c_s(x), then O_{X_(s),x}(= O_{X,x}) is faithfully flat
> over O_{X_(s),y} and the maximal ideal of the latter generates that of the former. (p. 156)

The printed `O_{X_(s),x}(= O_{X,x})` in (2) is read as `O_{X,x}` (the parenthesis equates the two): the statement is that `O_{X,x}` is
faithfully flat over `O_{X_(s),y}`.

These claims are deferred to [9] ("Some basic facts about analytic C-covers will be presented and proved in a forthcoming paper",
fn. 12, p. 122).  The claims about `Spec Γ`-covers (`SteinSpecIsAnalyticCover`, `AnalyticRSpecIsAnalyticCover`) are already
stated in `Hironaka/Ch0/AnalyticSpacesClaims.lean`.

## Formalization notes (encoding)

* `B_s` is `gammaLocalRing S s`; `X_s` is `X.left.restrictSubset (p⁻¹(s))` (restriction to a non-open subset: the project's
  `LocallyRingedSpace.restrictSubset`); `X_(s)` is a scheme with a morphism `q` to `Spec B_s` which is projective in the
  second definition (p. 132, `IsProjectiveOver`), together with `c_s`; (1) and (2) are `AlgebraizationData.IsAlgebraization`.
* The projectivity of `p`  is a parameter `proj`.
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section

universe u

namespace Hironaka

/-! ### Projective schemes over an arbitrary ring -/

open MvPolynomial in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The projective space `ℙⁿ_B = Proj B[T₀, …, Tₙ]` over a commutative ring `B` (the project's `Proj` of the polynomial ring with
its standard grading; the case of a field is `projectiveSpaceOver`). -/
def projectiveSpaceRing (B : Type) [CommRing B] (n : ℕ) : Scheme.{0} :=
  Proj (homogeneousSubmodule (Fin (n + 1)) B)

open MvPolynomial in
attribute [local instance] MvPolynomial.gradedAlgebra in
/-- The structure morphism `ℙⁿ_B → Spec B`. -/
def projectiveSpaceRingStructure (B : Type) [CommRing B] (n : ℕ) :
    projectiveSpaceRing B n ⟶ Spec (CommRingCat.of B) :=
  Proj.toSpecZero (homogeneousSubmodule (Fin (n + 1)) B) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (homogeneousSubmodule (Fin (n + 1)) B 0)))

/-- The `B`-scheme `X` is *projective* (p. 132) over an arbitrary commutative ring `B`: `X` is a closed subscheme of some
`ℙⁿ_B`, compatibly with the structure morphisms.  Formalization note (encoding): the paper defines "projective" (p. 132) as
`X ≅ Proj(H)` with `H` a graded quotient of a polynomial ring over `B` (`IsProjectiveOver`, for a field `B` in the project);
for a general ring `B` (here the local ring `B_s`) the equivalent form "closed subscheme of `ℙⁿ_B`" is used (the closed
subschemes of `Proj B[T]` are the `Proj` of the graded quotients, a standard fact). -/
@[blueprint "def:0.S7-projective-over-ring"
  (statement := /-- A $B$-scheme $X$ ($B$ any commutative ring) is \emph{projective} if it is a closed subscheme of some
    $\mathbb P^n_B=\operatorname{Proj}B[T_0,\dots,T_n]$ over $\operatorname{Spec}B$. Formalization note (encoding): the paper's
    $\operatorname{Proj}(H)$ with $H$ a graded quotient of a polynomial ring (p.~132), for a ring that is not a field. -/)
  (latexEnv := "definition")]
def IsProjectiveOverRing {B : Type} [CommRing B] (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of B)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpaceRing B n), IsClosedImmersion i ∧ i ≫ projectiveSpaceRingStructure B n = p

/-! ### The algebraization `X_(s)` (p. 156) -/

/-- The data `(X_(s), q, c_s)` of the algebraization of the analytic `ℂ`-space `X` over the Stein space `S` at the point `s`:
a scheme `X_(s)` with a morphism `q` to `Spec(B_s)` and the canonical morphism `c_s : X_s → X_(s)` of the restriction of `X` to
`p⁻¹(s)`. -/
structure AlgebraizationData (X S : LRSOver ℂ) (p : X ⟶ S) (s : S.left) where
  /-- The scheme `X_(s)`. -/
  Xs : Scheme.{0}
  /-- The structure morphism `X_(s) → Spec(B_s)`. -/
  q : Xs ⟶ Spec (CommRingCat.of (gammaLocalRing S.left s))
  /-- The canonical morphism `c_s : X_s → X_(s)`. -/
  c : X.left.restrictSubset (p.left.base ⁻¹' {s}) ⟶ Xs.toLocallyRingedSpace

namespace AlgebraizationData

variable {X S : LRSOver ℂ} {p : X ⟶ S} {s : S.left} (A : AlgebraizationData X S p s)

/-- The ring homomorphism `O_{X_(s),y} → O_{X,x}` for `y = c_s(x)`, `x ∈ X_s`: the stalk map of `c_s` followed by the
identification of the stalk of the restriction with that of `X`. -/
def stalkHom (x : X.left.restrictSubset (p.left.base ⁻¹' {s})) :
    A.Xs.presheaf.stalk (A.c.base x) →+* X.left.presheaf.stalk ((X.left.ofRestrictSubset (p.left.base ⁻¹' {s})).base x) :=
  (A.c.stalkMap x ≫ (X.left.restrictSubsetStalkIso (p.left.base ⁻¹' {s}) x).hom).hom

/-- `(X_(s), q, c_s)` has the properties of p. 156: `X_(s)` is a projective `B_s`-scheme (p. 132), (1) `c_s` induces a bijection of
the points of `X_s` onto the closed points of `X_(s)` mapped to the closed point of `Spec(B_s)`, and (2) for every `x ∈ X_s`,
`O_{X,x}` is faithfully flat over `O_{X_(s),c_s(x)}` and the maximal ideal of the latter generates that of the former. -/
def IsAlgebraization : Prop :=
  IsProjectiveOverRing A.Xs A.q ∧
  Set.BijOn (fun x => A.c.base x) Set.univ
    {y : A.Xs | IsClosed ({y} : Set A.Xs) ∧
      (A.q.base y : PrimeSpectrum (gammaLocalRing S.left s)) = IsLocalRing.closedPoint (gammaLocalRing S.left s)} ∧
  ∀ x : X.left.restrictSubset (p.left.base ⁻¹' {s}),
    letI : Algebra (A.Xs.presheaf.stalk (A.c.base x))
        (X.left.presheaf.stalk ((X.left.ofRestrictSubset (p.left.base ⁻¹' {s})).base x)) := (A.stalkHom x).toAlgebra
    Module.FaithfullyFlat (A.Xs.presheaf.stalk (A.c.base x))
        (X.left.presheaf.stalk ((X.left.ofRestrictSubset (p.left.base ⁻¹' {s})).base x)) ∧
      Ideal.map (A.stalkHom x) (IsLocalRing.maximalIdeal (A.Xs.presheaf.stalk (A.c.base x))) =
        IsLocalRing.maximalIdeal (X.left.presheaf.stalk ((X.left.ofRestrictSubset (p.left.base ⁻¹' {s})).base x))

/-- The sheaf of ideals `I` of `X` is *induced* by the subscheme `Vs` of `X_(s)` along `p⁻¹(s)`: at every point `x` of `X_s`,
the stalk of `I` is generated by the image of the stalk of the ideal of `Vs` (p. 157: "the sheaf of ideals of `V_(s)` on `X_(s)`
generates the sheaf of ideals of `V` on `X` within the set of `p⁻¹(s)`"). -/
def Induces (I : IdealSheaf X.left) (Vs : Subscheme A.Xs) : Prop :=
  ∀ x : X.left.restrictSubset (p.left.base ⁻¹' {s}),
    I.stalkIdeal ((X.left.ofRestrictSubset (p.left.base ⁻¹' {s})).base x) =
      Ideal.map (A.stalkHom x) (Vs.stalkIdeal (A.c.base x))

end AlgebraizationData

/-- **Existence of the algebraization** (p. 156): "Since p is projective, we have a projective B_s-scheme X_(s) and a canonical
morphism c_s: X_s → X_(s) … such that (1) … and (2) …", for a given reading `proj` of "projective morphism".

Deferred ([9], fn. 12: the basic facts on analytic covers); not proved here. -/
def ExistsAlgebraizationWith (proj : ProjPred) : Prop :=
  ∀ (X : LRSOver ℂ) (hX : IsAnalyticSpace X) (S : LRSOver ℂ) (hS : IsSteinSpace S) (p : X ⟶ S), proj hX hS.1 p →
    ∀ s : S.left, ∃ A : AlgebraizationData X S p s, A.IsAlgebraization

/-- **Existence of the algebraization** (p. 156), with the literal first definition of "projective". -/
@[blueprint "prop:0.S7-exists-algebraization"
  (statement := /-- Let $p\colon X\to S$ be a projective morphism of an analytic $\mathbf C$-space to a complex Stein space, $s$ a
    point of $S$, $\mathbf B_s$ the local ring of $\operatorname{Spec}(\Gamma(S,\mathcal O_S))$ at the point corresponding to $s$. Then
    there is a projective $\mathbf B_s$-scheme $X_{(s)}$ and a canonical morphism $c_s\colon X_s\to X_{(s)}$, $X_s=X|p^{-1}(s)$, such
    that (1) $c_s$ induces a bijection of the points of $X_s$ onto the closed points of $X_{(s)}$ mapped to the closed point of
    $\operatorname{Spec}(\mathbf B_s)$; (2) $\mathcal O_{X,x}$ is faithfully flat over $\mathcal O_{X_{(s)},y}$, $y=c_s(x)$, and the
    maximal ideal of the latter generates that of the former. (p.~156.) Not proved here: deferred ([9], footnote 12).
    Formalization note: ``projective'' is the literal first definition (p.~126); the printed $\mathcal O_{X_{(s)},x}$ is read
    $\mathcal O_{X,x}$ (misprint). -/)
  (latexEnv := "proposition")]
def ExistsAlgebraization : Prop := ExistsAlgebraizationWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f)

/-- **Existence of the algebraization** (p. 156), with the closed-immersion reading of "projective". -/
@[blueprint "prop:0.S7-exists-algebraization-closed"
  (statement := /-- \cref{prop:0.S7-exists-algebraization} with the closed-immersion reading of ``projective morphism''
    (p.~126). Not proved here: deferred ([9]). -/)
  (latexEnv := "proposition")]
def ExistsAlgebraizationClosed : Prop :=
  ExistsAlgebraizationWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f)

/-- **Uniqueness of the algebraization** (p. 157): "The pair (X_(s), c_s) is uniquely determined by these properties, up to an
isomorphism of X_(s)."  Stated without proof; deferred with the basic facts on analytic covers; not proved here. -/
@[blueprint "prop:0.S7-algebraization-unique"
  (statement := /-- The pair $(X_{(s)},c_s)$ is uniquely determined by the properties of \cref{prop:0.S7-exists-algebraization}, up to
    an isomorphism of $X_{(s)}$ over $\operatorname{Spec}(\mathbf B_s)$ compatible with $c_s$. (p.~157.) Not proved here:
    stated without proof. -/)
  (latexEnv := "proposition")]
def AlgebraizationUnique : Prop :=
  ∀ (X S : LRSOver ℂ) (p : X ⟶ S) (s : S.left) (A A' : AlgebraizationData X S p s), A.IsAlgebraization →
    A'.IsAlgebraization → ∃ e : A.Xs ≅ A'.Xs, e.hom ≫ A'.q = A.q ∧ A.c ≫ e.hom.toLRSHom = A'.c

/-- **Every analytic subspace induces an algebraic subscheme** (p. 157): "We see that every analytic subspace V of X induces an
algebraic subscheme V_(s) of X_(s) such that … the sheaf of ideals of V_(s) on X_(s) generates the sheaf of ideals of V on X within
the set of p⁻¹(s)."  Stated without proof ("We see"); deferred with the basic facts on analytic covers; not proved here. -/
@[blueprint "prop:0.S7-correspondence-exists"
  (statement := /-- Every analytic subspace $V$ of $X$ induces an algebraic subscheme $V_{(s)}$ of $X_{(s)}$ such that the sheaf of
    ideals of $V_{(s)}$ on $X_{(s)}$ generates the sheaf of ideals of $V$ on $X$ within the set of $p^{-1}(s)$. (p.~157.) Not
    proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def SubspaceCorrespondenceExists : Prop :=
  ∀ (X S : LRSOver ℂ) (p : X ⟶ S) (s : S.left) (A : AlgebraizationData X S p s), A.IsAlgebraization →
    ∀ I : IdealSheaf X.left, I.IsCoherent → ∃ Vs : Subscheme A.Xs, A.Induces I Vs

/-- **Every algebraic subscheme is induced** (p. 157): "Moreover, every algebraic subscheme of X_(s) is induced in this manner by an
analytic subspace of X."  Stated without proof; deferred; not proved here. -/
@[blueprint "prop:0.S7-correspondence-surjective"
  (statement := /-- Every algebraic subscheme of $X_{(s)}$ is induced by an analytic subspace of $X$. (p.~157.) Not proved here:
    stated without proof. -/)
  (latexEnv := "proposition")]
def SubspaceCorrespondenceSurjective : Prop :=
  ∀ (X S : LRSOver ℂ) (p : X ⟶ S) (s : S.left) (A : AlgebraizationData X S p s), A.IsAlgebraization →
    ∀ Vs : Subscheme A.Xs, ∃ I : IdealSheaf X.left, I.IsCoherent ∧ A.Induces I Vs

/-- **The key fact** (p. 158), for a given reading `proj` of "projective morphism".

> The key fact in the above deduction of the main theorems I′(n) and II′(N) is that the analytic C-space X in these theorems
> admits a morphism c: X → X_* for a scheme X_* (to be precise, a C-scheme X_*) such that (X, c) is an analytic C-cover of X_*,
> where the scheme X_* should have a morphism p_*: X_* → S_* such that S_* is a scheme whose local rings at the points in the image
> of p_* ∘ c belong to the class 𝔅 in the beginning of Ch. I; and that, for any of these points s of S_*, the restriction of p_*
> to p_*⁻¹(s) is of finite type. (p. 158)

Stated without proof (deferred with the basic facts on analytic covers, [9]); not proved here.  Formalization notes (encoding):
the restriction of `p_*` to `p_*⁻¹(s)` is read as the base change of `p_*` to `Spec O_{S_*,s}`, of finite type
(locally of finite type and quasi-compact); `(X, c)` an analytic `ℂ`-cover of `X_*` is `IsAnalyticCover`, the unique
`ℂ`-morphism `c` to the `ℂ`-scheme `X_*` (structure morphism `qX`). -/
def KeyFactAnalyticCoverWith (proj : ProjPred) : Prop :=
  ∀ (X : LRSOver ℂ) (hX : IsAnalyticSpace X), AdmitsProjectiveToStein proj X hX →
    ∃ (Xst Sst : Scheme.{0}) (qX : Xst ⟶ Spec (CommRingCat.of ℂ)) (c : X.left ⟶ Xst.toLocallyRingedSpace)
      (pst : Xst ⟶ Sst),
      (∃ lam : (restrictScalars (RingHom.id ℂ)).obj X ⟶ Over.mk (X := specLRS ℂ) qX.toLRSHom, lam.left = c ∧
        IsAnalyticCover (RingHom.id ℂ) (Over.mk (X := specLRS ℂ) qX.toLRSHom) X lam) ∧
      (∀ s ∈ Set.range (fun x => pst.base (c.base x)), IsHironakaBase (Sst.presheaf.stalk s)) ∧
      ∀ s ∈ Set.range (fun x => pst.base (c.base x)),
        LocallyOfFiniteType (pullback.snd pst (Sst.fromSpecStalk s)) ∧ QuasiCompact (pullback.snd pst (Sst.fromSpecStalk s))

/-- **The key fact** (p. 158), with the literal first definition of "projective". -/
@[blueprint "prop:0.S7-key-fact"
  (statement := /-- The analytic $\mathbf C$-space $X$ of Main Theorems I$'(n)$, II$'(N)$ (admitting a projective morphism to a complex
    Stein space) admits a morphism $c\colon X\to X_*$ to a $\mathbf C$-scheme $X_*$ such that $(X,c)$ is an analytic
    $\mathbf C$-cover of $X_*$, where $X_*$ has a morphism $p_*\colon X_*\to S_*$ to a scheme $S_*$ whose local rings at the
    points in the image of $p_*\circ c$ belong to $\mathfrak B$, and for any such point $s$ the restriction of $p_*$ to
    $p_*^{-1}(s)$ is of finite type. (p.~158.) Not proved here: stated without proof (deferred, [9]). Formalization note:
    ``projective'' is the literal first definition (p.~126). -/)
  (latexEnv := "proposition")]
def KeyFactAnalyticCover : Prop := KeyFactAnalyticCoverWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f)

/-- **The key fact** (p. 158), with the closed-immersion reading of "projective". -/
@[blueprint "prop:0.S7-key-fact-closed"
  (statement := /-- \cref{prop:0.S7-key-fact} with the closed-immersion reading of ``projective morphism'' (p.~126). Not proved
    here: stated without proof. -/)
  (latexEnv := "proposition")]
def KeyFactAnalyticCoverClosed : Prop :=
  KeyFactAnalyticCoverWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f)

/-! ### The systems carried along a succession are uniquely determined (p. 156) -/

/-- **"a sequence of sheaves of ideals J_λ on X_λ (or, analytic subspaces E_λ of X_λ) is uniquely determined by specifying the
way of deriving J_{λ+1} from J_λ (or, E_{λ+1} from E_λ) …"** (p. 156), for the strict transforms of subspaces, the weak transforms of sheaves of ideals and the
boundaries: for a locally finite succession of non-singular analytic `ℂ`-spaces with non-singular irreducible centers and a given
coherent sheaf of ideals on `X_0`, there is exactly one system with that initial term and the given step relation.

Stated without proof (p. 156: "is uniquely determined"); not proved here. -/
@[blueprint "prop:0.S7-transform-system-unique"
  (statement := /-- Let $\{f_\lambda\colon X_{\lambda+1}\to X_\lambda\}$ be a locally finite succession of monoidal transformations of
    non-singular analytic $\mathbf C$-spaces with non-singular irreducible centers. Then, given a sheaf of ideals $J_0$ on $X_0$
    (or an analytic subspace $E_0$), a sequence of sheaves of ideals $J_\lambda$ (analytic subspaces $E_\lambda$) is uniquely
    determined by specifying the way of deriving $J_{\lambda+1}$ from $J_\lambda$, with the limit convention at limit stages.
    (p.~156.) Not proved here: stated without proof. Formalization note: for the weak transforms and the boundaries. -/)
  (latexEnv := "proposition")]
def TransformSystemUnique : Prop :=
  ∀ (Λ : Type) [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ] (Sc : AnalyticSuccession ℂ Λ), Sc.IsLocallyFinite →
    (∀ a, (Sc.obj a).left.IsNonsingular) → Sc.HasNonsingularIrreducibleCenters →
    ∀ J₀ : IdealSheaf (Sc.obj ⊥).left, J₀.IsCoherent →
      (∃! Js : Sc.WeakSystem, Js.I ⊥ = J₀) ∧ ∃! Es : Sc.BoundarySystem, Es.I ⊥ = J₀

/-! ### The theorem of p. 149 in the analytic case -/

/-- Every center of the succession is a set of reduced points: a reduced analytic subspace whose set of points is discrete.
(p. 149: "a succession of monoidal transformations whose centers are points"; a step of a locally finite succession may blow up
a discrete set of points at once, so a center is a discrete set of reduced points, not a single point.) -/
@[blueprint "def:0.S7-point-centers"
  (statement := /-- The centers of a succession of monoidal transformations are \emph{points} if each is a reduced analytic subspace
    whose set of points is discrete; a center may thus be a discrete set of reduced points (p.~149: a step of a locally finite
    succession may blow up a discrete set of points at once). -/)
  (latexEnv := "definition")]
def AnalyticSuccession.HasPointCenters {K : Type} [RCLike K] {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ]
    (S : AnalyticSuccession K Λ) : Prop :=
  ∀ (a b : Λ) (h : a ⋖ b), (S.center h).IsCoherent ∧ (S.center h).IsReduced ∧
    DiscreteTopology (S.center h).zeroSet

/-- **The theorem of Zariski, dimension two, analytic case** (p. 149, footnote 23), with locally finite successions.

> Theorem.²³ Let X be a non-singular algebraic B-scheme (or, a non-singular analytic C-space) of dimension 2. Then every proper
> morphism f: X′ → X, such that X′ is non-singular and f is a modification, is obtained by a succession of monoidal
> transformations whose centers are points. (p. 149)
> ²³ This theorem is due to Zariski. (See the Lemma [27, p. 538], and notice that his proof applies to the general case.) …

Cited (Zariski [27, p. 538]; the analytic half is "the general case"); not proved here.  Formalization note:
the printed word is "a succession", not "a finite succession"; the analytic statement uses a locally finite succession over a
well-ordered set (p. 155) with centers sets of reduced points.  The finite reading (a finite composition of monoidal
transformations) is false for non-compact `X`: for `X = ℂ²` and the closed discrete set `{(n, 0)}`, blowing up `n` times over
the `n`-th point (each time at a point of the last exceptional curve), all `n` at once, is a proper modification from a
non-singular surface which is not a finite composition (the fibre over `(n, 0)` has `n` components); the locally finite reading
is true. -/
@[blueprint "thm:0.6-zariski-dim-two-an"
  (statement := /-- \textbf{Theorem}$^{23}$ (Zariski), analytic case. Let $X$ be a non-singular analytic $\mathbf C$-space of
    dimension $2$. Then every proper morphism $f\colon X'\to X$ with $X'$ non-singular which is a modification is obtained by a
    locally finite succession of monoidal transformations whose centers are points (a center may be a discrete set of
    reduced points). (p.~149.) Not proved here: cited (Zariski
    [27, p.~538]). Formalization note: the finite reading is false for non-compact $X$ (the fibre over the $n$-th point of
    $\{(n,0)\}\subset\mathbf C^2$ may have $n$ components), the locally finite reading is the one of p.~155. -/)
  (latexEnv := "theorem")]
def PointBlowupFactorizationAn : Prop :=
  ∀ X : LRSOver ℂ, IsAnalyticSpace X → X.left.IsNonsingular → X.left.dim = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ (X' : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' → X'.left.IsNonsingular → IsProperAnalytic f →
      (RationalSApplication.ofHom f).IsModification →
      ∃ (Λ : Type) (_ : LinearOrder Λ) (_ : WellFoundedLT Λ) (_ : OrderBot Λ) (Sc : AnalyticSuccession ℂ Λ) (γ : Λ)
        (e₀ : Sc.obj ⊥ ≅ X) (e₁ : Sc.obj γ ≅ X'), (∀ b : Λ, b ≤ γ) ∧ Sc.IsLocallyFinite ∧ Sc.HasPointCenters ∧
          f = e₁.inv ≫ Sc.toBase γ ≫ e₀.hom

/-- The statement of the theorem of p. 149, analytic case, in dimension `n`: every proper modification `f : X′ → X` of a
non-singular analytic `ℂ`-space `X` of dimension `n`, with `X′` non-singular, is obtained by a locally finite succession of
monoidal transformations whose centers are points.  For `n = 2` it is `PointBlowupFactorizationAn`
(`pointBlowupFactorizationAn_iff`).

Definition (p. 149, "the same statement for dim(X) ≧ 3"); the encodings are those of `PointBlowupFactorizationAn`. -/
@[blueprint "def:0.6-point-blowup-factorization-an"
  (statement := /-- The statement $\mathrm{PB}^{an}(n)$: let $X$ be a non-singular analytic $\mathbf C$-space of dimension $n$;
    then every proper morphism $f\colon X'\to X$ with $X'$ non-singular which is a modification is obtained by a locally finite
    succession of monoidal transformations whose centers are points. (The theorem of p.~149, analytic case, for $n=2$:
    \cref{thm:0.6-zariski-dim-two-an}.) -/)
  (latexEnv := "definition")]
def PointBlowupFactorizationAnOfDim (n : ℕ) : Prop :=
  ∀ X : LRSOver ℂ, IsAnalyticSpace X → X.left.IsNonsingular → X.left.dim = (n : WithBot ℕ∞) →
    ∀ (X' : LRSOver ℂ) (f : X' ⟶ X), IsAnalyticSpace X' → X'.left.IsNonsingular → IsProperAnalytic f →
      (RationalSApplication.ofHom f).IsModification →
      ∃ (Λ : Type) (_ : LinearOrder Λ) (_ : WellFoundedLT Λ) (_ : OrderBot Λ) (Sc : AnalyticSuccession ℂ Λ) (γ : Λ)
        (e₀ : Sc.obj ⊥ ≅ X) (e₁ : Sc.obj γ ≅ X'), (∀ b : Λ, b ≤ γ) ∧ Sc.IsLocallyFinite ∧ Sc.HasPointCenters ∧
          f = e₁.inv ≫ Sc.toBase γ ≫ e₀.hom

/-- The theorem of p. 149, analytic case, is the case `n = 2` of `PointBlowupFactorizationAnOfDim` (a check of the encoding). -/
theorem pointBlowupFactorizationAn_iff : PointBlowupFactorizationAn ↔ PointBlowupFactorizationAnOfDim 2 := Iff.rfl

/-- "The same statement for `dim(X) ≧ 3` is false" (p. 149), analytic case: for every `n ≥ 3` the statement
`PointBlowupFactorizationAnOfDim n` fails.

> Theorem.²³ Let X be a non-singular algebraic B-scheme (or, a non-singular analytic C-space) of dimension 2. Then every proper
> morphism f: X′ → X, such that X′ is non-singular and f is a modification, is obtained by a succession of monoidal
> transformations whose centers are points.
> The same statement for dim(X) ≧ 3 is false. (p. 149)

Stated without proof (p. 149); not proved here.  The algebraic half is `PointBlowupFactorizationFailsFromThree`
(`Hironaka/Ch0/ZariskiSpace.lean`).  Deviation (stronger statement), as in the algebraic half: for each dimension `n ≥ 3` there is
a counterexample.

Truth (checked by hand).  Let `X = ℂⁿ`, `n ≥ 3`, `L` a line, `f : X′ → X` the monoidal transformation with center `L`: `X′` is
non-singular, `f` is projective, hence proper, and a modification (an isomorphism over `X - L`, which is dense), and every fibre
over `L` is `ℙⁿ⁻²`, of positive dimension.  Suppose `f` is the composite of a locally finite succession whose centers are points.
Each center is a closed discrete set of points, and its image in `X` (under a proper morphism) is closed and discrete; by local
finiteness the union `C` of these images is closed and countable, and over `X - C` every step, hence the composite, is an
isomorphism.  But `L - C` is non-empty, and `f` is not an isomorphism over any point of `L`. -/
@[blueprint "prop:0.6-point-blowup-fails-an"
  (statement := /-- The same statement for $\dim(X)\ge3$ is false (p.~149), analytic case: for every $n\ge3$ there are a
    non-singular analytic $\mathbf C$-space $X$ of dimension $n$ and a proper morphism $X'\to X$ with $X'$ non-singular which is a
    modification and is not obtained by a locally finite succession of monoidal transformations whose centers are points. Not
    proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def PointBlowupFactorizationFailsFromThreeAn : Prop := ∀ n : ℕ, 3 ≤ n → ¬ PointBlowupFactorizationAnOfDim n

/-- "In fact, it can be easily derived from the following fact" (p. 149), analytic case: the theorem of footnote 23 gives the
affirmative answer to (F) for reduced analytic `ℂ`-spaces with `dim(X₁) = dim(X₂) = 2`.

> For dim(X₁) = dim(X₂) = 2, we have an affirmative answer to question (F), hence, to (F′). In fact, it can be easily derived
> from the following fact: Theorem.²³ … (p. 149)

The claim names its input (the dimension-two theorem, analytic case): argued by the paper from it; not proved here.  The algebraic
half is `QuestionFDimTwoFromZariski` (`Hironaka/Ch0/ZariskiSpace.lean`).  Formalization note: the input is the theorem with
locally finite successions (`PointBlowupFactorizationAn`), the conclusion the analytic (F) in dimension two
(`QuestionFDimTwoAn`, cited). -/
@[blueprint "prop:0.6-F-dim-two-from-zariski-an"
  (statement := /-- The affirmative answer to Question (F) for reduced analytic $\mathbf C$-spaces with
    $\dim(X_1)=\dim(X_2)=2$ can be easily derived from the theorem of footnote~23, analytic case
    (\cref{thm:0.6-zariski-dim-two-an}). (p.~149.) Not proved here: the claim names its input. -/)
  (latexEnv := "proposition")]
def QuestionFDimTwoFromZariskiAn : Prop := PointBlowupFactorizationAn → QuestionFDimTwoAn

end Hironaka

end
