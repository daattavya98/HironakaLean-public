/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticSpacesClaims
public import Hironaka.Compat.OModulesRestrict
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Ch. 0 §1, footnote 10 (p. 121): Theorems A and B on an analytic `ℝ`-space

> It follows that the Theorems A and B hold for every coherent sheaf of modules on an analytic R-space.¹⁰ (p. 121)
> Footnote 10: This fact may be proved as follows: We first prove it for a real number space, then for every restriction of an
> analytic R-space to a relatively compact open subset (using the fact that such a restriction admits a proper imbedding into a
> real number space by means of Narasimhan [16]), and finally for a general analytic R-space (which, by definition, can be
> expressed as a countable increasing union of relatively compact open subspaces).

`AnalyticRSpaceTheoremsAB` (`Hironaka/Ch0/AnalyticSpacesClaims.lean`) is proved here along the three printed steps
(`analyticRSpaceTheoremsAB_of_footnoteTen`).  The statements it rests on enter as explicit hypotheses:

* stated without proof in the footnote: step 1, `RealNumberSpaceTheoremsAB` ("We first prove it for a real number space");
* cited (Narasimhan [16]): `NarasimhanProperEmbedding`;
* cited leaves of the theory of coherent analytic sheaves (the citations of §1, footnote 8, cover the theory as a whole):
  `AnalyticSpaceLocallyCompact`, `DirectImageSubspaceCoherent`, `CohomologyDirectImageSubspace`,
  `CohomologyIncreasingUnion`, `TheoremBImpliesTheoremA`;
* the step the footnote does not print: `RelativelyCompactExhaustionLimOne` (see below).

## The printed steps

1. A and B for `(Rⁿ, A_{Rⁿ})`: the hypothesis `RealNumberSpaceTheoremsAB`.
2. A and B for `X|U`, `U` relatively compact (`theoremsAB_restrict_of_isCompact_closure`): `X|U` is isomorphic to a closed
   analytic subspace `D` of some `Rᴺ` (Narasimhan); a coherent `F` on `X|U` has a coherent direct image `i_*F` on `Rᴺ`;
   Theorem A for `F` follows from Theorem A for `i_*F` (`steinTheoremA_of_subspace`: the sections of `i_*F` over `V′` are those
   of `F` over `i⁻¹(V′)`, and `O_{Rᴺ}` acts through `i`), and Theorem B from Theorem B for `i_*F` (the cohomology of a direct
   image under a closed embedding).
3. A and B for `X` (`analyticRSpaceTheoremsAB_of_footnoteTen`): `X` is the increasing union of relatively compact open
   subsets `U_n` (`exists_relativelyCompact_exhaustion`), B holds on each `X|U_n` by step 2, so `H^q(X, F) = 0` for `q > 0`
   by the cohomology of an increasing union, given `lim¹ Γ(U_n, F) = 0`; and A follows from B.

## The step the footnote does not print

The passage to the union in step 3 needs, for `q = 1`, that `lim¹ Γ(U_n, F) = 0`: given sections `s_n` of `F` over `U_n`,
there are sections `t_n` with `s_n = t_n − t_{n+1}|U_n`.  The footnote says nothing about it.  It is not a formal
consequence of Theorems A and B on the `U_n` (for complex spaces the same passage fails: an increasing union of open subsets
biholomorphic to a ball need not be a Stein space, J. E. Fornæss, Math. Ann. 223 (1976)), so it needs a property of
real-analytic spaces that the footnote does not state.  It is the hypothesis `RelativelyCompactExhaustionLimOne` here; it is
true, because Theorem B holds on `X` (the conclusion of the footnote, known by other means) and `lim¹ Γ(U_n, F)` injects into
`H¹(X, F)`.  It is not a side lemma: once step 2 gives `H¹(U_n, F) = 0`, the exact sequence of `CohomologyIncreasingUnion`
gives `H¹(X, F) ≅ lim¹ Γ(U_n, F)`, so the hypothesis is equivalent to `H¹(X, F) = 0` for every coherent `F`, the degree-1 part of
Theorem B on `X`.  What the proof derives from it is the rest: `H^q(X, F) = 0` for `q ≥ 2`, and Theorem A.

## Steps not printed and proved here (gaps filled)

* The exhaustion by relatively compact open subsets: from local compactness and countability at infinity
  (`exists_relativelyCompact_exhaustion`; the paper's "by definition").
* The transfer of Theorem A along the inclusion of a closed analytic subspace (`steinTheoremA_of_subspace`).
* The restriction of a coherent sheaf to an open subset is coherent (`isCoherent_pullback_of_isOpenImmersion`).
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

noncomputable section

namespace Hironaka

/-! ### `lim¹` of the sections over an increasing sequence of open sets -/

/-- `lim¹ Γ(U_n, F) = 0` for an increasing sequence of open sets `U_n`: for every family of sections `s_n` of `F` over `U_n`
there is a family `t_n` with `s_n = t_n − t_{n+1}|U_n` (the cokernel of `∏ Γ(U_n, F) → ∏ Γ(U_n, F)`,
`(t_n) ↦ (t_n − t_{n+1}|U_n)`, vanishes). -/
def LimOneVanishes {X : LocallyRingedSpace.{0}} (F : OModules X) (U : ℕ → Opens X) (hU : ∀ n, U n ≤ U (n + 1)) : Prop :=
  ∀ s : ∀ n, F.val.obj (op (U n)), ∃ t : ∀ n, F.val.obj (op (U n)),
    ∀ n, s n = t n - (show F.val.obj (op (U n)) from (F.val.map (homOfLE (hU n)).op).hom (t (n + 1)))

/-! ### The hypotheses -/

/-- **Step 1 of footnote 10**: Theorems A and B hold for every coherent sheaf of modules on a real number space
`(Rⁿ, A_{Rⁿ})`.

> We first prove it for a real number space, … (p. 121, footnote 10)

Stated without proof in the footnote; assumed, as in the paper (the main text says that the whole fact "follows" from
Grauert's theorem on Stein neighbourhoods, p. 121, without the derivation).  Truth: H. Cartan, *Variétés analytiques
réelles et variétés analytiques complexes*, Bull. Soc. Math. France 85 (1957), Théorème 3, for every real-analytic manifold;
`Rⁿ` is one. -/
@[blueprint "prop:0.S1-theorems-ab-real-number-space"
  (statement := /-- Theorems A and B hold for every coherent sheaf of modules on the real number space
    $(\mathbf R^n,A_{\mathbf R^n})$. (p.~121, footnote~10: ``We first prove it for a real number space''.) Not proved here:
    stated without proof in the footnote; assumed. -/)
  (latexEnv := "proposition")]
def RealNumberSpaceTheoremsAB : Prop :=
  ∀ n : ℕ, SteinTheoremA (analyticModel ℝ n) ∧ SteinTheoremB (analyticModel ℝ n)

/-- **Narasimhan's embedding, as used in footnote 10**: the restriction of an analytic `ℝ`-space to a relatively compact open
subset admits a proper imbedding into a real number space, i.e. is `ℝ`-isomorphic to a closed analytic subspace of some
`(Rᴺ, A_{Rᴺ})`.

> … then for every restriction of an analytic R-space to a relatively compact open subset (using the fact that such a
> restriction admits a proper imbedding into a real number space by means of Narasimhan [16]), … (p. 121, footnote 10)

Cited (Narasimhan [16]); not proved here.  Formalization note (encoding): "a proper imbedding into a real number space" is an
`ℝ`-isomorphism onto a closed analytic subspace, as in `GrauertEmbedding` (p. 121); "relatively compact" is that the closure
is compact.  Truth: in a complexification `(Y, f)` of `X` (Bruhat–Whitney [3], `BruhatWhitney`), `f(U)` is closed in the open set
`W = Y ∖ f(X ∖ U)`; by Grauert's theorem (`GrauertSteinNeighbourhoods`, applied to `X|U`) `f(U)` has a Stein neighbourhood
inside `W` and inside a relatively compact open set, hence of bounded embedding dimension, in which `f(U)` is closed; it
embeds properly in some `Cᴺ` (Narasimhan [16]; for spaces with nilpotents, K.-W. Wiegmann, Math. Z. 1966), and the real and
imaginary parts of the embedding, restricted to the real points, give the closed embedding into `R²ᴺ`. -/
@[blueprint "thm:0.S1-narasimhan-embedding"
  (statement := /-- The restriction of an analytic $\mathbf R$-space to a relatively compact open subset is
    $\mathbf R$-isomorphic to a closed analytic subspace of some $(\mathbf R^N,A_{\mathbf R^N})$. (Narasimhan [16]; p.~121,
    footnote~10.) Not proved here: cited. -/)
  (latexEnv := "theorem")]
def NarasimhanProperEmbedding : Prop :=
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → ∀ U : Opens X.left, IsCompact (closure (U : Set X.left)) →
    ∃ (N : ℕ) (D : AnalyticSubspace (analyticModel ℝ N)), Nonempty (X.restrict U ≅ D.toLRSOver)

/-- **An analytic `ℝ`-space is locally compact.**  Used tacitly by footnote 10 ("which, by definition, can be expressed as a
countable increasing union of relatively compact open subspaces"): countability at infinity (condition (ii), p. 120) gives
such a union only together with local compactness.

Cited leaf (the citations of §1, footnote 8, cover the theory of coherent analytic sheaves as a whole); not proved here.
Truth: a local analytic `ℝ`-space `(S(I), (A_G/I)|S(I))` has for underlying space the common zero set of finitely many
analytic functions on the open set `G ⊆ Rⁿ`, a closed subset of a locally compact space. -/
@[blueprint "prop:0.S1-analytic-locally-compact"
  (statement := /-- The underlying topological space of an analytic $\mathbf R$-space is locally compact. (Used tacitly in
    footnote~10, p.~121.) Not proved here: a cited fact of the theory of analytic spaces. -/)
  (latexEnv := "proposition")]
def AnalyticSpaceLocallyCompact : Prop :=
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → LocallyCompactSpace X.left

/-- **The direct image of a coherent sheaf under the inclusion of a closed analytic subspace of `Rᴺ` is coherent.**  Used
tacitly in step 2 of footnote 10 (the coherent sheaf on `X|U` is carried to `Rᴺ` by the proper imbedding).

Cited leaf (the theory of coherent analytic sheaves, cited as a whole in §1); not proved here.  Formalization note
(encoding): the inclusion is `e.hom ≫ D.incl` for an `ℝ`-isomorphism
`e` onto the closed analytic subspace `D`; "coherent" is finite presentation, as everywhere.  Truth: the direct image under a
closed embedding is exact, `i_*O_D = O/I` with `I` coherent is of finite presentation, and so is the cokernel of a map of
finite sums of copies of it; outside the closed support the direct image vanishes. -/
@[blueprint "prop:0.S1-direct-image-subspace-coherent"
  (statement := /-- If $i\colon X\to\mathbf R^N$ is an isomorphism onto a closed analytic subspace followed by its inclusion
    and $F$ is a coherent sheaf of modules on $X$, then $i_*F$ is a coherent sheaf of modules on
    $(\mathbf R^N,A_{\mathbf R^N})$. (Used tacitly in footnote~10, p.~121.) Not proved here: a cited fact of the theory. -/)
  (latexEnv := "proposition")]
def DirectImageSubspaceCoherent : Prop :=
  ∀ (N : ℕ) (D : AnalyticSubspace (analyticModel ℝ N)) (X : LRSOver ℝ) (e : X ≅ D.toLRSOver) (F : OModules X.left),
    (RModule.mk X.left F).IsCoherent →
      (RModule.mk (analyticModel ℝ N).left ((OModules.pushforward (e.hom ≫ D.incl).left).obj F)).IsCoherent

/-- **The cohomology of the direct image under a closed embedding.**  If `H^q(Rᴺ, i_*F) = 0` then `H^q(X, F) = 0`, for `i` an
isomorphism onto a closed analytic subspace followed by its inclusion.  Used tacitly in step 2 of footnote 10 (Theorem B is
carried back from `Rᴺ` to `X|U`).

Cited leaf (the theory of coherent analytic sheaves, cited as a whole in §1); not proved here.  Truth: the inclusion
of the support of `O/I` is a closed embedding (the support of `O/I` is closed for every sheaf of ideals: `I_x = O_x` is an
open condition), so `i_*` is exact and preserves flabby sheaves, and
`H^q(Rᴺ, i_*G) ≅ H^q(X, G)` for every abelian sheaf `G` (R. Godement, *Topologie algébrique et théorie des faisceaux*,
II.4.9.1); `Hironaka.cohomology` is the derived-functor cohomology of the underlying abelian sheaf. -/
@[blueprint "prop:0.S1-cohomology-direct-image-subspace"
  (statement := /-- If $i\colon X\to\mathbf R^N$ is an isomorphism onto a closed analytic subspace followed by its inclusion,
    $F$ a sheaf of modules on $X$ and $H^q(\mathbf R^N,i_*F)=0$, then $H^q(X,F)=0$. (Used tacitly in footnote~10, p.~121.)
    Not proved here: a cited fact of sheaf theory. -/)
  (latexEnv := "proposition")]
def CohomologyDirectImageSubspace : Prop :=
  ∀ (N : ℕ) (D : AnalyticSubspace (analyticModel ℝ N)) (X : LRSOver ℝ) (e : X ≅ D.toLRSOver) (F : OModules X.left)
    (q : ℕ), Subsingleton (cohomology (analyticModel ℝ N).left ((OModules.pushforward (e.hom ≫ D.incl).left).obj F) q) →
      Subsingleton (cohomology X.left F q)

/-- **The cohomology of an increasing union of open sets.**  If `X` is the union of an increasing sequence of open sets `U_n`,
`H^q(U_n, F) = 0` for all `n` and `q > 0`, and `lim¹ Γ(U_n, F) = 0`, then `H^q(X, F) = 0` for `q > 0`.  Used tacitly in
step 3 of footnote 10 ("finally for a general analytic R-space (which … can be expressed as a countable increasing union of
relatively compact open subspaces)").

Cited leaf (the theory of coherent analytic sheaves, cited as a whole in §1); not proved here.  Formalization note
(encoding): `H^q(U_n, F)` is the cohomology of the restriction of
`F` to the open subspace `X|U_n`.  Truth: the exact sequences `0 → lim¹ H^{q-1}(U_n, F) → H^q(X, F) → lim H^q(U_n, F) → 0`
(the cohomology of a countable increasing union of open sets; M. Kashiwara and P. Schapira, *Sheaves on Manifolds*,
Prop. 2.7.1 and its proof), and `H^q(X|U_n, F|U_n) = H^q(U_n, F)`. -/
@[blueprint "prop:0.S1-cohomology-increasing-union"
  (statement := /-- If $X$ is the union of an increasing sequence of open subsets $U_n$, $F$ is a sheaf of modules on $X$ with
    $H^q(U_n,F)=0$ for all $n$ and $q>0$, and $\varprojlim^1\Gamma(U_n,F)=0$, then $H^q(X,F)=0$ for $q>0$. (Used tacitly
    in footnote~10, p.~121.) Not proved here: a cited fact of sheaf theory. -/)
  (latexEnv := "proposition")]
def CohomologyIncreasingUnion : Prop :=
  ∀ (X : LocallyRingedSpace.{0}) (F : OModules X) (U : ℕ → Opens X) (hU : ∀ n, U n ≤ U (n + 1)), (⨆ n, U n) = ⊤ →
    (∀ n q, 0 < q → Subsingleton (cohomology (X.restrict (U n).isOpenEmbedding)
      ((OModules.pullback (X.ofRestrict (U n).isOpenEmbedding)).obj F) q)) →
    LimOneVanishes F U hU → ∀ q, 0 < q → Subsingleton (cohomology X F q)

/-- **The passage to the union in step 3 of footnote 10, for `q = 1`**: if an analytic `ℝ`-space `X` is the union of an
increasing sequence of relatively compact open subsets `U_n` and `F` is a coherent sheaf of modules on `X`, then
`lim¹ Γ(U_n, F) = 0`.

> … and finally for a general analytic R-space (which, by definition, can be expressed as a countable increasing union of
> relatively compact open subspaces). (p. 121, footnote 10)

Not printed: the footnote passes from the `U_n` to their union without an argument, and this is the part of the passage that
Theorems A and B on the `U_n` do not give (see the module docstring); assumed here, as an explicit hypothesis, so that the rest
of the footnote is proved.  Given step 2 and `CohomologyIncreasingUnion` it is equivalent to `H¹(X, F) = 0` for every coherent
`F`: the degree-1 part of Theorem B on `X`.  Truth: Theorem B holds on `X` (Cartan, loc. cit., for manifolds; for analytic `ℝ`-spaces with
singularities by the Stein neighbourhoods of a complexification, Grauert [5] and Bruhat–Whitney [3] as extended by the paper),
and `lim¹ Γ(U_n, F)` injects into `H¹(X, F)` by the exact sequence recalled in `CohomologyIncreasingUnion`. -/
@[blueprint "prop:0.S1-exhaustion-lim-one"
  (statement := /-- If an analytic $\mathbf R$-space $X$ is the union of an increasing sequence of relatively compact open
    subsets $U_n$ and $F$ is a coherent sheaf of modules on $X$, then $\varprojlim^1\Gamma(U_n,F)=0$: for all sections
    $s_n\in\Gamma(U_n,F)$ there are $t_n\in\Gamma(U_n,F)$ with $s_n=t_n-t_{n+1}|U_n$. (Footnote~10, p.~121: not printed;
    needed for the passage to the union.) Not proved here: assumed. -/)
  (latexEnv := "proposition")]
def RelativelyCompactExhaustionLimOne : Prop :=
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → ∀ (U : ℕ → Opens X.left) (hU : ∀ n, U n ≤ U (n + 1)),
    (∀ n, IsCompact (closure (U n : Set X.left))) → (⨆ n, U n) = ⊤ →
      ∀ F : OModules X.left, (RModule.mk X.left F).IsCoherent → LimOneVanishes F U hU

/-- **Theorem B implies Theorem A** on an analytic `ℝ`-space.  Used tacitly in step 3 of footnote 10 (the footnote proves
"it", Theorems A and B, for the union, without saying how A is obtained there).

Cited leaf (H. Cartan's derivation of Theorem A from Theorem B, Séminaire Cartan 1951/52); not proved here.  Truth:
for `x ∈ X` the sheaf `m_x F` is coherent (the ideal of a point is coherent and `O_X` is coherent, Cartan [4]), so
`H¹(X, m_x F) = 0` and `Γ(X, F) → F_x / m_x F_x` is onto; `F_x` is a finite module over the noetherian local ring `O_{X,x}`,
so by Nakayama's lemma global sections generate `F_x`, and an equality of germs holds on a neighbourhood. -/
@[blueprint "prop:0.S1-theorem-b-implies-a"
  (statement := /-- On an analytic $\mathbf R$-space, Theorem~B for every coherent sheaf of modules implies Theorem~A for every
    coherent sheaf of modules. (Used tacitly in footnote~10, p.~121.) Not proved here: a cited fact of the theory
    (Cartan). -/)
  (latexEnv := "proposition")]
def TheoremBImpliesTheoremA : Prop :=
  ∀ X : LRSOver ℝ, IsAnalyticSpace X → SteinTheoremB X → SteinTheoremA X

/-! ### Step 2: relatively compact open subsets -/

/-- Gap filled (step 2 of footnote 10): the underlying map of the inclusion of an analytic subspace is an embedding (it is
the inclusion of the subspace `S ⊆ Y` of the support). -/
theorem analyticSubspace_incl_isInducing {K : Type} [RCLike K] {Y : LRSOver K} (D : AnalyticSubspace Y) :
    Topology.IsInducing D.incl.left.base :=
  Topology.IsEmbedding.subtypeVal.isInducing

/-- Gap filled (step 2 of footnote 10): the underlying map of an isomorphism of `K`-local-ringed spaces is a homeomorphism,
in particular an embedding. -/
theorem iso_left_base_isInducing {K : Type} [RCLike K] {X Z : LRSOver K} (e : X ≅ Z) :
    Topology.IsInducing e.hom.left.base := by
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have : IsIso (LocallyRingedSpace.forgetToTop.map e.hom.left) := inferInstance
  exact (TopCat.homeoOfIso (asIso (LocallyRingedSpace.forgetToTop.map e.hom.left))).isInducing

/-- Gap filled (step 2 of footnote 10): the conclusion of Theorem A for `F` follows from that for the direct image `f_*F`
along a morphism `f` of locally ringed spaces whose underlying map is an embedding: the sections of `f_*F` over `V′` are
those of `F` over `f⁻¹(V′)`, every open subset of the source is such an `f⁻¹(U′)`, and `O_Y` acts through `f`. -/
theorem steinTheoremA_conclusion_of_pushforward {Y X : LocallyRingedSpace.{0}} (f : X ⟶ Y)
    (hf : Topology.IsInducing f.base) (F : OModules X)
    (h : ∀ (U' : Opens Y) (y : Y) (_ : y ∈ U') (s : ((OModules.pushforward f).obj F).val.obj (op U')),
      ∃ (V : Opens Y) (hV : V ≤ U') (_ : y ∈ V) (r : ℕ)
        (g : Fin r → ((OModules.pushforward f).obj F).val.obj (op ⊤))
        (a : Fin r → (ringCatSheaf Y).obj.obj (op V)),
        (((OModules.pushforward f).obj F).val.map (homOfLE hV).op).hom s =
          ∑ i, a i • ((((OModules.pushforward f).obj F).val.map (homOfLE le_top : V ⟶ ⊤).op).hom (g i))) :
    ∀ (U : Opens X) (x : X) (_ : x ∈ U) (s : F.val.obj (op U)),
      ∃ (V : Opens X) (hV : V ≤ U) (_ : x ∈ V) (r : ℕ) (g : Fin r → F.val.obj (op ⊤))
        (a : Fin r → (ringCatSheaf X).obj.obj (op V)),
        (F.val.map (homOfLE hV).op).hom s =
          ∑ i, a i • ((F.val.map (homOfLE le_top : V ⟶ ⊤).op).hom (g i)) := by
  intro U x hx s
  obtain ⟨U', rfl⟩ : ∃ U' : Opens Y, (Opens.map f.base).obj U' = U := by
    obtain ⟨t, ht, h2⟩ := hf.isOpen_iff.1 U.isOpen
    exact ⟨⟨t, ht⟩, Opens.ext h2⟩
  obtain ⟨V', hV', hy, r, g, a, he⟩ := h U' (f.base x) hx s
  refine ⟨(Opens.map f.base).obj V', (Opens.map f.base).map (homOfLE hV') |>.le, hy, r, g,
    fun i => (f.c.app (op V')).hom (a i), ?_⟩
  exact he

/-- Gap filled (step 2 of footnote 10): Theorem A is carried back along an isomorphism onto a closed analytic subspace
followed by its inclusion `i`, for every coherent `F` whose direct image is coherent: the sections of `i_*F` over `V′` are
those of `F` over `i⁻¹(V′)`, every open subset of `X` is such an `i⁻¹(V′)` (`i` is an embedding), and `O_Y` acts on `i_*F`
through `i`. -/
theorem steinTheoremA_of_subspace {K : Type} [RCLike K] {Y X : LRSOver K} (D : AnalyticSubspace Y) (e : X ≅ D.toLRSOver)
    (hA : SteinTheoremA Y)
    (hcoh : ∀ F : OModules X.left, (RModule.mk X.left F).IsCoherent →
      (RModule.mk Y.left ((OModules.pushforward (e.hom ≫ D.incl).left).obj F)).IsCoherent) :
    SteinTheoremA X := by
  intro F hF U x hx s
  have hf : Topology.IsInducing (e.hom ≫ D.incl).left.base :=
    (analyticSubspace_incl_isInducing D).comp (iso_left_base_isInducing e)
  exact steinTheoremA_conclusion_of_pushforward (e.hom ≫ D.incl).left hf F
    (hA _ (hcoh F hF)) U x hx s

/-- **Step 2 of footnote 10**: Theorems A and B hold on the restriction of an analytic `ℝ`-space to a relatively compact open
subset.

> … then for every restriction of an analytic R-space to a relatively compact open subset (using the fact that such a
> restriction admits a proper imbedding into a real number space by means of Narasimhan [16]), … (p. 121, footnote 10)

Proved along the printed step from step 1 (`RealNumberSpaceTheoremsAB`), Narasimhan's embedding (`NarasimhanProperEmbedding`),
and the cited leaves `DirectImageSubspaceCoherent` and `CohomologyDirectImageSubspace`. -/
@[blueprint "prop:0.S1-theorems-ab-relatively-compact"
  (statement := /-- Theorems A and B hold for every coherent sheaf of modules on the restriction of an analytic
    $\mathbf R$-space to a relatively compact open subset. (p.~121, footnote~10.) -/)
  (proof := /-- By Narasimhan's embedding, $X|U$ is isomorphic to a closed analytic subspace of some
    $(\mathbf R^N,A_{\mathbf R^N})$; a coherent $F$ on $X|U$ has a coherent direct image $i_*F$ there. Theorem~A for $i_*F$
    (step~1) gives Theorem~A for $F$, since the sections of $i_*F$ over $V'$ are those of $F$ over $i^{-1}(V')$; Theorem~B
    for $i_*F$ gives Theorem~B for $F$ by the cohomology of a direct image under a closed embedding. -/)
  (proofUses := ["prop:0.S1-theorems-ab-real-number-space", "thm:0.S1-narasimhan-embedding",
    "prop:0.S1-direct-image-subspace-coherent", "prop:0.S1-cohomology-direct-image-subspace"])
  (latexEnv := "proposition")]
theorem theoremsAB_restrict_of_isCompact_closure (h1 : RealNumberSpaceTheoremsAB) (hN : NarasimhanProperEmbedding)
    (hcoh : DirectImageSubspaceCoherent) (hH : CohomologyDirectImageSubspace) (X : LRSOver ℝ) (hX : IsAnalyticSpace X)
    (U : Opens X.left) (hU : IsCompact (closure (U : Set X.left))) :
    SteinTheoremA (X.restrict U) ∧ SteinTheoremB (X.restrict U) := by
  obtain ⟨N, D, ⟨e⟩⟩ := hN X hX U hU
  refine ⟨steinTheoremA_of_subspace D e (h1 N).1 (hcoh N D _ e), ?_⟩
  intro F hF q hq
  exact hH N D _ e F q ((h1 N).2 _ (hcoh N D _ e F hF) q hq)

/-! ### Step 3: the countable increasing union -/

/-- Gap filled (step 3 of footnote 10, "which, by definition, can be expressed as a countable increasing union of relatively
compact open subspaces"): an analytic `ℝ`-space is the union of an increasing sequence of open subsets with compact closures,
from countability at infinity (condition (ii), p. 120) and local compactness (`AnalyticSpaceLocallyCompact`). -/
theorem exists_relativelyCompact_exhaustion (hlc : AnalyticSpaceLocallyCompact) (X : LRSOver ℝ) (hX : IsAnalyticSpace X) :
    ∃ (U : ℕ → Opens X.left) (_ : ∀ n, U n ≤ U (n + 1)),
      (∀ n, IsCompact (closure (U n : Set X.left))) ∧ (⨆ n, U n) = ⊤ := by
  have : LocallyCompactSpace X.left := hlc X hX
  have : SigmaCompactSpace X.left := hX.1.2
  have : T2Space X.left := hX.2
  let Kx := CompactExhaustion.choice X.left
  refine ⟨fun n => ⟨interior (Kx n), isOpen_interior⟩, fun n => interior_mono (Kx.subset_succ n), fun n => ?_, ?_⟩
  · exact (Kx.isCompact n).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (Kx.isCompact n).isClosed)
  · refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨n, hn⟩ := Kx.exists_mem x
    exact Opens.mem_iSup.2 ⟨n + 1, Kx.subset_interior_succ n hn⟩

/-- **Footnote 10**: Theorems A and B hold for every coherent sheaf of modules on an analytic `ℝ`-space
(`AnalyticRSpaceTheoremsAB`), proved along the three steps of the footnote.

> It follows that the Theorems A and B hold for every coherent sheaf of modules on an analytic R-space.¹⁰ … ¹⁰ This fact may
> be proved as follows: We first prove it for a real number space, then for every restriction of an analytic R-space to a
> relatively compact open subset (using the fact that such a restriction admits a proper imbedding into a real number space
> by means of Narasimhan [16]), and finally for a general analytic R-space (which, by definition, can be expressed as a
> countable increasing union of relatively compact open subspaces). (p. 121)

Proved along the printed steps.  Hypotheses: step 1 (`RealNumberSpaceTheoremsAB`, stated without proof); Narasimhan's
embedding (cited); the cited leaves `AnalyticSpaceLocallyCompact`, `DirectImageSubspaceCoherent`,
`CohomologyDirectImageSubspace`, `CohomologyIncreasingUnion`, `TheoremBImpliesTheoremA`; and the step the footnote does not
print, `RelativelyCompactExhaustionLimOne`. -/
theorem analyticRSpaceTheoremsAB_of_footnoteTen (h1 : RealNumberSpaceTheoremsAB) (hN : NarasimhanProperEmbedding)
    (hlc : AnalyticSpaceLocallyCompact) (hcoh : DirectImageSubspaceCoherent) (hH : CohomologyDirectImageSubspace)
    (hU : CohomologyIncreasingUnion) (hlim : RelativelyCompactExhaustionLimOne) (hBA : TheoremBImpliesTheoremA) :
    AnalyticRSpaceTheoremsAB := by
  intro X hX
  obtain ⟨U, hmono, hcpt, hcov⟩ := exists_relativelyCompact_exhaustion hlc X hX
  have hB : SteinTheoremB X := by
    intro F hF q hq
    refine hU X.left F U hmono hcov (fun n q' hq' => ?_) (hlim X hX U hmono hcpt hcov F hF) q hq
    exact (theoremsAB_restrict_of_isCompact_closure h1 hN hcoh hH X hX (U n) (hcpt n)).2 _
      (@OModules.isCoherent_pullback_of_isOpenImmersion _ _ _
        (LocallyRingedSpace.IsOpenImmersion.ofRestrict _ (U n).isOpenEmbedding) F hF) q' hq'
  exact ⟨hBA X hX hB, hB⟩

end Hironaka

end
