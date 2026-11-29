/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticEquimultiplicity
public import Hironaka.Ch0.AnalyticMonoidal
public import Hironaka.Ch0.AnalyticVocabulary

/-!
# Ch. 0 §6 (pp. 146-149): the Zariski space of an analytic space, complete morphisms, (LU), (RS), Questions (F), (F′)

The analytic halves ("resp. reduced analytic `K`-spaces") of the statements of Ch. 0 §6, each a `def … : Prop` with its classification
(as for the algebraic statements); nothing is proved here.  The algebraic halves are in `Hironaka/Ch0/ZariskiSpace.lean`.  The definitions
of modifications, the class `𝔐(X)` and the Zariski space data are in `Hironaka/Ch0/AnalyticVocabulary.lean`.

* the common refinement, existence, uniqueness, functoriality (as printed, false for non-dominant `g`, and corrected) of `𝔷(X)`;
* complete morphisms (existence-style identification of the Zariski spaces), the local uniformization theorem (cited, Zariski),
  (LU), (RS), the deduction of (RS) from (LU) given (F);
* Questions (F) and (F′), and their dimension-two cases.

The theorem of p. 149 (dimension two) and the statements of §7 are not here: they use the successions of §7.

Encodings common to the statements: analytic `K`-spaces are `LRSOver K`; the finite successions are `FiniteAnalyticSuccession`
(`Hironaka/Ch0/AnalyticEquimultiplicity.lean`); the dimension is the stalk Krull dimension; irreducibility is analytic.
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section

namespace Hironaka

/-! ### §6 (pp. 146-149): the Zariski space of an analytic space, complete morphisms, (LU), (RS), Questions (F), (F′) -/

/-- **Existence of a common refinement in `𝔐(X)`, analytic case** (p. 146; stated without proof or citation; not proved here): for
`(X₁, f₁), (X₂, f₂) ∈ 𝔐(X)` there is `(X₃, f₃) ∈ 𝔐(X)` such that the rational applications `f_i⁻¹ ∘ f₃` (`i = 1, 2`) are both
morphisms.

> For (X_1, f_1) ∈ 𝔐(X) and (X_2, f_2) ∈ 𝔐(X), there exists (X_3, f_3) ∈ 𝔐(X) such that the rational applications f_i⁻¹∘f_3
> (i = 1, 2) are both morphisms. (p. 146)

The algebraic alternative is `ExistsCommonModification`. -/
@[blueprint "thm:0.6-common-modification-an"
  (statement := /-- For $(X_1,f_1),(X_2,f_2)\in\mathfrak M(X)$, $X$ a reduced analytic $\mathbf K$-space, there exists $(X_3,f_3)
    \in\mathfrak M(X)$ such that the rational applications $f_i^{-1}\circ f_3$ ($i=1,2$) are both morphisms. (p.~146.) Not proved
    here: stated without proof. -/)
  (latexEnv := "theorem")]
def ExistsCommonModificationAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → ∀ m₁ m₂ : ModificationClassAn X,
    ∃ m₃ : ModificationClassAn X, m₁.InvCompIsMorphism m₃ ∧ m₂.InvCompIsMorphism m₃

/-- **Existence of the Zariski space, analytic case** (p. 146): for a reduced analytic `K`-space `X` there is a local-ringed space
`𝔷(X)` with morphisms `h(X', f)` having the properties (i) and (ii).

> We can prove that there exists a local-ringed space 𝔷(X) with morphisms h(X', f): 𝔷(X) → X' for (X', f) ∈ 𝔐(X), which has the
> following properties: (i) … (ii) … (pp. 146-147)

Deferred by the paper (fn. 2, p. 114); not proved here.  The algebraic alternative is `ExistsZariskiSpace`. -/
@[blueprint "thm:0.6-zariski-existence-an"
  (statement := /-- For a reduced analytic $\mathbf K$-space $X$ there exists a local-ringed space $\mathfrak Z(X)$ with morphisms
    $h(X',f)\colon\mathfrak Z(X)\to X'$ for $(X',f)\in\mathfrak M(X)$ with the properties (i) and (ii). (pp.~146--147.) Not
    proved here: deferred by the paper (fn.~2, p.~114). -/)
  (latexEnv := "theorem")]
def ExistsZariskiSpaceAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → ∃ Z : ZariskiSpaceDataAn X, Z.IsUniversal

/-- **Uniqueness of the Zariski space, analytic case** (p. 147; stated without proof; not proved here): `𝔷(X)` with the `h(X', f)` is
unique up to an isomorphism of `𝔷(X)`.  The algebraic alternative is `ZariskiSpaceUnique`. -/
@[blueprint "thm:0.6-zariski-unique-an"
  (statement := /-- We see that $\mathfrak Z(X)$ with $h(X',f)$ is unique up to an isomorphism of $\mathfrak Z(X)$: two data with
    (i) and (ii) are related by an isomorphism compatible with all $h(X',f)$. (p.~147.) Not proved here: stated without
    proof. -/)
  (latexEnv := "theorem")]
def ZariskiSpaceUniqueAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → ∀ Z Z' : ZariskiSpaceDataAn X, Z.IsUniversal →
    Z'.IsUniversal → ∃ e : Z.Z ≅ Z'.Z, ∀ m, Z.h m = e.hom ≫ Z'.h m

/-- "`k₀ = f ∘ k` on an open dense subset of `ℨ`" (p. 147), analytic case: for a rational application `f : X' ⤏ X` and morphisms
`k : ℨ → X'`, `k₀ : ℨ → X` of locally ringed spaces there are a representative `g` of `f`, an open dense subset `W` of `ℨ` and a lift
`l` of `k|_W` through the domain of `g` such that `g ∘ l = k₀|_W`.  Formalization note (encoding): as `Scheme.RationalMap.CompAgrees`. -/
@[blueprint "def:0.6-comp-agrees-an"
  (statement := /-- For a rational application $f\colon X'\dashrightarrow X$ and morphisms $k\colon\mathfrak Z\to X'$, $k_0\colon
    \mathfrak Z\to X$ of locally ringed spaces, $k_0=f\circ k$ on an open dense subset of $\mathfrak Z$ means: for some
    representative $g\colon X'|U\to X$ of $f$ and some open dense $W\subseteq\mathfrak Z$, $k|_W$ factors through $X'|U$ and $g$
    composed with the factorization is $k_0|_W$. (p.~147.) -/)
  (latexEnv := "definition")]
def CompAgreesAn {K : Type} [RCLike K] {X' X : LRSOver K} (f : RationalSApplication X' X) {Z : LocallyRingedSpace.{0}}
    (k : Z ⟶ X'.left) (k₀ : Z ⟶ X.left) : Prop :=
  ∃ (g : PartialSApplication X' X) (W : Opens Z) (_ : Dense (W : Set Z))
    (l : Z.restrict W.isOpenEmbedding ⟶ (overRestrict X' g.U).left),
    RationalSApplication.mk g = f ∧ l ≫ (overOfRestrict X' g.U).left = Z.ofRestrict W.isOpenEmbedding ≫ k ∧
      l ≫ g.hom.left = Z.ofRestrict W.isOpenEmbedding ≫ k₀

/-- **`h(X)` determines the other canonical morphisms, analytic case** (p. 147; stated without proof; not proved here): `h(X', f)` is
the unique morphism `k` with `h(X) = f ∘ k` on an open dense subset of `𝔷(X)`.  The algebraic alternative is `ZariskiHDeterminesOthers`. -/
@[blueprint "thm:0.6-zariski-h-determines-an"
  (statement := /-- This morphism $h(X)$ of $\mathfrak Z(X)$ to $X$ determines all the other morphisms $h(X',f)$ by the equality
    $h(X)=f\circ h(X',f)$, which makes sense in an open dense subset of $\mathfrak Z(X)$. (p.~147.) Not proved here: stated
    without proof. Formalization note (encoding): the reading of ``determines''. -/)
  (latexEnv := "theorem")]
def ZariskiHDeterminesOthersAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → ∀ Z : ZariskiSpaceDataAn X, Z.IsUniversal →
    ∀ (m : ModificationClassAn X) (k : Z.Z ⟶ m.X'.left) (k₀ : Z.Z ⟶ X.left),
      Z.IsCanonicalFor X (RationalSApplication.ofHom (𝟙 X)) k₀ → (CompAgreesAn m.f k k₀ ↔ k = Z.h m)

/-- **Functoriality of the Zariski space, analytic case, as printed** (p. 147; stated without proof; not proved here; **false in
general**): a morphism `g : Y → X` of reduced analytic `K`-spaces has a unique `𝔷(g) : 𝔷(Y) → 𝔷(X)` with `h(X) ∘ 𝔷(g) = g ∘ h(Y)`.

> If g: Y → X is a morphism of reduced algebraic B-schemes (resp. reduced analytic K-spaces), then we have a unique morphism
> 𝔷(g): 𝔷(Y) → 𝔷(X) such that h(X)∘𝔷(g) = g∘h(Y). (p. 147)

**Statement as printed (false for a non-dominant `g`).**  For `g : {0} → K²` the inclusion of the origin, `𝔷({0})` is a point and
the points of `𝔷(K²)` over `0` (two different points of the exceptional curve of the blow-up of the origin, lifted along every
proper modification) give two different morphisms `t` with `h(X) ∘ t = g ∘ h(Y)`; existence holds, uniqueness fails (the analytic
twin of the algebraic counterexample, `ZariskiFunctorial`; it uses the inverse-limit structure of `𝔷(X)`).  The corrected form is
`ZariskiFunctorialDominantAn`. -/
@[blueprint "thm:0.6-zariski-functorial-an"
  (statement := /-- If $g\colon Y\to X$ is a morphism of reduced analytic $\mathbf K$-spaces, then we have a unique morphism
    $\mathfrak Z(g)\colon\mathfrak Z(Y)\to\mathfrak Z(X)$ such that $h(X)\circ\mathfrak Z(g)=g\circ h(Y)$. (p.~147.) Not proved
    here: stated without proof. \textbf{Statement as printed (false in general):} for $g\colon\{0\}\to\mathbf K^2$ the origin, two
    different points of $\mathfrak Z(\mathbf K^2)$ over $0$ give two different morphisms $t$; see
    \cref{thm:0.6-zariski-functorial-dominant-an}. -/)
  (latexEnv := "theorem")]
def ZariskiFunctorialAn : Prop :=
  ∀ (K : Type) [RCLike K] (X Y : LRSOver K), IsReducedAnalyticSpace X → IsReducedAnalyticSpace Y →
    ∀ g : Y ⟶ X, ∀ (ZY : ZariskiSpaceDataAn Y) (ZX : ZariskiSpaceDataAn X), ZY.IsUniversal → ZX.IsUniversal →
      ∃! t : ZY.Z ⟶ ZX.Z, ∀ (hY : ZY.Z ⟶ Y.left) (hX : ZX.Z ⟶ X.left),
        ZY.IsCanonicalFor Y (RationalSApplication.ofHom (𝟙 Y)) hY →
        ZX.IsCanonicalFor X (RationalSApplication.ofHom (𝟙 X)) hX → t ≫ hX = hY ≫ g.left

/-- **Corrected form of `ZariskiFunctorialAn`, for a morphism mapping every irreducible component of `Y` dominantly onto an
irreducible component of `X`** (p. 147; stated, not proved; the correction of the paper's statement).

Corrected form of `ZariskiFunctorialAn` (false in general).  Formalization note (deviation: a hypothesis is added to the printed
statement): "every irreducible component of `Y` is mapped dominantly onto an irreducible component of `X`" is: for every
analytically irreducible component `C` of `Y` there is an irreducible component `C'` of `X` with `closure(g(C)) = C'`.  The algebraic
alternative is `ZariskiFunctorialDominant`. -/
@[blueprint "thm:0.6-zariski-functorial-dominant-an"
  (statement := /-- Let $g\colon Y\to X$ be a morphism of reduced analytic $\mathbf K$-spaces mapping every irreducible component
    of $Y$ dominantly onto an irreducible component of $X$. Then there is a unique morphism $\mathfrak Z(g)\colon\mathfrak Z(Y)
    \to\mathfrak Z(X)$ such that $h(X)\circ\mathfrak Z(g)=g\circ h(Y)$. (Corrected form of
    \cref{thm:0.6-zariski-functorial-an}, p.~147, which is false in general.) Not proved here: stated, not proved. -/)
  (latexEnv := "theorem")]
def ZariskiFunctorialDominantAn : Prop :=
  ∀ (K : Type) [RCLike K] (X Y : LRSOver K), IsReducedAnalyticSpace X → IsReducedAnalyticSpace Y →
    ∀ g : Y ⟶ X, (∀ C ∈ analyticIrreducibleComponents (Set.univ : Set Y.left),
        ∃ C' ∈ analyticIrreducibleComponents (Set.univ : Set X.left), closure (g.left.base '' C) = C') →
    ∀ (ZY : ZariskiSpaceDataAn Y) (ZX : ZariskiSpaceDataAn X), ZY.IsUniversal → ZX.IsUniversal →
      ∃! t : ZY.Z ⟶ ZX.Z, ∀ (hY : ZY.Z ⟶ Y.left) (hX : ZX.Z ⟶ X.left),
        ZY.IsCanonicalFor Y (RationalSApplication.ofHom (𝟙 Y)) hY →
        ZX.IsCanonicalFor X (RationalSApplication.ofHom (𝟙 X)) hX → t ≫ hX = hY ≫ g.left

/-- **`𝔷(g)` is an isomorphism for a proper modification `g`, analytic case** (p. 147; stated without proof; not proved here).  The
algebraic alternative is `ZariskiProperModificationIso`. -/
@[blueprint "thm:0.6-zariski-proper-modification-iso-an"
  (statement := /-- If $g$ is a proper modification of reduced analytic $\mathbf K$-spaces, then $\mathfrak Z(g)$ is an isomorphism
    of local-ringed spaces. (p.~147.) Not proved here: stated without proof. -/)
  (latexEnv := "theorem")]
def ZariskiProperModificationIsoAn : Prop :=
  ∀ (K : Type) [RCLike K] (X Y : LRSOver K), IsReducedAnalyticSpace X → IsReducedAnalyticSpace Y →
    ∀ g : Y ⟶ X, (RationalSApplication.ofHom g).IsProperModification →
      ∀ (ZY : ZariskiSpaceDataAn Y) (ZX : ZariskiSpaceDataAn X), ZY.IsUniversal → ZX.IsUniversal →
        ∀ t : ZY.Z ⟶ ZX.Z, (∀ (hY : ZY.Z ⟶ Y.left) (hX : ZX.Z ⟶ X.left),
          ZY.IsCanonicalFor Y (RationalSApplication.ofHom (𝟙 Y)) hY →
          ZX.IsCanonicalFor X (RationalSApplication.ofHom (𝟙 X)) hX → t ≫ hX = hY ≫ g.left) → IsIso t

/-- **The canonical isomorphism `𝔷(g)` for an arbitrary proper modification, analytic case** (p. 147; stated without proof; not
proved here).  The algebraic alternative is `ZariskiCanonicalIso`. -/
@[blueprint "thm:0.6-zariski-canonical-iso-an"
  (statement := /-- In fact, a canonical isomorphism $\mathfrak Z(g)$ is obtained for an arbitrary proper modification $g$, not
    necessarily a morphism. (p.~147.) Formalization note (encoding): the unique isomorphism $t$ with $h(X)\circ t=g\circ h(Y)$ on
    an open dense subset. Not proved here: stated without proof. -/)
  (latexEnv := "theorem")]
def ZariskiCanonicalIsoAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → ∀ m : ModificationClassAn X,
    ∀ (ZY : ZariskiSpaceDataAn m.X') (ZX : ZariskiSpaceDataAn X), ZY.IsUniversal → ZX.IsUniversal →
      ∃! t : ZY.Z ⟶ ZX.Z, IsIso t ∧ ∀ (hY : ZY.Z ⟶ m.X'.left) (hX : ZX.Z ⟶ X.left),
        ZY.IsCanonicalFor m.X' (RationalSApplication.ofHom (𝟙 m.X')) hY →
        ZX.IsCanonicalFor X (RationalSApplication.ofHom (𝟙 X)) hX → CompAgreesAn m.f hY (t ≫ hX)

/-! ### Complete morphisms (p. 147) -/

/-- A morphism `f : X' → X` of analytic `K`-spaces *induces an isomorphism of the restrictions to open dense subsets* (pp. 147-148):
there are open dense `U ⊆ X'`, `V ⊆ X` with `f(U) ⊆ V` such that `f|_U : U → V` is an isomorphism. -/
def InducesIsoOnDenseOpensAn {K : Type} [RCLike K] {X' X : LRSOver K} (f : X' ⟶ X) : Prop :=
  ∃ (U : Opens X'.left) (V : Opens X.left), Dense (U : Set X'.left) ∧ Dense (V : Set X.left) ∧
    ∃ h : U ≤ (Opens.map f.left.base).obj V,
      IsIso (restrictLift X'.left h ≫ restrictMapLift X.left X'.left f.left V)

/-- A 4ple `(U, X̄', f̄, j)` of condition (ii) of "complete" for a morphism `f : X' → X` of preanalytic `K`-spaces (p. 147).

Formalization note (encoding): as `CompleteFourple`: `U` open dense in `X'` (the condition `x' ∈ U` is not a field), `X̄'` a reduced
preanalytic `K`-space, `f̄ : X̄' → X` a proper morphism (`IsProperMorphismPreanalytic`), `j : X'|U → X̄'` inducing an isomorphism onto
the restriction of `X̄'` to an open dense subset `O`, with `f̄ ∘ j = f|_U`. -/
structure CompleteFourpleAn {K : Type} [RCLike K] {X' X : LRSOver K} (f : X' ⟶ X) where
  /-- The open dense subset `U` of `X'`. -/
  U : Opens X'.left
  /-- `U` is dense. -/
  dense_U : Dense (U : Set X'.left)
  /-- The space `X̄'`. -/
  Xb : LRSOver K
  /-- `X̄'` is a reduced preanalytic `K`-space. -/
  isPre : IsPreanalyticSpace Xb
  /-- `X̄'` is reduced. -/
  isReduced : Xb.left.IsReduced
  /-- The morphism `f̄`. -/
  fb : Xb ⟶ X
  /-- `f̄` is proper. -/
  isProper : IsProperMorphismPreanalytic fb.left
  /-- The morphism `j`. -/
  j : overRestrict X' U ⟶ Xb
  /-- The open dense subset of `X̄'` onto which `j` induces an isomorphism. -/
  O : Opens Xb.left
  /-- `O` is dense. -/
  dense_O : Dense (O : Set Xb.left)
  /-- The isomorphism `X'|U ≅ X̄'|O`. -/
  e : overRestrict X' U ≅ overRestrict Xb O
  /-- `j` is `e` followed by the inclusion. -/
  j_eq : j = e.hom ≫ overOfRestrict Xb O
  /-- `f̄ ∘ j = f|_U`. -/
  comp : j ≫ fb = overOfRestrict X' U ≫ f

namespace CompleteFourpleAn

variable {K : Type} [RCLike K] {X' X : LRSOver K} {f : X' ⟶ X}

/-- The restriction `X̄' | f̄⁻¹(V)` of the 4ple to the preimage of an open subset `V` of `X` (p. 147). -/
def restr (q : CompleteFourpleAn f) (V : Opens X.left) : LRSOver K :=
  overRestrict q.Xb ((Opens.map q.fb.left.base).obj V)

end CompleteFourpleAn

/-- The properties (i) and (ii) of a *complete* morphism (p. 147): the part of the definition that does not involve Zariski spaces.
(i) `f` is surjective; (ii) every point of `X'` lies in the open dense set of a 4ple. -/
def IsCompleteIAndIIAn {K : Type} [RCLike K] {X' X : LRSOver K} (f : X' ⟶ X) : Prop :=
  IsPreanalyticSpace X' ∧ IsPreanalyticSpace X ∧ X'.left.IsReduced ∧ X.left.IsReduced ∧
    Function.Surjective f.left.base ∧ ∀ x' : X'.left, ∃ q : CompleteFourpleAn f, x' ∈ q.U

/-- `f` is a *complete* morphism of reduced preanalytic `K`-spaces (p. 147), conditions (i), (ii) and (iii).

> Let us assume that X′ and X are both reduced. We then say that f is complete (or, X′ is complete over X by the morphism f), if
> the following conditions are satisfied: (i) The morphism f is surjective (i.e., so is the underlying continuous mapping), (ii)
> for every point x′ of X′, we can find a 4ple (U, X̄′, f̄, j) consisting of an open dense subset U of the underlying topological
> space of X′ which contains x′, a reduced algebraic B-prescheme (resp. reduced preanalytic K-space) X̄′, a proper morphism f̄: X̄′
> → X, and a morphism j: X′|U → X̄′ which induces an isomorphism of the same to the restriction of X̄′ to an open dense subset of
> its underlying topological space and such that f̄∘j = f|U; and (iii) every point x of X admits an open neighborhood V in the
> underlying topological space of X, such that X|V is an algebraic B-scheme (resp. an analytic K-space) and that, if we identify
> in a canonical way the Zariski spaces 𝔷(X̄′|f̄⁻¹(V)) for all 4ples (U, X̄′, f̄, j) of (ii) and call it 𝔷(X′|V), then the
> underlying topological space of 𝔷(X′|V) is equal to the union of h(X̄′|f̄⁻¹(V))⁻¹(j(U) ∩ f̄⁻¹(V)) for all (U, X̄′, f̄, j).
> (p. 147)

Formalization note (encoding; existence-style reading of "identify in a canonical way", as `IsComplete`): there are a locally ringed
space `ℨ(X′|V)` and, for every 4ple `q`, a Zariski space datum of `X̄′_q|f̄_q⁻¹(V)` with the property (ii) and an isomorphism `ι_q`, such
that the identifications are compatible with the canonical morphisms (on some open dense subset of `ℨ(X′|V)` both `h_q ∘ ι_q` and
`h_{q'} ∘ ι_{q'}` lift through `j_q` and `j_{q'}` to one and the same morphism to `X′`), and the underlying set of `ℨ(X′|V)` is the union
of the preimages of `j_q(U_q) ∩ f̄_q⁻¹(V)`.  The Zariski spaces of preanalytic spaces use the same datum as for reduced analytic spaces
(`ZariskiSpaceDataAn`, defined for every `K`-space; the paper defines `𝔷` only for reduced analytic spaces and uses it for
preanalytic ones, a tacit extension).  The algebraic alternative is `IsComplete`. -/
@[blueprint "def:0.6-complete-morphism-an"
  (statement := /-- A morphism $f\colon X'\to X$ of reduced preanalytic $\mathbf K$-spaces is \emph{complete} if (i) $f$ is
    surjective, (ii) for every point $x'$ of $X'$ there is a 4ple $(U,\bar X',\bar f,j)$ with $U$ open dense containing $x'$,
    $\bar X'$ a reduced preanalytic space, $\bar f\colon\bar X'\to X$ proper and $j\colon X'|U\to\bar X'$ inducing an isomorphism
    onto the restriction of $\bar X'$ to an open dense subset with $\bar f\circ j=f|U$, and (iii) every point $x$ of $X$ has an open
    neighbourhood $V$ with $X|V$ an analytic space such that, identifying the Zariski spaces
    $\mathfrak Z(\bar X'|\bar f^{-1}(V))$ canonically, the underlying space of $\mathfrak Z(X'|V)$ is the union of the
    $h(\bar X'|\bar f^{-1}(V))^{-1}(j(U)\cap\bar f^{-1}(V))$. (p.~147.) Formalization note (encoding): existence-style
    identification. -/)
  (latexEnv := "definition")]
def IsCompleteAn {K : Type} [RCLike K] {X' X : LRSOver K} (f : X' ⟶ X) : Prop :=
  IsCompleteIAndIIAn f ∧
  ∀ x : X.left, ∃ (V : Opens X.left) (_ : x ∈ V), IsAnalyticSpace (overRestrict X V) ∧
    ∃ (ZV : LocallyRingedSpace.{0}) (Zd : ∀ q : CompleteFourpleAn f, ZariskiSpaceDataAn (q.restr V))
      (ι : ∀ q : CompleteFourpleAn f, ZV ≅ (Zd q).Z),
      (∀ q, (Zd q).IsUniversal) ∧
      (∀ (q q' : CompleteFourpleAn f) (k : (Zd q).Z ⟶ (q.restr V).left) (k' : (Zd q').Z ⟶ (q'.restr V).left),
        (Zd q).IsCanonicalFor (q.restr V) (RationalSApplication.ofHom (𝟙 _)) k →
        (Zd q').IsCanonicalFor (q'.restr V) (RationalSApplication.ofHom (𝟙 _)) k' →
        ∃ (W : Opens ZV) (_ : Dense (W : Set ZV))
          (l : ZV.restrict W.isOpenEmbedding ⟶ (overRestrict X' q.U).left)
          (l' : ZV.restrict W.isOpenEmbedding ⟶ (overRestrict X' q'.U).left),
          l ≫ (overOfRestrict X' q.U).left = l' ≫ (overOfRestrict X' q'.U).left ∧
          l ≫ q.j.left = ZV.ofRestrict W.isOpenEmbedding ≫ (ι q).hom ≫ k ≫
            (overOfRestrict q.Xb ((Opens.map q.fb.left.base).obj V)).left ∧
          l' ≫ q'.j.left = ZV.ofRestrict W.isOpenEmbedding ≫ (ι q').hom ≫ k' ≫
            (overOfRestrict q'.Xb ((Opens.map q'.fb.left.base).obj V)).left) ∧
      ∀ z : ZV, ∃ (q : CompleteFourpleAn f) (k : (Zd q).Z ⟶ (q.restr V).left),
        (Zd q).IsCanonicalFor (q.restr V) (RationalSApplication.ofHom (𝟙 _)) k ∧
        (overOfRestrict q.Xb ((Opens.map q.fb.left.base).obj V)).left.base (k.base ((ι q).hom.base z)) ∈
          Set.range q.j.left.base

/-! ### The local uniformization theorem, (LU) and (RS), analytic case (pp. 147-148) -/

/-- **The local uniformization theorem of Zariski [24], analytic `ℂ`-case** (pp. 147-148; cited, Zariski [24]; not proved here).

> THEOREM. Let X be a reduced algebraic B-scheme (resp. a reduced analytic C-space), where B is a field of characteristic zero.
> Let x be a point of X. Then there exist an open neighborhood V of x in the underlying topological space of X, a non-singular
> algebraic B-prescheme (resp. a non-singular preanalytic C-space) X′, and a morphism f: X′ → X|V which is complete and induces an
> isomorphism of their restrictions to some open dense subsets. (pp. 147-148)

Formalization notes (encoding): as `LocalUniformization`; `X|V` is `overRestrict X V`.  The analogous theorem for analytic
`ℝ`-spaces, which the paper only mentions ("we omit this", p. 148), is not stated: no statement is printed.  The theorem is also (LU)
for analytic spaces (the paper changes the algebraic statement only: "we require that V contain all the points of X for the algebraic
case", p. 148), see `LUAn`.  Cited (Zariski [24]; the analytic case is as printed); not proved here. -/
@[blueprint "thm:0.6-local-uniformization-an"
  (statement := /-- Let $X$ be a reduced analytic $\mathbf C$-space and $x$ a point of $X$. Then there exist an open neighbourhood
    $V$ of $x$, a non-singular preanalytic $\mathbf C$-space $X'$, and a morphism $f\colon X'\to X|V$ which is complete and induces
    an isomorphism of their restrictions to some open dense subsets. (pp.~147--148.) Not proved here: cited (Zariski
    [24]). -/)
  (latexEnv := "theorem")]
def LocalUniformizationAn : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → ∀ x : X.left,
    ∃ (V : Opens X.left) (_ : x ∈ V) (X' : LRSOver ℂ) (f : X' ⟶ overRestrict X V),
      IsPreanalyticSpace X' ∧ X'.left.IsNonsingular ∧ IsCompleteAn f ∧ InducesIsoOnDenseOpensAn f

/-- **(LU)** (p. 148), analytic case: the local uniformization theorem for analytic `ℂ`-spaces (for them the theorem is not
modified: the requirement that `V` contain all points is for the algebraic case only). -/
@[blueprint "def:0.6-LU-an"
  (statement := /-- (LU), analytic case: the local uniformization theorem for reduced analytic $\mathbf C$-spaces (p.~148: ``we
    require that $V$ contain all the points of $X$ for the algebraic case''). -/)
  (latexEnv := "definition")]
def LUAn : Prop := LocalUniformizationAn

/-- **(RS)** (p. 148), analytic case: (LU) with `X'` an analytic `ℂ`-space.

> By requiring that X′ be an algebraic B-scheme (resp. an analytic C-space) in (LU), we obtain a statement which we shall denote
> by (RS). (p. 148)

Not asserted in general by the paper (it is a statement, as `RS`); a `Prop`. -/
@[blueprint "def:0.6-RS-an"
  (statement := /-- (RS), analytic case: (LU) with $X'$ an analytic $\mathbf C$-space. (p.~148.) -/)
  (latexEnv := "definition")]
def RSAn : Prop :=
  ∀ X : LRSOver ℂ, IsReducedAnalyticSpace X → ∀ x : X.left,
    ∃ (V : Opens X.left) (_ : x ∈ V) (X' : LRSOver ℂ) (f : X' ⟶ overRestrict X V),
      IsAnalyticSpace X' ∧ X'.left.IsNonsingular ∧ IsCompleteAn f ∧ InducesIsoOnDenseOpensAn f

/-! ### Questions (F) and (F′), analytic case (pp. 148-149) -/

namespace ZariskiSpaceDataAn

/-- `k : Z' → W` is the canonical morphism `h(W, f)` when the Zariski space `Z.Z` is identified with `Z'` by `ι` (p. 148: "`𝔷 =
𝔷(X₁) = 𝔷(X₂)`, the Zariski spaces canonically identified"). -/
def IsCanonicalVia {K : Type} [RCLike K] {X : LRSOver K} (Z : ZariskiSpaceDataAn X) {Z' : LocallyRingedSpace.{0}}
    (ι : Z' ≅ Z.Z) (W : LRSOver K) (f : RationalSApplication W X) (k : Z' ⟶ W.left) : Prop :=
  Z.IsCanonicalFor W f (ι.inv ≫ k)

end ZariskiSpaceDataAn

namespace FiniteAnalyticSuccession

variable {K : Type} [RCLike K]

/-- The property `P` holds at every stage of a succession, for the center of the stage `W` and the composite `W ⟶ X₀` of the earlier
monoidal transformations. -/
def AllStages {X₀ : LRSOver K} (P : ∀ (W : LRSOver K), IdealSheaf W.left → (W ⟶ X₀) → Prop) :
    ∀ {W Y : LRSOver K}, FiniteAnalyticSuccession W Y → (W ⟶ X₀) → Prop
  | _, _, nil _, _ => True
  | _, _, @cons _ _ _ _ J t rest, c => P _ J c ∧ rest.AllStages P (t.f ≫ c)

/-- Every center of the succession is a coherent sheaf of ideals whose set of points is nowhere dense. -/
def NowhereDenseCenters : ∀ {X Y : LRSOver K}, FiniteAnalyticSuccession X Y → Prop
  | _, _, nil _ => True
  | _, _, @cons _ _ _ _ J _ rest => J.IsCoherent ∧ IsNowhereDense J.zeroSet ∧ rest.NowhereDenseCenters

/-- Every center of the succession is a non-singular analytic subspace. -/
def HasNonsingularCenters : ∀ {X Y : LRSOver K}, FiniteAnalyticSuccession X Y → Prop
  | _, _, nil _ => True
  | _, _, @cons _ _ _ _ J _ rest => J.IsCoherent ∧ J.subspace.IsNonsingular ∧ rest.HasNonsingularCenters

end FiniteAnalyticSuccession

/-- `f'` is the *canonical rational application* `X₁' ⤏ X₂'` determined by `f : X₁ ⤏ X₂` and the morphisms `g_i : X_i' → X_i`
(pp. 148-149): the composite `g₂⁻¹ ∘ f ∘ g₁`.  Formalization note (encoding): as `IsCanonicalApplication`. -/
def IsCanonicalApplicationAn {K : Type} [RCLike K] {X₁ X₂ Y₁ Y₂ : LRSOver K} (g₁ : Y₁ ⟶ X₁) (g₂ : Y₂ ⟶ X₂)
    (f : RationalSApplication X₁ X₂) (f' : RationalSApplication Y₁ Y₂) : Prop :=
  ∃ (a : RationalSApplication Y₁ X₂) (g₂inv : RationalSApplication X₂ Y₂),
    RationalSApplication.IsComposite (RationalSApplication.ofHom g₁) f a ∧
    RationalSApplication.IsInverseOf g₂inv (RationalSApplication.ofHom g₂) ∧ RationalSApplication.IsComposite a g₂inv f'

/-- The data of Question (F): `𝔷` is identified with `𝔷(X₁)` and `𝔷(X₂)` by `ι₁, ι₂`, and the identification is the canonical
isomorphism for the proper modification `f` (`h₂ = f ∘ h₁` on an open dense subset). -/
def ZariskiIdentifiedAn {K : Type} [RCLike K] {X₁ X₂ : LRSOver K} (f : RationalSApplication X₁ X₂)
    {Z : LocallyRingedSpace.{0}} (Z₁ : ZariskiSpaceDataAn X₁) (Z₂ : ZariskiSpaceDataAn X₂) (ι₁ : Z ≅ Z₁.Z)
    (ι₂ : Z ≅ Z₂.Z) : Prop :=
  Z₁.IsUniversal ∧ Z₂.IsUniversal ∧
    ∀ (h₁ : Z ⟶ X₁.left) (h₂ : Z ⟶ X₂.left),
      Z₁.IsCanonicalVia ι₁ X₁ (RationalSApplication.ofHom (𝟙 X₁)) h₁ →
      Z₂.IsCanonicalVia ι₂ X₂ (RationalSApplication.ofHom (𝟙 X₂)) h₂ → CompAgreesAn f h₁ h₂

/-- The conclusion of Question (F) for the data `(f, 𝔷, G, U₁, U₂, h₁, h₂)`: there are morphisms `X_i' → X_i` obtained by finite
successions of monoidal transformations with nowhere dense centers `D_{ij}` which have the properties (1) and (2).

Formalization notes (encoding): as `HasFSuccessions`: the subject of "no multiple points" is the center `D_{ij}` (a point of the subspace
of `D_{ij}` is simple, `LocallyRingedSpace.IsSimpleAt` of the subspace), at the points in `h_{ij}(G) ∩ f_{ij}⁻¹(U_i)`. -/
def HasFSuccessionsAn {K : Type} [RCLike K] {X₁ X₂ : LRSOver K} (f : RationalSApplication X₁ X₂)
    {Z : LocallyRingedSpace.{0}} (Z₁ : ZariskiSpaceDataAn X₁) (Z₂ : ZariskiSpaceDataAn X₂) (ι₁ : Z ≅ Z₁.Z)
    (ι₂ : Z ≅ Z₂.Z) (G : Set Z) (U₁ : Opens X₁.left) (U₂ : Opens X₂.left) (h₁ : Z ⟶ X₁.left) (h₂ : Z ⟶ X₂.left) : Prop :=
  ∃ (Y₁ Y₂ : LRSOver K) (s₁ : FiniteAnalyticSuccession X₁ Y₁) (s₂ : FiniteAnalyticSuccession X₂ Y₂),
    s₁.NowhereDenseCenters ∧ s₂.NowhereDenseCenters ∧
    s₁.AllStages (fun W J c => ∃ k : Z ⟶ W.left,
      Z₁.IsCanonicalVia ι₁ W (RationalSApplication.ofHom c) k ∧
        ∀ y : J.subspace, J.subspaceHom.base y ∈ k.base '' G → c.left.base (J.subspaceHom.base y) ∈ U₁ →
          J.subspace.IsSimpleAt y) (𝟙 X₁) ∧
    s₂.AllStages (fun W J c => ∃ k : Z ⟶ W.left,
      Z₂.IsCanonicalVia ι₂ W (RationalSApplication.ofHom c) k ∧
        ∀ y : J.subspace, J.subspaceHom.base y ∈ k.base '' G → c.left.base (J.subspaceHom.base y) ∈ U₂ →
          J.subspace.IsSimpleAt y) (𝟙 X₂) ∧
    ∃ (f' : RationalSApplication Y₁ Y₂) (f'inv : RationalSApplication Y₂ Y₁) (h₁' : Z ⟶ Y₁.left) (h₂' : Z ⟶ Y₂.left),
      IsCanonicalApplicationAn s₁.composite s₂.composite f f' ∧ RationalSApplication.IsInverseOf f'inv f' ∧
      Z₁.IsCanonicalVia ι₁ Y₁ (RationalSApplication.ofHom s₁.composite) h₁' ∧
      Z₂.IsCanonicalVia ι₂ Y₂ (RationalSApplication.ofHom s₂.composite) h₂' ∧
      ∀ z ∈ G, h₁.base z ∈ U₁ → h₂.base z ∈ U₂ → h₁'.base z ∈ f'.domain ∧ h₂'.base z ∈ f'inv.domain

/-- **Question (F)** (p. 148), analytic case, for the pairs `(X₁, X₂)` whose dimensions satisfy `D` (the dimension of an analytic
space is the supremum of the stalk Krull dimensions): has it an affirmative answer?

> Question (F). Let f: X_1 → X_2 be a proper modification (not necessarily a morphism) of reduced algebraic B-schemes (resp.
> reduced analytic C-spaces). Let 𝔷 = 𝔷(X_1) = 𝔷(X_2), the Zariski spaces canonically identified. Let h_i = h(X_i): 𝔷 → X_i be
> the canonical morphisms for i = 1, 2. Let G be a quasi-compact (resp. compact) subset of the underlying topological space of 𝔷.
> Let U_i be an open subset of the underlying topological space of X_i such that X_i|U_i is non-singular, for i = 1, 2. We assume
> that G ⊂ h_1⁻¹(U_1) ∪ h_2⁻¹(U_2). Then we ask if there exist morphisms X_i′ → X_i (i = 1, 2) obtained by finite successions of
> monoidal transformations X_{ij+1} → X_{ij} with centers D_{ij}, nowhere dense in X_{ij}, which have the following properties: (1)
> D_{ij} has no multiple points contained in h_{ij}(G) ∩ f_{ij}⁻¹(U_i), … for all (i, j); and (2) for every point z of G such that
> h_i(z) ∈ U_i for i = 1, 2, the canonical rational application f′: X_1′ → X_2′ is defined at h_1′(z) as well as f′⁻¹ at h_2′(z), …
> (pp. 148-149)

Formalization notes (encoding): as `QuestionFOfDim`; `G` is compact; reduced analytic `ℂ`-spaces; `X_i|U_i` non-singular is that the
restriction has regular stalks; a question, "the answer is affirmative"; not proved here. -/
@[blueprint "def:0.6-question-F-of-dim-an"
  (statement := /-- \textbf{Question (F), analytic case.} Let $f\colon X_1\to X_2$ be a proper modification of reduced analytic
    $\mathbf C$-spaces, $\mathfrak Z=\mathfrak Z(X_1)=\mathfrak Z(X_2)$ canonically identified, $G$ a compact subset of
    $\mathfrak Z$, $U_i$ open in $X_i$ with $X_i|U_i$ non-singular and $G\subset h_1^{-1}(U_1)\cup h_2^{-1}(U_2)$. Do there exist
    morphisms $X_i'\to X_i$ obtained by finite successions of monoidal transformations with nowhere dense centers $D_{ij}$ such
    that (1) $D_{ij}$ has no multiple points in $h_{ij}(G)\cap f_{ij}^{-1}(U_i)$ and (2) for every point $z$ of $G$ with
    $h_i(z)\in U_i$ the canonical rational application $f'$ is defined at $h_1'(z)$ and $f'^{-1}$ at $h_2'(z)$? (pp.~148--149.)
    Formalization note (encoding): the affirmative answer is stated, for pairs of dimensions satisfying a predicate. Question:
    not proved here. -/)
  (latexEnv := "definition")]
def QuestionFOfDimAn (D : WithBot ℕ∞ → Prop) : Prop :=
  ∀ (X₁ X₂ : LRSOver ℂ), IsReducedAnalyticSpace X₁ → IsReducedAnalyticSpace X₂ → D X₁.left.dim → D X₂.left.dim →
    ∀ f : RationalSApplication X₁ X₂, f.IsProperModification →
    ∀ (Z : LocallyRingedSpace.{0}) (Z₁ : ZariskiSpaceDataAn X₁) (Z₂ : ZariskiSpaceDataAn X₂) (ι₁ : Z ≅ Z₁.Z)
      (ι₂ : Z ≅ Z₂.Z), ZariskiIdentifiedAn f Z₁ Z₂ ι₁ ι₂ →
    ∀ G : Set Z, IsCompact G → ∀ (U₁ : Opens X₁.left) (U₂ : Opens X₂.left),
      (overRestrict X₁ U₁).left.IsNonsingular → (overRestrict X₂ U₂).left.IsNonsingular →
      ∀ (h₁ : Z ⟶ X₁.left) (h₂ : Z ⟶ X₂.left),
        Z₁.IsCanonicalVia ι₁ X₁ (RationalSApplication.ofHom (𝟙 X₁)) h₁ →
        Z₂.IsCanonicalVia ι₂ X₂ (RationalSApplication.ofHom (𝟙 X₂)) h₂ →
        G ⊆ h₁.base ⁻¹' (U₁ : Set X₁.left) ∪ h₂.base ⁻¹' (U₂ : Set X₂.left) →
        HasFSuccessionsAn f Z₁ Z₂ ι₁ ι₂ G U₁ U₂ h₁ h₂

/-- **Question (F)** (p. 148), analytic case, without a restriction on the dimension: has it an affirmative answer?  Posed as a
question, not asserted. -/
@[blueprint "def:0.6-question-F-an"
  (statement := /-- Question (F), analytic case, without a restriction on the dimension. (p.~148.) Question: not proved
    here. -/)
  (latexEnv := "definition")]
def QuestionFAn : Prop := QuestionFOfDimAn fun _ => True

/-- **Question (F), analytic case, dimension two** (p. 149: "For dim(X₁) = dim(X₂) = 2, we have an affirmative answer to question
(F), hence, to (F′)"; cited, Zariski [27] and, in the complex case, Hopf (fn. 23); not proved here): the answer to (F) is affirmative
for reduced analytic `ℂ`-spaces of dimension two.  The algebraic alternative is `QuestionFDimTwo`; the derivation from the theorem
of p. 149 ("it can be easily derived from the following fact") is `QuestionFDimTwoFromZariskiAn`, stated with that theorem
(`Hironaka/Ch0/AnalyticMainTheorems3.lean`, where the analytic successions of §7 are available). -/
@[blueprint "prop:0.6-F-dim-two-an"
  (statement := /-- For $\dim(X_1)=\dim(X_2)=2$ we have an affirmative answer to question (F) for reduced analytic
    $\mathbf C$-spaces. (p.~149.) Not proved here: cited (Zariski [27]; fn.~23: Hopf). -/)
  (latexEnv := "proposition")]
def QuestionFDimTwoAn : Prop := QuestionFOfDimAn fun d => d = 2

/-- **Question (F′)** (p. 149), analytic case, for the pairs whose dimensions satisfy `D`: has it an affirmative answer?

> Question (F′). Let f: X_1 → X_2 be a proper modification as in question (F). We assume that both X_1 and X_2 are non-singular and
> that, especially in the analytic case, X_1 and hence X_2 are compact. Can one find a proper modification h_i: X_i′ → X_i for each
> i, which is obtained by a finite succession of monoidal transformations with non-singular centers, such that the rational
> application h_2⁻¹∘f∘h_1 is an isomorphism of X_1′ to X_2′? (p. 149)

Formalization notes (encoding): as `QuestionFPrimeOfDim`: `X_1` compact (and `X_2`, "hence"; asserted for both here), the proper
modifications `h_i` are the composites of the successions, `h₂⁻¹ ∘ f ∘ h₁` is `IsCanonicalApplicationAn`, "isomorphism" an
isomorphism over `ℂ` whose class is that rational application.  A question; not proved here. -/
@[blueprint "def:0.6-question-F-prime-of-dim-an"
  (statement := /-- \textbf{Question (F$'$), analytic case.} Let $f\colon X_1\to X_2$ be a proper modification of non-singular
    compact analytic $\mathbf C$-spaces. Can one find proper modifications $h_i\colon X_i'\to X_i$ obtained by finite
    successions of monoidal transformations with non-singular centers such that the rational application $h_2^{-1}\circ f\circ h_1$
    is an isomorphism of $X_1'$ to $X_2'$? (p.~149.) Question: not proved here. -/)
  (latexEnv := "definition")]
def QuestionFPrimeOfDimAn (D : WithBot ℕ∞ → Prop) : Prop :=
  ∀ (X₁ X₂ : LRSOver ℂ), IsReducedAnalyticSpace X₁ → IsReducedAnalyticSpace X₂ → X₁.left.IsNonsingular →
    X₂.left.IsNonsingular → CompactSpace X₁.left → CompactSpace X₂.left → D X₁.left.dim → D X₂.left.dim →
    ∀ f : RationalSApplication X₁ X₂, f.IsProperModification →
      ∃ (Y₁ Y₂ : LRSOver ℂ) (s₁ : FiniteAnalyticSuccession X₁ Y₁) (s₂ : FiniteAnalyticSuccession X₂ Y₂),
        s₁.HasNonsingularCenters ∧ s₂.HasNonsingularCenters ∧ IsReducedAnalyticSpace Y₁ ∧ IsReducedAnalyticSpace Y₂ ∧
        (RationalSApplication.ofHom s₁.composite).IsProperModification ∧
        (RationalSApplication.ofHom s₂.composite).IsProperModification ∧
        ∃ f' : RationalSApplication Y₁ Y₂, IsCanonicalApplicationAn s₁.composite s₂.composite f f' ∧
          ∃ e : Y₁ ≅ Y₂, RationalSApplication.ofHom e.hom = f'

/-- **Question (F′)** (p. 149), analytic case, without a restriction on the dimension: has it an affirmative answer? -/
@[blueprint "def:0.6-question-F-prime-an"
  (statement := /-- Question (F$'$), analytic case. (p.~149.) Question: not proved here. -/)
  (latexEnv := "definition")]
def QuestionFPrimeAn : Prop := QuestionFPrimeOfDimAn fun _ => True

/-- **Question (F′), analytic case, dimension two** (p. 149: "For dim(X₁) = dim(X₂) = 2, we have an affirmative answer to question
(F), hence, to (F′)"; cited, Zariski [27], Hopf (fn. 23); not proved here). -/
@[blueprint "prop:0.6-F-prime-dim-two-an"
  (statement := /-- For $\dim(X_1)=\dim(X_2)=2$ we have an affirmative answer to question (F$'$) for compact analytic
    $\mathbf C$-spaces. (p.~149.) Not proved here: cited (Zariski [27]; fn.~23: Hopf). -/)
  (latexEnv := "proposition")]
def QuestionFPrimeDimTwoAn : Prop := QuestionFPrimeOfDimAn fun d => d = 2

/-- **(F′) is a special case of (F), analytic case** (p. 149: "As a special case of question (F), we ask the following"; stated
without argument; not proved here): an affirmative answer to (F) gives one to (F′).  The algebraic alternative is `QuestionFPrimeOfF`. -/
@[blueprint "prop:0.6-F-prime-special-case-an"
  (statement := /-- (F$'$) is a special case of (F), analytic case: an affirmative answer to (F) gives one to (F$'$).
    (p.~149: ``As a special case of question (F), we ask''.) Not proved here: stated without argument. -/)
  (latexEnv := "proposition")]
def QuestionFPrimeOfFAn : Prop := QuestionFAn → QuestionFPrimeAn

/-- **(RS) from (LU) given (F), analytic case** (p. 148: "The deduction of (RS) from (LU) is immediate if the following question
is answered affirmatively"; argued, naming its input (F); not proved here): `(F) → (LU) → (RS)`.  The algebraic alternative is
`RSFromLUGivenF`. -/
@[blueprint "prop:0.6-RS-from-LU-given-F-an"
  (statement := /-- In the analytic case, the deduction of (RS) from (LU) is immediate if Question (F) is answered affirmatively.
    (p.~148.) Not proved here: the paper names the input (F) but prints no argument. -/)
  (latexEnv := "proposition")]
def RSFromLUGivenFAn : Prop := QuestionFAn → LUAn → RSAn

end Hironaka

end
