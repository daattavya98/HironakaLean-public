/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Architect
public import Hironaka.Ch0.Generalities
public import Hironaka.Ch0.QuestionE
public import Hironaka.Statements

/-!
# Ch. 0 §5 (pp. 139-142): five side remarks on rational applications, the graph, and the weak transform

The paper makes five remarks in passing, without proof and without reference, in the algebraic case:

> We shall only consider the case in which `X` is reduced, so that `X'` is necessarily reduced for every monoidal
> transformation `h` as above.  (p. 139)

> The assumption that `f` is proper may be replaced by the weaker one that the projection of `X × Y` to `X` induces a
> proper morphism of the graph of `f` to `X`.  For instance, the latter is satisfied (but not in general the former) by an
> arbitrary rational application of `X` into a proper `B`-scheme (resp. a compact analytic `K`-space) `Y`.  (In general, a
> `B`-scheme is said to be proper if the structural morphism of itself to `Spec(B)` is proper.)  However, we gain nothing at
> all by weakening the assumption in this manner.  In fact, in general, the question about `f` is equivalent to the question
> about the corresponding rational application of `X` to the graph of `f`.  (p. 140)

> The number `d` can be one if the morphism of the graph of `f` to `X` is obtained by a monoidal transformation of `X`.
> We remark that the same translation of the problem can be done even in the analytic case if the morphism of the graph of
> `f` to `X` is obtained by a monoidal transformation of `X`.  (p. 141)

> Note that this transform is determined by the monoidal transformation (in other words, by the center) but not by the
> morphism.  (p. 142)

Each is stated here, for algebraic `B`-schemes, as a `def … : Prop` that is not proved: nothing in the project uses
these statements.  The analytic halves of the same sentences ("resp. a compact analytic `K`-space", "even in the analytic
case") are stated with the analytic foundations.  The facts the sentences use are the fact (\*) of p. 141
(`RationalApplication.exists_finite_system_domain_precomp_eq`, its conclusion `RationalApplication.StarProperty`), Question
(E) (`RationalApplication.EliminatesIndeterminacy`), the weak transform (`Subscheme.weakTransform`) and the proper
rational applications of p. 139 (`Scheme.RationalMap.IsProperApplication`).

Encodings common to the statements:

* "algebraic `B`-scheme" is `IsAlgebraicSchemeOver` (a separated scheme of finite type over `Spec B`, pp. 118-119) in the
  first two statements, and a scheme with a morphism `pX : X ⟶ Spec B` locally of finite type, quasi-compact and separated
  (`B` a field) in the others, as in `question_E`; "algebraic scheme" in the last statement is `IsAlgebraicScheme` (p. 151),
  the setting of the weak transform of Ch. III;
* **the graph of `f`** (not defined in the paper for a rational application that is not proper): a closed subscheme `T`
  of the product `X ×_S Y` such that, for a representative `g : X | U → Y` of `f`, the first projection induces an
  isomorphism `T | p₁⁻¹(U) → X | U` and the second projection induces its composition with `g`: these are the conditions of
  p. 139 for "`f` is proper" without the requirement that the projections be proper (`IsGraphOf`).  "The projection of
  `X × Y` to `X` induces a proper morphism of the graph of `f` to `X`" is `IsProper (T.ι ≫ pullback.fst)`
  (`HasProperGraph`);
* "the corresponding rational application of `X` to the graph of `f`" is a rational application `f' : X ⤏ T` whose
  composition with the first projection is the identity rational application of `X` (this determines it: the first
  projection is an isomorphism over a dense open set).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Hironaka

/-! ### p. 139: the transform of a reduced scheme is reduced -/

/-- **p. 139: "`X'` is necessarily reduced"** (stated without proof or citation; not proved here): for a reduced algebraic
`B`-scheme `X`, a subscheme `D` whose set of points is nowhere dense and a monoidal transformation `h : X' → X` with
center `D`, the scheme `X'` is reduced.

> Let `f` be a rational application of algebraic `B`-schemes (resp. analytic `K`-spaces) from `X` to `Y`.  Let `D` be an
> algebraic subscheme (resp. an analytic subspace) of `X`, and `h : X' → X` the monoidal transformation of `X` with center
> `D`.  If the set of points of `D` is nowhere dense in the underlying topological space of `X`, then we get a unique
> rational application `f'` of `X'` to `Y` which is the composition `f ∘ h` … We shall only consider the case in which `X`
> is reduced, so that `X'` is necessarily reduced for every monoidal transformation `h` as above.  (p. 139)

Formalization notes (encoding): "as above" is read as a monoidal transformation whose center is nowhere dense (the
hypothesis of the preceding sentence); the statement is also true without it (the Rees algebra of a reduced ring is
reduced), but the paper's reading is kept.  "Algebraic `B`-scheme" is `IsAlgebraicSchemeOver` for a noetherian ring `B`;
"monoidal transformation with center `D`" is any `t : MonoidalTransformation X D`.

Stated without proof or citation (p. 139); not proved here.  Its truth was checked by hand (the blow-up is the `Proj` of
the Rees algebra, a subring of `A[t]`, locally on affine charts). -/
@[blueprint "prop:0.5-monoidal-reduced"
  (statement := /-- Let $X$ be a reduced algebraic $\mathbf B$-scheme and $h\colon X'\to X$ the monoidal transformation of
    $X$ with a center $D$ whose set of points is nowhere dense in $X$. Then $X'$ is reduced. (p.~139: ``We shall only
    consider the case in which $X$ is reduced, so that $X'$ is necessarily reduced for every monoidal transformation $h$
    as above.'') Formalization note (encoding): ``as above'' is read as a center that is nowhere dense. Not proved here:
    stated without proof (p.~139). -/)
  (latexEnv := "proposition")]
def MonoidalTransformationIsReduced : Prop :=
  ∀ (B : Type u) [CommRing B] [IsNoetherianRing B] (X : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B)),
    IsAlgebraicSchemeOver pX → AlgebraicGeometry.IsReduced X →
    ∀ D : Subscheme X, IsNowhereDense D.pts →
      ∀ t : MonoidalTransformation X D, AlgebraicGeometry.IsReduced t.X'

/-! ### pp. 139-140: the graph of a rational application -/

namespace RationalApplication

variable {X Y : Scheme.{u}}

/-- **The graph of a rational application** (p. 139-140; encoding): a closed subscheme `T` of the product `X ×_S Y` such
that, for a representative `g : X | U → Y` of `f` (`U` open dense), the first projection `p₁` induces an isomorphism
`T | p₁⁻¹(U) → X | U` and the second projection `p₂` induces the composition of this isomorphism and `g`.

> We say that a rational application `f` of `X` to `Y` is *proper*, if there exists an algebraic subscheme (or analytic
> subspace) `T` of the product `X × Y` (either in `𝒜l/B` or in `𝒜n/K`) and also a morphism `f : X | U → Y` belonging to
> the class `f` such that the projections `p₁` and `p₂` of `X × Y` to `X` and `Y` induce proper morphisms of `T`, and that
> `p₁` induces an isomorphism of `T | p₁⁻¹(U)` to `X | U` while `p₂` induces the composition of this isomorphism and the
> morphism `f : X | U → Y`.  (pp. 138-139)

The paper speaks of "the graph of `f`" (p. 140) without defining it for a rational application that is not proper.  The
encoding takes the subscheme `T` of the definition of "proper", without the requirement that the projections be proper, as
a graph of `f`; `f` is proper (`Scheme.RationalMap.IsProperApplication`) exactly when it has a graph whose two projections
are proper.  A graph exists and is the scheme-theoretic closure of the graph of a representative (for a separated target);
this is not asserted here.  Definition; no proof obligation. -/
@[blueprint "def:0.5-graph-of"
  (statement := /-- Let $f$ be a rational application of $X$ to $Y$ over $S$. A \emph{graph} of $f$ is a closed subscheme
    $T$ of the product $X\times_SY$ such that, for a morphism $g\colon X|U\to Y$ ($U$ open dense) belonging to the class
    $f$, the projection $p_1$ induces an isomorphism of $T|p_1^{-1}(U)$ to $X|U$ and $p_2$ induces the composition of this
    isomorphism and $g$. (pp.~139--140.) Formalization note (encoding): these are the conditions of the definition of
    ``proper'' (p.~139) without the requirement that $p_1,p_2$ induce proper morphisms of $T$. -/)
  (latexEnv := "definition")]
def IsGraphOf {S : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S) (f : X ⤏ Y)
    (T : Subscheme (pullback pX pY)) : Prop :=
  ∃ g : X.PartialMap Y, g.toRationalMap = f ∧
    IsIso ((T.ι ≫ pullback.fst pX pY) ∣_ g.domain) ∧
    ((T.ι ≫ pullback.fst pX pY) ∣_ g.domain) ≫ g.hom =
      ((T.ι ≫ pullback.fst pX pY) ⁻¹ᵁ g.domain).ι ≫ T.ι ≫ pullback.snd pX pY

/-- "The projection of `X × Y` to `X` induces a proper morphism of the graph of `f` to `X`" (p. 140): `f` has a graph `T`
(`IsGraphOf`) whose first projection `T → X` is proper (Mathlib `IsProper`; Grothendieck's sense).  Definition; no proof
obligation. -/
@[blueprint "def:0.5-has-proper-graph"
  (statement := /-- A rational application $f$ of $X$ to $Y$ has a \emph{proper graph over $X$} if it has a graph $T$
    (\cref{def:0.5-graph-of}) such that the projection $p_1$ induces a proper morphism $T\to X$. (p.~140: ``the projection
    of $X\times Y$ to $X$ induces a proper morphism of the graph of $f$ to $X$''.) -/)
  (latexEnv := "definition")]
def HasProperGraph {S : Scheme.{u}} (pX : X ⟶ S) (pY : Y ⟶ S) (f : X ⤏ Y) : Prop :=
  ∃ T : Subscheme (pullback pX pY), IsGraphOf pX pY f T ∧ IsProper (T.ι ≫ pullback.fst pX pY)

/-- **p. 140: the weaker assumption on `f`** (stated without proof or citation; not proved here).  Three assertions:
(1) a proper rational application has a graph whose first projection is proper (the assumption is weaker); (2) an arbitrary
rational application of an algebraic `B`-scheme `X` into a proper algebraic `B`-scheme `Y` has such a graph; (3) but in
general such an `f` is not proper (`Scheme.RationalMap.IsProperApplication`).

> The assumption that `f` is proper may be replaced by the weaker one that the projection of `X × Y` to `X` induces a
> proper morphism of the graph of `f` to `X`.  For instance, the latter is satisfied (but not in general the former) by an
> arbitrary rational application of `X` into a proper `B`-scheme (resp. a compact analytic `K`-space) `Y`.  (In general, a
> `B`-scheme is said to be proper if the structural morphism of itself to `Spec(B)` is proper.)  (p. 140)

Formalization notes (encoding): "the graph of `f`" is `IsGraphOf` (see there); "proper `B`-scheme" is
`IsProper pY` for the structure morphism; "`X` and `Y` algebraic `B`-schemes" is `IsAlgebraicSchemeOver` for a noetherian
ring `B`.  The assertion (1) is "weaker"; (2) is "for instance, the latter is satisfied"; (3) is "(but not in general
the former)", an existence of one rational application of a scheme into a proper scheme that is not proper (an open
immersion `𝔸¹ → ℙ¹` over a field: the graph is `𝔸¹`, whose second projection to `ℙ¹` is not proper).  The analytic half
("resp. a compact analytic `K`-space") is a separate statement.

Stated without proof or citation (p. 140); not proved here.  Its truth was checked by hand: for (2) the graph is the
scheme-theoretic closure of the graph of a representative and `T → X` is a closed subscheme of `X × Y → X`, which is
proper because `Y → Spec B` is. -/
@[blueprint "prop:0.5-graph-weaker-assumption"
  (statement := /-- (1) If a rational application $f$ of $X$ to $Y$ is proper, then the projection of $X\times Y$ to $X$
    induces a proper morphism of a graph of $f$ to $X$. (2) For an arbitrary rational application of an algebraic
    $\mathbf B$-scheme $X$ into a proper algebraic $\mathbf B$-scheme $Y$ this holds. (3) But not in general is such an
    $f$ proper. (p.~140: ``the weaker one \dots\ the latter is satisfied (but not in general the former) by an arbitrary
    rational application of $X$ into a proper $\mathbf B$-scheme''.) Formalization note (encoding): the graph is
    \cref{def:0.5-graph-of}; the analytic half (compact analytic $K$-space) is a separate statement. Not proved here:
    stated without proof (p.~140). -/)
  (latexEnv := "proposition")]
def GraphWeakerAssumption : Prop :=
  (∀ (S X Y : Scheme.{u}) (pX : X ⟶ S) (pY : Y ⟶ S) (f : X ⤏ Y),
      f.IsProperApplication pX pY → HasProperGraph pX pY f) ∧
  (∀ (B : Type u) [CommRing B] [IsNoetherianRing B] (X Y : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B))
      (pY : Y ⟶ Spec (CommRingCat.of B)), IsAlgebraicSchemeOver pX → IsAlgebraicSchemeOver pY → IsProper pY →
      ∀ f : X ⤏ Y, HasProperGraph pX pY f) ∧
  (∃ (B : Type u) (_ : CommRing B) (_ : IsNoetherianRing B) (X Y : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B))
      (pY : Y ⟶ Spec (CommRingCat.of B)), IsAlgebraicSchemeOver pX ∧ IsAlgebraicSchemeOver pY ∧ IsProper pY ∧
      ∃ f : X ⤏ Y, ¬ f.IsProperApplication pX pY)

/-- **Question (E) for one rational application `f` and one set `S₀`** (p. 140; the conclusion asked for): there is a finite
succession of monoidal transformations that satisfies (i), (ii), (iii) of Question (E) (`EliminatesIndeterminacy`) for
`f`, starting from `X₀ = X`.

> We then ask if there exists a finite succession of monoidal transformations `h_i : X_{i+1} → X_i` with centers `D_i` in
> `X_i`, where `0 ≦ i < r` and `X₀ = X`, such that if `S_{i+1} = h_i⁻¹(S_i)` for all `i`, then (i) `D_i` is irreducible and
> has no multiple points within a neighborhood of `S_i` in `X_i`; (ii) if `f_i` denotes the composition of `f` and those
> `h_j` with `j < i`, every point of `D_i` is a point of indeterminacy of `f_i`, and (iii) the domain of the definition of
> `f_r` contains `S_r`.  (p. 140)

The project proves the answer (`RationalApplication.question_E`, for a field of characteristic zero); this definition is
the proposition "the question has an affirmative answer for `f` and `S₀`" that the equivalence of p. 140 compares.
Definition; no proof obligation. -/
@[blueprint "def:0.5-question-E-for"
  (statement := /-- For a rational application $f$ of $X$ to $Y$ and a subset $S_0$ of $X$, \emph{Question~(E) has an
    affirmative answer for $f$ and $S_0$} if there exists a finite succession of monoidal transformations
    $h_i\colon X_{i+1}\to X_i$ with centers $D_i$, $X_0=X$, satisfying (i), (ii), (iii) of Question~(E) for $f$ and
    $S_0$ (\cref{def:0.5-eliminates-indeterminacy}). (p.~140.) -/)
  (latexEnv := "definition")]
def QuestionEFor (f : X ⤏ Y) (S₀ : Set X) : Prop :=
  ∃ (Xr : Scheme.{u}) (s : MonoidalSuccession X Xr),
    EliminatesIndeterminacy f (𝟙 X) (Scheme.Hom.PreimageDense.id X) S₀ s

/-- **p. 140: the question about `f` is equivalent to the question about the rational application to the graph**
(stated without proof or citation; not proved here): for a rational application `f` of a non-singular algebraic
`B`-scheme `X` to an algebraic `B`-scheme `Y`, a graph `T` of `f`, a rational application `f' : X ⤏ T` with `p₁ ∘ f' = id`
and a quasi-compact set `S₀`, Question (E) has an affirmative answer for `f` and `S₀` if and only if it has one for `f'` and
`S₀`.

> However, we gain nothing at all by weakening the assumption in this manner.  In fact, in general, the question about `f`
> is equivalent to the question about the corresponding rational application of `X` to the graph of `f`.  (p. 140)

Formalization notes (encoding): "the question about `f`" is `QuestionEFor f S₀` for every quasi-compact `S₀`; "the
corresponding rational application of `X` to the graph of `f`" is the rational application `f' : X ⤏ T` with
`f' ≫ (T → X) = 𝟙 X` as rational applications (`T` a graph in the sense of `IsGraphOf`; the rational application exists
since the first projection of `T` is an isomorphism over a dense open set, and it is unique).  `X` is non-singular and `B`
is a field, as in Question (E); `Y` and `T` are not assumed proper ("in general").  The paper does not say that the
hypothesis of Question (E) ("`f` is proper") is kept for `f'`; it is not needed to compare the two questions.

Stated without proof or citation (p. 140); not proved here.  Its truth was checked in outline only: a morphism `h` into `X`
from a reduced scheme has `f ∘ h` defined at a point if and only if `f' ∘ h` is, because `T` is closed in `X × Y`. -/
@[blueprint "prop:0.5-question-E-graph"
  (statement := /-- Let $X$ be a non-singular algebraic $\mathbf B$-scheme, $f$ a rational application of $X$ to an
    algebraic $\mathbf B$-scheme $Y$, $T$ a graph of $f$ and $f'$ the rational application of $X$ to $T$ with
    $p_1\circ f'=\mathrm{id}_X$. For every quasi-compact subset $S_0$ of $X$, Question~(E) has an affirmative answer for
    $f$ and $S_0$ if and only if it has one for $f'$ and $S_0$. (p.~140: ``in general, the question about $f$ is
    equivalent to the question about the corresponding rational application of $X$ to the graph of $f$''.)
    Formalization note (encoding): the graph is \cref{def:0.5-graph-of}; $f'$ is determined by $p_1\circ f'=\mathrm{id}$.
    Not proved here: stated without proof (p.~140). -/)
  (latexEnv := "proposition")]
def QuestionEIffGraph : Prop :=
  ∀ (B : Type u) [Field B] (X Y : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B)) (pY : Y ⟶ Spec (CommRingCat.of B))
    [LocallyOfFiniteType pX] [QuasiCompact pX] [IsSeparated pX]
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY],
    X.IsNonsingular →
    ∀ (f : X ⤏ Y) (T : Subscheme (pullback pX pY)), IsGraphOf pX pY f T →
      ∀ f' : X ⤏ T.toScheme, f'.compHom (T.ι ≫ pullback.fst pX pY) = Scheme.Hom.toRationalMap (𝟙 X) →
        ∀ S₀ : Set X, IsCompact S₀ → (QuestionEFor f S₀ ↔ QuestionEFor f' S₀)

/-! ### p. 141: the fact (\*) with a single sheaf of ideals -/

/-- **p. 141: "The number `d` can be one"** (stated without proof or citation; not proved here): in the fact (\*), if the
morphism of the graph of `f` to `X` is a monoidal transformation of `X` with center `D`, the system of (\*) can be taken to
be the single sheaf of ideals `J = D` of the center.

> The number `d` can be one if the morphism of the graph of `f` to `X` is obtained by a monoidal transformation of `X`.
> (p. 141)

and, at the end of the preceding paragraph (p. 140): "If `f⁻¹` is a morphism obtained by a monoidal transformation of `X`
with center `D`, then the elimination of points of indeterminacy of `f` can be translated into what we call the
trivialization of a coherent sheaf of ideals `J` on `X`, where `J` is the sheaf of ideals defining the subscheme `D` of
`X`."

Formalization notes (encoding): (\*) is stated in the project for a field `B` of characteristic zero
(`StarProperty`, `exists_finite_system_domain_precomp_eq`); the printed (\*) (p. 141) has no such hypothesis ("a non-singular
algebraic `B`-scheme `X` … another algebraic `B`-scheme `Y`", `f` proper), so this remark is stated only in that range, with `X`
non-singular and `f` proper; "the morphism of the graph of `f` to `X` is obtained by a monoidal transformation of `X`" is: for a
graph `T` of `f` and a monoidal transformation `t : X' → X` with center `D`, an isomorphism `T ≅ X'` over `X` (`e.hom ≫ t.f`
is the first projection of `T`); "`d = 1`" with `J₁` the sheaf of ideals of `D`, as p. 140 says, is `StarProperty pX f
(fun _ : Fin 1 => D)`; (\*) asks the sheaves of ideals to be `≠ (0)`, which is added as `∀ x, D.stalkIdeal x ≠ ⊥`.
The analytic half ("even in the analytic case") is a separate statement.

Stated without proof or citation (p. 141); not proved here.  Its truth was not checked: (\*) is itself a cited leaf. -/
@[blueprint "prop:0.5-fact-star-single-center"
  (statement := /-- In the situation of (\textbf{*}) (p.~141), if the morphism of the graph of $f$ to $X$ is a monoidal
    transformation of $X$ with center $D$, then the finite system of (\textbf{*}) can be taken to be the single sheaf of
    ideals $J_1=J$ of $D$ (so $d=1$), which is $\ne(0)$. (p.~141: ``The number $d$ can be one if the morphism of the graph
    of $f$ to $X$ is obtained by a monoidal transformation of $X$.'') Formalization note (encoding): ``obtained by a
    monoidal transformation'' is an isomorphism of a graph of $f$ with the blown-up scheme over $X$. Not proved here:
    stated without proof (p.~141). -/)
  (latexEnv := "proposition")]
def FactStarSingleCenter : Prop :=
  ∀ (B : Type u) [Field B] [CharZero B] (X Y : Scheme.{u}) (pX : X ⟶ Spec (CommRingCat.of B))
    (pY : Y ⟶ Spec (CommRingCat.of B))
    [LocallyOfFiniteType pX] [QuasiCompact pX] [IsSeparated pX]
    [LocallyOfFiniteType pY] [QuasiCompact pY] [IsSeparated pY],
    X.IsNonsingular →
    ∀ (f : X ⤏ Y), f.IsProperApplication pX pY →
      ∀ (T : Subscheme (pullback pX pY)) (D : Subscheme X) (t : MonoidalTransformation X D),
        IsGraphOf pX pY f T →
        ∀ e : T.toScheme ≅ t.X', e.hom ≫ t.f = T.ι ≫ pullback.fst pX pY →
          (∀ x, D.stalkIdeal x ≠ ⊥) ∧ StarProperty pX f (fun _ : Fin 1 => D)

end RationalApplication

/-! ### p. 142: the weak transform is determined by the center and not by the morphism -/

/-- **p. 142: "determined by the monoidal transformation (in other words, by the center) but not by the morphism"**
(stated without proof or citation; not proved here).  (1) Two monoidal transformations with the same center are isomorphic
over `X`, and the weak transforms of a sheaf of non-zero ideals `J` correspond under the isomorphism.  (2) But a monoidal
transformation of `X` with center `D` and one with a different center `D'` can be isomorphic over `X`, with different weak
transforms.

> Note that this transform is determined by the monoidal transformation (in other words, by the center) but not by the
> morphism.  (p. 142)

Formalization notes (encoding): "the weak transform" is `Subscheme.weakTransform` (p. 142 defines it by division by the
`m`-th power of the ideal of `f⁻¹(D)`, with `m = ν(J_x)` at the generic point `x` of `D`; the project's definition is that
of Ch. III, Remark 2, p. 214, the increasing union of `f⁻¹(J) P⁻ᵛ` for `ν ≤ ν(J_ξ)`); "`X` a non-singular algebraic
scheme, `D` non-singular irreducible, `J` coherent non-zero" are the hypotheses of the definition of p. 142 (`IsAlgebraicScheme`,
`IsNonsingular`, `IsCenter`: non-singular irreducible or empty).  (1) says: for `t, t' : MonoidalTransformation X B` and an
isomorphism `e : t.X' ≅ t'.X'` with `e.hom ≫ t'.f = t.f`, the weak transform of `J` by `t` is the inverse image of that by
`t'` under `e.hom` (`Subscheme.totalTransform e.hom`).  (2) says: there are `X`, `D ≠ D'` and monoidal transformations with an
isomorphism `e` over `X` for which this fails.  An example: `X = 𝔸¹` over a field, `D = {0}`, `D' = {1}`, both
monoidal transformations are the identity (the centers are Cartier divisors), and `J = (x)`: the weak transform is `𝒪` for
`D` (`ν(J₀) = 1`) and `J` for `D'` (`J₁ = 𝒪`, `ν = 0`).  Only the first alternative of "the same morphism" (an isomorphism over
`X` between the blown-up schemes) is encoded.

Stated without proof or citation (p. 142); not proved here.  Its truth was checked by hand (the example above for (2);
for (1), naturality of the construction under an isomorphism over `X`). -/
@[blueprint "prop:0.5-weak-transform-center"
  (statement := /-- Let $X$ be a non-singular algebraic scheme and $J$ a coherent sheaf of non-zero ideals on $X$.
    (1) If $t,t'$ are monoidal transformations of $X$ with the same non-singular irreducible center, and $e$ is an
    isomorphism of the blown-up schemes with $t'\circ e=t$, then the weak transform of $J$ by $t$ is the inverse image
    under $e$ of the weak transform of $J$ by $t'$. (2) But the weak transform is not determined by the morphism: there are
    $X$, centers $D\ne D'$ and monoidal transformations $t$ with center $D$ and $t'$ with center $D'$, isomorphic over
    $X$, whose weak transforms of some $J$ do not correspond. (p.~142: ``this transform is determined by the monoidal
    transformation (in other words, by the center) but not by the morphism''.) Not proved here: stated without proof
    (p.~142). -/)
  (latexEnv := "proposition")]
def WeakTransformDeterminedByCenter : Prop :=
  (∀ (X : Scheme.{u}) [IsAlgebraicScheme X], X.IsNonsingular →
      ∀ (B : Subscheme X), B.IsCenter → ∀ J : Subscheme X, (∀ x, J.stalkIdeal x ≠ ⊥) →
        ∀ (t t' : MonoidalTransformation X B) (e : t.X' ≅ t'.X'), e.hom ≫ t'.f = t.f →
          Subscheme.weakTransform t J = Subscheme.totalTransform e.hom (Subscheme.weakTransform t' J)) ∧
  (∃ (X : Scheme.{u}) (_ : IsAlgebraicScheme X) (_ : X.IsNonsingular) (D D' : Subscheme X),
      D.IsCenter ∧ D'.IsCenter ∧ D ≠ D' ∧
      ∃ J : Subscheme X, (∀ x, J.stalkIdeal x ≠ ⊥) ∧
        ∃ (t : MonoidalTransformation X D) (t' : MonoidalTransformation X D') (e : t.X' ≅ t'.X'),
          e.hom ≫ t'.f = t.f ∧
            Subscheme.weakTransform t J ≠ Subscheme.totalTransform e.hom (Subscheme.weakTransform t' J))

end Hironaka
