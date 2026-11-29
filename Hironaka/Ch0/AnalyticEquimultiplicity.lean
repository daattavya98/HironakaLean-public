/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticMonoidal
public import Hironaka.Ch0.Generalities
public import Hironaka.Ch0.AnalyticVocabulary

/-!
# Ch. 0 §§3-4 (pp. 131-137): the analytic alternatives of the cover transfer, the facts (A)-(C), Question (D), (I), (II)

The analytic halves ("resp. analytic `K`-space") of the statements of Ch. 0 §§3-4, each a `def … : Prop` with its
classification (as for the algebraic statements); nothing is proved here.  The algebraic halves are in
`Hironaka/Ch0/AlgebraicVarieties.lean` (p. 131), `Hironaka/Ch0/EquimultiplicityQuestions.lean` ((A)-(D), pp. 134-137),
`Hironaka/Ch0/NormalFlatnessCriteria.lean` ((I), (II), p. 136) and `Hironaka/Ch4/ProjectiveModel.lean` (p. 132).

* p. 131: a morphism of algebraic `B`-schemes lifts uniquely to the analytic `ℂ`-covers, and is proper iff the lift is;
* p. 132: the complex-analytic sentence of the Corollary;
* pp. 133-134: the multiplicity along an analytic cover;
* p. 134: (A), (B), (C) and Question (D);
* p. 136: normal flatness along an analytic cover, (I) (corrected, with the printed form recorded), its converse, "but not in
  general", (II), and the fact of footnotes 18-19, deferred to [9].

Encodings common to the statements (see `Hironaka/Ch0/AnalyticVocabulary.lean`): analytic `K`-spaces are `LRSOver K`,
`K = ℝ` or `ℂ` (`[RCLike K]`); an algebraic `B`-scheme `(X, p)` is regarded as the `B`-local-ringed space `Over.mk p.toLRSHom`;
an analytic subspace is a coherent sheaf of ideals; **irreducibility is analytic irreducibility**
(`IsAnalyticallyIrreducible`), never `IrreducibleSpace`; dimension is the stalk Krull dimension.
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section

namespace Hironaka

/-! ### p. 131: algebraic `ℂ`-schemes and analytic covers -/

/-- **p. 131: a `B`-morphism of algebraic `B`-schemes lifts uniquely to the analytic `ℂ`-covers** (stated without proof or
citation; not proved here).

> We note that if Ω is the field of complex numbers (hence, B is a subfield of C) then an algebraic B-scheme X_i admits an
> analytic C-cover (X̂_i, λ_i), that a B-morphism f: X_1 → X_2 gives rise to a unique morphism f̂: X̂_1 → X̂_2 with
> λ_2∘f̂ = f∘λ_1, and that f is proper if and only if f̂ is proper in the sense that the preimage of every compact set of
> points of X̂_2 by f̂ is compact. (p. 131)

Formalization notes (encoding): `B` is a field with a ring homomorphism `ι : B → ℂ`; the algebraic `B`-schemes are Mathlib
schemes `X_i` with `p_i : X_i ⟶ Spec B` (`IsAlgebraicSchemeOver`), regarded as `B`-local-ringed spaces; the analytic
`ℂ`-covers `(X̂_i, λ_i)` are given (`IsAnalyticCover`, whose existence is the first clause of the sentence, stated in
`AlgebraicPreschemeHasAnalyticCover`); the equation `λ_2 ∘ f̂ = f ∘ λ_1` is that of the underlying morphisms of locally ringed
spaces.  The derivation from the universal property (\*) of p. 122 is not printed (stated without argument).

Stated without proof or citation (p. 131); not proved here.  The existence of covers is the claim of p. 122, stated by
`AlgebraicPreschemeHasAnalyticCover`. -/
@[blueprint "prop:0.3-cover-lift-an"
  (statement := /-- Let $\mathbf B$ be a subfield of $\mathbf C$ and $f\colon X_1\to X_2$ a $\mathbf B$-morphism of algebraic
    $\mathbf B$-schemes, $(\hat X_i,\lambda_i)$ analytic $\mathbf C$-covers of $X_i$. Then $f$ gives rise to a unique
    morphism $\hat f\colon\hat X_1\to\hat X_2$ with $\lambda_2\circ\hat f=f\circ\lambda_1$. (p.~131.) Not proved here: stated
    without proof or citation. -/)
  (latexEnv := "proposition")]
def CoverLiftExists : Prop :=
  ∀ (B : Type) [Field B] (ι : B →+* ℂ) (X₁ X₂ : Scheme.{0}) (p₁ : X₁ ⟶ Spec (CommRingCat.of B))
    (p₂ : X₂ ⟶ Spec (CommRingCat.of B)), IsAlgebraicSchemeOver p₁ → IsAlgebraicSchemeOver p₂ →
    ∀ (Xh₁ Xh₂ : LRSOver ℂ) (l₁ : (restrictScalars ι).obj Xh₁ ⟶ Over.mk p₁.toLRSHom)
      (l₂ : (restrictScalars ι).obj Xh₂ ⟶ Over.mk p₂.toLRSHom),
      IsAnalyticCover ι (Over.mk p₁.toLRSHom) Xh₁ l₁ → IsAnalyticCover ι (Over.mk p₂.toLRSHom) Xh₂ l₂ →
      ∀ f : X₁ ⟶ X₂, f ≫ p₂ = p₁ →
        ∃! fh : Xh₁ ⟶ Xh₂, fh.left ≫ l₂.left = l₁.left ≫ f.toLRSHom

/-- **p. 131: `f` is proper iff the lift `f̂` is proper** (stated without proof or citation; not proved here; it uses the
standard comparison of algebraic and analytic properness, a cited fact of the theory of analytic spaces, `ℂ`-schemes of finite
type).

> … and that f is proper if and only if f̂ is proper in the sense that the preimage of every compact set of points of X̂_2 by
> f̂ is compact. (This definition of being proper is applicable only to morphisms of analytic K-spaces, and not to morphisms
> of schemes. As for the latter, one should refer to A. Grothendieck's definition.) (p. 131)

Formalization notes (encoding): `f` is proper in Grothendieck's sense (Mathlib `IsProper`); `f̂` is proper in the sense of
preimages of compact sets (`IsProperAn`, the underlying morphism of locally ringed spaces); `f̂` is any morphism with
`λ_2 ∘ f̂ = f ∘ λ_1` (unique by `CoverLiftExists`). -/
@[blueprint "prop:0.3-proper-iff-cover-proper-an"
  (statement := /-- With $f$, $\hat f$ as in \cref{prop:0.3-cover-lift-an}, $f$ is proper (in Grothendieck's sense) if and only
    if $\hat f$ is proper in the sense that the preimage of every compact set of points of $\hat X_2$ by $\hat f$ is
    compact. (p.~131.) Not proved here: stated without proof or citation. -/)
  (latexEnv := "proposition")]
def ProperIffCoverProper : Prop :=
  ∀ (B : Type) [Field B] (ι : B →+* ℂ) (X₁ X₂ : Scheme.{0}) (p₁ : X₁ ⟶ Spec (CommRingCat.of B))
    (p₂ : X₂ ⟶ Spec (CommRingCat.of B)), IsAlgebraicSchemeOver p₁ → IsAlgebraicSchemeOver p₂ →
    ∀ (Xh₁ Xh₂ : LRSOver ℂ) (l₁ : (restrictScalars ι).obj Xh₁ ⟶ Over.mk p₁.toLRSHom)
      (l₂ : (restrictScalars ι).obj Xh₂ ⟶ Over.mk p₂.toLRSHom),
      IsAnalyticCover ι (Over.mk p₁.toLRSHom) Xh₁ l₁ → IsAnalyticCover ι (Over.mk p₂.toLRSHom) Xh₂ l₂ →
      ∀ f : X₁ ⟶ X₂, f ≫ p₂ = p₁ → ∀ fh : Xh₁ ⟶ Xh₂, fh.left ≫ l₂.left = l₁.left ≫ f.toLRSHom →
        (IsProper f ↔ IsProperAn fh.left)

/-! ### p. 132: the Corollary of Main Theorem I, complex-analytic form -/

/-- **p. 132: the complex-analytic sentence of the Corollary** (stated without proof or citation; not proved here; it uses
Chow's theorem and the identification of the field of meromorphic functions of a projective variety with its function field, cited
facts of the theory of analytic spaces).

> COROLLARY. If L is a finitely generated field over a field of characteristic zero, say B, then there exists an
> irreducible non-singular projective algebraic B-scheme whose function field is B-isomorphic to L. … If B = C, the assertion
> is equivalent to saying that there exists a complex projective manifold (i.e., a non-singular analytic subspace of a complex
> projective space) of which the field of meromorphic functions is C-isomorphic to the given L. (p. 132)

Formalization notes (encoding): for a finitely generated field `L` over `ℂ`, the algebraic assertion (an irreducible
non-singular projective algebraic `ℂ`-scheme with function field `ℂ`-isomorphic to `L`, as in
`MainTheorem.Ch0.exists_projective_model`) is equivalent to the existence of a complex projective manifold `M`
(`IsComplexProjectiveManifold`) with a field of meromorphic functions (`HasFieldOfMeromorphicFunctions`) that is
`ℂ`-isomorphic to `L`.  "Complex projective space" is `IsAnalyticProjectiveSpace` and "field of meromorphic functions" the
existence-style `IsFieldOfMeromorphicFunctions`, neither defined in the paper.

Stated without proof or citation (p. 132: "the assertion is equivalent to saying"); not proved here. -/
@[blueprint "prop:0.3-corollary-analytic-an"
  (statement := /-- Let $L$ be a finitely generated field over $\mathbf C$. There exists an irreducible non-singular
    projective algebraic $\mathbf C$-scheme whose function field is $\mathbf C$-isomorphic to $L$ if and only if there
    exists a complex projective manifold (a non-singular analytic subspace of a complex projective space) of which the
    field of meromorphic functions is $\mathbf C$-isomorphic to $L$. (p.~132.) Formalization note (encoding): the field of
    meromorphic functions is existence-style. Not proved here: stated without proof or citation. -/)
  (latexEnv := "proposition")]
def CorollaryAnalyticEquivalent : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℂ L], (⊤ : IntermediateField ℂ L).FG →
    ((∃ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of ℂ)) (_ : IrreducibleSpace X),
        LocallyOfFiniteType p ∧ QuasiCompact p ∧ IsSeparated p ∧ X.IsNonsingular ∧ IsProjectiveOver X p ∧
        ∃ e : X.functionField ≃+* L, ∀ b : ℂ, e (functionFieldAlgebraMap p b) = algebraMap ℂ L b) ↔
      ∃ M : LRSOver ℂ, IsComplexProjectiveManifold M ∧
        ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F), HasFieldOfMeromorphicFunctions M F ∧ Nonempty (F ≃ₐ[ℂ] L))

/-! ### pp. 133-134: multiplicity along a cover; (A), (B), (C) -/

/-- **p. 133-134: the multiplicity along an analytic cover** (stated without argument, "it is easy to see"; not proved here).

> It is easy to see that if X belongs to 𝔄(K/k), and if (X̂, λ) is an analytic K-cover of X, then for every point x̂ of X̂ the
> multiplicity of X̂ at x̂ is equal to that of X at λ(x̂). (pp. 133-134)

Formalization note (encoding): `X ∈ 𝔄(K/k)` is given by the cover `(X̂, λ)` (`IsAnalyticCover`); the multiplicity is
`LocallyRingedSpace.multAt`.  Stated without proof or argument (p. 133-134); not proved here. -/
@[blueprint "prop:0.4-multiplicity-cover-an"
  (statement := /-- If $X$ belongs to $\mathcal A(\mathbf K/\mathbf k)$ and $(\hat X,\lambda)$ is an analytic $\mathbf K$-cover
    of $X$, then for every point $\hat x$ of $\hat X$ the multiplicity of $\hat X$ at $\hat x$ is equal to that of $X$ at
    $\lambda(\hat x)$. (pp.~133--134: ``It is easy to see''.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def MultiplicityCover : Prop :=
  ∀ (K : Type) [RCLike K] (k : Type) [Field k] (ι : k →+* K) (X : LRSOver k) (Xh : LRSOver K)
    (lam : (restrictScalars ι).obj Xh ⟶ X), IsAnalyticCover ι X Xh lam →
      ∀ xh : Xh.left, Xh.left.multAt xh = X.left.multAt (lam.left.base xh)

/-- **(A) of p. 134, analytic case** ("One can prove"; stated without proof or citation; not proved here): for an irreducible
analytic `K`-space `X` and each integer `d` there is an analytic subspace `S_d` of `X` whose points are exactly the points
at which the multiplicity of `X` is `≧ d`.

> (A) If X is either an analytic K-space or an algebraic B-scheme, irreducible and with a field B, then for each integer d
> there exists an analytic subspace or an algebraic subscheme S_d of X, respectively, such that x is a point of S_d if and
> only if the multiplicity of X at x is greater than or equal to d. (p. 134)

Formalization notes (encoding): "irreducible" is analytic irreducibility of the space (`IsAnalyticallyIrreducibleSpace`);
`S_d` is a coherent sheaf of ideals (an analytic subspace) with zero set the locus; "each integer `d`" is `d : ℤ`.  The
algebraic alternative is `ExistsMultiplicityLocus`.  Stated without proof (p. 134, "One can prove"; deferred, fn. 2, p. 114);
not proved here.  Its truth was not checked (the closedness of the multiplicity locus is standard; for `K = ℝ` the existence
of a coherent ideal with this zero set was not checked). -/
@[blueprint "prop:0.4-A-an"
  (statement := /-- Let $X$ be an irreducible analytic $\mathbf K$-space. For each integer $d$ there exists an analytic
    subspace $S_d$ of $X$ such that $x$ is a point of $S_d$ if and only if the multiplicity of $X$ at $x$ is greater than
    or equal to $d$. (Ch.~0 \S4 (A), p.~134: ``One can prove'', analytic case.) Formalization note (encoding): irreducible
    means analytically irreducible. Not proved here: stated without proof (p.~134), deferred (footnote~2, p.~114). -/)
  (latexEnv := "proposition")]
def ExistsMultiplicityLocusAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsAnalyticSpace X → IsAnalyticallyIrreducibleSpace X.left →
    ∀ d : ℤ, ∃ S : IdealSheaf X.left, S.IsCoherent ∧ ∀ x : X.left, x ∈ S.zeroSet ↔ d ≤ (X.left.multAt x : ℤ)

/-- **(B) of p. 134, analytic case** ("One can prove"; stated without proof or citation; not proved here): for a reduced
irreducible analytic `K`-space `X`, a non-singular analytic subspace `D` along which `X` is equi-multiple and the monoidal
transformation `f : X' → X` with center `D`, the multiplicity of `X'` at every `x'` is at most that of `X` at `f(x')`.

> (B) Let X be as above, and assume that X is reduced and irreducible. Let D be a non-singular analytic subspace or algebraic
> subscheme of X, respectively, along which X is equi-multiple. Let f: X' → X be the monoidal transformation of X with center
> D. Then for every point x' of X' the multiplicity of X' at x' is at most equal to that of X at f(x'). (p. 134)

Formalization notes (encoding): "the monoidal transformation of `X` with center `D`" is any `AnalyticMonoidalTransformation X D`
(row of `Hironaka/Ch0/AnalyticMonoidal.lean`; unique up to isomorphism by the universal property); "non-singular analytic
subspace" is a coherent `D` whose subspace has regular stalks; reduced is `IsReducedAnalyticSpace`.  The algebraic alternative
is `MultiplicityNotIncreasing`.  Stated without proof (p. 134, "One can prove"; deferred, fn. 2); not proved here. -/
@[blueprint "prop:0.4-B-an"
  (statement := /-- Let $X$ be a reduced irreducible analytic $\mathbf K$-space, $D$ a non-singular analytic subspace of
    $X$ along which $X$ is equi-multiple, and $f\colon X'\to X$ the monoidal transformation of $X$ with center $D$. Then for
    every point $x'$ of $X'$ the multiplicity of $X'$ at $x'$ is at most equal to that of $X$ at $f(x')$. (Ch.~0 \S4 (B),
    p.~134: ``One can prove'', analytic case.) Not proved here: stated without proof (p.~134), deferred
    (footnote~2, p.~114). -/)
  (latexEnv := "proposition")]
def MultiplicityNotIncreasingAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → IsAnalyticallyIrreducibleSpace X.left →
    ∀ D : IdealSheaf X.left, D.IsCoherent → D.subspace.IsNonsingular → X.left.IsEquimultipleAlong D.zeroSet →
      ∀ t : AnalyticMonoidalTransformation X D, ∀ x' : t.P.left,
        t.P.left.multAt x' ≤ X.left.multAt (t.f.left.base x')

/-- **(C) of p. 134, analytic case** ("One can prove"; stated without proof or citation; not proved here): for a reduced
irreducible analytic `K`-space `X`, a point `x` is simple if and only if the multiplicity of `X` at `x` is one.

> (C) Let X be the same as in (B). Then a point x of X is simple if and only if the multiplicity of X at x is equal to one. (p. 134)

Formalization note (encoding): "simple" is `LocallyRingedSpace.IsSimpleAt` (regular stalk); the algebraic alternative is
`IsSimpleIffMultiplicityEqOne`.  Stated without proof (p. 134); deferred (fn. 2); not proved here. -/
@[blueprint "prop:0.4-C-an"
  (statement := /-- Let $X$ be a reduced irreducible analytic $\mathbf K$-space. Then a point $x$ of $X$ is simple if and only
    if the multiplicity of $X$ at $x$ is equal to one. (Ch.~0 \S4 (C), p.~134: ``One can prove'', analytic case.) Not proved
    here: stated without proof (p.~134), deferred (footnote~2, p.~114). -/)
  (latexEnv := "proposition")]
def IsSimpleIffMultiplicityEqOneAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → IsAnalyticallyIrreducibleSpace X.left →
    ∀ x : X.left, X.left.IsSimpleAt x ↔ X.left.multAt x = 1

/-! ### Question (D), analytic case: finite successions of analytic monoidal transformations -/

/-- A finite succession of monoidal transformations of analytic `K`-spaces `X = X₀ ← X₁ ← ⋯ ← X_r = Y`, each with its center, a
sheaf of ideals `J_i` on `X_i`, and the monoidal transformation of `X_i` with center `J_i` (`AnalyticMonoidalTransformation`).
Formalization note (encoding): the analytic twin of `MonoidalSuccession`, for finite successions only. -/
inductive FiniteAnalyticSuccession {K : Type} [RCLike K] : LRSOver K → LRSOver K → Type 1
  | nil (X : LRSOver K) : FiniteAnalyticSuccession X X
  | cons {X Y : LRSOver K} (J : IdealSheaf X.left) (t : AnalyticMonoidalTransformation X J)
      (rest : FiniteAnalyticSuccession t.P Y) : FiniteAnalyticSuccession X Y

namespace FiniteAnalyticSuccession

variable {K : Type} [RCLike K]

/-- The composite `Y ⟶ X` of a finite succession. -/
def composite : ∀ {X Y : LRSOver K}, FiniteAnalyticSuccession X Y → (Y ⟶ X)
  | _, _, nil _ => 𝟙 _
  | _, _, cons _ t rest => rest.composite ≫ t.f

/-- The properties (i) and (ii) of Question (D) for a succession `{f_i : X_{i+1} → X_i}` with centers `D_i` and the compact set
`W` of points of `X₀`, carried along as `W_i = (f_0 ∘ ⋯ ∘ f_{i-1})⁻¹(W)`: (i) `D_i` is a non-singular analytic subspace and
`X_i` is equi-multiple along `D_i` with multiplicity `≧ d` within a neighborhood `U` of `W_i`; (ii) `X_r` has multiplicities `< d`
at all points of `W_r = f⁻¹(W)`. -/
def IsQuestionDSteps (d : ℕ) : ∀ {X Y : LRSOver K}, FiniteAnalyticSuccession X Y → Set X.left → Prop
  | _, Y, nil _, W => ∀ y ∈ W, Y.left.multAt y < d
  | X, _, @cons _ _ _ _ J t rest, W =>
      J.IsCoherent ∧ J.subspace.IsNonsingular ∧
        (∃ U : Opens X.left, W ⊆ U ∧ X.left.IsEquimultipleAlong (J.zeroSet ∩ U) ∧
          ∀ x ∈ J.zeroSet ∩ U, d ≤ X.left.multAt x) ∧
        rest.IsQuestionDSteps d (t.f.left.base ⁻¹' W)

end FiniteAnalyticSuccession

/-- **Question (D) of p. 134, analytic case**: the property that the question has an affirmative answer: for a reduced
irreducible analytic `K`-space `X`, a compact set `W` of points of `X` and `d > 1` the maximum of the multiplicities of `X` at
the points of `W`, is there a finite succession of monoidal transformations satisfying (i) and (ii)?

> Question (D). Let X be the same as in (B), W a quasi-compact (or compact) set of points of X, and d the maximum of the
> multiplicities of X at the points in W, say d > 1. We ask if there exists a finite succession of monoidal transformations
> f_i: X_{i+1} → X_i with centers D_i in X_i, say 0 ≦ i < r and X_0 = X, such that (i) D_i is non-singular, and X_i is
> equi-multiple along D_i with multiplicity ≧ d within a neighborhood of the preimage of W in X_i, for all i, and (ii) if f
> denotes the composition of the f_i, X_r has multiplicities < d at all points of f⁻¹(W)? (p. 134)

Formalization notes (encoding): `W` compact (`IsCompact`; "(or compact)"); "`d` the maximum" is that `d` bounds the multiplicities
on `W` and is attained; "within a neighborhood of the preimage of `W`" is an open `U ⊇ W_i` (`IsQuestionDSteps`).  The algebraic
alternative is `QuestionD` (with `W` all points).  A question is a `Prop` meaning "the answer is affirmative"; not proved here. -/
@[blueprint "def:0.4-question-D-an"
  (statement := /-- \textbf{Question (D), analytic case.} Let $X$ be a reduced irreducible analytic $\mathbf K$-space, $W$ a
    compact set of points of $X$ and $d>1$ the maximum of the multiplicities of $X$ at the points of $W$. Does there exist a
    finite succession of monoidal transformations $f_i\colon X_{i+1}\to X_i$ with centers $D_i$ such that (i) $D_i$ is
    non-singular and $X_i$ is equi-multiple along $D_i$ with multiplicity $\ge d$ within a neighbourhood of the preimage of
    $W$ in $X_i$, for all $i$, and (ii) $X_r$ has multiplicities $<d$ at all points of $f^{-1}(W)$? (p.~134.)
    Formalization note (encoding): the affirmative answer is stated. Question: not proved here. -/)
  (latexEnv := "definition")]
def QuestionDAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsReducedAnalyticSpace X → IsAnalyticallyIrreducibleSpace X.left →
    ∀ W : Set X.left, IsCompact W → ∀ d : ℕ, 1 < d → (∀ x ∈ W, X.left.multAt x ≤ d) → (∃ x ∈ W, X.left.multAt x = d) →
      ∃ (Y : LRSOver K) (s : FiniteAnalyticSuccession X Y), s.IsQuestionDSteps d W

/-! ### p. 136: normal flatness along a cover; (I) and (II) -/

/-- **p. 136: normal flatness along an analytic cover** (stated without proof, "one can prove"; not proved here).

> Let X be a k-local-ringed space belonging to the category 𝔄(K/k), and let (X̂, λ) be an analytic K-cover of X. Then one can
> prove that, for a local-ringed subspace D of X such that λ⁻¹(D) is an analytic subspace of X̂, X̂ is normally flat along
> λ⁻¹(D) at a point x̂ if and only if X is normally flat along D at λ(x̂). (p. 136)

Formalization notes (encoding): `D` is given by a sheaf of ideals `J` on `X` (Definition 1; any local-ringed subspace defined by a
sheaf of ideals); `λ⁻¹(D)` is the subspace of `J.pullback λ` (`IdealSheaf.pullback`, the sheaf generated by `J` with reference to `λ`),
and "is an analytic subspace" is the coherence of that sheaf of ideals, a hypothesis; the conclusion is the pointwise equivalence
of `IdealSheaf.IsNormallyFlatAlongAt`.  Stated without proof (p. 136, "one can prove"; deferred, fn. 2); not proved here. -/
@[blueprint "prop:0.4-normally-flat-cover-an"
  (statement := /-- Let $X\in\mathcal A(\mathbf K/\mathbf k)$, $(\hat X,\lambda)$ an analytic $\mathbf K$-cover of $X$, and $D$
    a local-ringed subspace of $X$ (defined by a sheaf of ideals $J$) such that $\lambda^{-1}(D)$ is an analytic subspace of
    $\hat X$. Then $\hat X$ is normally flat along $\lambda^{-1}(D)$ at a point $\hat x$ if and only if $X$ is normally flat
    along $D$ at $\lambda(\hat x)$. (p.~136: ``one can prove''.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def NormallyFlatCover : Prop :=
  ∀ (K : Type) [RCLike K] (k : Type) [Field k] (ι : k →+* K) (X : LRSOver k) (Xh : LRSOver K)
    (lam : (restrictScalars ι).obj Xh ⟶ X), IsAnalyticCover ι X Xh lam →
      ∀ J : IdealSheaf X.left, (J.pullback lam.left).IsCoherent →
        ∀ xh : Xh.left, (J.pullback lam.left).IsNormallyFlatAlongAt xh ↔ J.IsNormallyFlatAlongAt (lam.left.base xh)

/-- The sheaf of ideals `I` is *locally principal*: every stalk `I_x` is a principal ideal of `O_{X,x}`.
Formalization note (encoding): "everywhere locally principal" (p. 136) is read stalkwise (possibly the zero ideal). -/
def IdealSheaf.IsLocallyPrincipal {X : LocallyRingedSpace.{0}} (I : IdealSheaf X) : Prop :=
  ∀ x : X, ∃ a : X.presheaf.stalk x, I.stalkIdeal x = Ideal.span {a}

/-- **(I) of p. 136, analytic case, corrected** (argued in the paper, fn. 18: "immediate consequences of the corresponding ones
in the algebraic case"; not proved here): for a non-singular **analytically irreducible** analytic subspace `D` of an analytic
`K`-space `X`, if `X` is normally flat along `D` then `X` is equi-multiple along `D`, and if `D` contains a simple point of `X`
then every point of `D` is a simple point of `X`.

> (I) Let D be a non-singular algebraic subscheme, or analytic subspace, of X respectively. If X is normally flat along D, then
> X is equi-multiple along D. (Moreover, if D contains a simple point of X then every point of D is a simple point of X.)
> (p. 136)

**Deviation from the paper (statement corrected).**  The hypothesis "`D` irreducible" is added, as in the algebraic case
(`equimultiple_of_normallyFlat`): the printed statement is false without it, for the same reason as in the algebraic case
(`X = V(xy) ⊂ K²` the node and `D` the two reduced points `(0,0)`, `(1,0)`: `X` is normally flat along `D`, and has multiplicities
`2` and `1` there); the printed form is `EquimultipleOfNormallyFlatAsPrintedAn`.  "Irreducible" is analytic irreducibility of the
zero set of `D` (never `IrreducibleSpace`).

The deduction in fn. 18 uses the algebraic case and the fact deferred to [9] (`SteinCompactFlatness`); its inputs are named, no
argument is printed: the statement is argued in the paper; not proved here. -/
@[blueprint "prop:0.4-I-an"
  (statement := /-- Let $D$ be a non-singular analytically irreducible analytic subspace of an analytic $\mathbf K$-space $X$.
    If $X$ is normally flat along $D$, then $X$ is equi-multiple along $D$. Moreover, if $D$ contains a simple point of $X$
    then every point of $D$ is a simple point of $X$. (Ch.~0 \S4 (I), p.~136, analytic case.)
    \textbf{Correction of the paper (statement).} The paper omits ``irreducible''; the statement is false without it (the node
    $xy=0$ and $D=\{(0,0),(1,0)\}$). Not proved here: argued (footnote~18: from the algebraic case and a deferred fact of
    [9]). -/)
  (latexEnv := "proposition")]
def EquimultipleOfNormallyFlatAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsAnalyticSpace X → ∀ D : IdealSheaf X.left, D.IsCoherent →
    D.subspace.IsNonsingular → D.IsAnalyticallyIrreducible → D.IsNormallyFlatAlong →
      X.left.IsEquimultipleAlong D.zeroSet ∧
        ((∃ x ∈ D.zeroSet, X.left.IsSimpleAt x) → ∀ x ∈ D.zeroSet, X.left.IsSimpleAt x)

/-- **(I) of p. 136, analytic case, as printed** (false; the record of the printed statement; not proved here): the statement
of `EquimultipleOfNormallyFlatAn` without the hypothesis "`D` irreducible".

> (I) Let D be a non-singular algebraic subscheme, or analytic subspace, of X respectively. If X is normally flat along D, then
> X is equi-multiple along D. (Moreover, if D contains a simple point of X then every point of D is a simple point of X.)
> (p. 136)

Statement as printed (false; see the corrected statement `EquimultipleOfNormallyFlatAn`): `X = V(xy) ⊂ K²` and `D` the two reduced
points `(0,0)` and `(1,0)` are a counterexample (checked by hand).  The algebraic record is `EquimultipleOfNormallyFlatAsPrinted`. -/
@[blueprint "prop:0.4-I-as-printed-an"
  (statement := /-- Let $D$ be a non-singular analytic subspace of an analytic $\mathbf K$-space $X$. If $X$ is normally flat
    along $D$, then $X$ is equi-multiple along $D$. Moreover, if $D$ contains a simple point of $X$ then every point of $D$
    is a simple point of $X$. (Ch.~0 \S4 (I), p.~136, without the hypothesis ``$D$ irreducible''.)
    \textbf{Statement as printed (false); see the corrected statement \cref{prop:0.4-I-an}.} -/)
  (latexEnv := "proposition")]
def EquimultipleOfNormallyFlatAsPrintedAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsAnalyticSpace X → ∀ D : IdealSheaf X.left, D.IsCoherent →
    D.subspace.IsNonsingular → D.IsNormallyFlatAlong →
      X.left.IsEquimultipleAlong D.zeroSet ∧
        ((∃ x ∈ D.zeroSet, X.left.IsSimpleAt x) → ∀ x ∈ D.zeroSet, X.left.IsSimpleAt x)

/-- **The converse of (I), analytic case** (argued in the paper, fn. 18; not proved here): if the analytic `K`-space
`X = V` is embedded in a non-singular analytic `K`-space `Y` with everywhere locally principal sheaf of ideals, then equi-
multiplicity along a non-singular analytic subspace `D` of `X` implies normal flatness.

> The converse is true if X is imbedded in a non-singular algebraic B-scheme, or analytic K-space, Y such that the sheaf of
> ideals of X on Y is everywhere locally principal; but not in general. (p. 136)

Formalization notes (encoding): `X` is the subspace `V.subspace` of the coherent sheaf of ideals `V` of `Y`; "locally
principal" is `IdealSheaf.IsLocallyPrincipal`; `D` is a coherent sheaf of ideals on `X` whose subspace is non-singular; the
statement is as printed (no irreducibility of `D`: the converse holds on each connected component, as in the algebraic printed
form `isNormallyFlatAlong_of_isEquimultipleAlong_of_isLocallyPrincipal`).  "but not in general" is `ConverseOfIFailsInGeneralAn`.
Argued (fn. 18); not proved here. -/
@[blueprint "prop:0.4-I-converse-an"
  (statement := /-- Let $X$ be embedded in a non-singular analytic $\mathbf K$-space $Y$ such that the sheaf of ideals of $X$ on
    $Y$ is everywhere locally principal, and $D$ a non-singular analytic subspace of $X$. If $X$ is equi-multiple along $D$,
    then $X$ is normally flat along $D$. (Ch.~0 \S4 (I), p.~136, ``the converse'', analytic case.) Not proved here: argued
    (footnote~18). -/)
  (latexEnv := "proposition")]
def NormallyFlatOfEquimultipleAn : Prop :=
  ∀ (K : Type) [RCLike K] (Y : LRSOver K), IsAnalyticSpace Y → Y.left.IsNonsingular →
    ∀ V : IdealSheaf Y.left, V.IsCoherent → V.IsLocallyPrincipal →
      ∀ D : IdealSheaf V.subspace, D.IsCoherent → D.subspace.IsNonsingular →
        V.subspace.IsEquimultipleAlong D.zeroSet → D.IsNormallyFlatAlong

/-- **"but not in general"** (p. 136, stated without proof or example; not proved here): the converse of (I) fails for analytic
spaces in general. -/
@[blueprint "prop:0.4-I-converse-not-general-an"
  (statement := /-- The converse of (I) is not true in general for analytic spaces: there are an analytic $\mathbf K$-space $X$
    and a non-singular analytic subspace $D$ along which $X$ is equi-multiple but not normally flat. (p.~136: ``but not in
    general''.) Not proved here: stated without proof or example. -/)
  (latexEnv := "proposition")]
def ConverseOfIFailsInGeneralAn : Prop :=
  ¬ ∀ (K : Type) [RCLike K] (X : LRSOver K), IsAnalyticSpace X → ∀ D : IdealSheaf X.left, D.IsCoherent →
    D.subspace.IsNonsingular → X.left.IsEquimultipleAlong D.zeroSet → D.IsNormallyFlatAlong

/-- **(II) of p. 136, analytic case** (argued in the paper, fn. 19; not proved here): for an analytic subspace `D` of an
analytic `K`-space `X` there is an analytic subspace `S` of `D` such that `X` is normally flat along `D` at a point `x` of `D`
iff `x ∉ S`.

> (II) Let D be an algebraic subscheme, or analytic subspace, of X. Then there exists an algebraic subscheme, or analytic
> subspace, S of D such that for a point x of D, X is normally flat along D at the point x if and only if x is not a point of S.
> (p. 136) -/
@[blueprint "prop:0.4-II-an"
  (statement := /-- Let $D$ be an analytic subspace of an analytic $\mathbf K$-space $X$. Then there exists an analytic subspace
    $S$ of $D$ such that for a point $x$ of $D$, $X$ is normally flat along $D$ at $x$ if and only if $x$ is not a point of $S$.
    (Ch.~0 \S4 (II), p.~136, analytic case.) Formalization note: $S$ is a coherent sheaf of ideals containing that of $D$. Not
    proved here: argued (footnote~19: ``follows immediately for the same reason as in the previous footnote''). -/)
  (latexEnv := "proposition")]
def ExistsNonNormallyFlatLocusAn : Prop :=
  ∀ (K : Type) [RCLike K] (X : LRSOver K), IsAnalyticSpace X → ∀ D : IdealSheaf X.left, D.IsCoherent →
    ∃ S : IdealSheaf X.left, S.IsCoherent ∧ D ≤ S ∧ ∀ x ∈ D.zeroSet, (D.IsNormallyFlatAlongAt x ↔ x ∉ S.zeroSet)

/-! ### Footnote 18: the fact deferred to [9] -/

open Classical in
/-- The value `f(x) ∈ ℂ` of a global section of the structure sheaf of a `ℂ`-space at a point: the unique complex number `c`
with `f_x - c ∈ m_x` (zero if none). -/
def evalAt (X : LRSOver ℂ) (f : X.left.presheaf.obj (op ⊤)) (x : X.left) : ℂ :=
  if h : ∃ c : ℂ, (X.left.presheaf.germ ⊤ x trivial).hom f - X.algebraMapStalk x c ∈
      IsLocalRing.maximalIdeal (X.left.presheaf.stalk x) then h.choose else 0

/-- `H` is *holomorphically convex* in the `ℂ`-space `X`: it equals its hull for the global holomorphic functions,
`{x | ∀ f ∈ Γ(X, O_X), |f(x)| ≤ sup_H |f|}`.  Formalization note (encoding): the term is not defined in the paper. -/
def IsHolomorphicallyConvex (X : LRSOver ℂ) (H : Set X.left) : Prop :=
  ∀ x : X.left, (∀ f : X.left.presheaf.obj (op ⊤), ‖evalAt X f x‖ ≤ sSup ((fun y => ‖evalAt X f y‖) '' H)) → x ∈ H

/-- A function `g : X → ℝ` is *real-analytic on* `U`: near each point of `U` it is the composite of a local `ℂⁿ`-coordination with a
real-analytic function on an open subset of `ℂⁿ = ℝ²ⁿ`.  Formalization note (encoding): the term is not defined in the paper. -/
def IsRealAnalyticOn (X : LRSOver ℂ) (U : Opens X.left) (g : X.left → ℝ) : Prop :=
  ∀ x ∈ U, ∃ (n : ℕ) (c : LocalCoordination X x n) (G : (Fin n → ℂ) → ℝ) (O : Set (Fin n → ℂ)),
    IsOpen O ∧ AnalyticOnNhd ℝ G O ∧
      ∀ y : (X.restrict c.U).left, c.h.left.base y ∈ O ∧ g (X.left.ofRestrict c.U.isOpenEmbedding |>.base y) = G (c.h.left.base y)

/-- `H` is *defined by a finite number of real-analytic inequalities locally everywhere on `X`*: every point has an open
neighbourhood `U` and finitely many real-analytic functions `g_i` on `U` with `H ∩ U = {g_i ≥ 0 for all i}` (non-strict
inequalities, `H` being compact). -/
def IsDefinedByRealAnalyticInequalities (X : LRSOver ℂ) (H : Set X.left) : Prop :=
  ∀ x : X.left, ∃ (U : Opens X.left) (_ : x ∈ U) (m : ℕ) (g : Fin m → X.left → ℝ),
    (∀ i, IsRealAnalyticOn X U (g i)) ∧ ∀ y ∈ U, y ∈ H ↔ ∀ i, 0 ≤ g i y

/-- A morphism of locally ringed spaces is *flat*: every stalk map `O_{Y,f(x)} → O_{X,x}` is flat. -/
def IsFlatMorphismLRS {X Y : LocallyRingedSpace.{0}} (f : X ⟶ Y) : Prop :=
  ∀ x : X,
    letI : Algebra (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
    Module.Flat (Y.presheaf.stalk (f.base x)) (X.presheaf.stalk x)

/-- The functor of global sections `Γ(X, −)` from sheaves of `O_X`-modules to modules over `Γ(X, O_X)`. -/
def globalSectionsFunctor (X : LocallyRingedSpace.{0}) : OModules X ⥤ ModuleCat ((ringCatSheaf X).obj.obj (op ⊤)) :=
  SheafOfModules.forget (ringCatSheaf X) ⋙ PresheafOfModules.evaluation _ (op ⊤)

/-- **The fact of footnote 18** (deferred to the forthcoming paper [9]; stated as a `Prop`, not proved here).

> Let H be a compact and holomorphically convex subset of a complex Stein space X. Suppose H is defined by a finite number of
> real-analytic inequalities locally everywhere on X. Then the ring A of all holomorphic functions on H, i.e., A =
> Γ(H, O_X | H), is noetherian, and the canonical C-morphism of local-ringed spaces, X | H → Spec (A), is flat. Moreover, we
> have a canonical isomorphism of categories from the category of coherent sheaves of modules on X | H to the category of
> A-modules of finite type. Proofs of these facts will be found in a forthcoming paper [9]. (p. 136, fn. 18)

Formalization notes (encoding): `X | H` is `restrictSubset` (`Hironaka/Compat/RestrictSubset.lean`) and `A` its ring of global
sections; the canonical morphism to `Spec A` is Mathlib's `toΓSpec`; flatness is stalkwise (`IsFlatMorphismLRS`); the
"canonical isomorphism of categories" is the functor of global sections, read as an equivalence between coherent sheaves of modules
and finite `A`-modules: fully faithful on coherent sheaves and essentially surjective onto finite modules.  "Holomorphically convex"
and "defined by real-analytic inequalities locally everywhere" are `IsHolomorphicallyConvex` and `IsDefinedByRealAnalyticInequalities`.

Deferred to [9] (fn. 18); not proved here. -/
@[blueprint "thm:0.4-fn18-fact"
  (statement := /-- Let $H$ be a compact and holomorphically convex subset of a complex Stein space $X$, defined by a finite
    number of real-analytic inequalities locally everywhere on $X$. Then the ring $A=\Gamma(H,O_X|H)$ is noetherian, the
    canonical $\mathbf C$-morphism $X|H\to\operatorname{Spec}(A)$ is flat, and the global sections give an equivalence of the
    category of coherent sheaves of modules on $X|H$ with the category of $A$-modules of finite type. (Footnote~18,
    p.~136.) Not proved here: deferred to the forthcoming paper [9]. -/)
  (latexEnv := "theorem")]
def SteinCompactFlatness : Prop :=
  ∀ X : LRSOver ℂ, IsSteinSpace X → ∀ H : Set X.left, IsCompact H → IsHolomorphicallyConvex X H →
    IsDefinedByRealAnalyticInequalities X H →
      IsNoetherianRing ((X.left.restrictSubset H).presheaf.obj (op ⊤)) ∧
      IsFlatMorphismLRS (X.left.restrictSubset H).toΓSpec ∧
      (∀ F G : OModules (X.left.restrictSubset H), (RModule.mk _ F).IsCoherent → (RModule.mk _ G).IsCoherent →
        Function.Bijective (fun φ : F ⟶ G => (globalSectionsFunctor (X.left.restrictSubset H)).map φ)) ∧
      (∀ M : ModuleCat ((ringCatSheaf (X.left.restrictSubset H)).obj.obj (op ⊤)),
        Module.Finite ((ringCatSheaf (X.left.restrictSubset H)).obj.obj (op ⊤)) M →
        ∃ F : OModules (X.left.restrictSubset H), (RModule.mk _ F).IsCoherent ∧
          Nonempty ((globalSectionsFunctor (X.left.restrictSubset H)).obj F ≅ M))

end Hironaka

end
