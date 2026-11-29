/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Architect
public import Hironaka.Ch0.AnalyticSuccessions
public import Hironaka.Ch0.AnalyticMainTheorems
public import Hironaka.Ch0.AnalyticMonoidal
public import Hironaka.Ch0.AnalyticVocabulary
public import Hironaka.Ch0.AnalyticCovers
public import Hironaka.Ch0.AnalyticSpaces
public import Hironaka.Ch0.ZariskiSpace
public import Hironaka.Statements
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Ch. 0 §7 (pp. 155-159): Main Theorems I′(n), II′(N), the algebraization X(s), I″(n), II″(N), the theorem of p. 149

> MAIN THEOREM I′(n). Let X be an analytic C-space, W a reduced analytic subspace of X, and V_i (0 ≦ i ≦ a) a finite number
> of analytic subspaces of X each of which contains W. Let n denote the dimension of W. We assume that there exists a
> projective morphism of X to a complex Stein space. Then there exists a well-ordered set Λ, countable and with the maximal
> element γ, and a locally finite succession of monoidal transformations {f_λ: X(λ+1) → X(λ)} with centers D(λ) for λ ∈ Λ and
> for X(0) = X, which has the following properties: (i) … (ii) … (iii) … (iv) W(γ) is non-singular, and all the V_i(γ) and
> X(γ) are normally flat along W(γ). (p. 155)

## Formalization notes (encoding)

* **Projectivity**: both readings of the first definition of "projective" (p. 126) are formalized: the hypothesis "there exists a projective morphism of `X` to a complex Stein space" and the
  analogous ones are stated twice: `…` with the literal first definition (`IsProjectiveFirstAn`, p. 126) and `…Closed` with the
  closed-immersion reading (`IsProjectiveFirstAnClosed`); the common statement takes the projectivity predicate `ProjPred`
  as a parameter.
* **Successions** are `AnalyticSuccession`s over `Λ`; "`X(0) = X`" is a `K`-isomorphism `e : X(0) ≅ X`, the families
  `W(λ)`, `V_i(λ)` are `StrictSystem`s with `W(0)`, `V_i(0)` the inverse images of `W`, `V_i` by `e`.
* **Dimension**: `dim W` is the dimension of the locally ringed space of `W` (stalk dimensions).
-/

@[expose] public section

open scoped Topology
open TopologicalSpace Opposite CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

noncomputable section

universe u

namespace Hironaka

/-! ### The projectivity parameter  -/

/-- A predicate "projective morphism" on morphisms of analytic `ℂ`-spaces: `IsProjectiveFirstAn` (literal first definition,
p. 126) or `IsProjectiveFirstAnClosed` (closed-immersion reading). -/
def ProjPred : Type 1 := ∀ {X' X : LRSOver ℂ}, IsAnalyticSpace X' → IsAnalyticSpace X → (X' ⟶ X) → Prop

/-- The analytic `ℂ`-space `X` admits a projective morphism (in the sense `proj`) to a complex Stein space. -/
def AdmitsProjectiveToStein (proj : ProjPred) (X : LRSOver ℂ) (hX : IsAnalyticSpace X) : Prop :=
  ∃ (S : LRSOver ℂ) (hS : IsSteinSpace S) (p : X ⟶ S), proj hX hS.1 p

/-! ### The conclusions of Main Theorems I′(n) and II′(N) -/

namespace AnalyticSuccession

variable {K : Type} [RCLike K] {Λ : Type} [LinearOrder Λ] [WellFoundedLT Λ] [OrderBot Λ] (S : AnalyticSuccession K Λ)

/-- The properties (i)-(iv) of Main Theorem I′(n) (p. 155) for the systems `W(λ)`, `V_i(λ)`:
(i) `W(λ)` is reduced, `D(λ) ⊆ W(λ) ⊆ V_i(λ)`; (ii) `D(λ)` is non-singular and does not contain any simple point of `W(λ)` at
which `X(λ)` and all `V_i(λ)` are normally flat along `W(λ)`; (iii) `X(λ)` and the `V_i(λ)` are normally flat along `D(λ)`;
(iv) `W(γ)` is non-singular and the `V_i(γ)`, `X(γ)` are normally flat along `W(γ)`.  (Inclusions of subspaces are reverse
inclusions of ideal sheaves; the "induced successions of monoidal transformations" of (i) are the step relations of the strict
systems.) -/
def IsMainIPrimeNConclusion {a : ℕ} (γ : Λ) (Ws : S.StrictSystem) (Vs : Fin (a + 1) → S.StrictSystem) : Prop :=
  (∀ b : Λ, (Ws.I b).IsReduced) ∧
  (∀ (b c : Λ) (h : b ⋖ c), (S.center h).IsSubspaceOf (Ws.I b)) ∧
  (∀ (b : Λ) (i : Fin (a + 1)), (Ws.I b).IsSubspaceOf ((Vs i).I b)) ∧
  (∀ (b c : Λ) (h : b ⋖ c), (S.center h).IsCoherent ∧ (S.center h).subspace.IsNonsingular ∧
      ∀ x ∈ (S.center h).zeroSet, ¬ IdealSheaf.IsResolvedAt (fun i => (Vs i).I b) (Ws.I b) x) ∧
  (∀ (b c : Λ) (h : b ⋖ c), ∀ x ∈ (S.center h).zeroSet, IdealSheaf.IsNormallyFlatSubAt ⊥ (S.center h) x ∧
      ∀ i, IdealSheaf.IsNormallyFlatSubAt ((Vs i).I b) (S.center h) x) ∧
  ((Ws.I γ).subspace.IsNonsingular ∧ ∀ x ∈ (Ws.I γ).zeroSet, IdealSheaf.IsNormallyFlatSubAt ⊥ (Ws.I γ) x ∧
      ∀ i, IdealSheaf.IsNormallyFlatSubAt ((Vs i).I γ) (Ws.I γ) x)

end AnalyticSuccession

/-! ### The statements I′(n), II′(N), I″(n), II″(N) -/

/-- The shape of Main Theorem I′(n) and I″(n), for analytic `K`-spaces with an extra hypothesis `extra` on `X`. -/
def MainIStatement (K : Type) [RCLike K] (n : ℕ) (extra : ∀ X : LRSOver K, IsAnalyticSpace X → Prop) : Prop :=
  ∀ (X : LRSOver K) (hX : IsAnalyticSpace X) (W : IdealSheaf X.left), W.IsCoherent → W.IsReduced →
    W.subspace.dim = (n : WithBot ℕ∞) →
    ∀ (a : ℕ) (V : Fin (a + 1) → IdealSheaf X.left), (∀ i, (V i).IsCoherent) → (∀ i, W.IsSubspaceOf (V i)) →
    extra X hX →
      ∃ (Λ : Type) (_ : LinearOrder Λ) (_ : WellFoundedLT Λ) (_ : OrderBot Λ) (_ : Countable Λ)
        (Sc : AnalyticSuccession K Λ) (γ : Λ) (e : Sc.obj ⊥ ≅ X), (∀ b : Λ, b ≤ γ) ∧ Sc.IsLocallyFinite ∧
        ∃ (Ws : Sc.StrictSystem) (Vs : Fin (a + 1) → Sc.StrictSystem),
          Ws.I ⊥ = W.pullback e.hom.left ∧ (∀ i, (Vs i).I ⊥ = (V i).pullback e.hom.left) ∧
          Sc.IsMainIPrimeNConclusion γ Ws Vs

/-- The shape of Main Theorem II′(N) and II″(N), with an extra hypothesis `extra` on `X`. -/
def MainIIStatement (K : Type) [RCLike K] (N : ℕ) (extra : ∀ X : LRSOver K, IsAnalyticSpace X → Prop) : Prop :=
  ∀ (X : LRSOver K) (hX : IsAnalyticSpace X), IsNonsingularSpace X → X.left.dim = (N : WithBot ℕ∞) →
    ∀ E₀ : IdealSheaf X.left, E₀.IsCoherent → E₀.IsReduced → E₀.IsEverywhereOfCodim 1 →
    ∀ J₀ : IdealSheaf X.left, J₀.IsCoherent → (∀ y, J₀.stalkIdeal y ≠ ⊥) → extra X hX → E₀.HasOnlyNormalCrossings →
      ∃ (Λ : Type) (_ : LinearOrder Λ) (_ : WellFoundedLT Λ) (_ : OrderBot Λ) (_ : Countable Λ)
        (Sc : AnalyticSuccession K Λ) (γ : Λ) (e : Sc.obj ⊥ ≅ X), (∀ b : Λ, b ≤ γ) ∧ Sc.IsLocallyFinite ∧
        ∃ (Js : Sc.WeakSystem) (Es : Sc.BoundarySystem),
          Js.I ⊥ = J₀.pullback e.hom.left ∧ Es.I ⊥ = E₀.pullback e.hom.left ∧
          Sc.HasNonsingularIrreducibleCenters ∧ Sc.NuConstantPositive Js ∧ Sc.BoundaryNormalCrossings Es ∧
          Sc.FinalTrivial γ Js Es

/-- **Main Theorem I′(n)** (p. 155), for a given reading `proj` of "projective morphism".

Argued (p. 155 "will be stated and proved"; the deduction of pp. 157-158 from I(n′) is not proved here); not proved here.
Formalization notes (encoding): see the module docstring. -/
def MainTheoremIPrimeNWith (proj : ProjPred) (n : ℕ) : Prop :=
  MainIStatement ℂ n (fun X hX => AdmitsProjectiveToStein proj X hX)

/-- **Main Theorem I′(n)** (p. 155), the literal first definition of "projective" (p. 126).

> We assume that there exists a projective morphism of X to a complex Stein space. (See § 1 for the definition of a complex
> Stein space, and § 2 for the definition of a projective morphism.) (p. 155)

Argued (the deduction of pp. 157-158); not proved here. -/
@[blueprint "thm:0.S7-main-I-prime-n"
  (statement := /-- \textbf{Main Theorem I$'(n)$.} Let $X$ be an analytic $\mathbf C$-space, $W$ a reduced analytic subspace of $X$ of
    dimension $n$, $V_i$ ($0\le i\le a$) analytic subspaces of $X$ each containing $W$. Assume there is a projective morphism of
    $X$ to a complex Stein space. Then there exist a countable well-ordered set $\Lambda$ with maximal element $\gamma$ and a
    locally finite succession of monoidal transformations $\{f_\lambda\colon X(\lambda+1)\to X(\lambda)\}$ with centers
    $D(\lambda)$, $X(0)=X$, with the properties (i)--(iv): (i) reduced $W(\lambda)$ and analytic subspaces $V_i(\lambda)$ with
    $D(\lambda)\subseteq W(\lambda)\subseteq V_i(\lambda)$ and induced successions; (ii) $D(\lambda)$ is non-singular and contains
    no simple point of $W(\lambda)$ at which $X(\lambda)$ and all $V_i(\lambda)$ are normally flat along $W(\lambda)$; (iii)
    $X(\lambda)$, $V_i(\lambda)$ are normally flat along $D(\lambda)$; (iv) $W(\gamma)$ is non-singular and $V_i(\gamma)$,
    $X(\gamma)$ are normally flat along $W(\gamma)$. (p.~155.) Not proved here: argued. Formalization note: ``projective'' is
    the literal first definition (p.~126); see \cref{thm:0.S7-main-I-prime-n-closed}. -/)
  (latexEnv := "theorem")]
def MainTheoremIPrimeN (n : ℕ) : Prop := MainTheoremIPrimeNWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f) n

/-- **Main Theorem I′(n)** (p. 155), the closed-immersion reading of "projective" (`IsProjectiveFirstAnClosed`), stated beside
the literal reading. -/
@[blueprint "thm:0.S7-main-I-prime-n-closed"
  (statement := /-- Main Theorem I$'(n)$ with the closed-immersion reading of ``projective morphism'' (p.~126), stated beside the
    literal reading \cref{thm:0.S7-main-I-prime-n}. Not proved here: argued. -/)
  (latexEnv := "theorem")]
def MainTheoremIPrimeNClosed (n : ℕ) : Prop :=
  MainTheoremIPrimeNWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f) n

/-- **Main Theorem II′(N)** (p. 156), for a given reading `proj` of "projective morphism".

> MAIN THEOREM II′(N). Let X be a non-singular analytic C-space of dimension N, E_0 a reduced analytic subspace everywhere of
> codimension one of X, and J_0 a coherent sheaf of non-zero ideals on X. We assume that X admits a projective morphism of
> itself to a complex Stein space, and that E_0 has only normal crossings. Then there exists a well-ordered set Λ, countable and
> with the maximal element γ, and a locally finite succession of monoidal transformations f_λ: X_{λ+1} → X_λ with centers D_λ
> for λ ∈ Λ, where X_0 = X, such that (i) D_λ is non-singular and irreducible; (ii) if J_{λ+1} is the weak transform of J_λ by
> f_λ for all λ ∈ Λ, then ν(J_{λy}) is a positive constant for y ∈ D_λ; (iii) if E_{λ+1} is the reduced analytic subspace
> red(f_λ⁻¹(E_λ) ∪ f_λ⁻¹(D_λ)) of X_{λ+1} for all λ ∈ Λ, then E_λ has only normal crossings with D_λ; and (iv) E_γ has only
> normal crossings, and J_γ = O_{X_γ}. (p. 156)

Formalization notes: (ii) has no "equal to its maximum" (unlike Main Theorem II′, p. 152, and the algebraic II(N)); read as
printed. "Irreducible" is analytic irreducibility. -/
def MainTheoremIIPrimeNWith (proj : ProjPred) (N : ℕ) : Prop :=
  MainIIStatement ℂ N (fun X hX => AdmitsProjectiveToStein proj X hX)

/-- **Main Theorem II′(N)** (p. 156), the literal first definition of "projective".  Argued (by the same principle as I′(n),
p. 158; the inputs are unprinted); not proved here. -/
@[blueprint "thm:0.S7-main-II-prime-n"
  (statement := /-- \textbf{Main Theorem II$'(N)$.} Let $X$ be a non-singular analytic $\mathbf C$-space of dimension $N$, $E_0$ a
    reduced analytic subspace everywhere of codimension one, $J_0$ a coherent sheaf of non-zero ideals on $X$. Assume $X$
    admits a projective morphism to a complex Stein space and $E_0$ has only normal crossings. Then there exist a countable
    well-ordered set $\Lambda$ with maximal element $\gamma$ and a locally finite succession of monoidal transformations
    $f_\lambda\colon X_{\lambda+1}\to X_\lambda$ with centers $D_\lambda$, $X_0=X$, such that (i) $D_\lambda$ is non-singular
    and irreducible; (ii) if $J_{\lambda+1}$ is the weak transform of $J_\lambda$ by $f_\lambda$, then $\nu(J_{\lambda y})$ is a
    positive constant for $y\in D_\lambda$; (iii) if $E_{\lambda+1}=\operatorname{red}(f_\lambda^{-1}(E_\lambda)\cup
    f_\lambda^{-1}(D_\lambda))$ then $E_\lambda$ has only normal crossings with $D_\lambda$; (iv) $E_\gamma$ has only normal
    crossings and $J_\gamma=\mathcal O_{X_\gamma}$. (p.~156.) Not proved here: argued. Formalization note: ``projective'' is the
    literal first definition (p.~126); see \cref{thm:0.S7-main-II-prime-n-closed}. -/)
  (latexEnv := "theorem")]
def MainTheoremIIPrimeN (N : ℕ) : Prop := MainTheoremIIPrimeNWith (fun hX' hX f => IsProjectiveFirstAn hX' hX f) N

/-- **Main Theorem II′(N)** (p. 156), the closed-immersion reading of "projective", stated beside the literal one. -/
@[blueprint "thm:0.S7-main-II-prime-n-closed"
  (statement := /-- Main Theorem II$'(N)$ with the closed-immersion reading of ``projective morphism'' (p.~126), stated beside the
    literal reading \cref{thm:0.S7-main-II-prime-n}. Not proved here: argued. -/)
  (latexEnv := "theorem")]
def MainTheoremIIPrimeNClosed (N : ℕ) : Prop :=
  MainTheoremIIPrimeNWith (fun hX' hX f => IsProjectiveFirstAnClosed hX' hX f) N

/-- **Main Theorem I″(n)** (p. 158), the real-analytic case.

> MAIN THEOREM I″(n). Let X be an arbitrary analytic R-space, W a reduced analytic subspace of dimension n of X, and V_i (0 ≦ i ≦
> a) a finite number of analytic subspaces of X which contain W. Then there exist Λ and a succession of monoidal transformations
> f_λ: X(λ+1) → X(λ) for λ ∈ Λ, which have the properties stated in the main theorem I′(n). (p. 158)

Argued by analogy (p. 158: "can be formulated and proved for arbitrary analytic R-spaces"); not proved here.  Formalization note
(encoding): "the properties stated in I′(n)" is the whole conclusion of I′(n) (countable, with maximal element, locally
finite, (i)-(iv)). -/
@[blueprint "thm:0.S7-main-I-double-prime"
  (statement := /-- \textbf{Main Theorem I$''(n)$.} Let $X$ be an arbitrary analytic $\mathbf R$-space, $W$ a reduced analytic
    subspace of dimension $n$, $V_i$ analytic subspaces containing $W$. Then there exist $\Lambda$ and a succession of monoidal
    transformations $f_\lambda\colon X(\lambda+1)\to X(\lambda)$ which have the properties stated in Main Theorem I$'(n)$.
    (p.~158.) Not proved here: argued by analogy. -/)
  (latexEnv := "theorem")]
def MainTheoremIDoublePrime (n : ℕ) : Prop := MainIStatement ℝ n (fun _ _ => True)

/-- **Main Theorem II″(N)** (p. 158-159), the real-analytic case.

> MAIN THEOREM II″(N). Let X be a non-singular analytic R-space, E_0 a reduced analytic subspace everywhere of codimension one of
> X, and J_0 a coherent sheaf of non-zero ideals on X. We assume that E_0 has only normal crossings. Then there exist Λ and a
> succession of monoidal transformations f_λ: X_{λ+1} → X_λ for λ ∈ Λ, which have the properties stated in the main theorem
> II′(N). (pp. 158-159)

Argued by analogy; not proved here.  Formalization note (encoding): the printed statement has no "of dimension N"; the natural
hypothesis `dim X = N` of II′(N) is added (an omitted hypothesis natural in context). -/
@[blueprint "thm:0.S7-main-II-double-prime"
  (statement := /-- \textbf{Main Theorem II$''(N)$.} Let $X$ be a non-singular analytic $\mathbf R$-space (of dimension $N$), $E_0$ a
    reduced analytic subspace everywhere of codimension one, $J_0$ a coherent sheaf of non-zero ideals on $X$, $E_0$ with only
    normal crossings. Then there exist $\Lambda$ and a succession of monoidal transformations $f_\lambda$ which have the
    properties stated in Main Theorem II$'(N)$. (pp.~158--159.) Not proved here: argued by analogy. Formalization note: the
    dimension $N$ is added as in II$'(N)$. -/)
  (latexEnv := "theorem")]
def MainTheoremIIDoublePrime (N : ℕ) : Prop := MainIIStatement ℝ N (fun _ _ => True)

/-- **Main Theorems I′(n), II′(N) without the projectivity assumption for `n ≤ 3`, `N ≤ 3`** (p. 159): "the main theorems
I′(n) and II′(N) can be proved without the assumption on the existence of a projective morphism of X to a complex Stein space
if n ≦ 3 and N ≦ 3. Their proofs are non-trivial, and will be presented on another occasion."

Deferred ("on another occasion"); not proved here. -/
@[blueprint "thm:0.S7-main-prime-no-proj"
  (statement := /-- The Main Theorems I$'(n)$ and II$'(N)$ hold without the assumption on the existence of a projective morphism of
    $X$ to a complex Stein space if $n\le3$ and $N\le3$. (p.~159.) Not proved here: deferred (``on another occasion''). -/)
  (latexEnv := "theorem")]
def MainTheoremPrimeNoProjective : Prop :=
  (∀ n : ℕ, n ≤ 3 → MainIStatement ℂ n (fun _ _ => True)) ∧ ∀ N : ℕ, N ≤ 3 → MainIIStatement ℂ N (fun _ _ => True)

/-! ### The canonical modification of I′(n) (pp. 155-156) -/

/-- **"Notice that we have a canonical modification f: X(γ) → X which is a proper morphism, and that it induces such
modifications W(γ) → W and V_i(γ) → V_i, for all i. In fact, if U is the maximal open subset … then U is dense and equal to the
domain of definition of f⁻¹ | W."** (pp. 155-156)

Stated without proof (p. 155: "Notice"); not proved here.  Formalization notes (encoding): for every succession as in the
conclusion of I′(n), `f = (X(γ) → X(0) ≅ X)` is a proper modification inducing proper modifications `W(γ) → W`, `V_i(γ) → V_i`;
`U` is the interior, in the space of `W`, of the set of points which are simple on `W` with `X`, `V_i` normally flat along `W`;
"`f⁻¹|W`" is the restriction of the rational application `f⁻¹` to `W`: its domain of definition is the set of points of `W` at which
the morphism `f⁻¹` is defined (reading (A); the reading as a rational application of `W` with its own domain of definition makes
the claim false). -/
@[blueprint "prop:0.S7-main-I-prime-n-modification"
  (statement := /-- For a succession as in Main Theorem~I$'(n)$ the canonical $f\colon X(\gamma)\to X$ is a modification which is a
    proper morphism and induces modifications $W(\gamma)\to W$, $V_i(\gamma)\to V_i$ which are proper; and if $U$ is the maximal
    open subset of $\mathbf W$ whose points are simple on $W$ and at which $X$ and the $V_i$ are normally flat along $W$, then $U$
    is dense and equal to the domain of definition of $f^{-1}|W$. (pp.~155--156.) Not proved here: stated without proof. -/)
  (latexEnv := "proposition")]
def MainTheoremIPrimeNModification : Prop :=
  ∀ (X : LRSOver ℂ) (W : IdealSheaf X.left) (a : ℕ) (V : Fin (a + 1) → IdealSheaf X.left)
    (Λ : Type) (_ : LinearOrder Λ) (_ : WellFoundedLT Λ) (_ : OrderBot Λ) (Sc : AnalyticSuccession ℂ Λ) (γ : Λ)
    (e : Sc.obj ⊥ ≅ X) (Ws : Sc.StrictSystem) (Vs : Fin (a + 1) → Sc.StrictSystem),
    Sc.IsLocallyFinite → (∀ b : Λ, b ≤ γ) → Ws.I ⊥ = W.pullback e.hom.left →
    (∀ i, (Vs i).I ⊥ = (V i).pullback e.hom.left) → Sc.IsMainIPrimeNConclusion γ Ws Vs →
      (IsProperAnalytic (Sc.toBase γ ≫ e.hom) ∧ (RationalSApplication.ofHom (Sc.toBase γ ≫ e.hom)).IsModification ∧
        (∃ φ : IdealSheaf.subspaceOver (Sc.obj γ) (Ws.I γ) ⟶ IdealSheaf.subspaceOver X W,
          φ ≫ Over.homMk W.subspaceHom rfl = Over.homMk (Ws.I γ).subspaceHom rfl ≫ (Sc.toBase γ ≫ e.hom) ∧
            IsProperAnalytic φ ∧ (RationalSApplication.ofHom φ).IsModification) ∧
        ∀ i, ∃ φ : IdealSheaf.subspaceOver (Sc.obj γ) ((Vs i).I γ) ⟶ IdealSheaf.subspaceOver X (V i),
          φ ≫ Over.homMk (V i).subspaceHom rfl = Over.homMk ((Vs i).I γ).subspaceHom rfl ≫ (Sc.toBase γ ≫ e.hom) ∧
            IsProperAnalytic φ ∧ (RationalSApplication.ofHom φ).IsModification) ∧
      (Dense (interior {x' : W.subspace | IdealSheaf.IsResolvedAt V W (W.subspaceHom.base x')}) ∧
        ∀ finv : RationalSApplication X (Sc.obj γ),
          RationalSApplication.IsInverseOf finv (RationalSApplication.ofHom (Sc.toBase γ ≫ e.hom)) →
            W.subspaceHom.base '' interior {x' : W.subspace | IdealSheaf.IsResolvedAt V W (W.subspaceHom.base x')} =
              W.zeroSet ∩ (finv.domain : Set X.left))

end Hironaka

end
