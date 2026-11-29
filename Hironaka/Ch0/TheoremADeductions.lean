/-
Copyright (c) 2026 Daattavya Aggarwal, Minhyong Kim, Oisin Kim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daattavya Aggarwal, Minhyong Kim, Oisin Kim
-/
module

public import Hironaka.Ch0.AnalyticMainTheorems

/-!
# Ch. 0 §7 (p. 150): the sequence of Theorem (a) is finite in the algebraic case

> Then the sequence is necessarily finite over any quasi-compact (or compact) subset W of the underlying topological space
> of X, i.e., if W_0 = W and W_{i+1} = f_i⁻¹(W_i) for all i, then X_i has no multiple points in W_i for some integer i.
> Thus the sequence is finite in the algebraic case, and in both cases we have the projective limit ... (p. 150)

Argued in the paper; proved here along the printed argument: the finiteness over every quasi-compact `W` is applied to
`W = X`, which is quasi-compact because an algebraic `B`-scheme is quasi-compact over the affine `Spec B`.  The input is
the algebraic case of Theorem (a) (`TheoremA.algebraic`), an explicit hypothesis.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Hironaka

universe u

namespace TheoremA

/-- Gap filled: the preimage subsets `W_i` of `W_0 = X` (p. 150) are all of `X_i`: the preimage of the whole space under
any map is the whole space. -/
lemma chainPreimage_univ {α : ℕ → Type*} (g : ∀ i, α (i + 1) → α i) (i : ℕ) :
    chainPreimage g (Set.univ : Set (α 0)) i = Set.univ := by
  induction i with
  | zero => rfl
  | succ i ih => simp [chainPreimage, ih]

/-- Gap filled: an algebraic `B`-scheme is quasi-compact (as a topological space).  The structure morphism is quasi-compact
and `Spec B` is quasi-compact (affine). -/
lemma compactSpace_of_isReducedAlgebraicBScheme {B : Type u} [Field B] {X : Scheme.{u}}
    {pX : X ⟶ Spec (CommRingCat.of B)} (h : IsReducedAlgebraicBScheme pX) : CompactSpace X := by
  have : QuasiCompact pX := h.1.1.2.2
  exact QuasiCompact.compactSpace_of_compactSpace pX

/-- **"Thus the sequence is finite in the algebraic case"** (p. 150): some `X_i` has no multiple points.

> Then the sequence is necessarily finite over any quasi-compact (or compact) subset W of the underlying topological space of X,
> i.e., if W_0 = W and W_{i+1} = f_i⁻¹(W_i) for all i, then X_i has no multiple points in W_i for some integer i. Thus the
> sequence is finite in the algebraic case, … (p. 150)

Argued in the paper; proved here along the printed argument.  The hypothesis is the algebraic case of Theorem (a)
(`TheoremA.algebraic`, cited from Zariski).  Proof: apply its finiteness over quasi-compact `W` to `W = X`; then every
`W_i` is all of `X_i`, so every point of `X_i` is simple, i.e. `X_i` is non-singular.
Gap filled: `X` is quasi-compact (`compactSpace_of_isReducedAlgebraicBScheme`), and the subsets `W_i` are all of `X_i`
(`chainPreimage_univ`). -/
theorem algebraic_finite_of_algebraic (h : algebraic.{u}) : algebraic_finite.{u} := by
  intro B _ _ X pX hX hdim S hS
  have := compactSpace_of_isReducedAlgebraicBScheme hX
  obtain ⟨hfin, -⟩ := h B X pX hX hdim S hS
  obtain ⟨i, hi⟩ := hfin Set.univ isCompact_univ
  refine ⟨i, fun x => hi x ?_⟩
  have : chainPreimage (fun i x => (S.fs i).base x) (S.e.hom.base ⁻¹' (Set.univ : Set X)) i = Set.univ := by
    simpa using chainPreimage_univ (fun i x => (S.fs i).base x) i
  rw [this]
  trivial

end TheoremA

end Hironaka

end
