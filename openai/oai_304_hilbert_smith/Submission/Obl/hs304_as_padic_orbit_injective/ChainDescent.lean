import Submission.Obl.hs304_as_padic_orbit_injective.CochainEvaluation

namespace Submission.Obl.hs304_as_padic_orbit_injective

noncomputable section

/-- A locally small chain transfer, together with a locally small homotopy of
its projection to the identity, descends an Alexander–Spanier primitive. -/
theorem locallyExact_of_chain_transfer {E Y : Type*} [TopologicalSpace Y]
    (n : ℕ) (q : E → Y) (c : (Fin (n + 1) → Y) → ℚ) (u : (Fin n → E) → ℚ)
    (T : OrderedChain Y →ₗ[ℚ] OrderedChain E)
    (H : OrderedChain Y →ₗ[ℚ] OrderedChain Y)
    (hlocal : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      ∀ v : Fin (n + 1) → Y, (∀ i, v i ∈ V) →
        boundary (T (simplex (List.ofFn v))) = T (boundary (simplex (List.ofFn v))) ∧
        (boundary (H (simplex (List.ofFn v))) + H (boundary (simplex (List.ofFn v))) =
          pushChain q (T (simplex (List.ofFn v))) - simplex (List.ofFn v)) ∧
        (∀ s ∈ (T (simplex (List.ofFn v))).support, ∃ h : s.length = n + 1,
          coboundary u (tupleOfList s h) = c (q ∘ tupleOfList s h)) ∧
        (∀ s ∈ (H (simplex (List.ofFn v))).support, ∃ h : s.length = n + 2,
          coboundary c (tupleOfList s h) = 0)) :
    LocallyExactAlong n id c := by
  let L : OrderedChain Y →ₗ[ℚ] ℚ := (pairCochain u).comp T - (pairCochain c).comp H
  refine ⟨fun v => L (simplex (List.ofFn v)), fun y => ?_⟩
  obtain ⟨V, hV, hyV, hgood⟩ := hlocal y
  refine ⟨V, hV, hyV, fun v hv => ?_⟩
  obtain ⟨hTd, hHd, hTs, hHs⟩ := hgood v hv
  have hTlen : ∀ s ∈ (T (simplex (List.ofFn v))).support, s.length = n + 1 :=
    fun s hs => (hTs s hs).choose
  have hHlen : ∀ s ∈ (H (simplex (List.ofFn v))).support, s.length = (n + 1) + 1 :=
    fun s hs => (hHs s hs).choose
  have hTeval : pairCochain u (boundary (T (simplex (List.ofFn v)))) =
      pairCochain c (pushChain q (T (simplex (List.ofFn v)))) := by
    rw [← pairCochain_boundary u hTlen, pairCochain_pushChain q c hTlen]
    exact pairCochain_eq_on_support _ _ hTs
  have hHeval : pairCochain c (boundary (H (simplex (List.ofFn v)))) = 0 := by
    rw [← pairCochain_boundary c hHlen]
    exact pairCochain_eq_zero_of_support _ hHs
  have hpair := congrArg (pairCochain c) hHd
  simp only [map_add, map_sub, pairCochain_ofFn] at hpair
  rw [cochain_boundary_eval]
  change c v - (pairCochain u (T (boundary (simplex (List.ofFn v)))) -
    pairCochain c (H (boundary (simplex (List.ofFn v))))) = 0
  rw [← hTd, hTeval]
  linarith only [hpair, hHeval]

end

end Submission.Obl.hs304_as_padic_orbit_injective
