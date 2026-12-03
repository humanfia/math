import Mathlib

/-! Bounded Hilbert-space sequences represent limits of their test pairings. -/

open Filter Set
open scoped Topology

namespace Submission.Obl.Root.WeakHilbertLimit

/-- A bounded sequence in a real Hilbert space represents every convergent test
pairing by a single vector, with the same norm bound. The test set need not be
linear or dense. -/
theorem exists_representative {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    {u : ℕ → H} {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C)
    {z : ι → H} {L : ι → ℝ}
    (hlim : ∀ i, Tendsto (fun n => inner ℝ (u n) (z i)) atTop (𝓝 (L i))) :
    ∃ g : H, ‖g‖ ≤ C ∧ ∀ i, inner ℝ g (z i) = L i := by
  let q : ℕ → WeakDual ℝ H := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  have hq (n : ℕ) : q n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) C := by
    simpa [q, Metric.mem_closedBall, dist_zero_right] using hu n
  obtain ⟨a, ha, hcluster⟩ :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).exists_mapClusterPt
      (show Filter.map q atTop ≤ 𝓟 (WeakDual.toStrongDual ⁻¹'
        Metric.closedBall (0 : StrongDual ℝ H) C) from
        Filter.tendsto_principal.mpr (Eventually.of_forall hq))
  refine ⟨(InnerProductSpace.toDual ℝ H).symm a.toStrongDual, ?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using ha
  · intro i
    rw [InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
    have heval : Tendsto (fun b : WeakDual ℝ H => b (z i)) (Filter.map q atTop)
        (𝓝 (L i)) := by
      simpa only [tendsto_map'_iff, Function.comp_def, q,
        StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply] using hlim i
    have hc := hcluster.map (WeakDual.eval_continuous (z i)).continuousAt heval
    exact eq_of_nhds_neBot hc

/-- Boundedness and convergence on a separating family of Hilbert-space tests
imply convergence of every inner-product pairing. -/
theorem tendsto_inner_of_separating_tests {H ι κ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {l : Filter κ} {u : κ → H} {g : H} {C : ℝ}
    (hu : ∀ᶠ n in l, ‖u n‖ ≤ C) {z : ι → H}
    (hsep : ∀ a b : H, (∀ i, inner ℝ a (z i) = inner ℝ b (z i)) → a = b)
    (hlim : ∀ i, Tendsto (fun n => inner ℝ (u n) (z i)) l (𝓝 (inner ℝ g (z i))))
    (y : H) : Tendsto (fun n => inner ℝ (u n) y) l (𝓝 (inner ℝ g y)) := by
  let q : κ → WeakDual ℝ H := fun n =>
    StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H (u n))
  let a : WeakDual ℝ H := StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H g)
  have hq : ∀ᶠ n in l, q n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual ℝ H) C := by
    simpa [q, Metric.mem_closedBall, dist_zero_right] using hu
  have ht : Tendsto q l (𝓝 a) := by
    apply (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) C).tendsto_nhds_of_unique_mapClusterPt hq
    intro b _ hb
    have he : (InnerProductSpace.toDual ℝ H).symm b.toStrongDual = g := by
      apply hsep
      intro i
      rw [InnerProductSpace.toDual_symm_apply, WeakDual.toStrongDual_apply]
      have hi : Tendsto (fun c : WeakDual ℝ H => c (z i)) (Filter.map q l)
          (𝓝 (inner ℝ g (z i))) := by
        simpa only [tendsto_map'_iff, Function.comp_def, q,
          StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply] using hlim i
      exact eq_of_nhds_neBot (hb.map (WeakDual.eval_continuous (z i)).continuousAt hi)
    apply WeakDual.toStrongDual.injective
    apply (InnerProductSpace.toDual ℝ H).symm.injective
    simpa [a] using he
  simpa only [Function.comp_def,q,a,StrongDual.toWeakDual_apply,
    InnerProductSpace.toDual_apply_apply] using (WeakDual.eval_continuous y).tendsto a |>.comp ht

end Submission.Obl.Root.WeakHilbertLimit
