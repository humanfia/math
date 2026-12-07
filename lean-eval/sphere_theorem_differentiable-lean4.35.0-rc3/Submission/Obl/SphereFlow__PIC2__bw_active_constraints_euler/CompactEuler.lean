import Mathlib

namespace Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler

open Set
open scoped Topology

/-- A positive derivative on the zero set gives a uniform scalar Euler margin. -/
lemma compact_scalar_euler {D : Type*} [TopologicalSpace D] {K : Set D}
    (hK : IsCompact K) (A G : D → ℝ) (hA : ContinuousOn A K)
    (hG : ContinuousOn G K) (hpos : ∀ z ∈ K, 0 ≤ A z)
    (hactive : ∀ z ∈ K, A z = 0 → 0 < G z) :
    ∃ δ τ : ℝ, 0 < δ ∧ 0 < τ ∧ ∀ z ∈ K, ∀ t ∈ Ioc 0 τ,
      δ * t ≤ A z + t * G z := by
  obtain ⟨m, hm, hmin⟩ := hK.exists_forall_le' (hA.sup hG) (a := (0 : ℝ)) (by
    intro z hz
    rcases (hpos z hz).eq_or_lt with h | h
    · exact (hactive z hz h.symm).trans_le (le_max_right _ _)
    · exact h.trans_le (le_max_left _ _))
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hG.abs).bddAbove
  let b : ℝ := |B| + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hbound : ∀ z ∈ K, -b ≤ G z := by
    intro z hz
    have hh : |G z| ≤ B := hB (mem_image_of_mem _ hz)
    have := neg_abs_le (G z)
    have := le_abs_self B
    dsimp [b]
    linarith
  let δ : ℝ := m / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, δ / (b + δ), hδ, div_pos hδ (add_pos hb hδ), ?_⟩
  intro z hz t ht
  have ht0 : 0 ≤ t := ht.1.le
  by_cases ha : A z ≤ δ
  · have hag : m ≤ G z := by
      have h := hmin z hz
      rcases le_max_iff.mp h with h | h
      · dsimp [δ] at ha
        linarith
      · exact h
    have hdg : δ ≤ G z := by dsimp [δ]; linarith
    have := mul_le_mul_of_nonneg_left hdg ht0
    linarith [hpos z hz]
  · have htime : t * (b + δ) ≤ δ := (le_div_iff₀ (add_pos hb hδ)).mp ht.2
    have hmul := mul_le_mul_of_nonneg_left (hbound z hz) ht0
    linarith

/-- Jointly continuous linear tests have a uniform norm bound on compact index sets. -/
lemma compact_linear_bound {P Z E : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Z] [CompactSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : P → Z → E →ₗ[ℝ] ℝ)
    (hF : Continuous (fun x : (P × Z) × E => F x.1.1 x.1.2 x.2)) :
    ∃ M : ℝ, 0 < M ∧ ∀ p z v, |F p z v| ≤ M * ‖v‖ := by
  have hc : IsCompact ((univ : Set (P × Z)) ×ˢ Metric.closedBall (0 : E) 1) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := (hc.image hF.abs).bddAbove
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro p z v
  by_cases hv : v = 0
  · simp [hv]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hh : |F p z (‖v‖⁻¹ • v)| ≤ B :=
    hB (mem_image_of_mem (fun x : (P × Z) × E => |F x.1.1 x.1.2 x.2|)
      (show ((p, z), ‖v‖⁻¹ • v) ∈ (univ : Set (P × Z)) ×ˢ Metric.closedBall (0 : E) 1 from
        ⟨mem_univ _, by simpa [Metric.mem_closedBall, dist_zero_right, hnorm]⟩))
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hn)] at hh
  have hmul := mul_le_mul_of_nonneg_left hh hn.le
  have hcancel : ‖v‖ * (‖v‖⁻¹ * |F p z v|) = |F p z v| := by
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [hcancel] at hmul
  calc
    |F p z v| ≤ ‖v‖ * B := hmul
    _ ≤ (|B| + 1) * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right (le_abs_self B) hn.le
      nlinarith

/-- The Euler estimate for one compact family of linear inequalities. -/
lemma compact_constraints_euler {P Z E : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace Z] [CompactSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : P → Z → E →ₗ[ℝ] ℝ)
    (hF : Continuous (fun x : (P × Z) × E => F x.1.1 x.1.2 x.2))
    (Q : E → E) (hQ : Continuous Q) {K : Set (P × E)} (hK : IsCompact K)
    (hpos : ∀ x ∈ K, ∀ z, 0 ≤ F x.1 z x.2)
    (hactive : ∀ x ∈ K, ∀ z, F x.1 z x.2 = 0 → 0 < F x.1 z (Q x.2)) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∀ x ∈ K, ∀ t ∈ Ioc 0 τ,
      ∀ S : E, ‖S - (x.2 + t • Q x.2)‖ ≤ c * t → ∀ z, 0 ≤ F x.1 z S := by
  have hAc : Continuous (fun y : (P × E) × Z => F y.1.1 y.2 y.1.2) :=
    hF.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)
  have hGc : Continuous (fun y : (P × E) × Z => F y.1.1 y.2 (Q y.1.2)) :=
    hF.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk
      (hQ.comp continuous_fst.snd))
  obtain ⟨δ, τ, hδ, hτ, hscalar⟩ := compact_scalar_euler
    (hK.prod (isCompact_univ : IsCompact (univ : Set Z)))
    (fun y : (P × E) × Z => F y.1.1 y.2 y.1.2)
    (fun y : (P × E) × Z => F y.1.1 y.2 (Q y.1.2))
    hAc.continuousOn hGc.continuousOn
    (fun y hy => hpos y.1 hy.1 y.2)
    (fun y hy => hactive y.1 hy.1 y.2)
  obtain ⟨M, hM, hbound⟩ := compact_linear_bound F hF
  refine ⟨δ / M, τ, div_pos hδ hM, hτ, ?_⟩
  intro x hx t ht S hS z
  have hs := hscalar (x, z) ⟨hx, mem_univ _⟩ t ht
  have hb := hbound x.1 z (S - (x.2 + t • Q x.2))
  have he := mul_le_mul_of_nonneg_left hS hM.le
  have hcancel : M * (δ / M * t) = δ * t := by field_simp
  rw [hcancel] at he
  have hl := (neg_abs_le (F x.1 z (S - (x.2 + t • Q x.2))))
  rw [map_sub, map_add, map_smul, smul_eq_mul] at hb hl
  linarith

end Submission.Obl.SphereFlow__PIC2__bw_active_constraints_euler
