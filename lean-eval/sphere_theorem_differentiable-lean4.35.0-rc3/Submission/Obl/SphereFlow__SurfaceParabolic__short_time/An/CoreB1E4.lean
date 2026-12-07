import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1E3

/-! Summing the chart coercivity estimates. -/
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

lemma dissipation_eq (n : ℕ) {u : M → ℝ} (hu : A.Smooth u) :
    (∑ i, ∫ z, A.wt i z * (0 + ∑ j ∈ Finset.range (n + 1), hs2 (j + 1) (A.hat i u) z)) =
      A.energy (n + 1) u - A.energy 0 u := by
  unfold Atlas.energy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Integrable (fun z => A.wt i z *
      (0 + ∑ j ∈ Finset.range (n + 1), hs2 (j + 1) (A.hat i u) z)) :=
    wt_sum_integrable A i (hu i) (Finset.range (n + 1)) (fun j => j + 1) 0
  have h0 := wt_hs2_integrable A hu i 0
  have he : (fun z => A.wt i z * ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i u) z) =
      fun z => A.wt i z * (0 + ∑ j ∈ Finset.range (n + 1), hs2 (j + 1) (A.hat i u) z) +
        A.wt i z * ∑ j ∈ Finset.range (0 + 1), hs2 j (A.hat i u) z := by
    funext z
    rw [Finset.sum_range_succ']
    simp only [Finset.sum_range_one, zero_add, mul_add]
  rw [he, MeasureTheory.integral_add hd h0]
  ring

lemma mass_energy_eq (n : ℕ) {u : M → ℝ} (hu : A.Smooth u) :
    (∑ i, ∫ z, A.wt i z * (1 + ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z)) =
      (∑ i, ∫ z, A.wt i z) + A.energy n u := by
  unfold Atlas.energy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (fun z => A.wt i z * (1 + ∑ j ∈ Finset.range (n + 1), hs2 (id j) (A.hat i u) z)) =
      fun z => A.wt i z + A.wt i z * ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z := by
    funext z; simp only [id_eq, mul_add, mul_one]
  rw [he, MeasureTheory.integral_add (wt_integrable A i) (wt_hs2_integrable A hu i n)]

lemma unweighted_energy_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → ℝ, A.Smooth u →
    (∑ i, ∫ z, (Kc A i).indicator (fun z => ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z) z) ≤
      C * A.energy n u := by
  choose C hC using fun j : ℕ => chart_sq_le_energy A j
  refine ⟨(Fintype.card A.ι : ℝ) * ∑ j ∈ Finset.range (n + 1), |C j|, by positivity, ?_⟩
  intro u hu
  have hi : ∀ i, (∫ z, (Kc A i).indicator
      (fun z => ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z) z) ≤
      (∑ j ∈ Finset.range (n + 1), |C j|) * A.energy n u := by
    intro i
    have he : (fun z => (Kc A i).indicator
        (fun z => ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z) z) =
        fun z => ∑ j ∈ Finset.range (n + 1), (Kc A i).indicator (fun z => hs2 j (A.hat i u) z) z := by
      funext z
      by_cases hz : z ∈ Kc A i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
    rw [he, integral_finset_sum _ fun j _ => ind_integrable A i (g := A.hat i u) (hu i) j, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    exact chart_bound_abs A (hC j) hu i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)
  calc _ ≤ ∑ _i : A.ι, (∑ j ∈ Finset.range (n + 1), |C j|) * A.energy n u :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp; ring

lemma main_global (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    (n s₀ m₀ : ℕ) (hs : s₀ + 2 ≤ m₀) (hn : n + 1 ≤ 2 * s₀) (hs1 : 1 ≤ s₀) (R : ℝ) :
    ∃ m > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → ℝ, A.Smooth u → A.energy m₀ u ≤ R →
      (∑ i, ∑ N ∈ Finset.range (n + 1), ∑ wd : Fin N → Fin 2,
        ∫ z, A.wt i z * (dw wd (A.hat i u) z * dw wd (A.hat i (Fx A P K k u)) z)) ≤
      -(m / 4) * A.energy (n + 1) u + C * (1 + A.energy n u) := by
  obtain ⟨m, hm, C₁, C₃, hC₁, hC₃, hmain⟩ := main_chart A P hP hK k n s₀ m₀ hs hn hs1 R
  obtain ⟨D, hD, hDb⟩ := unweighted_energy_bound A n
  let W : ℝ := ∑ i, ∫ z, A.wt i z
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    MeasureTheory.integral_nonneg fun z => wt_nonneg' A i z
  refine ⟨m, hm, m / 4 + C₁ * D + C₃ * (W + 1), by positivity, ?_⟩
  intro u hu hR
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmain u hu hR i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  rw [dissipation_eq A n hu, mass_energy_eq A n hu] at hh
  have hlow := energy_mono A (Nat.zero_le n) u hu
  have hb := mul_le_mul_of_nonneg_left (hDb u hu) hC₁
  have he := energy_nonneg A n u
  have hprod : 0 ≤ C₃ * W * A.energy n u := by positivity
  dsimp only [W] at *
  nlinarith

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
