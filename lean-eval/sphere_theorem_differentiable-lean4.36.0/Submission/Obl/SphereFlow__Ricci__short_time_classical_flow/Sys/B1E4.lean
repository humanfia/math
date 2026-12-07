import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1E3

/-!
# Energy inequality, part 4: summing the chart estimates of the main term (layer B1E)

Vector and `d`-dimensional port of o071's `An/CoreB1E4.lean`:

* `dissipation_eq`, `mass_venergy_eq`, `unweighted_energy_bound`: the chart integrals of
  `main_chart`, summed over the charts, in terms of energies;
* `main_global`: for a tuple `V` with `∑ β, energy m₀ (V β) ≤ R`,
  `∑ α ∑ i ∑ k ≤ n ∑ wd ∫ wt D^wd V̂_α D^wd (P V)_α ≤ -(m/4) venergy (n+1) V + C (1 + venergy n V)`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1E

open B1

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

lemma dissipation_eq (n : ℕ) {u : M → ℝ} (hu : A.Smooth u) :
    (∑ i, ∫ z, A.wt i z * (0 + ∑ j ∈ Finset.range (n + 1), hs2 (j + 1) (A.hat i u) z)) =
      A.energy (n + 1) u - A.energy 0 u := by
  unfold Atlas.energy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : Integrable (fun z => A.wt i z *
      (0 + ∑ j ∈ Finset.range (n + 1), hs2 (j + 1) (A.hat i u) z)) :=
    wt_mul_integrable A i (continuousOn_const.fun_add (continuousOn_finsetSum _ fun j _ =>
      hs2_continuousOn (A.ch i).open_target (hu i) (j + 1)))
  have h0 := wt_hs2_integrable A hu i 0
  have he : (fun z => A.wt i z * ∑ j ∈ Finset.range (n + 1 + 1), hs2 j (A.hat i u) z) =
      fun z => A.wt i z * (0 + ∑ j ∈ Finset.range (n + 1), hs2 (j + 1) (A.hat i u) z) +
        A.wt i z * ∑ j ∈ Finset.range (0 + 1), hs2 j (A.hat i u) z := by
    funext z
    rw [Finset.sum_range_succ']
    simp only [Finset.sum_range_one, zero_add, mul_add]
  rw [he, MeasureTheory.integral_add hd h0]
  ring

lemma mass_venergy_eq (n : ℕ) {V : Fin N → M → ℝ} (hV : ∀ β, A.Smooth (V β)) :
    (∑ i, ∫ z, A.wt i z * (1 + ∑ β, ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i (V β)) z)) =
      (∑ i, ∫ z, A.wt i z) + A.venergy n V := by
  rw [venergy_eq_charts A hV n, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have i2 : Integrable (fun z => A.wt i z * ∑ β, ∑ j ∈ Finset.range (n + 1),
      hs2 j (A.hat i (V β)) z) :=
    wt_mul_integrable A i (continuousOn_finsetSum _ fun β _ => continuousOn_finsetSum _
      fun j _ => hs2_continuousOn (A.ch i).open_target (hV β i) j)
  rw [← MeasureTheory.integral_add (wt_integrable A i) i2]
  congr 1
  funext z
  ring

lemma unweighted_energy_bound (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : M → ℝ, A.Smooth u →
    (∑ i, ∫ z, (Kc A i).indicator
      (fun z => ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z) z) ≤ C * A.energy n u := by
  choose C hC using fun j : ℕ => chart_sq_le_energy A j
  refine ⟨(Fintype.card A.ι : ℝ) * ∑ j ∈ Finset.range (n + 1), |C j|, by positivity, ?_⟩
  intro u hu
  have hi : ∀ i, (∫ z, (Kc A i).indicator
      (fun z => ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z) z) ≤
      (∑ j ∈ Finset.range (n + 1), |C j|) * A.energy n u := by
    intro i
    have he : (fun z => (Kc A i).indicator
        (fun z => ∑ j ∈ Finset.range (n + 1), hs2 j (A.hat i u) z) z) =
        fun z => ∑ j ∈ Finset.range (n + 1),
          (Kc A i).indicator (fun z => hs2 j (A.hat i u) z) z := by
      funext z
      by_cases hz : z ∈ Kc A i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hz]
    rw [he, integral_finsetSum _ fun j _ => ind_integrable A i (g := A.hat i u) (hu i) j,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    exact chart_bound_abs A (hC j) hu i
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj)
  calc _ ≤ ∑ _i : A.ι, (∑ j ∈ Finset.range (n + 1), |C j|) * A.energy n u :=
      Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp; ring

/-- **The main term, summed over components and charts.** -/
lemma main_global (hd : 0 < d) (P : QOp A N) (hP : P.Compatible)
    (n s₀ m₀ : ℕ) (hs : s₀ + d ≤ m₀) (hn : n + 1 ≤ 2 * s₀) (R : ℝ) :
    ∃ m > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Fin N → M → ℝ, (∀ β, A.Smooth (V β)) →
      ∑ β, A.energy m₀ (V β) ≤ R →
      (∑ α, ∑ i, ∑ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d,
        ∫ z, A.wt i z * (dw wd (A.hat i (V α)) z * dw wd (A.hat i (P.op V α)) z)) ≤
      -(m / 4) * A.venergy (n + 1) V + C * (1 + A.venergy n V) := by
  obtain ⟨m, hm, A₁, θ, hA₁, hθ, hNθ, hmain⟩ := main_chart A hd P hP n s₀ m₀ hs hn R
  obtain ⟨D, hD, hDb⟩ := unweighted_energy_bound A n
  set W : ℝ := ∑ i, ∫ z, A.wt i z with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    MeasureTheory.integral_nonneg fun z => wt_nonneg' A i z
  refine ⟨m, hm, m / 2 + A₁ * D + m / 4 * W, by positivity, ?_⟩
  intro V hV hR
  have hα : ∀ α, (∑ i, ∑ k ∈ Finset.range (n + 1), ∑ wd : Fin k → Fin d,
        ∫ z, A.wt i z * (dw wd (A.hat i (V α)) z * dw wd (A.hat i (P.op V α)) z)) ≤
      -(m / 2) * (A.energy (n + 1) (V α) - A.energy 0 (V α)) +
        A₁ * (D * A.energy n (V α)) + θ * (W + A.venergy (n + 1) V) := by
    intro α
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hmain V hV hR i α)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    rw [dissipation_eq A n (hV α), mass_venergy_eq A (n + 1) hV] at hh
    have hb := mul_le_mul_of_nonneg_left (hDb (V α) (hV α)) hA₁
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun α _ => hα α)
  have e : ∑ α, (-(m / 2) * (A.energy (n + 1) (V α) - A.energy 0 (V α)) +
        A₁ * (D * A.energy n (V α)) + θ * (W + A.venergy (n + 1) V)) =
      -(m / 2) * (A.venergy (n + 1) V - A.venergy 0 V) + A₁ * (D * A.venergy n V) +
        (N : ℝ) * θ * (W + A.venergy (n + 1) V) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    simp only [Atlas.venergy]
    ring
  rw [e] at hsum
  have hV1 := venergy_nonneg A (n + 1) V
  have hVn := venergy_nonneg A n V
  have hV0 : A.venergy 0 V ≤ A.venergy n V := venergy_mono A (Nat.zero_le n) hV
  have h1 : (N : ℝ) * θ * A.venergy (n + 1) V ≤ m / 4 * A.venergy (n + 1) V :=
    mul_le_mul_of_nonneg_right hNθ hV1
  have h2 : (N : ℝ) * θ * W ≤ m / 4 * W := mul_le_mul_of_nonneg_right hNθ hW0
  have h3 : 0 ≤ m / 4 * W * A.venergy n V := by positivity
  have h4 : 0 ≤ A₁ * D := by positivity
  have h5 : 0 ≤ A₁ * D * A.venergy n V := by positivity
  nlinarith

end B1E
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
