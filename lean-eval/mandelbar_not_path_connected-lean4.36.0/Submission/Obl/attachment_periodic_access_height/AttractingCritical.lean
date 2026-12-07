import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParabolicCycleData

/-!
# The critical orbit at an attracting cycle; no simple parabolic cycle beside it

If `p₀` is fixed by `f_c^5` and attracting for `F = f_c^10`, the immediate basin contains a critical
point of `F` (`exists_critical_point_in_attracting_basin`), so `f_c^{5n}(c)` converges to a point
of the cycle of `p₀` (`attracting_critical_value`). Together with the parabolic case
(`parabolic_critical_orbit`) this shows that a parameter with an attracting `f_c^5`-fixed point has
no simple parabolic `f_c^5`-fixed point (`not_simple_parabolic_of_attracting`): the critical value
would converge to both cycles, so a point of the attracting cycle would be parabolic, but attracting
points are interior to their basins while parabolic points are not.
-/

open Complex Filter Topology Set Function Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.normalized_fatou_coordinates_five (exists_Q iterate_ten_eq)

namespace Submission.Obl.attachment_periodic_access_height

/-- If a point `w` with `f_c^j(w) = 0` lies in the `F`-basin of an `f_c^5`-fixed point `z`, then
`f_c^{5n}(c) → f_c^{j+1}(z)`. -/
lemma tendsto_critical_value_of_mem_basinOf {c z w : ℂ} (h5 : (Tantibar c)^[5] z = z)
    (hw : w ∈ basinOf ((Tantibar c)^[10]) z) {j : ℕ} (hjw : (Tantibar c)^[j] w = 0) :
    Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 ((Tantibar c)^[j + 1] z)) := by
  set f := Tantibar c with hf
  have htend : Tendsto (fun n => (f^[10])^[n] w) atTop (𝓝 z) := hw
  have hc : f 0 = c := by simp [hf, Tantibar]
  have hj1 : Continuous (f^[j + 1]) := continuous_iterate_tantibar' c (j + 1)
  have hA : Tendsto (fun m : ℕ => f^[10 * (m + 1)] c) atTop (𝓝 (f^[j + 1] z)) := by
    have h1 : Tendsto (fun m => f^[j + 1] ((f^[10])^[m + 1] w)) atTop (𝓝 (f^[j + 1] z)) :=
      (hj1.tendsto z).comp ((tendsto_add_atTop_iff_nat 1).mpr htend)
    refine h1.congr (fun m => ?_)
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← hc,
      ← Function.iterate_succ_apply, ← hjw, ← Function.iterate_add_apply]
    congr 1
    omega
  have hA' : Tendsto (fun m : ℕ => f^[10 * m] c) atTop (𝓝 (f^[j + 1] z)) :=
    (tendsto_add_atTop_iff_nat 1).mp hA
  have hfix : f^[5] (f^[j + 1] z) = f^[j + 1] z := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, h5]
  have hB : Tendsto (fun m : ℕ => f^[10 * m + 5] c) atTop (𝓝 (f^[j + 1] z)) := by
    have h1 := ((continuous_iterate_tantibar' c 5).tendsto _).comp hA'
    rw [hfix] at h1
    refine h1.congr (fun m => ?_)
    simp only [Function.comp_apply]
    rw [← Function.iterate_add_apply, add_comm]
  rw [Metric.tendsto_atTop] at hA' hB ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hA' ε hε
  obtain ⟨N₂, hN₂⟩ := hB ε hε
  refine ⟨2 * (N₁ + N₂), fun n hn => ?_⟩
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have : 5 * n = 10 * m := by omega
    rw [this]
    exact hN₁ m (by omega)
  · have : 5 * n = 10 * m + 5 := by omega
    rw [this]
    exact hN₂ m (by omega)

/-- **The critical orbit at an attracting cycle.** If `p₀` is fixed by `f_c^5` with
`‖F'(p₀)‖ < 1`, then `f_c^{5n}(c)` converges to a point of the cycle of `p₀`. -/
theorem attracting_critical_value {c p₀ : ℂ} (h5 : (Tantibar c)^[5] p₀ = p₀)
    (hlam : ‖deriv ((Tantibar c)^[10]) p₀‖ < 1) :
    ∃ k : ℕ, k ≤ 10 ∧
      Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 ((Tantibar c)^[k] p₀)) := by
  set f := Tantibar c with hf
  obtain ⟨Q, hQ⟩ := exists_Q c
  set p : ℂ[X] := (Q.map (starRingEnd ℂ)).comp Q with hp
  have hFp : f^[10] = p.eval := iterate_ten_eq hQ
  have h10 : f^[10] p₀ = p₀ := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, h5, h5]
  have hbound : ∀ w ∈ basinOf p.eval p₀, ‖w‖ ≤ escR c := by
    intro w hw
    rw [← hFp] at hw
    exact (norm_lt_escR_of_mem_filled (mem_filled_of_mem_basinOf hw)).le
  have hz : p.eval p₀ = p₀ := by
    have := h10
    rw [hFp] at this
    exact this
  have hl : ‖p.derivative.eval p₀‖ < 1 := by rw [← Polynomial.deriv, ← hFp]; exact hlam
  obtain ⟨w, hwU, hw0⟩ := exists_critical_point_in_attracting_basin p hz hl hbound
  rw [← hFp] at hwU
  have hwB : w ∈ basinOf (f^[10]) p₀ := interior_subset (connectedComponentIn_subset _ _ hwU)
  have hdw : deriv (f^[10]) w = 0 := by rw [hFp, Polynomial.deriv]; exact hw0
  obtain ⟨j, hj, hjw⟩ := exists_iterate_eq_zero_of_deriv_eq_zero hdw
  exact ⟨j + 1, by omega, tendsto_critical_value_of_mem_basinOf h5 hwB hjw⟩

lemma isOpenMap_tantibar (c : ℂ) : IsOpenMap (Tantibar c) := by
  have h1 : IsOpenMap (fun w : ℂ => (X ^ 2 + C c : ℂ[X]).eval w) := by
    refine isOpenMap_eval_of_derivative_ne_zero _ (x := 1) ?_
    rw [derivative_add, derivative_X_pow, derivative_C, add_zero, eval_mul, eval_C, eval_pow,
      eval_X]
    norm_num
  have h2 : IsOpenMap (starRingEnd ℂ) :=
    IsOpenMap.of_inverse Complex.continuous_conj (fun x => Complex.conj_conj x)
      (fun x => Complex.conj_conj x)
  have : Tantibar c = (fun w : ℂ => (X ^ 2 + C c : ℂ[X]).eval w) ∘ (starRingEnd ℂ) := by
    funext w
    simp [Tantibar]
  rw [this]
  exact h1.comp h2

lemma isOpenMap_iterate_tantibar (c : ℂ) (n : ℕ) : IsOpenMap ((Tantibar c)^[n]) := by
  induction n with
  | zero => exact IsOpenMap.id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp (isOpenMap_tantibar c)

/-- `f_c^l` maps the interior of the `F`-basin of `p` into the interior of the `F`-basin of
`f_c^l(p)`. -/
lemma iterate_mem_interior_basinOf {c p : ℂ} (l : ℕ)
    (hp : p ∈ interior (basinOf ((Tantibar c)^[10]) p)) :
    (Tantibar c)^[l] p ∈ interior (basinOf ((Tantibar c)^[10]) ((Tantibar c)^[l] p)) := by
  have hsub : (Tantibar c)^[l] '' interior (basinOf ((Tantibar c)^[10]) p) ⊆
      basinOf ((Tantibar c)^[10]) ((Tantibar c)^[l] p) := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 : Tendsto (fun n => ((Tantibar c)^[10])^[n] w) atTop (𝓝 p) := interior_subset hw
    have h2 := ((continuous_iterate_tantibar' c l).tendsto p).comp h1
    refine h2.congr (fun n => ?_)
    simp only [Function.comp_apply]
    rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply,
      add_comm]
  exact interior_maximal hsub (isOpenMap_iterate_tantibar c l _ isOpen_interior)
    (mem_image_of_mem _ hp)

/-- **No simple parabolic cycle beside an attracting one.** A parameter with an attracting
`f_c^5`-fixed point has no `f_c^5`-fixed point `z` with `F'(z) = 1` and `F''(z) ≠ 0`. -/
theorem not_simple_parabolic_of_attracting {c p₀ z : ℂ} (hp5 : (Tantibar c)^[5] p₀ = p₀)
    (hlam : ‖deriv ((Tantibar c)^[10]) p₀‖ < 1) (hz5 : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0) : False := by
  set f := Tantibar c with hf
  obtain ⟨-, k, -, hk⟩ := parabolic_critical_orbit hz5 hd1 hd2
  obtain ⟨l, -, hl⟩ := attracting_critical_value hp5 hlam
  have heq : f^[k] z = f^[l] p₀ := tendsto_nhds_unique hk hl
  have hFd : Differentiable ℂ (f^[10]) := differentiable_iterate_ten c
  have hp10 : f^[10] p₀ = p₀ := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hp5, hp5]
  have hz10 : f^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hz5, hz5]
  have hpI : p₀ ∈ interior (basinOf (f^[10]) p₀) :=
    mem_interior_basinOf_of_attracting (hFd p₀) hp10 hlam
  have hlI := iterate_mem_interior_basinOf l hpI
  obtain ⟨hfix, -, h1, -⟩ := parabolic_data_iterate hz10 hd1 hd2 k
  have hbound : ∀ w ∈ basinOf (f^[10]) (f^[k] z), ‖w‖ ≤ escR c := fun w hw =>
    (norm_lt_escR_of_mem_filled (mem_filled_of_mem_basinOf hw)).le
  apply not_mem_interior_basinOf hFd hfix h1 hbound
  rw [heq]
  exact hlI

end Submission.Obl.attachment_periodic_access_height
