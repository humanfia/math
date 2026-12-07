import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ParabolicGeneral
import Submission.Obl.attachment_periodic_access_height.AttractingCritical

/-!
# Neutral fixed points of `F = f_c^10` capture the critical orbit

With the multiplicity-free parabolic Fatou theorem (`exists_critical_point_in_parabolic_basin`),
every `F`-fixed point `z` with `F'(z) = 1` has a critical point of `F` in the interior of its basin
(`exists_critical_point_neutral`). Consequences:

* `neutral_critical_orbit`: for `f_c^5 z = z` and `F'(z) = 1` (no non-degeneracy needed) the
  critical orbit is injective and `f_c^{5n}(c) → f_c^k(z)` for some `k ≤ 10`;
* `not_neutral_of_attracting`: a parameter with an attracting `f_c^5`-fixed point has no
  `F`-fixed point with `F' = 1`.
-/

open Complex Filter Topology Set Function Metric Polynomial
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis
open Submission.Obl.normalized_fatou_coordinates_five (exists_Q iterate_ten_eq)

namespace Submission.Obl.attachment_periodic_access_height

/-- At an `F`-fixed point with `F' = 1`, the interior of the `F`-basin contains a critical point
of `F`. -/
theorem exists_critical_point_neutral {c z : ℂ} (h10 : (Tantibar c)^[10] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) :
    ∃ w ∈ interior (basinOf ((Tantibar c)^[10]) z), deriv ((Tantibar c)^[10]) w = 0 := by
  obtain ⟨Q, hQ⟩ := exists_Q c
  set p : ℂ[X] := (Q.map (starRingEnd ℂ)).comp Q with hp
  have hFp : (Tantibar c)^[10] = p.eval := iterate_ten_eq hQ
  have hbound : ∀ w ∈ basinOf p.eval z, ‖w‖ ≤ escR c := by
    intro w hw
    rw [← hFp] at hw
    exact (norm_lt_escR_of_mem_filled (mem_filled_of_mem_basinOf hw)).le
  have hz : p.eval z = z := by
    have := h10
    rw [hFp] at this
    exact this
  have hd : p.derivative.eval z = 1 := by rw [← Polynomial.deriv, ← hFp]; exact hd1
  have hpX : p ≠ X := by
    intro h
    have h0 := deriv_iterate_ten_zero c
    rw [hFp, h, Polynomial.deriv, derivative_X, eval_one] at h0
    exact one_ne_zero h0
  obtain ⟨w, hwI, hw0⟩ := exists_critical_point_in_parabolic_basin p hz hd hpX hbound
  refine ⟨w, ?_, ?_⟩
  · rw [hFp]
    exact hwI
  · rw [hFp, Polynomial.deriv]
    exact hw0

/-- If `w` with `f_c^j(w) = 0` lies in the `F`-basin of `z`, then `f_c^{10m}(c) → f_c^{j+1}(z)`. -/
lemma tendsto_critical_value_ten {c z w : ℂ} (hw : w ∈ basinOf ((Tantibar c)^[10]) z) {j : ℕ}
    (hjw : (Tantibar c)^[j] w = 0) :
    Tendsto (fun m : ℕ => (Tantibar c)^[10 * m] c) atTop (𝓝 ((Tantibar c)^[j + 1] z)) := by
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
  exact (tendsto_add_atTop_iff_nat 1).mp hA

/-- **The critical orbit at a neutral cycle of period dividing five.** If `f_c^5 z = z` and
`F'(z) = 1`, the critical orbit is injective and `f_c^{5n}(c)` converges to a point of the cycle
of `z`. No non-degeneracy hypothesis is needed. -/
theorem neutral_critical_orbit {c z : ℂ} (h5 : (Tantibar c)^[5] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) :
    Injective (fun n : ℕ => (Tantibar c)^[n] 0) ∧
      ∃ k : ℕ, k ≤ 10 ∧
        Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 ((Tantibar c)^[k] z)) := by
  set f := Tantibar c with hf
  have h10 : f^[10] z = z := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, h5, h5]
  obtain ⟨w, hwI, hdw⟩ := exists_critical_point_neutral h10 hd1
  have hFd : Differentiable ℂ (f^[10]) := differentiable_iterate_ten c
  have hbound : ∀ w ∈ basinOf (f^[10]) z, ‖w‖ ≤ escR c := fun w hw =>
    (norm_lt_escR_of_mem_filled (mem_filled_of_mem_basinOf hw)).le
  have hzI : z ∉ interior (basinOf (f^[10]) z) := not_mem_interior_basinOf hFd h10 hd1 hbound
  have hopen : IsOpenMap (f^[10]) := isOpenMap_iterate_tantibar c 10
  have horbI : ∀ n, (f^[10])^[n] w ∈ interior (basinOf (f^[10]) z) := by
    intro n
    induction n with
    | zero => simpa using hwI
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact image_interior_basinOf_subset hopen z (mem_image_of_mem _ ih)
  have hne : ∀ n, (f^[10])^[n] w ≠ z := fun n h => hzI (h ▸ horbI n)
  have htend : Tendsto (fun n => (f^[10])^[n] w) atTop (𝓝 z) := interior_subset hwI
  obtain ⟨j, hj, hjw⟩ := exists_iterate_eq_zero_of_deriv_eq_zero hdw
  have hcrit : ∀ m, (f^[10])^[m + 1] w = f^[10 * (m + 1) - j] 0 := by
    intro m
    rw [← Function.iterate_mul, ← hjw, ← Function.iterate_add_apply]
    congr 1
    omega
  refine ⟨?_, ⟨j + 1, by omega, tendsto_critical_value_of_mem_basinOf h5 (interior_subset hwI) hjw⟩⟩
  intro a b hab
  by_contra hab'
  have key : ∀ {a b : ℕ}, a < b → f^[a] 0 = f^[b] 0 → False := by
    intro a b hlt heq
    set S : Set ℂ := (fun i => f^[i] 0) '' Iio b with hS
    have hSf : S.Finite := (finite_Iio b).image _
    have hmem : ∀ n, f^[n] 0 ∈ S := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        by_cases hn : n < b
        · exact mem_image_of_mem _ hn
        · have e : f^[n] 0 = f^[n - b + a] 0 := by
            rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply]
            congr 1
            omega
          rw [e]
          exact ih _ (by omega)
    have hev : ∀ᶠ m in atTop, (f^[10])^[m + 1] w ∈ (S \ {z})ᶜ := by
      have h1 : Tendsto (fun m => (f^[10])^[m + 1] w) atTop (𝓝 z) :=
        (tendsto_add_atTop_iff_nat 1).mpr htend
      exact h1 ((hSf.sdiff).isClosed.isOpen_compl.mem_nhds (by simp))
    obtain ⟨m, hm⟩ := hev.exists
    apply hne (m + 1)
    by_contra hz'
    apply hm
    refine ⟨?_, hz'⟩
    rw [hcrit m]
    exact hmem _
  rcases lt_or_gt_of_ne hab' with h | h
  · exact key h hab
  · exact key h hab.symm

/-- **No neutral `F`-fixed point beside an attracting cycle.** If `f_c` has an attracting
`f_c^5`-fixed point, then no `F`-fixed point has multiplier `1`. -/
theorem not_neutral_of_attracting {c p₀ z : ℂ} (hp5 : (Tantibar c)^[5] p₀ = p₀)
    (hlam : ‖deriv ((Tantibar c)^[10]) p₀‖ < 1) (hz10 : (Tantibar c)^[10] z = z)
    (hd1 : deriv ((Tantibar c)^[10]) z = 1) : False := by
  set f := Tantibar c with hf
  obtain ⟨w, hwI, hdw⟩ := exists_critical_point_neutral hz10 hd1
  obtain ⟨j, -, hjw⟩ := exists_iterate_eq_zero_of_deriv_eq_zero hdw
  have hA := tendsto_critical_value_ten (interior_subset hwI) hjw
  obtain ⟨l, -, hl⟩ := attracting_critical_value hp5 hlam
  have hB : Tendsto (fun m : ℕ => f^[10 * m] c) atTop (𝓝 (f^[l] p₀)) := by
    have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
      tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id
    refine (hl.comp h2).congr (fun m => ?_)
    simp only [Function.comp_apply]
    rw [show 5 * (2 * m) = 10 * m by ring]
  have heq : f^[j + 1] z = f^[l] p₀ := tendsto_nhds_unique hA hB
  have hFd : Differentiable ℂ (f^[10]) := differentiable_iterate_ten c
  have hp10 : f^[10] p₀ = p₀ := by
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hp5, hp5]
  have hpI : p₀ ∈ interior (basinOf (f^[10]) p₀) :=
    mem_interior_basinOf_of_attracting (hFd p₀) hp10 hlam
  have hlI := iterate_mem_interior_basinOf l hpI
  -- the multiplier `1` propagates along the orbit of `z`
  have hprop : ∀ i : ℕ, f^[10] (f^[i] z) = f^[i] z ∧ deriv (f^[10]) (f^[i] z) = 1 := by
    intro i
    induction i with
    | zero => exact ⟨h10z hz10, hd1⟩
    | succ i ih =>
      obtain ⟨hfix, h1⟩ := ih
      have hne : f^[i] z ≠ 0 := by
        intro h0
        rw [h0, deriv_iterate_ten_zero] at h1
        exact zero_ne_one h1
      have hs : f^[i + 1] z = f (f^[i] z) := Function.iterate_succ_apply' _ _ _
      refine ⟨?_, ?_⟩
      · rw [hs, iterate_ten_tantibar_comm, hfix]
      · rw [hs, deriv_iterate_ten_tantibar_apply hfix hne, h1, map_one]
  obtain ⟨hfix, h1⟩ := hprop (j + 1)
  have hbound : ∀ w ∈ basinOf (f^[10]) (f^[j + 1] z), ‖w‖ ≤ escR c := fun w hw =>
    (norm_lt_escR_of_mem_filled (mem_filled_of_mem_basinOf hw)).le
  apply not_mem_interior_basinOf hFd hfix h1 hbound
  rw [heq]
  exact hlI
where
  h10z {c z : ℂ} (h : (Tantibar c)^[10] z = z) : (Tantibar c)^[10] ((Tantibar c)^[0] z) =
      (Tantibar c)^[0] z := by simpa using h

end Submission.Obl.attachment_periodic_access_height
