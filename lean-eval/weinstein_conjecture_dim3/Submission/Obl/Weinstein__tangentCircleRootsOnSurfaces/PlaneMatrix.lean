import Mathlib

/-! # A symmetric rank-one matrix for an oriented two-plane in three-space

Write its independent columns as the real and imaginary parts of a vector `z`. We deform
`z` equivariantly to a nonzero vector on the complex null cone. The binary quadratic form
associated to that null vector has rank one.
-/

namespace Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces
namespace PlaneMatrix

open ComplexConjugate Matrix
noncomputable section

private def mass (z : Fin 3 → ℂ) : ℝ := ∑ k, ‖z k‖ ^ 2
private def quadratic (z : Fin 3 → ℂ) : ℂ := ∑ k, z k ^ 2
private def area (z : Fin 3 → ℂ) : ℝ := √(mass z ^ 2 - ‖quadratic z‖ ^ 2)
private def nullVector (z : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  ((mass z + area z : ℝ) : ℂ) * z k - quadratic z * conj (z k)

private theorem area_formula (z : Fin 3 → ℂ) :
    mass z ^ 2 - ‖quadratic z‖ ^ 2 =
      4 * ∑ k, (crossProduct (fun l => (z l).re) (fun l => (z l).im) k) ^ 2 := by
  simp only [mass, quadratic, Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  simp [pow_two, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, cross_apply]
  ring

private theorem discr_pos (z : Fin 3 → ℂ)
    (hz : LinearIndependent ℝ ![fun l => (z l).re, fun l => (z l).im]) :
    0 < mass z ^ 2 - ‖quadratic z‖ ^ 2 := by
  rw [area_formula]
  apply mul_pos (by norm_num)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (crossProduct_ne_zero_iff_linearIndependent.mpr hz)
  exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨k, Finset.mem_univ _, sq_pos_of_ne_zero hk⟩

private theorem quadratic_nullVector (z : Fin 3 → ℂ)
    (hz : LinearIndependent ℝ ![fun l => (z l).re, fun l => (z l).im]) :
    quadratic (nullVector z) = 0 := by
  have hm : (∑ k, z k * conj (z k)) = (mass z : ℂ) := by
    simp [mass, Complex.mul_conj', Complex.ofReal_sum]
  have ha : area z ^ 2 = mass z ^ 2 - ‖quadratic z‖ ^ 2 :=
    Real.sq_sqrt (discr_pos z hz).le
  have hc : (area z : ℂ) ^ 2 = (mass z : ℂ) ^ 2 - quadratic z * conj (quadratic z) := by
    rw [Complex.mul_conj']
    exact_mod_cast ha
  let t : ℂ := (mass z + area z : ℝ)
  calc
    quadratic (nullVector z) = ∑ k,
        (t ^ 2 * (z k ^ 2) - (2 * t * quadratic z) * (z k * conj (z k)) +
          quadratic z ^ 2 * conj (z k ^ 2)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [nullVector, map_pow, t]
      ring
    _ = t ^ 2 * quadratic z - 2 * t * quadratic z * mass z +
        quadratic z ^ 2 * conj (quadratic z) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, hm, ← map_sum]
      rfl
    _ = 0 := by
      simp only [t, Complex.ofReal_add]
      linear_combination quadratic z * hc

private theorem nullVector_ne_zero (z : Fin 3 → ℂ)
    (hz : LinearIndependent ℝ ![fun l => (z l).re, fun l => (z l).im]) :
    nullVector z ≠ 0 := by
  have hd := discr_pos z hz
  have ha : 0 < area z := Real.sqrt_pos.mpr hd
  have hm : 0 ≤ mass z := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hlt : ‖quadratic z‖ < mass z := by nlinarith [norm_nonneg (quadratic z), sq_nonneg (mass z)]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp (hz.ne_zero 0)
  have hn : z k ≠ 0 := fun h => hk (by simp [h])
  intro hzero
  have he := congrFun hzero k
  change (↑(mass z + area z) : ℂ) * z k - quadratic z * conj (z k) = 0 at he
  have he' := congrArg norm (sub_eq_zero.mp he)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_conj,
    Real.norm_of_nonneg (by positivity : 0 ≤ mass z + area z)] at he'
  have := mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) he'
  linarith

/-- Matrix of the binary quadratic form corresponding to the null vector. -/
def form (z : Fin 3 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let w := nullVector z
  !![w 0 + Complex.I * w 1, w 2; w 2, -w 0 + Complex.I * w 1]

theorem form_pivot (z : Fin 3 → ℂ)
    (hz : LinearIndependent ℝ ![fun l => (z l).re, fun l => (z l).im]) :
    ∃ k, form z k k ≠ 0 := by
  by_contra! h
  let w := nullVector z
  have h₀ : w 0 + Complex.I * w 1 = 0 := h 0
  have h₁ : -w 0 + Complex.I * w 1 = 0 := h 1
  have he : w 0 = 0 := by linear_combination (h₀ - h₁) / 2
  have he' : w 1 = 0 := (mul_eq_zero.mp (by simpa [he] using h₀ :
    Complex.I * w 1 = 0)).resolve_left Complex.I_ne_zero
  have hq : (w 2) ^ 2 = 0 := by
    have hh := quadratic_nullVector z hz
    change quadratic w = 0 at hh
    simpa only [quadratic, Fin.sum_univ_three, he, he', zero_pow (by decide : 2 ≠ 0),
      zero_add] using hh
  exact nullVector_ne_zero z hz (funext fun k => by
    change w k = 0
    fin_cases k <;> simp_all)

theorem form_rankOne (z : Fin 3 → ℂ)
    (hz : LinearIndependent ℝ ![fun l => (z l).re, fun l => (z l).im]) (k l m : Fin 2) :
    form z k l * form z k m = form z k k * form z l m := by
  let w := nullVector z
  have hq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 0 := by
    simpa [quadratic, Fin.sum_univ_three, w] using quadratic_nullVector z hz
  have he : w 2 * w 2 = (w 0 + Complex.I * w 1) * (-w 0 + Complex.I * w 1) := by
    linear_combination hq - w 1 ^ 2 * Complex.I_sq
  fin_cases k <;> fin_cases l <;> fin_cases m <;> simp [form, ← show w = nullVector z from rfl, mul_comm, he]

private theorem nullVector_unit_mul {g : ℂ} (hg : ‖g‖ = 1) (z : Fin 3 → ℂ) (k : Fin 3) :
    nullVector (fun l => g * z l) k = g * nullVector z k := by
  have hm : mass (fun l => g * z l) = mass z := by simp [mass, hg]
  have hq : quadratic (fun l => g * z l) = g ^ 2 * quadratic z := by
    simp [quadratic, mul_pow, Finset.mul_sum]
  have ha : area (fun l => g * z l) = area z := by simp [area, hm, hq, norm_pow, hg]
  have hgc : g * conj g = 1 := by rw [Complex.mul_conj', hg]; norm_num
  simp only [nullVector, hm, hq, ha, map_mul]
  linear_combination -g * quadratic z * conj (z k) * hgc

theorem form_unit_mul {g : ℂ} (hg : ‖g‖ = 1) (z : Fin 3 → ℂ) (k l : Fin 2) :
    form (fun m => g * z m) k l = g * form z k l := by
  fin_cases k <;> fin_cases l <;> simp [form, nullVector_unit_mul hg] <;> ring

theorem continuous_form (k l : Fin 2) : Continuous (fun z => form z k l) := by
  fin_cases k <;> fin_cases l <;> simp [form, nullVector, area, mass, quadratic] <;> fun_prop

end
end PlaneMatrix
end Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces
