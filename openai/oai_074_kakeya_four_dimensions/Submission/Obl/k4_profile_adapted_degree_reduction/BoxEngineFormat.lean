import Submission.Obl.k4_profile_adapted_degree_reduction.EngineInput
import Submission.Obl.k4_profile_adapted_degree_reduction.EngineCoefficientBounds
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FiniteClassCatalog

namespace Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine

open MeasureTheory Set MvPolynomial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def engineCoefficientConstant (q : ℕ) : ℝ :=
  Classical.choose (exists_engine_coefficient_constant q)

theorem engineCoefficientConstant_one_le (q : ℕ) : 1 ≤ engineCoefficientConstant q :=
  (Classical.choose_spec (exists_engine_coefficient_constant q)).1

def boxCoefficientBudget (q : ℕ) (A G : ℝ) : ℝ :=
  engineCoefficientConstant q*(A*(1+G))^10

/-- An actual discovery input gives the engine's absolute coefficient
format from its retained height bound. -/
theorem BoxEngineInput.coefficient_bounds {q : ℕ} {a A η G : ℝ}
    {b Q₀ P : MvPolynomial (Fin 3) ℝ}
    (input : BoxEngineInput q a b Q₀ P A η) (hη : η ≤ 1) (hG : 0 ≤ G)
    (hheight : input.heightCap ≤ G) :
    (∀ d, |b.coeff d| ≤ boxCoefficientBudget q A G) ∧
    (∀ d, |Q₀.coeff d| ≤ boxCoefficientBudget q A G) ∧
    (∀ d, |P.coeff d| ≤ boxCoefficientBudget q A G) ∧
    1 ≤ boxCoefficientBudget q A G ∧ G ≤ boxCoefficientBudget q A G := by
  let μ := (volume : Measure (Fin 3 → ℝ)).restrict input.Carrier
  haveI : IsFiniteMeasure μ := input.finite
  have hpos : μ input.Carrier ≠ 0 := by
    simpa only [μ,Measure.restrict_apply input.measurable,inter_self] using input.positive
  have hA0 : 0 < A := by linarith only [input.hA]
  have hbox (z : Fin 3 → ℝ) (hz : z ∈ input.Carrier) : z ∈ Icc (0 : Fin 3 → ℝ) 1 := by
    have hInv : 0 ≤ A⁻¹ := (inv_pos.mpr hA0).le
    exact ⟨fun i => hInv.trans (input.hmargin z hz i).1,
      fun i => by change z i ≤ 1; have hh := (input.hmargin z hz i).2; linarith only [hh,hInv]⟩
  exact (Classical.choose_spec (exists_engine_coefficient_constant q)).2
    μ input.Carrier hpos id input.ξ a A η G b Q₀ P input.hA input.hη.le hη hG
    input.hb input.hQ input.hP input.ha input.hcap hbox
    (fun z hz => (input.hheight z hz).trans hheight)
    (fun z hz => (input.hpoints z hz).2.2.2.2.2.1) input.hPotential
    (fun z hz => by simpa only [eval_disc] using input.hDisc z hz)

/-- The actual native hidden-height envelope has a fixed power format,
chosen after the problem data and before the slack or the census. -/
theorem native_height_power_bound {N L rr B : ℝ} {MB Mf : ℕ}
    (hN : 2 ≤ N) (hB : 0 ≤ B) (hBpow : B ≤ N^MB) (hrr : rr ≤ L) :
    (B/δ N rr)*(2*N^Mf) ≤ N^(MB+⌈L⌉₊+Mf+1) := by
  have hN1 : 1 ≤ N := by linarith
  have hδ0 : 0 < δ N rr := by dsimp only [δ]; positivity
  have hlower : (N^⌈L⌉₊)⁻¹ ≤ δ N rr :=
    Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.class_width_lower_at_depth
      hN1 hrr le_rfl
  have hInv : (δ N rr)⁻¹ ≤ N^⌈L⌉₊ := by
    simpa only [inv_inv] using inv_anti₀ (by positivity : 0 < (N^⌈L⌉₊)⁻¹) hlower
  calc
    _ = (B*(δ N rr)⁻¹)*(2*N^Mf) := by rw [div_eq_mul_inv]
    _ ≤ (N^MB*N^⌈L⌉₊)*(N*N^Mf) := by
      exact mul_le_mul
        (mul_le_mul hBpow hInv (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right hN (by positivity)) (by positivity) (by positivity)
    _ = _ := by simp only [pow_add,pow_one]; ring

/-- Fixed powers absorb the coefficient constant at an eventual cutoff
independent of the future atlas and source. -/
theorem boxCoefficientBudget_power {q MA MH : ℕ} {N A G : ℝ}
    (hN : 2 ≤ N) (hC : engineCoefficientConstant q ≤ N)
    (hA0 : 0 ≤ A) (hA : A ≤ N^MA) (hG0 : 0 ≤ G) (hG : G ≤ N^MH) :
    boxCoefficientBudget q A G ≤ N^((MA+MH+1)*10+1) := by
  have hN1 : 1 ≤ N := by linarith
  have hNg : 1 ≤ N^MH := one_le_pow₀ hN1
  have hG' : 1+G ≤ N*N^MH := by nlinarith only [hG,hN,hNg]
  have hprod : A*(1+G) ≤ N^(MA+MH+1) := by
    calc
      _ ≤ (N^MA)*(N*N^MH) := mul_le_mul hA hG' (by positivity) (by positivity)
      _ = _ := by simp only [pow_add,pow_one]; ring
  have hpow : (A*(1+G))^10 ≤ (N^(MA+MH+1))^10 :=
    pow_le_pow_left₀ (mul_nonneg hA0 (by linarith)) hprod 10
  unfold boxCoefficientBudget
  calc
    _ ≤ N*(N^(MA+MH+1))^10 :=
      mul_le_mul hC hpow (by positivity) (by linarith [engineCoefficientConstant_one_le q])
    _ = _ := by symm; rw [pow_add,pow_mul,pow_one]; ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction.ConicEngine
