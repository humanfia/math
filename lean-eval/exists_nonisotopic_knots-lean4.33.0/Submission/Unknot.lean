import Submission.Topology

open CategoryTheory LeanEval.KnotTheory
open Submission.Helpers Submission.Invariant
open scoped ContinuousMap

namespace Submission.Unknot

noncomputable section

private abbrev coord (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i

abbrev periodSubgroup := AddSubgroup.zmultiples (2 * Real.pi)

def periodGenerator : periodSubgroup :=
  ⟨2 * Real.pi, AddSubgroup.mem_zmultiples _⟩

private theorem periodGenerator_zmultiples :
    AddSubgroup.zmultiples periodGenerator = ⊤ := by
  ext x
  simp only [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_top, iff_true]
  rcases x.property with ⟨k, hk⟩
  exact ⟨k, Subtype.ext hk⟩

private theorem periodGenerator_injective :
    Function.Injective (fun n : ℤ => n • periodGenerator) := by
  intro m n h
  have hc := congrArg Subtype.val h
  change m • (2 * Real.pi : ℝ) = n • (2 * Real.pi : ℝ) at hc
  simp only [zsmul_eq_mul] at hc
  have hperiod : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hmn : (m : ℝ) = n := mul_right_cancel₀ hperiod hc
  exact_mod_cast hmn

noncomputable local instance : Infinite periodSubgroup :=
  Infinite.of_injective (fun n : ℤ => n • periodGenerator) periodGenerator_injective

noncomputable def intPeriodEquiv : ℤ ≃+ periodSubgroup :=
  intEquivOfZMultiplesEqTop periodGenerator periodGenerator_zmultiples

noncomputable def circleFundamentalGroupEquiv (x : Circle) :
    FundamentalGroup Circle x ≃* Multiplicative ℤ :=
  let e : Circle.exp ⁻¹' {x} :=
    ⟨Classical.choose (Circle.exp_surjective x),
      Classical.choose_spec (Circle.exp_surjective x)⟩
  (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv e).trans
    MulOpposite.opMulEquiv.symm |>.trans
      (AddEquiv.toMultiplicative intPeriodEquiv.symm)

noncomputable def fundamentalGroupMulEquivOfHomotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let hff := E.fullyFaithfulFunctor
  exact
    { toFun := hff.homEquiv
      invFun := hff.homEquiv.symm
      left_inv := hff.homEquiv.left_inv
      right_inv := hff.homEquiv.right_inv
      map_mul' := by
        intro a b
        change E.functor.map (b ≫ a) = E.functor.map b ≫ E.functor.map a
        exact E.functor.map_comp b a }

def invertVector (p : R3) : R3 := (‖p‖ ^ 2)⁻¹ • p

@[simp]
theorem invertVector_zero : invertVector (0 : R3) = 0 := by
  simp [invertVector]

theorem invertVector_ne_zero {p : R3} (hp : p ≠ 0) : invertVector p ≠ 0 := by
  apply smul_ne_zero
  · exact inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp))
  · exact hp

theorem norm_invertVector {p : R3} (hp : p ≠ 0) :
    ‖invertVector p‖ = ‖p‖⁻¹ := by
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  rw [invertVector, norm_smul, Real.norm_eq_abs, abs_inv, abs_pow, abs_norm]
  field_simp

theorem invertVector_involutive {p : R3} (hp : p ≠ 0) :
    invertVector (invertVector p) = p := by
  rw [invertVector, norm_invertVector hp, inv_pow, inv_inv, invertVector, smul_smul]
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  field_simp
  simp

noncomputable def puncturedInversion :
    {p : R3 // p ≠ 0} ≃ₜ {p : R3 // p ≠ 0} where
  toFun p := ⟨invertVector p, invertVector_ne_zero p.property⟩
  invFun p := ⟨invertVector p, invertVector_ne_zero p.property⟩
  left_inv p := Subtype.ext (invertVector_involutive p.property)
  right_inv p := Subtype.ext (invertVector_involutive p.property)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp continuous_subtype_val).pow 2).inv₀
      (fun p : {p : R3 // p ≠ 0} =>
        pow_ne_zero 2 (norm_ne_zero_iff.mpr p.property)) |>.smul continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((continuous_norm.comp continuous_subtype_val).pow 2).inv₀
      (fun p : {p : R3 // p ≠ 0} =>
        pow_ne_zero 2 (norm_ne_zero_iff.mpr p.property)) |>.smul continuous_subtype_val

theorem mem_roundCurve_range_iff (p : R3) :
    p ∈ Set.range roundCurve ↔
      (coord 0 p) ^ 2 + (coord 1 p) ^ 2 = 1 ∧ coord 2 p = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    simp [roundCurve, Real.cos_sq_add_sin_sq]
  · rintro ⟨hxy, hz⟩
    let zc : ℂ := ⟨coord 0 p, coord 1 p⟩
    have hnormsq : ‖zc‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [zc, pow_two] using hxy
    have hnorm : ‖zc‖ = 1 := by nlinarith [norm_nonneg zc]
    let z : Circle := ⟨zc, mem_sphere_zero_iff_norm.mpr hnorm⟩
    rcases Circle.exp_surjective z with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext i
    fin_cases i
    · have hre := congrArg (fun w : Circle => ((w : ℂ).re)) ht
      simpa [z, zc, roundCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using hre
    · have him := congrArg (fun w : Circle => ((w : ℂ).im)) ht
      simpa [z, zc, roundCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using him
    · simpa [roundCurve] using hz.symm

def roundCenter : R3 := r3 1 0 0

theorem roundCenter_mem_range : roundCenter ∈ Set.range roundCurve := by
  refine ⟨0, ?_⟩
  ext i
  fin_cases i <;> simp [roundCenter, roundCurve]

theorem translate_roundCenter_ne_zero (p : KnotComplement roundKnot) :
    (p : R3) - roundCenter ≠ 0 := by
  intro h
  apply p.property
  simpa [roundKnot, sub_eq_zero.mp h] using roundCenter_mem_range

theorem norm_sq_eq_coords (p : R3) :
    ‖p‖ ^ 2 = (coord 0 p) ^ 2 + (coord 1 p) ^ 2 + (coord 2 p) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
  ring

theorem invert_line_of_round {y : R3} (hy : y ≠ 0)
    (hround : roundCenter + y ∈ Set.range roundCurve) :
    coord 0 (invertVector y) = -(1 / 2 : ℝ) ∧ coord 2 (invertVector y) = 0 := by
  rw [mem_roundCurve_range_iff] at hround
  have hnorm := norm_sq_eq_coords y
  have h0 : coord 0 (roundCenter + y) = 1 + coord 0 y := by simp [roundCenter]
  have h1 : coord 1 (roundCenter + y) = coord 1 y := by simp [roundCenter]
  have h2 : coord 2 (roundCenter + y) = coord 2 y := by simp [roundCenter]
  rw [h0, h1, h2] at hround
  constructor
  · simp only [invertVector, map_smul]
    change (‖y‖ ^ 2)⁻¹ * coord 0 y = -(1 / 2 : ℝ)
    field_simp
    nlinarith [hround.1, hnorm]
  · simp only [invertVector, map_smul, hround.2, smul_zero]

theorem round_of_invert_line {y : R3} (hy : y ≠ 0)
    (h0 : coord 0 (invertVector y) = -(1 / 2 : ℝ))
    (h2 : coord 2 (invertVector y) = 0) :
    roundCenter + y ∈ Set.range roundCurve := by
  let q := invertVector y
  have hq : q ≠ 0 := invertVector_ne_zero hy
  have hyq : invertVector q = y := invertVector_involutive hy
  rw [← hyq, mem_roundCurve_range_iff]
  have hnorm := norm_sq_eq_coords q
  have hn : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  change coord 0 q = -(1 / 2 : ℝ) at h0
  change coord 2 q = 0 at h2
  have hc0 : coord 0 (roundCenter + invertVector q) =
      1 + (‖q‖ ^ 2)⁻¹ * coord 0 q := by simp [roundCenter, invertVector]
  have hc1 : coord 1 (roundCenter + invertVector q) =
      (‖q‖ ^ 2)⁻¹ * coord 1 q := by simp [roundCenter, invertVector]
  have hc2 : coord 2 (roundCenter + invertVector q) = 0 := by
    rw [map_add, invertVector, map_smul]
    simp [roundCenter, h2]
  rw [hc0, hc1, hc2]
  constructor
  · field_simp
    nlinarith [hnorm]
  · rfl

end

end Submission.Unknot
