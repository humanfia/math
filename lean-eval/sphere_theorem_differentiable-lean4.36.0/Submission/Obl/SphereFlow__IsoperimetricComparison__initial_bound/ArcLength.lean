import Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound.Wirtinger

open Set MeasureTheory Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound

lemma surjective_of_derivative_lower_bound {q q' : ℝ → ℝ} {m : ℝ}
    (hd : ∀ x, HasDerivAt q (q' x) x) (hm : 0 < m)
    (hbound : ∀ x, m ≤ q' x) : Function.Surjective q := by
  have hdiff : Differentiable ℝ q := fun x => (hd x).differentiableAt
  have hslope : ∀ {x y : ℝ}, x ≤ y → m * (y - x) ≤ q y - q x := by
    intro x y hxy
    exact mul_sub_le_image_sub_of_le_deriv hdiff
      (fun x => by rw [(hd x).deriv]; exact hbound x) hxy
  intro y
  let B : ℝ := (|y - q 0| + 1) / m
  have hB : 0 < B := by dsimp [B]; positivity
  have hBm : m * B = |y - q 0| + 1 := by dsimp [B]; field_simp
  have hlo := hslope (x := -B) (y := 0) (by linarith)
  have hhi := hslope (x := 0) (y := B) hB.le
  have hy : y ∈ Icc (q (-B)) (q B) := by
    constructor <;> nlinarith [le_abs_self (y - q 0), neg_abs_le (y - q 0)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -B ≤ B)
    hdiff.continuous.continuousOn hy
  exact ⟨x, hx⟩

/-- A positive continuous periodic speed has a global positive lower bound. -/
lemma periodic_speed_lower_bound {v : ℝ → ℝ} {T : ℝ}
    (hv : Continuous v) (hpos : ∀ x, 0 < v x)
    (hperiod : Function.Periodic v T) (hT : T ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, m ≤ v x := by
  obtain ⟨m, hm, hmin⟩ := (hperiod.compact_of_continuous hT hv).exists_isMinOn
    (range_nonempty v) continuousOn_id
  obtain ⟨x, rfl⟩ := hm
  exact ⟨v x, hpos x, fun y => hmin (mem_range_self y)⟩

/-- Normalized cumulative arc length is an order isomorphism of the line.
Its inverse parametrizes a regular periodic curve at constant speed. -/
theorem exists_normalized_arclength {v : ℝ → ℝ} {T : ℝ}
    (hv : Continuous v) (hpos : ∀ x, 0 < v x)
    (hperiod : Function.Periodic v T) (hT : 0 < T) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ e T = T ∧
      ∀ x, HasDerivAt e (T / (∫ t in (0 : ℝ)..T, v t) * v x) x := by
  obtain ⟨m, hm, hmin⟩ := periodic_speed_lower_bound hv hpos hperiod hT.ne'
  let L : ℝ := ∫ t in (0 : ℝ)..T, v t
  have hL : 0 < L := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (f := fun _ => m) intervalIntegrable_const (hv.intervalIntegrable 0 T)
      (fun x _ => hmin x)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact (mul_pos hT hm).trans_le h
  let q : ℝ → ℝ := fun x => T / L * ∫ t in (0 : ℝ)..x, v t
  have hd : ∀ x, HasDerivAt q (T / L * v x) x := by
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 x)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt).const_mul _
  have hmono : StrictMono q := strictMono_of_hasDerivAt_pos hd
    (fun x => mul_pos (div_pos hT hL) (hpos x))
  have hsurj : Function.Surjective q := surjective_of_derivative_lower_bound hd
    (mul_pos (div_pos hT hL) hm)
    (fun x => mul_le_mul_of_nonneg_left (hmin x) (by positivity))
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective q hsurj
  refine ⟨e, ?_, ?_, hd⟩
  · change q 0 = 0
    simp [q]
  · change T / L * L = T
    field_simp

lemma periodic_derivative {f f' : ℝ → ℂ} {T : ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hp : Function.Periodic f T) :
    Function.Periodic f' T := by
  intro x
  have h := (hd (x + T)).scomp x ((hasDerivAt_id x).add_const T)
  have heq : f ∘ (fun x : ℝ => x + T) = f := funext hp
  simp only [id_eq] at h
  rw [heq, one_smul] at h
  exact h.unique (hd x)

/-- Signed boundary area is unchanged by an increasing smooth
reparametrization fixing the ends of the parameter interval. -/
lemma signedBoundaryArea_reparam {f f' : ℝ → ℂ} {s s' : ℝ → ℝ}
    (hf : Continuous f) (hf' : Continuous f')
    (hs' : Continuous s') (hd : ∀ x, HasDerivAt s (s' x) x)
    (hzero : s 0 = 0) (hend : s (2 * Real.pi) = 2 * Real.pi) :
    signedBoundaryArea (f ∘ s) (fun x => s' x • f' (s x)) =
      signedBoundaryArea f f' := by
  have hi := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 2 * Real.pi) (fun x _ => hd x) hs'.continuousOn
    (Complex.continuous_im.comp (hf.star.mul hf'))
  rw [hzero, hend] at hi
  simp only [Function.comp_def, Pi.mul_apply, Pi.star_apply] at hi
  unfold signedBoundaryArea
  congr 1
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro x _
  simp
  ring

/-- The sharp planar boundary inequality for every regular periodic `C¹`
curve, with no restriction on its original speed. -/
theorem signedBoundaryArea_isoperimetric {f f' : ℝ → ℂ}
    (hf' : Continuous f') (hd : ∀ x, HasDerivAt f (f' x) x)
    (hperiod : Function.Periodic f (2 * Real.pi)) (hregular : ∀ x, f' x ≠ 0) :
    4 * Real.pi * |signedBoundaryArea f f'| ≤
      (∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖) ^ 2 := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hspeed : ∀ x, 0 < ‖f' x‖ := fun x => norm_pos_iff.mpr (hregular x)
  have hp : Function.Periodic (fun x => ‖f' x‖) (2 * Real.pi) :=
    (periodic_derivative hd hperiod).comp norm
  let L : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), ‖f' x‖
  have hL : 0 < L := by
    obtain ⟨m, hm, hmin⟩ := periodic_speed_lower_bound hf'.norm hspeed hp hπ.ne'
    have h := intervalIntegral.integral_mono_on (μ := volume) hπ.le
      (f := fun _ => m) intervalIntegrable_const (hf'.norm.intervalIntegrable _ _)
      (fun x _ => hmin x)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact (mul_pos hπ hm).trans_le h
  obtain ⟨e, he0, heT, heD⟩ := exists_normalized_arclength hf'.norm hspeed hp hπ
  let s : ℝ → ℝ := e.symm
  let s' : ℝ → ℝ := fun x => (2 * Real.pi / L * ‖f' (s x)‖)⁻¹
  have hs0 : s 0 = 0 := by
    change e.symm 0 = 0
    calc
      e.symm 0 = e.symm (e 0) := congrArg e.symm he0.symm
      _ = 0 := e.symm_apply_apply 0
  have hsT : s (2 * Real.pi) = 2 * Real.pi := by
    change e.symm (2 * Real.pi) = 2 * Real.pi
    calc
      e.symm (2 * Real.pi) = e.symm (e (2 * Real.pi)) := congrArg e.symm heT.symm
      _ = 2 * Real.pi := e.symm_apply_apply _
  have hs : Continuous s := e.symm.continuous
  have hs' : Continuous s' :=
    (continuous_const.mul (hf'.comp hs).norm).inv₀
      (fun x => (mul_pos (div_pos hπ hL) (hspeed (s x))).ne')
  have hsD : ∀ x, HasDerivAt s (s' x) x := by
    intro x
    exact (heD (s x)).of_local_left_inverse hs.continuousAt
      (mul_pos (div_pos hπ hL) (hspeed (s x))).ne'
      (Filter.Eventually.of_forall (fun y => e.apply_symm_apply y))
  have hnewD : ∀ x, HasDerivAt (f ∘ s) (s' x • f' (s x)) x :=
    fun x => (hd (s x)).scomp x (hsD x)
  have hconst : ∀ x, ‖s' x • f' (s x)‖ = L / (2 * Real.pi) := by
    intro x
    have hv : 0 < ‖f' (s x)‖ := hspeed (s x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [s']; positivity)]
    dsimp [s']
    field_simp
  have hcomparison := signedBoundaryArea_isoperimetric_of_constant_speed
    (hf.comp hs).continuousOn (hs'.smul (hf'.comp hs)).continuousOn
    (fun x _ => hnewD x)
    (by simp only [Function.comp_apply, hsT, hs0]; simpa using hperiod 0)
    (fun x _ => hconst x)
  change 4 * Real.pi * |signedBoundaryArea (f ∘ s) (fun x => s' x • f' (s x))| ≤
    (∫ x in (0 : ℝ)..(2 * Real.pi), ‖s' x • f' (s x)‖) ^ 2 at hcomparison
  rw [signedBoundaryArea_reparam hf hf' hs' hsD hs0 hsT] at hcomparison
  have hlength : (∫ x in (0 : ℝ)..(2 * Real.pi), ‖s' x • f' (s x)‖) = L := by
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp
  rw [hlength] at hcomparison
  exact hcomparison

end Submission.Obl.SphereFlow__IsoperimetricComparison__initial_bound
