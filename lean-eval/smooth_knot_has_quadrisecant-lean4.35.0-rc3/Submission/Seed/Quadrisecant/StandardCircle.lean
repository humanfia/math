import Mathlib
import ChallengeDeps
import Submission.Seed.Quadrisecant.Basic

/-!
# The standard circle is a smooth knot

`standardCircle_isSmoothKnot`: the target of `IsUnknotted` satisfies `IsSmoothKnot` (analytic,
`2π`-periodic, injective on `[0, 2π)`, regular), with its velocity and norm computed.
Also the x-axis rotations `rotX θ` (an analytic family of linear isometries), used to fix the
orientation at the end of an isotopy: `rotX π (standardCircle t) = standardCircle (-t)`.
-/

open LeanEval.KnotTheory.Quadrisecant
open scoped ContDiff

namespace Submission.Seed.Quadrisecant

/-- The coordinate form of the standard circle. -/
noncomputable def circleCoords (t : ℝ) : Fin 3 → ℝ := ![Real.cos t, Real.sin t, 0]

theorem standardCircle_eq : standardCircle = fun t => (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (circleCoords t) := rfl

@[simp] theorem standardCircle_apply_zero (t : ℝ) : standardCircle t 0 = Real.cos t := rfl
@[simp] theorem standardCircle_apply_one (t : ℝ) : standardCircle t 1 = Real.sin t := rfl
@[simp] theorem standardCircle_apply_two (t : ℝ) : standardCircle t 2 = 0 := rfl

theorem contDiff_circleCoords : ContDiff ℝ ω circleCoords := by
  have hc := (Real.contDiff_cos (n := ω))
  have hs := (Real.contDiff_sin (n := ω))
  exact contDiff_pi.2 fun i => by fin_cases i <;> simp [circleCoords, hc, hs, contDiff_const]

theorem contDiff_standardCircle : ContDiff ℝ ω standardCircle := by
  rw [standardCircle_eq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp contDiff_circleCoords

/-- Velocity of the coordinate circle. -/
noncomputable def circleVel (t : ℝ) : Fin 3 → ℝ := ![-Real.sin t, Real.cos t, 0]

theorem hasDerivAt_circleCoords (t : ℝ) : HasDerivAt circleCoords (circleVel t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [circleCoords, circleVel] using Real.hasDerivAt_cos t
  · simpa [circleCoords, circleVel] using Real.hasDerivAt_sin t
  · simpa [circleCoords, circleVel] using hasDerivAt_const t (0 : ℝ)

theorem hasDerivAt_standardCircle (t : ℝ) :
    HasDerivAt standardCircle ((EuclideanSpace.equiv (Fin 3) ℝ).symm (circleVel t)) t := by
  rw [standardCircle_eq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_circleCoords t)

theorem deriv_standardCircle (t : ℝ) :
    deriv standardCircle t = (EuclideanSpace.equiv (Fin 3) ℝ).symm (circleVel t) :=
  (hasDerivAt_standardCircle t).deriv

theorem velocity_standardCircle_ne_zero (t : ℝ) : velocity standardCircle t ≠ 0 := by
  unfold velocity
  rw [deriv_standardCircle]
  intro h
  have h' : circleVel t = 0 := by
    have := congrArg (EuclideanSpace.equiv (Fin 3) ℝ) h
    simpa using this
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  simp [circleVel] at h0 h1
  have := Real.sin_sq_add_cos_sq t
  rw [h0, h1] at this
  norm_num at this

theorem standardCircle_periodic : Function.Periodic standardCircle period := by
  intro t
  rw [standardCircle_eq]
  simp only [circleCoords, period]
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem standardCircle_injOn : Set.InjOn standardCircle (Set.Ico (0 : ℝ) period) := by
  intro s hs t ht hst
  have hc : Real.cos s = Real.cos t := by
    simpa using congrArg (fun x : Space => x 0) hst
  have hsn : Real.sin s = Real.sin t := by
    simpa using congrArg (fun x : Space => x 1) hst
  have hang := Real.Angle.cos_sin_inj hc hsn
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at hang
  obtain ⟨k, hk⟩ := hang
  have hs' := hs; have ht' := ht
  simp only [Set.mem_Ico, period] at hs' ht'
  have hlt : |s - t| < 2 * Real.pi := by
    rw [abs_lt]; constructor <;> linarith
  rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hlt
  have hk0 : k = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
    nlinarith [Real.pi_pos]
  rw [hk0] at hk
  simp at hk
  linarith

/-- The standard circle is a smooth knot. -/
theorem standardCircle_isSmoothKnot : IsSmoothKnot standardCircle where
  smooth := contDiff_standardCircle
  periodic := standardCircle_periodic
  injective_on_period := standardCircle_injOn
  regular := velocity_standardCircle_ne_zero

theorem norm_standardCircle (t : ℝ) : ‖standardCircle t‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.cos_sq_add_sin_sq]

/-! ### Rotations about the x-axis -/

/-- Rotation by angle `θ` about the x-axis, in coordinates. -/
noncomputable def rotX (θ : ℝ) (x : Space) : Space :=
  !₂[x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2]

@[simp] theorem rotX_zero (x : Space) : rotX 0 x = x := by
  ext i; fin_cases i <;> simp [rotX]

theorem rotX_pi_standardCircle (t : ℝ) : rotX Real.pi (standardCircle t) = standardCircle (-t) := by
  ext i; fin_cases i <;> simp [rotX]

theorem contDiff_rotX : ContDiff ℝ ω (fun p : ℝ × Space => rotX p.1 p.2) := by
  have hc := (Real.contDiff_cos (n := ω))
  have hs := (Real.contDiff_sin (n := ω))
  have hcoord : ∀ i : Fin 3, ContDiff ℝ ω (fun p : ℝ × Space => p.2 i) := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd
  have hθc : ContDiff ℝ ω (fun p : ℝ × Space => Real.cos p.1) := hc.comp contDiff_fst
  have hθs : ContDiff ℝ ω (fun p : ℝ × Space => Real.sin p.1) := hs.comp contDiff_fst
  have : (fun p : ℝ × Space => rotX p.1 p.2) = fun p => (EuclideanSpace.equiv (Fin 3) ℝ).symm
      ![p.2 0, Real.cos p.1 * p.2 1 - Real.sin p.1 * p.2 2,
        Real.sin p.1 * p.2 1 + Real.cos p.1 * p.2 2] := rfl
  rw [this]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · simpa using hcoord 0
  · simpa using (hθc.mul (hcoord 1)).sub (hθs.mul (hcoord 2))
  · simpa using (hθs.mul (hcoord 1)).add (hθc.mul (hcoord 2))

theorem norm_rotX (θ : ℝ) (x : Space) : ‖rotX θ x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  congr 1
  simp only [rotX, Real.norm_eq_abs, sq_abs]
  simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

end Submission.Seed.Quadrisecant
