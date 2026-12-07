import Submission.Obl.Piccirillo__traceOfKirbyReductions.AffineMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundMeridian

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open Submission.Lib.MarkedHandles

noncomputable section

abbrev meridianAxis := range (fun z : ℝ => BraidClosure.mkR3 0 0 z)

private theorem axis_coords (x : R3) : x ∈ meridianAxis ↔ x 0 = 0 ∧ x 1 = 0 := by
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨hx,hy⟩
    refine ⟨x 2,?_⟩
    ext i; fin_cases i
    · exact hx.symm
    · exact hy.symm
    · rfl

private theorem red_coords (x : R3) : x ∈ redCircle ↔ x 2 = 0 ∧ (x 0)^2 + (x 1)^2 = 1 := by
  constructor
  · rintro ⟨⟨u,v⟩,hc,rfl⟩
    exact ⟨rfl,hc⟩
  · rintro ⟨hz,hc⟩
    refine ⟨(x 0,x 1),hc,?_⟩
    ext i; fin_cases i
    · rfl
    · rfl
    · exact hz.symm

private def signEquiv (s : Fin 3 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := s i * x i
  invFun x i := s i * x i
  left_inv x := by funext i; rcases hs i with h|h <;> simp [h]
  right_inv x := by funext i; rcases hs i with h|h <;> simp [h]
  map_add' x y := by ext i; exact mul_add ..
  map_smul' a x := by ext i; exact mul_left_comm ..

/-- Identify the standard radius-one red circle with the round meridian in its
affine frame. The same affine terminal map preserves the axis test and controls
the radius of every model point. -/
theorem circle_frame_slices (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) {k : ℝ} (hk : 0 < k) :
    ∃ (T : R3 ≃ᵃ[ℝ] R3) (Ψ : TopAmbientIsotopy), AffineSlices Ψ ∧ Ψ.H 1 = T ∧
      T '' redCircle = F '' horizontalCircle k ∧
      ∀ x : R3, ‖F.symm (T x)‖ ≤ k*‖x‖ ∧ ((F.symm (T x)).1 = 0 ↔ x ∈ meridianAxis) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  let scal : (ℂ × ℝ) ≃ₗ[ℝ] (ℂ × ℝ) := LinearEquiv.smulOfUnit (Units.mk0 k hk.ne')
  let G := (meridianCoordinates.symm.trans scal).toAffineEquiv.trans F
  obtain ⟨s,Ψ,slices,hs,hend⟩ := affine_motion_slices G
  let T := (e.toLinearEquiv.trans (signEquiv s hs)).toAffineEquiv.trans G
  let v (x : R3) : ℂ × ℝ := (⟨s 0 * x 0, s 1 * x 1⟩, s 2 * x 2)
  have hT (x : R3) : T x = F (k • v x) := rfl
  have sign0 (i : Fin 3) : s i ≠ 0 := by rcases hs i with h|h <;> simp [h]
  have signabs (i : Fin 3) : |s i| = 1 := by rcases hs i with h|h <;> simp [h]
  have hsquare (i : Fin 3) (a : ℝ) : (s i * a)^2 = a^2 := by rcases hs i with h|h <;> simp [h]
  have normxy (x : R3) : ‖(v x).1‖^2 = (x 0)^2 + (x 1)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    change (s 0 * x 0)*(s 0 * x 0) + (s 1 * x 1)*(s 1 * x 1) = _
    simp only [← pow_two,hsquare]
  have bounded (x : R3) : ‖v x‖ ≤ ‖x‖ := by
    have hn := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_three] at hn
    rw [Prod.norm_def,max_le_iff]
    refine ⟨?_,?_⟩
    · nlinarith [normxy x,sq_nonneg (x 2),norm_nonneg x,norm_nonneg (v x).1]
    · change |s 2 * x 2| ≤ ‖x‖
      rw [abs_mul,signabs,one_mul,abs_le]
      constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),norm_nonneg x]
  have ax (x : R3) : (v x).1 = 0 ↔ x ∈ meridianAxis := by
    rw [axis_coords,Complex.ext_iff]
    change s 0 * x 0 = 0 ∧ s 1 * x 1 = 0 ↔ _
    simp [sign0]
  have circ (x : R3) : k • v x ∈ horizontalCircle k ↔ x ∈ redCircle := by
    rw [red_coords]
    change k * (s 2 * x 2) = 0 ∧ ‖k • v x‖ = k ↔ _
    rw [norm_smul,Real.norm_of_nonneg hk.le]
    simp only [mul_eq_zero,hk.ne',sign0,false_or]
    apply and_congr_right
    intro hz
    have normv : ‖v x‖ = ‖(v x).1‖ := by
      rw [Prod.norm_def,show (v x).2 = 0 by simp [v,hz],norm_zero,max_eq_left (norm_nonneg _)]
    rw [normv,← normxy]
    constructor
    · intro he
      have eq : ‖(v x).1‖ = 1 := by
        apply mul_left_cancel₀ hk.ne'
        simpa using he
      rw [eq,one_pow]
    · intro he
      have eq : ‖(v x).1‖ = 1 := by nlinarith [norm_nonneg (v x).1]
      rw [eq,mul_one]
  refine ⟨T,Ψ,slices,funext hend,?_,?_⟩
  · ext y
    obtain ⟨x,rfl⟩ := T.surjective y
    rw [T.injective.mem_set_image,hT,F.injective.mem_set_image,circ]
  · intro x
    rw [hT,F.symm_apply_apply,norm_smul,Real.norm_of_nonneg hk.le]
    exact ⟨mul_le_mul_of_nonneg_left (bounded x) hk.le,by simpa [hk.ne'] using ax x⟩

theorem circle_frame (F : (ℂ × ℝ) ≃ᵃ[ℝ] R3) {k : ℝ} (hk : 0 < k) :
    ∃ (T : R3 ≃ᵃ[ℝ] R3) (Ψ : TopAmbientIsotopy), Ψ.H 1 = T ∧
      T '' redCircle = F '' horizontalCircle k ∧
      ∀ x : R3, ‖F.symm (T x)‖ ≤ k*‖x‖ ∧ ((F.symm (T x)).1 = 0 ↔ x ∈ meridianAxis) := by
  obtain ⟨T,Ψ,_,eq,red,axis⟩ := circle_frame_slices F hk
  exact ⟨T,Ψ,eq,red,axis⟩

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
