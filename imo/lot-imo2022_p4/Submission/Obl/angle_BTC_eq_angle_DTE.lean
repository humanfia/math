import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.angle_BTC_eq_angle_DTE`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.angle_BTC_eq_angle_DTE`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/angle_BTC_eq_angle_DTE/`
belong to this obligation.
-/

namespace Submission.Obl.angle_BTC_eq_angle_DTE

/-- If two points `B`, `D` lie strictly on opposite sides of the line through `C` and `T`,
then at `T` the oriented angles from `TC` to `TB` and from `TC` to `TD` have opposite signs.

Indeed, `SOppSide` gives points `p₁`, `p₂` of the line such that `B -ᵥ p₁` and `p₂ -ᵥ D` are
on the same ray.  Both `p₁ -ᵥ T` and `p₂ -ᵥ T` are multiples of `C -ᵥ T`, and adding a
multiple of the first argument to the second argument of `oangle` does not change its sign, so
the sign of `∡CTB` is the sign of `oangle (C -ᵥ T) (B -ᵥ p₁)`, which is the sign of
`oangle (C -ᵥ T) (p₂ -ᵥ D)` (the ray multiples have positive coefficient), which is minus the
sign of `∡CTD`. -/
lemma sign_oangle_eq_neg_of_sOppSide {V Pt : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt]
    [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] {C T B D : Pt}
    (h : (line[ℝ, C, T]).SOppSide B D) :
    (EuclideanGeometry.oangle C T B).sign = -(EuclideanGeometry.oangle C T D).sign := by
  obtain ⟨p₁, hp₁, p₂, hp₂, hray⟩ := h.1
  obtain ⟨a₁, ha₁⟩ := (vadd_right_mem_affineSpan_pair (p₁ := C) (p₂ := T)).1
    (show (p₁ -ᵥ T) +ᵥ T ∈ line[ℝ, C, T] by rwa [vsub_vadd])
  obtain ⟨a₂, ha₂⟩ := (vadd_right_mem_affineSpan_pair (p₁ := C) (p₂ := T)).1
    (show (p₂ -ᵥ T) +ᵥ T ∈ line[ℝ, C, T] by rwa [vsub_vadd])
  have hB_ne : B -ᵥ p₁ ≠ 0 := by
    intro h0
    apply h.left_notMem
    have hB : B = p₁ := vsub_eq_zero_iff_eq.1 h0
    rw [hB]; exact hp₁
  have hD_ne : p₂ -ᵥ D ≠ 0 := by
    intro h0
    apply h.right_notMem
    have hD : p₂ = D := vsub_eq_zero_iff_eq.1 h0
    rw [← hD]; exact hp₂
  obtain ⟨r, hr_pos, hr⟩ := hray.exists_pos_left hB_ne hD_ne
  have hBt : B -ᵥ T = a₁ • (C -ᵥ T) + (B -ᵥ p₁) := by
    rw [← vsub_add_vsub_cancel B p₁ T, ha₁, add_comm]
  have hDt : D -ᵥ T = a₂ • (C -ᵥ T) + (-(p₂ -ᵥ D)) := by
    rw [← vsub_add_vsub_cancel D p₂ T, ha₂, ← neg_vsub_eq_vsub_rev p₂ D, add_comm]
  have h1 : (EuclideanGeometry.oangle C T B).sign
      = (EuclideanGeometry.o.oangle (C -ᵥ T) (B -ᵥ p₁)).sign := by
    simp only [EuclideanGeometry.oangle]
    rw [hBt, Orientation.oangle_sign_smul_add_right]
  have h2 : (EuclideanGeometry.oangle C T D).sign
      = -(EuclideanGeometry.o.oangle (C -ᵥ T) (p₂ -ᵥ D)).sign := by
    simp only [EuclideanGeometry.oangle]
    rw [hDt, Orientation.oangle_sign_smul_add_right, Orientation.oangle_sign_neg_right]
  have h3 : (EuclideanGeometry.o.oangle (C -ᵥ T) (p₂ -ᵥ D)).sign
      = (EuclideanGeometry.o.oangle (C -ᵥ T) (B -ᵥ p₁)).sign := by
    rw [← hr, Orientation.oangle_sign_smul_right, sign_pos hr_pos, one_mul]
  rw [h1, h2, h3, neg_neg]

end Submission.Obl.angle_BTC_eq_angle_DTE

theorem Submission.angle_BTC_eq_angle_DTE : ∀ {V Pt : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Pt] [NormedAddTorsor V Pt] [Fact (Module.finrank ℝ V = 2)] [Module.Oriented ℝ V (Fin 2)] {A B C D E T Q S : Pt}, ((line[ℝ, A, B]).SSameSide C D ∧ (line[ℝ, A, B]).SSameSide D E) → ((line[ℝ, B, C]).SSameSide D E ∧ (line[ℝ, B, C]).SSameSide E A) → ((line[ℝ, C, D]).SSameSide E A ∧ (line[ℝ, C, D]).SSameSide A B) → ((line[ℝ, D, E]).SSameSide A B ∧ (line[ℝ, D, E]).SSameSide B C) → ((line[ℝ, E, A]).SSameSide B C ∧ (line[ℝ, E, A]).SSameSide C D) → dist B C = dist D E → ((line[ℝ, A, B]).SSameSide T C ∧ (line[ℝ, B, C]).SSameSide T D ∧ (line[ℝ, C, D]).SSameSide T E ∧ (line[ℝ, D, E]).SSameSide T A ∧ (line[ℝ, E, A]).SSameSide T B) → dist T B = dist T D → dist T C = dist T E → (EuclideanGeometry.angle B T C = EuclideanGeometry.angle D T E ∧ EuclideanGeometry.angle T B C = EuclideanGeometry.angle T D E ∧ EuclideanGeometry.angle T C B = EuclideanGeometry.angle T E D) → EuclideanGeometry.angle A B T = EuclideanGeometry.angle T E A → Q ∈ line[ℝ, A, B] → Q ∈ line[ℝ, C, T] → S ∈ line[ℝ, A, E] → S ∈ line[ℝ, D, T] → (line[ℝ, A, T]).SOppSide B E → (line[ℝ, C, T]).SOppSide B D → (line[ℝ, D, T]).SOppSide C E → EuclideanGeometry.oangle B T C = EuclideanGeometry.oangle D T E := by
  intro V Pt _ _ _ _ _ _ A B C D E T Q S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have hCT := Submission.Obl.angle_BTC_eq_angle_DTE.sign_oangle_eq_neg_of_sOppSide
    (C := C) (T := T) (B := B) (D := D) h17
  have hDT := Submission.Obl.angle_BTC_eq_angle_DTE.sign_oangle_eq_neg_of_sOppSide
    (C := D) (T := T) (B := C) (D := E) h18
  refine EuclideanGeometry.oangle_eq_of_angle_eq_of_sign_eq h10.1 ?_
  have e1 : (EuclideanGeometry.oangle B T C).sign
      = -(EuclideanGeometry.oangle C T B).sign := by
    rw [EuclideanGeometry.oangle_rev C T B, Real.Angle.sign_neg]
  have e2 : (EuclideanGeometry.oangle C T D).sign
      = -(EuclideanGeometry.oangle D T C).sign := by
    rw [EuclideanGeometry.oangle_rev D T C, Real.Angle.sign_neg]
  calc (EuclideanGeometry.oangle B T C).sign
      = -(EuclideanGeometry.oangle C T B).sign := e1
    _ = -(-(EuclideanGeometry.oangle C T D).sign) := by rw [hCT]
    _ = (EuclideanGeometry.oangle C T D).sign := neg_neg _
    _ = -(EuclideanGeometry.oangle D T C).sign := by rw [e2]
    _ = -(-(EuclideanGeometry.oangle D T E).sign) := by rw [hDT]
    _ = (EuclideanGeometry.oangle D T E).sign := neg_neg _
