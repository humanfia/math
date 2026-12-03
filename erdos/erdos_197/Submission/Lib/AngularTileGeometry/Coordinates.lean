import Submission.Lib.AngularTileGeometry.Labels

namespace Submission.Lib.AngularTileGeometry

open Set MeasureTheory Filter

noncomputable section

abbrev Angle := AddCircle (1 : ℝ)

abbrev openHalf : Set Angle := ((↑) : ℝ → Angle) '' Ioo (0 : ℝ) (1/2)

def turn (z : Angle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 z).val

theorem measurable_turn : Measurable turn :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

theorem coe_turn (z : Angle) : (turn z : Angle) = z := AddCircle.coe_equivIco

/-- Choose the last left endpoint preceding time zero. -/
def angleOrigin (w : ℝ) (z : Angle) : ℝ := -(2*w) * turn z

theorem cut_of_angleOrigin {w : ℝ} (hw : 0 < w) (b θ ε : Angle) :
    θ = b-ε+↑(angleOrigin w (b-θ-ε)/(2*w)) := by
  have h : angleOrigin w (b-θ-ε)/(2*w) = -turn (b-θ-ε) := by
    unfold angleOrigin
    field_simp
  rw [h, AddCircle.coe_neg, coe_turn]
  abel

theorem mem_openHalf_iff_tile {w t : ℝ} (hw : 0 < w) (z : Angle) :
    z + ((t/(2*w) : ℝ) : Angle) ∈ openHalf ↔ ∃ k, t ∈ tile (angleOrigin w z) w k := by
  let d := 2*w
  have hd : 0 < d := by dsimp [d]; positivity
  have hhalf : (1/2)*d = w := by dsimp [d]; ring
  have hleft (k : ℤ) : tileStart (angleOrigin w z) w k = ((k:ℝ)-turn z)*d := by
    dsimp only [tileStart, angleOrigin, d]
    ring
  rw [← coe_turn z]
  change ((turn z : Angle) + ((t/d : ℝ) : Angle) ∈ openHalf ↔ _)
  rw [← AddCircle.coe_add, coe_turn]
  constructor
  · rintro ⟨q,hq,he⟩
    have hzero : (((turn z + t/d - q : ℝ)) : Angle) = 0 := by
      rw [AddCircle.coe_sub, ← he, sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp hzero
    rw [zsmul_eq_mul, mul_one] at hk
    have hl : (k:ℝ)-turn z < t/d := by linarith [hq.1]
    have hr : t/d < (k:ℝ)-turn z + 1/2 := by linarith [hq.2]
    change ∃ k, t ∈ Ioo (tileStart (angleOrigin w z) w k) (tileStart (angleOrigin w z) w k+w)
    refine ⟨k, ?_⟩
    rw [hleft]
    exact ⟨(lt_div_iff₀ hd).mp hl, by simpa only [add_mul,hhalf] using (div_lt_iff₀ hd).mp hr⟩
  · rintro ⟨k,hk⟩
    change _ < t ∧ t < _ at hk
    rw [hleft] at hk
    have hl := (lt_div_iff₀ hd).mpr hk.1
    have hr : t/d < (k:ℝ)-turn z + 1/2 := (div_lt_iff₀ hd).mpr (by simpa only [add_mul,hhalf] using hk.2)
    have hz : ((k : ℝ) : Angle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨k, by simp⟩
    exact ⟨turn z+t/d-(k:ℝ), ⟨by linarith, by linarith⟩, by rw [AddCircle.coe_sub,hz,sub_zero]⟩

theorem mem_openHalf_iff_zero_in_tile {w : ℝ} (hw : 0 < w) (z : Angle) :
    z ∈ openHalf ↔ 0 ∈ tile (angleOrigin w z) w 0 := by
  have hd : 0 < 2*w := by positivity
  have hturn : turn z ∈ Ico (0 : ℝ) (0+1) := (AddCircle.equivIco (1:ℝ) 0 z).property
  have hθ : z ∈ openHalf ↔ 0 < turn z ∧ turn z < 1/2 := by
    constructor
    · rintro ⟨q,hq,he⟩
      have he' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (show q ∈ Ico (0:ℝ) (0+1) from
        ⟨hq.1.le,by linarith [hq.2]⟩) hturn).mp (he.trans (coe_turn z).symm)
      exact he' ▸ hq
    · exact fun h ↦ ⟨turn z,h,coe_turn z⟩
  have hhalf : (1/2)*(2*w) = w := by ring
  change _ ↔ _ < (0:ℝ) ∧ 0 < _
  rw [hθ]
  simp only [tileStart, angleOrigin, Int.cast_zero, zero_mul, add_zero, neg_mul]
  rw [neg_lt_zero]
  constructor
  · intro h
    have h' := (mul_lt_mul_iff_left₀ hd).mpr h.2
    refine ⟨mul_pos hd h.1, ?_⟩
    nlinarith only [h',hhalf]
  · intro h
    refine ⟨(mul_pos_iff_of_pos_left hd).mp h.1, (mul_lt_mul_iff_left₀ hd).mp ?_⟩
    nlinarith only [h.2,hhalf]

end
end Submission.Lib.AngularTileGeometry
