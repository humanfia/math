import Mathlib

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

lemma normal_length_algebra {a b da db c d l om : ℝ}
    (hl : 0 < l) (hsq : a ^ 2 + b ^ 2 = l ^ 2)
    (hd : (c + om * (-a / l)) * a + (b / l) * da +
      (d - om * (b / l)) * b + (-a / l) * db = 0) :
    (c * a + d * b) / l = (a * db - b * da) / (a ^ 2 + b ^ 2) + om := by
  have he : (c * a + d * b) * l = a * db - b * da + om * (a ^ 2 + b ^ 2) := by
    field_simp [hl.ne'] at hd
    nlinarith only [hd]
  calc
    _ = ((c * a + d * b) * l) / l ^ 2 := by field_simp
    _ = (a * db - b * da + om * (a ^ 2 + b ^ 2)) / l ^ 2 := by rw [he]
    _ = _ := by rw [hsq]; field_simp <;> ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
