import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.TimeSlices

open Set
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

lemma exists_flow_time_window {M : Type*} [TopologicalSpace M]
    {T : WithTop ℝ} {t : ℝ} (ht : 0 < t) (htT : (t : WithTop ℝ) < T) :
    ∃ (U : Set (ℝ × M)) (a b : ℝ), IsOpen U ∧
      U ⊆ {p : ℝ × M | 0 ≤ p.1 ∧ (p.1 : WithTop ℝ) < T} ∧
      Icc a b ×ˢ (univ : Set M) ⊆ U ∧ t ∈ Ioo a b := by
  obtain ⟨c, htc, hcT⟩ := WithTop.lt_iff_exists_coe_btwn.mp htT
  have htc' : t < c := WithTop.coe_lt_coe.mp htc
  refine ⟨Ioo (0 : ℝ) c ×ˢ (univ : Set M), t / 2, (t + c) / 2,
    isOpen_Ioo.prod isOpen_univ, ?_, ?_, ?_⟩
  · intro p hp
    exact ⟨hp.1.1.le, (WithTop.coe_lt_coe.mpr hp.1.2).trans hcT⟩
  · intro p hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  · constructor <;> linarith

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
