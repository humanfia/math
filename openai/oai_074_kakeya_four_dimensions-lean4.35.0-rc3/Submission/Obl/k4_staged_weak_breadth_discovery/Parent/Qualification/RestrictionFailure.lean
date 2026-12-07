-- Ported by x1082 from this LOT tree, obligation o294 (k4_physical_row_packet_source), branch x1082 and the branches merged into it; namespace Submission.Obl.k4_physical_row_packet_source renamed to Submission.Obl.k4_staged_weak_breadth_discovery. Earlier provenance lines are kept below.
import Mathlib

set_option autoImplicit false

namespace Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification

open Set MeasureTheory
open scoped ENNReal

/-- Control need only be constructed on a hypothetical failure subset.
Its selection loss multiplies the analytic failure estimate, and the
original physical source need never be replaced by that selection. -/
theorem failure_mass_le_of_controlled_subselection {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (E good : Set Ω) (hE : MeasurableSet E) (hgood : MeasurableSet good)
    (control : Set Ω → Prop) (factor loss eta : ENNReal)
    (hselection : ∀ U : Set Ω, MeasurableSet U → U⊆E →
      ∃ S : Set Ω, MeasurableSet S ∧ S⊆U ∧ μ U≤factor*μ S+loss ∧ control S)
    (hqualified : ∀ S : Set Ω, MeasurableSet S → S⊆E → control S → μ (S\good)≤eta) :
    μ (E\good)≤factor*eta+loss := by
  obtain ⟨S,hS,hSbad,hmass,hcontrol⟩ := hselection (E\good) (hE.diff hgood) sdiff_subset
  have hdisjoint : S\good=S := by
    ext z
    constructor
    · exact fun hz => hz.1
    · exact fun hz => ⟨hz,(hSbad hz).2⟩
  have hbound := hqualified S hS (hSbad.trans sdiff_subset) hcontrol
  rw [hdisjoint] at hbound
  exact hmass.trans (add_le_add (mul_le_mul' le_rfl hbound) le_rfl)

end Submission.Obl.k4_staged_weak_breadth_discovery.Parent.Qualification
