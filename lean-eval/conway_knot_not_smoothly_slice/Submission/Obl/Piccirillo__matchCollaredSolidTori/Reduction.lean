-- Adapted from this LOT tree, o063/x0154 at 931ffd4, Submission/Obl/Piccirillo__matchCollaredSolidTori/Reduction.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.Transport
import Submission.Obl.Piccirillo__slideAcrossTubeBoundaryProduct

/-! Match collared solid tori from the product between two tubes with the same core. -/

namespace Submission.Obl.Piccirillo__matchCollaredSolidTori

open LeanEval.KnotTheory Set Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus
  Submission.Lib.TorusRegions

/-- Same-core products suffice after transporting and shrinking the original pair of tubes. -/
theorem match_of_same_core_products
    (recognize : ∀ p : Chart tube, p.mark = core → HasBoundaryProduct p.carrier tube)
    (b : AffineBasis (Fin 4) ℝ R3) (e f : Chart (solid b)) (h : solid b ≃ₜ solid b)
    (hfix : FixesBoundary h) (hmark : Carries h e.mark f.mark) :
    ∃ g : solid b ≃ₜ solid b, FixesBoundary g ∧ Carries g e.carrier f.carrier := by
  have closedD : IsClosed (solid b) := ((finite_range b).isCompact_convexHull ℝ).isClosed
  obtain ⟨n, hn, hnm⟩ := transport_chart closedD e h hfix
  have common := carries_target_unique h (mark_subset_domain n) (mark_subset_domain f) hnm hmark
  have insideN : f.mark ⊆ interior n.carrier := common ▸ mark_interior_carrier n
  obtain ⟨t, s, ht, htm, hsfix, hs⟩ := shrink_into closedD f isOpen_interior insideN
  obtain ⟨p, hpmark, hpt⟩ := nested_chart_in_model n t ht (htm.trans common.symm)
  have product := recognize p hpmark
  obtain ⟨k, hkfix, hk⟩ := Submission.Piccirillo.slideAcrossTubeBoundaryProduct (solid b) n p product
  rw [hpt] at hk
  refine ⟨(h.trans k).trans s.symm, ?_, ?_⟩
  · intro x hx
    change s.symm (k (h x)) = x
    rw [hfix x hx, hkfix x hx, s.symm_apply_eq]
    exact (hsfix x hx).symm
  · intro x
    have back := hs (s.symm (k (h x)))
    rw [s.apply_symm_apply] at back
    exact ((hn x).trans (hk (h x))).trans back.symm

end Submission.Obl.Piccirillo__matchCollaredSolidTori
