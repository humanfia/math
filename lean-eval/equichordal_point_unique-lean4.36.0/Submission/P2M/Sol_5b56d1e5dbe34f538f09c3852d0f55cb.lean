import Submission.P2M.Context_96c5a8469d15453f8bc23ec45bf0fa0a
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_bounded_preconnected_stage
                                                                                         

open Geometry.Equichordal Set Topology Filter Metric Function

theorem _root_.P2M_Sol_5b56d1e5dbe34f538f09c3852d0f55cb.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    {ι X : Type*} [TopologicalSpace X]
    (P : X → (ι → DirectLimit (BoundaryAnchoredHistory D) T.transition))
    (hP : IsProperMap P) (A : Set X) (hA : IsPreconnected A) :
    IsCompact (closure A) ↔
      ∀ i, Bornology.IsBounded ((fun x => T.parameter (P x i)) '' A) := by
  let W := DirectLimit (BoundaryAnchoredHistory D) T.transition
  have : T2Space W := T.hausdorff
  have hc : ∀ i, Continuous (fun x => P x i) :=
    fun i => (continuous_apply i).comp hP.continuous
  constructor
  · intro hK i
    exact (hK.image (T.parameter_continuous.comp (hc i))).isBounded.subset
      (image_mono subset_closure)
  · intro hb
    have hK : ∀ i, IsCompact (closure ((fun x => P x i) '' A)) := by
      intro i
      have hi := rawBoundaryTrajectory_bounded_preconnected_stage cfg D T
        ((fun x => P x i) '' A) (hA.image _ (hc i).continuousOn)
        (by simpa only [image_image] using hb i)
      exact hi.choose_spec.2
    have hprod := hP.isCompact_preimage (isCompact_pi_infinite hK)
    apply hprod.of_isClosed_subset isClosed_closure
    intro x hx i
    exact mem_closure_image (hc i).continuousAt hx

