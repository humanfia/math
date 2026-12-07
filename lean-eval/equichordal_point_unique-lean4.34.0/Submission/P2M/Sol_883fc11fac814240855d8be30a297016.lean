import Submission.P2M.Context_bcc0050e11044807929edfc0e2b61d4d
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_neg_equivariance
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_isOpen_analytic
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_mapsTo_involutive
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
                                                               
                                                                             
                                                                            
                                                                              
                                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

theorem _root_.P2M_Sol_883fc11fac814240855d8be30a297016.solution (O : Plane) : Nonempty (ComplexCenteredEndpointChart O) := by
  obtain ⟨hopen, ha⟩ := complexEndpointFlip_isOpen_analytic O
  obtain ⟨hmaps, hinv⟩ := complexEndpointFlip_mapsTo_involutive O
  have hneg {z : AffinePoint} (hz : z ∈ complexEndpointFlipDomain O) :
      -z ∈ complexEndpointFlipDomain (-O) :=
    (complexEndpointFlip_neg_equivariance O z).2.2.mpr hz
  have hnegRev {z : AffinePoint} (hz : z ∈ complexEndpointFlipDomain (-O)) :
      -z ∈ complexEndpointFlipDomain O := by
    simpa only [neg_neg] using
      (complexEndpointFlip_neg_equivariance (-O) z).2.2.mpr hz
  have hforward : AnalyticOnNhd ℂ (complexCenteredEndpointMap O)
      (complexEndpointFlipDomain O) := ha.neg
  have hbackward : AnalyticOnNhd ℂ (fun z => complexEndpointFlip O (-z))
      (complexEndpointFlipDomain (-O)) := by
    intro z hz
    exact (ha _ (hnegRev hz)).comp (by fun_prop : AnalyticAt ℂ (fun z : AffinePoint => -z) z)
  let e : OpenPartialHomeomorph AffinePoint AffinePoint := {
    toFun := complexCenteredEndpointMap O
    invFun := fun z => complexEndpointFlip O (-z)
    source := complexEndpointFlipDomain O
    target := complexEndpointFlipDomain (-O)
    map_source' := fun z hz => hneg (hmaps hz)
    map_target' := fun z hz => hmaps (hnegRev hz)
    left_inv' := fun z hz => by simpa [complexCenteredEndpointMap] using hinv z hz
    right_inv' := fun z hz => by
      change -complexEndpointFlip O (complexEndpointFlip O (-z)) = z
      rw [hinv (-z) (hnegRev hz), neg_neg]
    open_source := hopen
    open_target := (complexEndpointFlip_isOpen_analytic (-O)).1
    continuousOn_toFun := hforward.continuousOn
    continuousOn_invFun := hbackward.continuousOn }
  refine ⟨{
    equiv := e
    source_eq := rfl
    target_eq := rfl
    formula := fun _ => rfl
    inverse_formula := fun _ => rfl
    analytic := hforward
    analytic_symm := hbackward
    real_source := fun _ hp => (complexEndpointFlip_real_compatibility hp).1
    real_agrees := ?_ }⟩
  intro p hp
  change -complexEndpointFlip O (complexifyPoint p) =
    complexifyPoint (-endpointFlip O p)
  rw [(complexEndpointFlip_real_compatibility hp).2]
  ext <;> simp [complexifyPoint]


