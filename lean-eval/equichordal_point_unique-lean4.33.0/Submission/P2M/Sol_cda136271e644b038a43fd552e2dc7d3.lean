import Submission.P2M.Context_a23e8064b71c475a8796bb255eae0c17
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal

theorem _root_.P2M_Sol_cda136271e644b038a43fd552e2dc7d3.solution (O : Plane) (z : AffinePoint) :
    complexSquaredRadius (-O) (-z) = complexSquaredRadius O z ∧
      complexEndpointFlip (-O) (-z) = -complexEndpointFlip O z ∧
      (-z ∈ complexEndpointFlipDomain (-O) ↔ z ∈ complexEndpointFlipDomain O) := by
  have hq : complexSquaredRadius (-O) (-z) = complexSquaredRadius O z := by
    simp only [complexSquaredRadius, Prod.fst_neg, Prod.snd_neg,
      PiLp.neg_apply, Complex.ofReal_neg]
    ring
  have hneg : complexifyPoint (-O) = -complexifyPoint O := by
    ext <;> simp [complexifyPoint]
  refine ⟨hq, ?_, ?_⟩
  · simp only [complexEndpointFlip, hq, hneg]
    simp only [neg_sub_neg, smul_sub]
    abel
  · simp only [complexEndpointFlipDomain, Set.mem_ofPred_eq, hq]

