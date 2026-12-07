import Submission.P2M.Context_22f4e0a5af904b489613f131cad6c3a0
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal Metric Set

namespace Geometry.Equichordal

private theorem complexEndpointFlipDomain_open (O : Plane) :
    IsOpen (complexEndpointFlipDomain O) := by
  let q : AffinePoint → ℂ := complexSquaredRadius O
  let B : Set AffinePoint := q ⁻¹' Complex.slitPlane
  have hq : Continuous q := by
    change Continuous (fun z : AffinePoint =>
      (z.1 - Complex.ofReal (O 0)) ^ 2 +
        (z.2 - Complex.ofReal (O 1)) ^ 2)
    fun_prop
  have hB : IsOpen B := Complex.isOpen_slitPlane.preimage hq
  have hsqrt : ContinuousOn (fun z => Complex.sqrt (q z)) B :=
    Complex.continuousOn_sqrt.comp hq.continuousOn (by
      intro z hz
      exact hz)
  have hre : ContinuousOn (fun z => (Complex.sqrt (q z)).re) B :=
    Complex.continuous_re.comp_continuousOn hsqrt
  have hopen : IsOpen (B ∩
      (fun z => (Complex.sqrt (q z)).re) ⁻¹' Set.Ioo (0 : ℝ) 1) :=
    hre.isOpen_inter_preimage hB isOpen_Ioo
  rw [show complexEndpointFlipDomain O = B ∩
      (fun z => (Complex.sqrt (q z)).re) ⁻¹' Set.Ioo (0 : ℝ) 1 by
    ext z
    simp only [complexEndpointFlipDomain, B, q, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]]
  exact hopen

private theorem complexEndpointFlip_analytic (O : Plane) :
    AnalyticOnNhd ℂ (complexEndpointFlip O)
      (complexEndpointFlipDomain O) := by
  let D := complexEndpointFlipDomain O
  let q : AffinePoint → ℂ := complexSquaredRadius O
  have hq : AnalyticOnNhd ℂ q D := by
    intro z hz
    change AnalyticAt ℂ (fun w : AffinePoint =>
      (w.1 - Complex.ofReal (O 0)) ^ 2 +
        (w.2 - Complex.ofReal (O 1)) ^ 2) z
    exact ((analyticAt_fst.fun_sub analyticAt_const).fun_pow 2).fun_add
      ((analyticAt_snd.fun_sub analyticAt_const).fun_pow 2)
  have hsqrtBase : AnalyticOnNhd ℂ Complex.sqrt Complex.slitPlane :=
    Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane
  have hsqrt : AnalyticOnNhd ℂ (fun z => Complex.sqrt (q z)) D :=
    hsqrtBase.comp hq (by
      intro z hz
      exact hz.1)
  have hsqrt_ne : ∀ z ∈ D, Complex.sqrt (q z) ≠ 0 := by
    intro z hz hzero
    have hpos : 0 < (Complex.sqrt (q z)).re := hz.2.1
    rw [hzero] at hpos
    exact (lt_self_iff_false 0).mp hpos
  have hinv : AnalyticOnNhd ℂ
      (fun z => (Complex.sqrt (q z))⁻¹) D := hsqrt.inv hsqrt_ne
  have hdiff : AnalyticOnNhd ℂ (fun z : AffinePoint =>
      z - complexifyPoint O) D := by
    intro z hz
    fun_prop
  have hscaled : AnalyticOnNhd ℂ (fun z : AffinePoint =>
      (Complex.sqrt (q z))⁻¹ • (z - complexifyPoint O)) D :=
    hinv.smul hdiff
  change AnalyticOnNhd ℂ (fun z : AffinePoint =>
    z - (Complex.sqrt (q z))⁻¹ • (z - complexifyPoint O)) D
  exact analyticOnNhd_id.sub hscaled

end Geometry.Equichordal

theorem _root_.P2M_Sol_d2d7b3b01f744c378516a62d52e11162.solution (O : Plane) :
    IsOpen (complexEndpointFlipDomain O) ∧
      AnalyticOnNhd ℂ (complexEndpointFlip O) (complexEndpointFlipDomain O) := by
  exact ⟨complexEndpointFlipDomain_open O, complexEndpointFlip_analytic O⟩

