import Submission.P2M.Context_4836780a4af64ca48cfdf44163b54516
import Submission.Definitions.Def_Geometry_Equichordal_ComplexEndpointFlip
import Submission.Theorems.Thm_Geometry_Equichordal_complex_circle_iff_exists_unique_laurent_parameter
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_unique_parameters
                                                               
                                                                                           
                                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal

theorem _root_.P2M_Sol_56a194a8beeb43d9867ba2de3cd55cea.solution (O : Plane) (hO : O 1 = 0) (z : AffinePoint)
    (hz : complexSquaredRadius O z ≠ 0) :
    ∃! w : ℂ × ℂˣ,
      w.1 = Complex.sqrt (complexSquaredRadius O z) ∧
      affineRelationParam (O 0 : ℂ) w = (z, -complexEndpointFlip O z) := by
  let b : ℂ := O 0
  let r : ℂ := Complex.sqrt (complexSquaredRadius O z)
  have hrq : r^2 = complexSquaredRadius O z := by
    dsimp [r, Complex.sqrt]
    exact Complex.cpow_nat_inv_pow _ (by norm_num : (2 : ℕ) ≠ 0)
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hrq
    exact hz hrq.symm
  have hr2 : r^2 = (z.1-b)^2 + z.2^2 := by
    simpa [complexSquaredRadius, hO, b] using hrq
  have hc : ((z.1-b)/r)^2 + (z.2/r)^2 = 1 := by
    field_simp [hr0]
    linear_combination -hr2
  obtain ⟨t, ht, _⟩ :=
    (complex_circle_iff_exists_unique_laurent_parameter ((z.1-b)/r) (z.2/r)).mp hc
  have heq : affineRelationParam b (r, t) = (z, -complexEndpointFlip O z) := by
    dsimp [affineRelationParam]
    rw [ht]
    apply Prod.ext
    · apply Prod.ext <;> dsimp [signedAffineSource] <;> field_simp [hr0] <;> ring
    · apply Prod.ext
      · change -b + (1-r)*((z.1-b)/r) = -(z.1-r⁻¹*(z.1-b))
        field_simp [hr0]
        ring
      · change (1-r)*(z.2/r) = -(z.2-r⁻¹*(z.2-(O 1 : ℂ)))
        rw [hO]
        simp only [Complex.ofReal_zero, sub_zero]
        field_simp [hr0] <;> ring
  have hrel : CartesianAffineRelation b z (-complexEndpointFlip O z) := by
    have hparam : CartesianAffineRelation b (affineRelationParam b (r,t)).1
        (affineRelationParam b (r,t)).2 := by
      dsimp [affineRelationParam]
      rw [ht]
      constructor
      · dsimp [signedAffineSource, signedAffineTarget]
        convert hc using 1 <;> ring
      · dsimp [signedAffineSource, signedAffineTarget]
        ring
    simpa only [heq] using hparam
  obtain ⟨w0, hw0, huni⟩ :=
    (cartesian_affine_iff_unique_parameters b z (-complexEndpointFlip O z)).mp hrel
  refine ⟨(r,t), ⟨rfl, heq⟩, ?_⟩
  intro w hw
  exact (huni w hw.2).trans (huni (r,t) heq).symm

