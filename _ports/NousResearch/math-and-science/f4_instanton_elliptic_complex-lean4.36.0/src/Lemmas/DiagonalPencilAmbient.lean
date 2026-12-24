import Lemmas.DiagonalCertificates
namespace F4InstantonComplex
private theorem ds_factor (ξ : V) : (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp (wedge1 ξ) = (d2 ξ).comp (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2) := by
  ext1 x
  let p := Q2.orthogonalProjectionOnto x
  have hy : x-(p : Form 2) ∈ f4Subspace := by
    have H : x-(p : Form 2) ∈ f4Subspaceᗮᗮ := Q2.sub_starProjection_mem_orthogonal x
    rwa [Submodule.orthogonal_orthogonal] at H
  have he : wedge1 ξ (x-(p : Form 2)) ∈ W3 := Submodule.subset_span ⟨ξ,_,hy,rfl⟩
  have hz : Q3.orthogonalProjectionOnto (wedge1 ξ (x-(p : Form 2))) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (by simpa [Q3] using he)
  rw [map_sub,map_sub,sub_eq_zero] at hz
  exact hz
private theorem ds_adj {k} (S : Submodule ℝ (Form k)) : LinearMap.adjoint (S.orthogonalProjectionOnto : Form k →ₗ[ℝ] S) = S.subtype := by rw [ContinuousLinearMap.adjoint_toLinearMap,Submodule.adjoint_orthogonalProjectionOnto]; rfl
theorem pencil_ambient_factor (s t : ℝ) (hf : (32 : ℝ) • frame3 - frame3.comp frame3 = (192 : ℝ) • ambientProj W3) : pencil s t = (576 : ℝ) • (Q2.subtype.comp ((L2 (diagV s t)).comp (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2))) := (by
  let E := wedge1 (k := 2) (diagV s t)
  let P := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3)
  let R := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2)
  have hc : (LinearMap.id : Form 3 →ₗ[ℝ] Form 3) - ambientProj W3 = ambientProj Q3 := by
    apply LinearMap.ext
    intro x
    change x - W3.starProjection x = W3ᗮ.starProjection x
    rw [Submodule.starProjection_orthogonal]
    rfl
  have ha (a b c : Form 3 →ₗ[ℝ] Form 3) : a - b + c = a - (b - c) := by
    abel
  have hproj : (192 : ℝ) • LinearMap.id - (32 : ℝ) • frame3 + frame3.comp frame3 = (192 : ℝ) • ambientProj Q3 := by
    rw [ha, hf, ← smul_sub, hc]
  have hU : P.comp E = (d2 (diagV s t)).comp R := ds_factor (diagV s t)
  have hP : LinearMap.adjoint P = Q3.subtype := ds_adj Q3
  have hR : LinearMap.adjoint R = Q2.subtype := ds_adj Q2
  have hp : pencil s t = (576 : ℝ) • (LinearMap.adjoint (P.comp E)).comp (P.comp E) := by
    unfold pencil
    dsimp only
    rw [hproj, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
      show (3 : ℝ) * 192 = 576 by norm_num, LinearMap.adjoint_comp, hP]
    rfl
  rw [hp, hU, LinearMap.adjoint_comp, hR]
  rfl
  )
end F4InstantonComplex
