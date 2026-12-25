import Lemmas.F4Projector
namespace F4InstantonComplex
theorem frame_three_of_range_cubic (hr : LinearMap.range frame3 = W3) (hc : ∀ x, (32:ℝ) • frame3 (frame3 x) - frame3 (frame3 (frame3 x)) = (192:ℝ) • frame3 x) : (32 : ℝ) • frame3 - frame3.comp frame3 = (192 : ℝ) • ambientProj W3 := (by
  have symm_sum {k l : ℕ} (A : Form k →ₗ[ℝ] Form k)
      (B : Fin 26 → Form k →ₗ[ℝ] Form l) (hA : LinearMap.adjoint A = A) :
      LinearMap.adjoint (∑ i, (B i).comp (A.comp (LinearMap.adjoint (B i)))) =
        ∑ i, (B i).comp (A.comp (LinearMap.adjoint (B i))) := by
    simp only [map_sum, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, hA,
      LinearMap.comp_assoc]
  have recover {k : ℕ} (A : Form k →ₗ[ℝ] Form k) (S : Submodule ℝ (Form k))
      (hs : LinearMap.adjoint A = A) (hr' : LinearMap.range A = S)
      (hc' : ∀ x, (32 : ℝ) • A (A x) - A (A (A x)) = (192 : ℝ) • A x) :
      (32 : ℝ) • A - A.comp A = (192 : ℝ) • ambientProj S := by
    have hk : Sᗮ = LinearMap.ker A := by
      rw [← hr', LinearMap.orthogonal_range, hs]
    apply LinearMap.ext
    intro x
    have hm : ambientProj S x ∈ LinearMap.range A := by
      rw [hr']
      exact (S.orthogonalProjectionOnto x).property
    obtain ⟨y, hy⟩ := hm
    have hz : x - ambientProj S x ∈ LinearMap.ker A := by
      rw [← hk]
      exact S.sub_starProjection_mem_orthogonal x
    have he := LinearMap.mem_ker.mp hz
    rw [map_sub, sub_eq_zero] at he
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
    rw [he, ← hy]
    exact hc' y
  exact recover frame3 W3
    (symm_sum frame2 (fun i => wedge1 (k := 2) (eVec i)) frame2_selfadjoint) hr hc
  )
end F4InstantonComplex
