import Lemmas.F4Projector
namespace F4InstantonComplex
theorem frame_three_of_range_cubic (hr : LinearMap.range frame3 = W3) (hc : ∀ x, (32:ℝ) • frame3 (frame3 x) - frame3 (frame3 (frame3 x)) = (192:ℝ) • frame3 x) : (32 : ℝ) • frame3 - frame3.comp frame3 = (192 : ℝ) • ambientProj W3 := (by
  have symm_aux : ∀ {k l : ℕ} (A : Fin 26 → Form k →ₗ[ℝ] Form l) (B : Form k →ₗ[ℝ] Form k), LinearMap.adjoint B = B → LinearMap.adjoint (∑ i, (A i).comp (B.comp (LinearMap.adjoint (A i)))) = ∑ i, (A i).comp (B.comp (LinearMap.adjoint (A i))) := by
    intro k l A B hB
    simp only [map_sum, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, hB, LinearMap.comp_assoc]
  have recover : ∀ {k : ℕ} (T : Form k →ₗ[ℝ] Form k) (S : Submodule ℝ (Form k)), LinearMap.adjoint T = T → LinearMap.range T = S → (∀ x, (32 : ℝ) • T (T x) - T (T (T x)) = (192 : ℝ) • T x) → (32 : ℝ) • T - T.comp T = (192 : ℝ) • ambientProj S := by
    intro k T S hs hS hT
    have hk : Sᗮ = LinearMap.ker T := by rw [← hS, LinearMap.orthogonal_range, hs]
    apply LinearMap.ext
    intro x
    let p := S.orthogonalProjectionOnto x
    have mem : (p : Form k) ∈ LinearMap.range T := by rw [hS]; exact p.property
    obtain ⟨y, hy⟩ := mem
    have hz : T (x - (p : Form k)) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [← hk]
      exact S.sub_starProjection_mem_orthogonal x
    rw [map_sub, sub_eq_zero] at hz
    change (32 : ℝ) • T x - T (T x) = (192 : ℝ) • (p : Form k)
    rw [hz, ← hy]
    exact hT y
  exact recover frame3 W3 (symm_aux (fun i => wedge1 (k := 2) (eVec i)) frame2 frame2_selfadjoint) hr hc
  )
end F4InstantonComplex
