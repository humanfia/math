import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskJacobian

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

lemma plane_clm_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : (ℝ × ℝ) →L[ℝ] V) (v : ℝ × ℝ) :
    L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  have hv : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
  calc
    _ = L (v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1)) := congrArg L hv
    _ = _ := by rw [map_add, map_smul, map_smul]

noncomputable def planeTrace : ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L => (L (1, 0)).1 + (L (0, 1)).2
      map_add' := by intro A B; simp; ring
      map_smul' := by intro a A; simp; ring }

lemma planeTrace_apply (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    planeTrace L = (L (1, 0)).1 + (L (0, 1)).2 := rfl

lemma planeTrace_smulRight (l : (ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ) :
    planeTrace (l.smulRight v) = l v := by
  rw [planeTrace_apply, plane_clm_apply l v]
  simp only [ContinuousLinearMap.smulRight_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma planeTrace_comp_square (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    planeTrace (A.comp A) = planeTrace A ^ 2 - 2 * planarLinearJacobian A := by
  simp only [planeTrace_apply, ContinuousLinearMap.comp_apply, planarLinearJacobian]
  rw [plane_clm_apply A (A (1, 0)), plane_clm_apply A (A (0, 1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
