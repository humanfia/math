import Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations.DiskEvolution

open Set Filter
open scoped Topology Manifold ContDiff

namespace Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary time derivative of a jointly smooth scalar is jointly smooth
on any open spacetime domain. -/
theorem contMDiffOn_time_deriv {U : Set (ℝ × M)} (hU : IsOpen U)
    {w : ℝ → M → ℝ}
    (hw : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => w p.1 p.2) U) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => deriv (fun t => w t p.2) p.1) U := by
  intro p hp
  let f : (ℝ × M) → ℝ → ℝ := fun q t => w t q.2
  have hf : ContMDiffAt ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
      (Function.uncurry f) (p, p.1) := by
    have hmap : ContMDiff ((𝓘(ℝ).prod I).prod 𝓘(ℝ)) (𝓘(ℝ).prod I) ∞
        (fun q : (ℝ × M) × ℝ => (q.2, q.1.2)) :=
      contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
    exact (hw.contMDiffAt (hU.mem_nhds hp)).comp (p, p.1) hmap.contMDiffAt
  have h := ContMDiffAt.mfderiv_apply f (fun q : ℝ × M => q.1) id
    (fun _ : ℝ × M => (1 : ℝ)) hf contMDiffAt_fst contMDiffAt_id contMDiffAt_const
    (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)
  have h' : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M => deriv (fun t => w t q.2) q.1) p := by
    have he := inTangentCoordinates_model_space (I := 𝓘(ℝ)) (I' := 𝓘(ℝ))
      (fun q : ℝ × M => q.1) (fun q : ℝ × M => w q.1 q.2)
      (fun q : ℝ × M => mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t => w t q.2) q.1) p
    change ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun q => inTangentCoordinates 𝓘(ℝ) 𝓘(ℝ) (fun q : ℝ × M => q.1)
        (fun q : ℝ × M => w q.1 q.2)
        (fun q : ℝ × M => mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t => w t q.2) q.1) p q 1) p at h
    rw [he] at h
    convert h using 1
    funext q
    exact (congrArg (fun A : ℝ →L[ℝ] ℝ => A 1)
      (mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun t => w t q.2) (x := q.1))).symm
  exact h'.contMDiffWithinAt

end Submission.Obl.SphereFlow__IsoperimetricGeometry__disk_flow_variations
