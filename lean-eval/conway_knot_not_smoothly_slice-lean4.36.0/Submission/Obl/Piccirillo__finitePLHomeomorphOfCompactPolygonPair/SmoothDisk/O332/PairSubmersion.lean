import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingSheet
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SubmersionStability

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {S : FiniteNormalSystem q ρ d} {z w : Disk}
namespace PairMotion
variable (P : PairMotion S z w)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.plane, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:19-19, lib 73afa41051ce.
def plane (p : S.Parameter × E) : ℝ × ℝ := (P.second.normal p, P.first.normal p)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.boundary, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:21-22, lib 73afa41051ce.
def boundary (p : S.Parameter × E) : (ℝ × ℝ) × ℝ :=
  ((ρ p.2, P.second.normal p), P.first.normal p)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.W, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:24-24, lib 73afa41051ce.
def W : Set (S.Parameter × E) := P.first.J.e.target ∩ P.second.J.e.target

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.open_W, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:26-26, lib 73afa41051ce.
lemma open_W : IsOpen P.W := P.first.J.e.open_target.inter P.second.J.e.open_target

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.mem_W, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:28-29, lib 73afa41051ce.
lemma mem_W (heq : d z = d w) : (0, q (d z)) ∈ P.W := by
  exact ⟨P.first.J.mem_target, heq.symm ▸ P.second.J.mem_target⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.contDiffOn_plane, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:31-33, lib 73afa41051ce.
lemma contDiffOn_plane : ContDiffOn ℝ ∞ P.plane P.W :=
  (P.second.contDiffOn_normal.mono inter_subset_right).prodMk
    (P.first.contDiffOn_normal.mono inter_subset_left)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.contDiffOn_boundary, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:35-38, lib 73afa41051ce.
lemma contDiffOn_boundary (hρ : ContDiff ℝ ∞ ρ) : ContDiffOn ℝ ∞ P.boundary P.W :=
  ((hρ.comp contDiff_snd).contDiffOn.prodMk
    (P.second.contDiffOn_normal.mono inter_subset_right)).prodMk
      (P.first.contDiffOn_normal.mono inter_subset_left)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.plane_submersion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:40-48, lib 73afa41051ce.
lemma plane_submersion (heq : d z = d w) :
    Surjective (fderiv ℝ P.plane (0, q (d z))) := by
  have h₁ := ((P.first.contDiffOn_normal).contDiffAt
    (P.first.J.e.open_target.mem_nhds (P.mem_W heq).1)).differentiableAt (by simp)
  have h₂ := ((P.second.contDiffOn_normal).contDiffAt
    (P.second.J.e.open_target.mem_nhds (P.mem_W heq).2)).differentiableAt (by simp)
  exact surjective_fderiv_pair_of_parameter h₂ h₁
    (heq.symm ▸ P.second.normal_spatial_surjective)
    (heq.symm ▸ P.second_parameter) P.first_parameter (neg_ne_zero.mpr P.speed_pos.ne')

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion.boundary_submersion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSubmersion.lean:50-67, lib 73afa41051ce.
lemma boundary_submersion (heq : d z = d w) (hw : ‖(w : ℂ)‖ = 1)
    (hρ : ContDiff ℝ ∞ ρ) (hreg : fderiv ℝ ρ (q (d w)) ≠ 0) (hρ₀ : ρ (q (d w)) = 0) :
    Surjective (fderiv ℝ P.boundary (0, q (d z))) := by
  have h₁ := ((P.first.contDiffOn_normal).contDiffAt
    (P.first.J.e.open_target.mem_nhds (P.mem_W heq).1)).differentiableAt (by simp)
  have h₂ := ((P.second.contDiffOn_normal).contDiffAt
    (P.second.J.e.open_target.mem_nhds (P.mem_W heq).2)).differentiableAt (by simp)
  have hr : HasFDerivAt (fun p : S.Parameter × E => ρ p.2)
      ((fderiv ℝ ρ (q (d z))).comp (ContinuousLinearMap.snd ℝ S.Parameter E)) (0, q (d z)) :=
    (hρ.differentiable (by simp) (q (d z))).hasFDerivAt.comp
      (f := fun p : S.Parameter × E => p.2) ((0 : S.Parameter), q (d z)) hasFDerivAt_snd
  apply surjective_fderiv_pair_of_parameter (hr.differentiableAt.prodMk h₂) h₁
    (heq.symm ▸ P.second.level_normal_spatial_surjective hw
      (hρ.differentiable (by simp) _) hreg hρ₀) ?_ P.first_parameter (neg_ne_zero.mpr P.speed_pos.ne')
  rw [(hr.prodMk h₂.hasFDerivAt).fderiv]
  change (fderiv ℝ ρ (q (d z)) 0,
    fderiv ℝ P.second.normal (0, q (d z)) (P.direction, 0)) = (0, 0)
  rw [map_zero, heq, P.second_parameter]

end PairMotion
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
