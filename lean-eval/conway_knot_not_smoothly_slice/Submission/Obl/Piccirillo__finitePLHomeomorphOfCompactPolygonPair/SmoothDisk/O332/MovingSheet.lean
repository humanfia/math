import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.JointInverse
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingCoordinates
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingDerivative
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SupportedFamily

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:15-22, lib 73afa41051ce.
structure MovingSheet (S : FiniteNormalSystem q ρ d) (z : Disk) where
  C : ImmersionChart q ρ d z
  H : AmbientFamily S.Parameter q ρ
  J : JointInverse H C.O (d z)
  V : Set S.Parameter
  open_V : IsOpen V
  zero_mem : 0 ∈ V
  raw_eq : ∀ a ∈ V, ∀ w ∈ C.U, S.perturb a w = H.map a (d w)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_movingSheet, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:24-41, lib 73afa41051ce.
theorem exists_movingSheet (S : FiniteNormalSystem q ρ d) {z : Disk}
    (C : ImmersionChart q ρ d z) (hq : IsLocalHomeomorph q) (hρ : Continuous ρ)
    (hzero : ∀ w : Disk, ρ (q (d w)) = 0 ↔ ‖(w : ℂ)‖ = 1) :
    ∃ M : MovingSheet S z, (M.C.φ : E → ℂ × ℝ) = C.φ ∧ M.C.U ⊆ C.U := by
  obtain ⟨H, hH⟩ := SupportedSheetFamily.locally_ambient S.motions z
  obtain ⟨V, N, hV, hV₀, hN, hzN, hVN⟩ := mem_nhds_prod_iff'.mp hH
  obtain ⟨C', hC'N, hC'O, hφ⟩ := C.exists_restrict_coordinates hq hρ hzero
    (C.open_U.inter hN) ⟨C.mem_U, hzN⟩
  obtain ⟨J⟩ := exists_jointInverse H hq C'.open_O C'.mem_O
  exact ⟨{
    C := C'
    H := H
    J := J
    V := V
    open_V := hV
    zero_mem := hV₀
    raw_eq := fun a ha w hw => hVN (show (a, w) ∈ V ×ˢ N from ⟨ha, (hC'N hw).2⟩) },
    hφ, fun _ hw => (hC'N hw).1⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
namespace MovingSheet
variable {S : FiniteNormalSystem q ρ d} {z : Disk} (M : MovingSheet S z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.normal, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:46-46, lib 73afa41051ce.
def normal (p : S.Parameter × E) : ℝ := (M.C.movingCoordinates M.J p).2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.contDiffOn_normal, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:48-49, lib 73afa41051ce.
lemma contDiffOn_normal : ContDiffOn ℝ ∞ M.normal M.J.e.target :=
  (M.C.contDiffOn_movingCoordinates M.J).snd

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.axis_germ, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:54-59, lib 73afa41051ce.
lemma axis_germ (v : S.Parameter) :
    (fun t : ℝ => M.H.map (t • v) (d z)) =ᶠ[𝓝 0] fun t => S.perturb (t • v) z := by
  have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have h₀ : ((0 : ℝ) • v) ∈ M.V := by simpa using M.zero_mem
  filter_upwards [hc.continuousAt.preimage_mem_nhds (M.open_V.mem_nhds h₀)] with t ht
  exact (M.raw_eq _ ht _ M.C.mem_U).symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.normal_parameter, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:61-66, lib 73afa41051ce.
lemma normal_parameter (hq : Continuous q) (v : S.Parameter) {r : ℝ}
    (hpath : HasDerivAt (fun t : ℝ => (M.C.φ (q (S.perturb (t • v) z))).2) r 0) :
    fderiv ℝ M.normal (0, q (d z)) (v, 0) = -r := by
  apply M.C.movingNormal_parameter M.J hq v
  apply hpath.congr_of_eventuallyEq
  exact (M.axis_germ v).mono (fun _ h => congrArg (fun y => (M.C.φ (q y)).2) h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.normal_spatial_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:68-70, lib 73afa41051ce.
lemma normal_spatial_surjective :
    Surjective (fderiv ℝ (fun x => M.normal (0, x)) (q (d z))) :=
  M.C.movingNormal_spatial_surjective M.J M.C.mem_O

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.MovingSheet.level_normal_spatial_surjective, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/MovingSheet.lean:72-76, lib 73afa41051ce.
lemma level_normal_spatial_surjective (hz : ‖(z : ℂ)‖ = 1)
    (hρ : DifferentiableAt ℝ ρ (q (d z))) (hreg : fderiv ℝ ρ (q (d z)) ≠ 0)
    (hρ₀ : ρ (q (d z)) = 0) :
    Surjective (fderiv ℝ (fun x => (ρ x, M.normal (0, x))) (q (d z))) :=
  M.C.movingLevelNormal_spatial_surjective M.J M.C.mem_O hz hρ hreg hρ₀

end MovingSheet
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
