import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ChartMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.DoublePatch
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.NormalMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ProjectionChart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SupportedFamily

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Metric
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z w : Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.NormalPatch, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalPatch.lean:16-37, lib 73afa41051ce.
/-- A normal motion together with an open core on which its bump is one. -/
structure NormalPatch (q : Y → E) (ρ : E → ℝ) (d : C(Disk, Y)) (z w : Disk) where
  collision : d z = d w
  chart : DoubleChart q ρ d z w
  level_chart : ‖(z : ℂ)‖ = 1 ∨ ∀ x ∈ chart.first.O, ρ (q x) ≠ 0
  core : Set Disk
  open_core : IsOpen core
  mem_core : z ∈ core
  core_subset : core ⊆ chart.first.U
  χ : ℂ × ℝ → ℝ
  one_on_core : ∀ v ∈ core, χ (chart.first.φ (q (d v))) = 1
  speed : ℝ
  speed_pos : 0 < speed
  family : AmbientFamily ℝ q ρ
  K : Set Y
  closed_K : IsClosed K
  support_subset : K ⊆ chart.first.O
  fixed : ∀ t x, x ∉ K → family.map t x = x
  coordinates : ∀ t x, x ∈ chart.first.O →
    chart.first.φ (q (family.map t x)) =
      ((chart.first.φ (q x)).1,
        (chart.first.φ (q x)).2 + boundedAmplitude speed t * χ (chart.first.φ (q x)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_normalPatch, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalPatch.lean:39-92, lib 73afa41051ce.
theorem exists_normalPatch {requireEssential : Bool} (hd : GoodImmersion q ρ d requireEssential) (hq : IsLocalHomeomorph q)
    (hρ : Continuous ρ) (hne : z ≠ w) (heq : d z = d w) :
    Nonempty (NormalPatch q ρ d z w) := by
  obtain ⟨C, hlevel⟩ := hd.exists_level_doubleChart hq hρ hne heq
  let v₀ := C.first.φ (q (d z))
  have hv₀ : v₀ ∈ C.first.φ.target := C.first.φ.map_source (C.first.mem_source C.first.mem_O)
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp C.first.φ.open_target v₀ hv₀
  let χ : ContDiffBump v₀ := ⟨ε / 3, 2 * ε / 3, by positivity, by linarith⟩
  have hχK : IsCompact (tsupport (χ : ℂ × ℝ → ℝ)) := χ.hasCompactSupport
  have hχt : tsupport (χ : ℂ × ℝ → ℝ) ⊆ C.first.φ.target := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change 2 * ε / 3 < ε; linarith)).trans hεt
  obtain ⟨ℓ, hℓ, H, hform, hs, hsc, hH0, hfix⟩ := exists_normal_motion χ.contDiff χ.hasCompactSupport
  let M : AmbientFamily ℝ q ρ := {
    map := C.first.liftMotion hq H hχK hχt hfix
    zero := C.first.liftMotion_zero hq H hχK hχt hfix hH0
    continuous := C.first.continuous_liftMotion hq H hχK hχt hfix hsc.continuous
    smooth := C.first.smoothOver_liftMotion hq H hχK hχt hfix hs
    smooth_family := C.first.smoothFamily_liftMotion hq H hχK hχt hfix hsc
    level := by
      rcases hlevel with hz | hi
      · exact C.first.liftMotion_level_boundary hq H hχK hχt hfix hz
          (fun t v => by rw [hform])
      · exact C.first.liftMotion_level_interior hq H hχK hχt hfix hi }
  let K := (C.first.ambientChart hq).symm '' tsupport (χ : ℂ × ℝ → ℝ)
  have hKc : IsCompact K := hχK.image_of_continuousOn
    ((C.first.ambientChart hq).continuousOn_symm.mono hχt)
  have hKO : K ⊆ C.first.O := by
    rintro _ ⟨v, hv, rfl⟩
    exact (C.first.ambientChart hq).map_target (hχt hv)
  let N : Set Y := C.first.O ∩ (fun x => C.first.φ (q x)) ⁻¹' ball v₀ χ.rIn
  have hN : IsOpen N := (C.first.continuousOn_coordinates hq.continuous).isOpen_inter_preimage
    C.first.open_O isOpen_ball
  have hzN : d z ∈ N := ⟨C.first.mem_O, by change v₀ ∈ ball v₀ χ.rIn; exact mem_ball_self χ.rIn_pos⟩
  refine ⟨{
    collision := heq
    chart := C
    level_chart := hlevel
    core := C.first.U ∩ d ⁻¹' N
    open_core := C.first.open_U.inter (hN.preimage d.continuous)
    mem_core := ⟨C.first.mem_U, hzN⟩
    core_subset := inter_subset_left
    χ := χ
    one_on_core := fun v hv => χ.one_of_mem_closedBall (ball_subset_closedBall hv.2.2)
    speed := ℓ
    speed_pos := hℓ
    family := M
    K := K
    closed_K := hKc.isClosed
    support_subset := hKO
    fixed := C.first.liftMotion_fixed hq H hχK hχt hfix
    coordinates := ?_ }⟩
  intro t x hx
  rw [C.first.liftMotion_coordinates hq H hχK hχt hfix t hx, hform]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Metric
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)} {z w : Disk}
namespace NormalPatch
variable (P : NormalPatch q ρ d z w)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.NormalPatch.toSupported, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalPatch.lean:97-103, lib 73afa41051ce.
def toSupported : SupportedSheetFamily ℝ q ρ d where
  patch := P.chart.toPatch
  family := P.family
  K := P.K
  closed_K := P.closed_K
  subset := P.support_subset
  fixed := P.fixed

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.NormalPatch.pairNeighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalPatch.lean:105-105, lib 73afa41051ce.
def pairNeighborhood : Set (Disk × Disk) := P.core ×ˢ P.chart.second.U

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.NormalPatch.open_pairNeighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalPatch.lean:107-107, lib 73afa41051ce.
lemma open_pairNeighborhood : IsOpen P.pairNeighborhood := P.open_core.prod P.chart.second.open_U

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.NormalPatch.mem_pairNeighborhood, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/NormalPatch.lean:109-109, lib 73afa41051ce.
lemma mem_pairNeighborhood : (z, w) ∈ P.pairNeighborhood := ⟨P.mem_core, P.chart.second.mem_U⟩

end NormalPatch
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
