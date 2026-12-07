import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.MovingSheet
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.NormalMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.NormalPatch
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Recenter

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairMotion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairMotion.lean:13-21, lib 73afa41051ce.
structure PairMotion (S : FiniteNormalSystem q ρ d) (z w : Disk) where
  first : MovingSheet S z
  second : MovingSheet S w
  disjoint : Disjoint first.C.U second.C.U
  direction : S.Parameter
  speed : ℝ
  speed_pos : 0 < speed
  first_parameter : fderiv ℝ first.normal (0, q (d z)) (direction, 0) = -speed
  second_parameter : fderiv ℝ second.normal (0, q (d w)) (direction, 0) = 0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_pairMotion, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairMotion.lean:23-73, lib 73afa41051ce.
theorem exists_pairMotion (S : FiniteNormalSystem q ρ d) (hq : IsLocalHomeomorph q)
    (hρ : Continuous ρ) (hzero : ∀ v : Disk, ρ (q (d v)) = 0 ↔ ‖(v : ℂ)‖ = 1)
    {z w : Disk} (hne : z ≠ w) (heq : d z = d w) : Nonempty (PairMotion S z w) := by
  classical
  obtain ⟨i, hi⟩ := mem_iUnion.mp (S.cover (show (z, w) ∈ collisionPairs d from ⟨hne, heq⟩))
  let P := S.patch i
  have hz : z ∈ P.core := hi.1
  have hw : w ∈ P.chart.second.U := hi.2
  have hsecond : ‖(S.second i : ℂ)‖ = 1 ∨ ∀ y ∈ P.chart.second.O, ρ (q y) ≠ 0 := by
    rcases P.level_chart with hb | hn
    · left
      apply (hzero _).mp
      rw [← P.collision]
      exact (hzero _).mpr hb
    · right
      intro y hy
      exact hn y (P.chart.same_open.symm ▸ hy)
  obtain ⟨C₁, hC₁U, _, hC₁φ⟩ := P.chart.first.exists_recenter hq hzero P.level_chart (P.core_subset hz)
  obtain ⟨C₂, hC₂U, _, hC₂φ⟩ := P.chart.second.exists_recenter hq hzero hsecond hw
  obtain ⟨M₁, hM₁φ, hM₁U⟩ := exists_movingSheet S C₁ hq hρ hzero
  obtain ⟨M₂, hM₂φ, hM₂U⟩ := exists_movingSheet S C₂ hq hρ hzero
  let v : S.Parameter := Pi.single i 1
  have hv (t : ℝ) : t • v = Pi.single i t := by
    ext j
    by_cases h : j = i <;> simp [v, Pi.single_apply, h]
  have hfirst (t : ℝ) :
      (M₁.C.φ (q (S.perturb (t • v) z))).2 =
        (P.chart.first.φ (q (d z))).2 + boundedAmplitude P.speed t := by
    rw [hM₁φ, hC₁φ, hv, S.perturb_axis, if_pos (P.core_subset hz),
      P.coordinates t (d z) (P.chart.first.mapsTo (P.core_subset hz)), P.one_on_core z hz]
    simp
  have hfirstD : HasDerivAt (fun t : ℝ => (M₁.C.φ (q (S.perturb (t • v) z))).2) P.speed 0 := by
    have h := (hasDerivAt_boundedAmplitude P.speed).const_add (P.chart.first.φ (q (d z))).2
    simpa only [← hfirst] using h
  have hwfirst : w ∉ P.chart.first.U := fun h => Set.disjoint_left.mp P.chart.disjoint h hw
  have hsecondD : HasDerivAt (fun t : ℝ => (M₂.C.φ (q (S.perturb (t • v) w))).2) 0 0 := by
    have h : (fun t : ℝ => (M₂.C.φ (q (S.perturb (t • v) w))).2) =
        fun _ => (M₂.C.φ (q (d w))).2 := by
      funext t
      rw [hv, S.perturb_axis, if_neg hwfirst]
    rw [h]
    exact hasDerivAt_const _ _
  exact ⟨{
    first := M₁
    second := M₂
    disjoint := P.chart.disjoint.mono (hM₁U.trans hC₁U) (hM₂U.trans hC₂U)
    direction := v
    speed := P.speed
    speed_pos := P.speed_pos
    first_parameter := M₁.normal_parameter hq.continuous v hfirstD
    second_parameter := by simpa using M₂.normal_parameter hq.continuous v hsecondD }⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
