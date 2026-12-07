import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSard
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairSubmersion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.ParametricSard
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SubmersionStability

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter Module
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.PairSard, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSard.lean:14-26, lib 73afa41051ce.
structure PairSard (S : FiniteNormalSystem q ρ d) (z w : Disk) where
  motion : PairMotion S z w
  W : Set (S.Parameter × E)
  open_W : IsOpen W
  mem_W : (0, q (d z)) ∈ W
  subset_W : W ⊆ motion.W
  B : Set S.Parameter
  small_B : B = ∅ ∨ dimH B < finrank ℝ S.Parameter
  level_kind : ‖(z : ℂ)‖ = 1 ∨ ∀ p ∈ W, ρ p.2 ≠ 0
  regular_plane : ∀ a ∉ B, ∀ x, (a, x) ∈ W → motion.plane (a, x) = 0 →
    Surjective (fderiv ℝ (fun y => motion.plane (a, y)) x)
  regular_boundary : ∀ a ∉ B, ∀ x, (a, x) ∈ W → motion.boundary (a, x) = 0 →
    Surjective (fderiv ℝ (fun y => motion.boundary (a, y)) x)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_pairSard, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/PairSard.lean:28-69, lib 73afa41051ce.
theorem exists_pairSard (S : FiniteNormalSystem q ρ d) (hq : IsLocalHomeomorph q)
    (hρ : ContDiff ℝ ∞ ρ) (hreg : ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (hzero : ∀ v : Disk, ρ (q (d v)) = 0 ↔ ‖(v : ℂ)‖ = 1)
    {z w : Disk} (hne : z ≠ w) (heq : d z = d w) : Nonempty (PairSard S z w) := by
  obtain ⟨P⟩ := exists_pairMotion S hq hρ.continuous hzero hne heq
  obtain ⟨U₂, hU₂, hx₂, h₂W, hf₂, hsub₂⟩ :=
    exists_submersion_neighborhood P.open_W P.contDiffOn_plane (P.mem_W heq) (P.plane_submersion heq)
  obtain ⟨B₂, hB₂, hreg₂⟩ := exists_parametric_exceptional_set hU₂ hf₂ (fun x hx _ => hsub₂ x hx)
  by_cases hz : ‖(z : ℂ)‖ = 1
  · have hw : ‖(w : ℂ)‖ = 1 := (hzero w).mp (heq ▸ (hzero z).mpr hz)
    have hρ₀ := (hzero w).mpr hw
    obtain ⟨U₃, hU₃, hx₃, h₃W, hf₃, hsub₃⟩ :=
      exists_submersion_neighborhood P.open_W (P.contDiffOn_boundary hρ) (P.mem_W heq)
        (P.boundary_submersion heq hw hρ (hreg _ hρ₀) hρ₀)
    obtain ⟨B₃, hB₃, hreg₃⟩ := exists_parametric_exceptional_set hU₃ hf₃ (fun x hx _ => hsub₃ x hx)
    exact ⟨{
      motion := P
      W := U₂ ∩ U₃
      open_W := hU₂.inter hU₃
      mem_W := ⟨hx₂, hx₃⟩
      subset_W := inter_subset_left.trans h₂W
      B := B₂ ∪ B₃
      small_B := small_exceptional_union hB₂ hB₃
      level_kind := Or.inl hz
      regular_plane := fun a ha x hx h0 => hreg₂ (fun h => ha (Or.inl h)) x hx.1 h0
      regular_boundary := fun a ha x hx h0 => hreg₃ (fun h => ha (Or.inr h)) x hx.2 h0 }⟩
  · let T : Set (S.Parameter × E) := {p | ρ p.2 ≠ 0}
    have hT : IsOpen T := (isClosed_eq (hρ.continuous.comp continuous_snd) continuous_const).isOpen_compl
    have hxT : ((0 : S.Parameter), q (d z)) ∈ T := fun h => hz ((hzero z).mp h)
    refine ⟨{
      motion := P
      W := U₂ ∩ T
      open_W := hU₂.inter hT
      mem_W := ⟨hx₂, hxT⟩
      subset_W := inter_subset_left.trans h₂W
      B := B₂
      small_B := hB₂
      level_kind := Or.inr (fun _ hp => hp.2)
      regular_plane := fun a ha x hx h0 => hreg₂ ha x hx.1 h0
      regular_boundary := ?_ }⟩
    intro a _ x hx h0
    exact False.elim (hx.2 (congrArg (fun v : (ℝ × ℝ) × ℝ => v.1.1) h0))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
