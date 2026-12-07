import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.AmbientFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Charts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.Collisions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteFamily
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FinitePairSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSard
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.FiniteSystem
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairNeighborhood
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.PairSard
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O332.SupportedFamily

noncomputable section

variable [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.PlaneOpenImage]

section
section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Function Filter Metric
open scoped Topology ContDiff
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_generic_good, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/GenericSelection.lean:13-42, lib 73afa41051ce.
theorem exists_generic_good {requireEssential : Bool} (S : FiniteNormalSystem q ρ d) (Q : FinitePairSystem S)
    (hd : GoodImmersion q ρ d requireEssential) (hq : IsLocalHomeomorph q) (hρ : Continuous ρ) :
    ∃ a : S.Parameter, ∃ e : C(Disk, Y), (∀ z, e z = S.perturb a z) ∧ GoodImmersion q ρ e requireEssential ∧
      (∀ i, a ∈ (Q.patch i).V ∧ a ∉ (Q.patch i).sard.B) ∧
      ∀ z w, z ≠ w → e z = e w → ∃ i, (z, w) ∈ (Q.patch i).N := by
  have hloc : ∀ z : Disk, ∃ U, IsOpen U ∧ z ∈ U ∧ InjOn d U := by
    intro z
    obtain ⟨C⟩ := hd.2.2.2.nonempty_chart z
    exact ⟨C.U, C.open_U, C.mem_U, C.inj_d⟩
  obtain ⟨V, hV, hV₀, hm⟩ := SupportedSheetFamily.exists_uniform_local_ambient S.motions hloc
  let N : Set (Disk × Disk) := ⋃ i, (Q.patch i).N
  have hN : IsOpen N := isOpen_iUnion (fun i => (Q.patch i).open_N)
  obtain ⟨V₁, hV₁, hV₁₀, hc⟩ := SupportedSheetFamily.exists_collision_neighborhood S.motions hV hm
    hV₀ hN (fun z w hne heq => Q.cover (show (z, w) ∈ collisionPairs d from ⟨hne, heq⟩))
  obtain ⟨ε, hε, hg⟩ := SupportedSheetFamily.exists_good_ball S.motions hq hρ hd
  let T : Set S.Parameter := V₁ ∩ (⋂ i, (Q.patch i).V) ∩ ball 0 ε
  have hT : IsOpen T := (hV₁.inter (isOpen_iInter_of_finite fun i => (Q.patch i).open_V)).inter isOpen_ball
  have hT₀ : (0 : S.Parameter) ∈ T :=
    ⟨⟨hV₁₀, mem_iInter.mpr fun i => (Q.patch i).zero_mem⟩, mem_ball_self hε⟩
  have hDense := dense_compl_iUnion_of_dimH_lt (fun i => (Q.patch i).sard.B)
    (fun i => (Q.patch i).sard.small_B)
  obtain ⟨a, haB, haT⟩ := hDense.exists_mem_open hT ⟨0, hT₀⟩
  obtain ⟨e, he, hgood⟩ := hg a (by simpa only [mem_ball_zero_iff] using haT.2)
  refine ⟨a, e, he, hgood, ?_, ?_⟩
  · intro i
    exact ⟨mem_iInter.mp haT.1.2 i, fun hi => haB (mem_iUnion.mpr ⟨i, hi⟩)⟩
  · intro z w hne heq
    apply mem_iUnion.mp
    apply hc a haT.1.1 z w hne
    simpa only [he] using heq

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end
end

end
