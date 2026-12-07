-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/NativeDisk.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.BoundaryCharts
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.BoundaryTopology
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.InteriorDiskChart
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.InwardDisplacement
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.LocalizedPairFlow
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.RegularMaximum
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeSurface
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.Region
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.RelativeRounding
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.TransverseChart

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Metric Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.exists_native_neat_disk, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/NativeDisk.lean:15-162, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Metric Topology Manifold | open scoped ContDiff
/-- Relative smoothing and displacement in a smooth three-manifold. The
parametrization remains merely continuous; the image has smooth neat charts. -/
theorem exists_native_neat_disk
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M : Type} [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M]
    [T2Space M] [SigmaCompactSpace M] (hdim : Module.finrank ℝ F = 3)
    {a b : M → ℝ}
    (ha : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ a)
    (hb : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ b)
    (hrega : ∀ x, a x = 0 → mvfderiv (𝓘(ℝ, F)) a x ≠ 0)
    (hregb : ∀ x, b x = 0 → mvfderiv (𝓘(ℝ, F)) b x ≠ 0)
    (hcharts : ∀ x, a x = 0 → b x = 0 →
      ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, (ℝ × ℝ) × ℝ)) M ((ℝ × ℝ) × ℝ) ∞,
        x ∈ e.source ∧ ∀ y ∈ e.source, (e y).1 = (a y, b y))
    (hV : IsCompact {x | max (a x) (b x) ≤ 0})
    (g : C(Disk, M)) (hg : Function.Injective g)
    (hB : ∀ z, max (a (g z)) (b (g z)) = 0)
    (hK : ∀ z : Disk, ‖(z : ℂ)‖ = 1 → a (g z) = 0 ∧ b (g z) = 0) :
    ∃ d : C(Disk, M), Function.Injective d ∧
      (∀ z : Disk, ‖(z : ℂ)‖ = 1 → d z = g z) ∧
      (∀ z : Disk, b (d z) = 0 ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ z : Disk, ∃ e : PartialDiffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, ℂ × ℝ)) M (ℂ × ℝ) ∞,
        d z ∈ e.source ∧
        (‖(z : ℂ)‖ < 1 → ∀ x ∈ e.source, x ∈ range d ↔ (e x).2 = 0) ∧
        (‖(z : ℂ)‖ = 1 → ∀ x ∈ e.source,
          (x ∈ range d ↔ (e x).2 = 0 ∧ (e x).1.re ≤ 0) ∧
          (b x = 0 ↔ (e x).1.re = 0)) := by
  letI : CompleteSpace F := FiniteDimensional.complete ℝ F
  letI := (native_corner_chartedSpace hcharts).some
  obtain ⟨s, U, hs, hU, hKU, hCU, hside⟩ :=
    exists_one_sided_edge_neighborhood ha.continuous hb.continuous g hg hB hK
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  let K : Set M := diskEdge g
  have hKc : IsCompact K := isCompact_diskEdge g
  have hKC : K ⊆ {x | a x = 0 ∧ b x = 0} := by
    rintro x ⟨z, hz, rfl⟩
    exact hK z hz
  have hCc : IsCompact {x : M | a x = 0 ∧ b x = 0} := hV.of_isClosed_subset
    ((isClosed_eq ha.continuous continuous_const).inter (isClosed_eq hb.continuous continuous_const))
    (by intro x hx; simp only [mem_setOf_eq, hx.1, hx.2, max_self, le_refl])
  obtain ⟨flows⟩ := exists_relativePairFlows ha hb hCc hcharts hKc hKC hU hKU
  have hsgn (x : M) (hx : x ∈ range g) (hxU : x ∈ U) : 0 ≤ s * (a x - b x) := by
    obtain ⟨z, rfl⟩ := hx
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.property) with hz | hz
    · exact (hside z hxU hz).le
    · rw [(hK z hz).1, (hK z hz).2, sub_self, mul_zero]
  obtain ⟨δ, hδ, H, hHB, hnear, D, hfix, hnonpos, O, hO, hKO, hformula⟩ :=
    exists_relative_flow_rounding ha hb flows.G flows.J flows.smoothJ
      flows.derivGa flows.derivGb flows.derivJa flows.derivJb flows.bound hV
      flows.openW flows.cornerW flows.oneW (by rintro _ ⟨z, rfl⟩; exact hB z)
      (fun x hx => hKC hx) hU flows.compactN flows.subsetU flows.openZ flows.subsetZ
      flows.fixed flows.pos flows.agree s hsgn
  let R : Set M := {x | roundedMax δ (a x) (b x) = 0}
  have hR : NativeSurface (F := F) R := nativeSurface_regular_level hdim
    (contMDiff_roundedMax hδ ha hb)
    (regular_roundedMax_level hδ ha hb (fun x hx _ => hrega x hx)
      (fun x hx _ => hregb x hx) (fun x hx hgap => flows.chartsW x (hnear x hx hgap)))
  let S : Set M := D '' R
  have hS : NativeSurface (F := F) S := hR.image D
  let j : C(Disk, M) := ⟨fun z => D (H (g z)), D.continuous.comp (H.continuous.comp g.continuous)⟩
  have hj : Function.Injective j := D.injective.comp (H.injective.comp hg)
  have hjfix (z : Disk) (hz : ‖(z : ℂ)‖ = 1) : j z = g z := hfix (g z) ⟨z, hz, rfl⟩
  have hjS : range j ⊆ S := by
    rintro x ⟨z, rfl⟩
    refine ⟨H (g z), ?_, rfl⟩
    change H (g z) ∈ {x | roundedMax δ (a x) (b x) = 0}
    rw [← hHB]
    exact ⟨g z, hB z, rfl⟩
  have hSmem (x : M) : x ∈ S ↔ roundedMax δ (a (D.symm x)) (b (D.symm x)) = 0 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [D.symm_apply_apply] using (show roundedMax δ (a y) (b y) = 0 from hy)
    · intro hx
      exact ⟨D.symm x, hx, D.apply_symm_apply x⟩
  have hSlocal (x : M) (hx : x ∈ O) :
      x ∈ S ↔ (a x + b x - (1 - s) * (a x - b x)) / 2 = 0 := by
    rw [hSmem, hformula x hx]
  have hlocalK (x : M) (hxO : x ∈ O) (hxU : x ∈ U) (hxS : x ∈ S) :
      b x = 0 ↔ x ∈ K := by
    constructor
    · intro hb0
      have he := (hSlocal x hxO).mp hxS
      have ha0 : a x = 0 := by
        rcases hs with rfl | rfl <;> rw [hb0] at he <;> linarith
      exact (hCU x hxU).mp ⟨ha0, hb0⟩
    · intro hxK
      exact (hKC hxK).2
  obtain ⟨A, hAlevel, W, hW, hKW, hAid⟩ := exists_relative_inward_displacement hb hregb
    (isCompact_range j.continuous) hKc
    (by rintro _ ⟨z, rfl⟩; exact hnonpos (g z) (mem_range_self z))
    (fun x hx => (hKC hx).2) (hO.inter hU) (subset_inter hKO hKU)
    (fun x hx hxOU hx0 => (hlocalK x hxOU.1 hxOU.2 (hjS hx)).mp hx0)
  let d : C(Disk, M) := ⟨fun z => A (j z), A.continuous.comp j.continuous⟩
  have hd : Function.Injective d := A.injective.comp hj
  have hdfix (z : Disk) (hz : ‖(z : ℂ)‖ = 1) : d z = g z := by
    change A (j z) = g z
    rw [hjfix z hz, hAid (g z) (hKW ⟨z, hz, rfl⟩)]
  have hKj (z : Disk) : j z ∈ K ↔ ‖(z : ℂ)‖ = 1 := by
    constructor
    · rintro ⟨w, hw, hwz⟩
      have he : j w = j z := (hjfix w hw).trans hwz
      exact (hj he) ▸ hw
    · intro hz
      rw [hjfix z hz]
      exact ⟨z, hz, rfl⟩
  have hKd : diskEdge d = K := by
    ext x
    constructor <;> rintro ⟨z, hz, rfl⟩
    · exact ⟨z, hz, (hdfix z hz).symm⟩
    · exact ⟨z, hz, hdfix z hz⟩
  let T : Set M := A '' S
  have hT : NativeSurface (F := F) T := hS.image A
  have hdT : range d ⊆ T := by
    rintro x ⟨z, rfl⟩
    exact ⟨j z, hjS (mem_range_self z), rfl⟩
  have hTS (x : M) (hxW : x ∈ W) : x ∈ T ↔ x ∈ S := by
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = x := A.injective (hyx.trans (hAid x hxW).symm)
      exact this ▸ hy
    · intro hxS
      exact ⟨x, hxS, hAid x hxW⟩
  refine ⟨d, hd, hdfix, fun z => (hAlevel (j z) (mem_range_self z)).trans (hKj z), ?_⟩
  intro z
  by_cases hz : ‖(z : ℂ)‖ = 1
  · obtain ⟨e₀, hze₀, he₀⟩ := hcharts (g z) (hK z hz).1 (hK z hz).2
    obtain ⟨e, hze, he⟩ := exists_relative_plane_chart s hs0 e₀ hze₀ he₀
    let V := (O ∩ U) ∩ W
    have hV : IsOpen V := (hO.inter hU).inter hW
    let c := restrictSmoothChart e V hV
    have hzc : d z ∈ c.source := by
      rw [hdfix z hz]
      exact ⟨hze, ⟨⟨hKO ⟨z, hz, rfl⟩, hKU ⟨z, hz, rfl⟩⟩, hKW ⟨z, hz, rfl⟩⟩⟩
    have hcT (x : M) (hx : x ∈ c.source) : x ∈ T ↔ (c x).2 = 0 := by
      rw [hTS x hx.2.2, hSlocal x hx.2.1.1]
      change _ ↔ (e x).2 = 0
      rw [(he x hx.1).2]
    have hcB (x : M) (hx : x ∈ c.source) : b x = 0 ↔ (c x).1.re = 0 := by
      change _ ↔ (e x).1.re = 0
      rw [(he x hx.1).1]
    have hcK (x : M) (hx : x ∈ c.source) (hxT : x ∈ T) : b x = 0 ↔ x ∈ diskEdge d := by
      rw [hKd]
      exact hlocalK x hx.2.1.1 hx.2.1.2 ((hTS x hx.2.2).mp hxT)
    obtain ⟨c', hzc', hc'⟩ := native_boundary_disk_chart hT d hd hdT z hz c hzc hcT hcB hcK
    exact ⟨c', hzc', fun hlt => False.elim (hlt.ne hz), fun _ => hc'⟩
  · have hzlt := lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.property) hz
    obtain ⟨c, hzc, hc⟩ := native_interior_disk_chart hT d hd hdT z hzlt
    exact ⟨c, hzc, fun _ => hc, fun he => False.elim (hz he)⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
