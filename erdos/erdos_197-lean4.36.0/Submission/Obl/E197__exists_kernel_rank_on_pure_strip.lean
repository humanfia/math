import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.StationaryArcKernels
import Submission.Obl.E197__exists_supported_rank_graph_with_independent_rule
import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.ChartTests
import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.Rectangle
import Submission.Obl.E197__exists_kernel_rank_on_pure_strip.Component

open MeasureTheory Filter Set
open Submission.Lib.RankedDilation Submission.Lib.StationaryArcKernels
open Submission.Lib.PhaseFibreGeometry
open Submission.Obl.E197__exists_kernel_rank_on_pure_strip

theorem Submission.E197.exists_kernel_rank_on_pure_strip : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∀ lo hi : ℝ, 0 < lo → lo < hi → ∀ (W : Submission.Lib.StationaryArcKernels.PureStrip m lo hi) (C : Submission.Lib.StationaryArcKernels.KernelChart m W.character), ∃ R : Submission.Lib.StationaryArcKernels.KernelRank W C, ∀ᵐ k ∂C.haar, k ∈ Submission.Lib.StationaryArcKernels.sites m W.character W.residues → 0 < R.rank k := by
  intro e m he hm lo hi hlo hlt W C
  let K := angleKernel m W.character
  let : CompactSpace K := isCompact_iff_compactSpace.mp (closed_angleKernel hm.1 W.character).isCompact
  let : SecondCountableTopology Torus := EMetric.secondCountable_of_sigmaCompact _
  let : SecondCountableTopology Phase := inferInstanceAs (SecondCountableTopology (ℕ → Torus))
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology _
  let : IsProbabilityMeasure C.haar := ⟨C.mass⟩
  let : C.haar.IsAddHaarMeasure := C.isHaar
  let : IsFiniteMeasure (layerRanks m.law W.colour) :=
    ((m.law : Measure Entry).restrict _).isFiniteMeasure_map _
  obtain ⟨L,hL,hg,hiL⟩ := Submission.E197.exists_supported_rank_graph_with_independent_rule e m he hm W.colour
  have H := chart_rankTests (C := C) hm hlo hL hg hiL
  have ho : IsOpen (stripBox W) := isOpen_Ioo.prod isOpen_Ioo
  have hn : (stripBox W).Nonempty := (nonempty_Ioo.mpr hlt).prod (nonempty_Ioo.mpr W.left_lt_right)
  have hc : Convex ℝ (stripBox W) := (convex_Ioo ..).prod (convex_Ioo ..)
  obtain ⟨R,hR,hrep⟩ := exists_kernel_slice (U := stripBox W)
    (A := sites m W.character W.residues) H ho hn hc
  have Hk := kernel_slice_tests H ho hn (measurable_sites W) hR hrep
  refine ⟨{ rank := R, measurable_rank := hR, represents := ?_, atomless := ?_,
            invariant := kernel_component_invariance hm.1 C W.residues Hk, progressions := ?_ }, ?_⟩
  · have h : ∀ᵐ q ∂chartMeasure C, q ∈ stripSites W →
        (layerRanks m.law W.colour).condKernel (chartSite C q) = Measure.dirac (R q.2) := by
      filter_upwards [chart_dirac (C := C) hm hlo hL hg, hrep] with q hq he hs
      exact (hq hs).trans (congrArg Measure.dirac (he hs))
    have hxt := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod h)
    filter_upwards [ae_restrict_of_ae hxt, ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx hxI
    filter_upwards [ae_restrict_of_ae hx, ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht htI
    filter_upwards [ht] with k hk hS
    have he := hk ⟨⟨hxI,htI⟩, hS⟩
    change ∀ᵐ r ∂(layerRanks m.law W.colour).condKernel (chartSite C ((x,t),k)), r = R k
    rw [he]
    simp
  · intro r
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [Hk.diffuse r] with k hk hs
    exact hk hs.1 hs.2
  · filter_upwards [Hk.independent] with p hp ha hb hd
    simpa only [uIoo_eq_union, mem_union, mem_Ioo] using hp ha hb hd
  · apply ae_from_box ho hn
    filter_upwards [chart_rank_pos (C := C) hm hlo hL hg, hrep] with q hq he hs
    exact he hs ▸ hq hs
