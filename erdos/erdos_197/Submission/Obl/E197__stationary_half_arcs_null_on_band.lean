import Mathlib
import ChallengeDeps
import Submission.Lib.LayerHalfArcs
import Submission.Lib.RankedDilation
import Submission.Obl.E197__stationary_half_arcs_null_on_band.ChartExistence
import Submission.Obl.E197__stationary_half_arcs_null_on_band.FixedAnchors
import Submission.Obl.E197__stationary_half_arcs_null_on_band.KernelProjection
import Submission.Obl.E197__exists_kernel_rank_on_pure_strip
import Submission.Obl.E197__carry_order_at_sublinear_anchor
import Submission.Obl.E197__exists_sublinear_anchor_in_kernel_coset
import Submission.Obl.E197__uniform_density_for_slices_and_anchors

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open MeasureTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs
open Submission.Lib.PhaseFibreGeometry Submission.Lib.StationaryArcKernels
open Submission.Lib.SublinearAnchors
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

private theorem no_prepared_strip {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (hm : m.Full e) {lo hi : ℝ} (hlo : 0 < lo) (hwide : 2*lo < hi)
    (W : PureStrip m lo hi) (hp : Prepared m W.character)
    (hleft : 2*W.left-W.right ≤ 0) (hright : 1 < 2*W.right-W.left) : False := by
  obtain ⟨C,hlift,-⟩ := exists_stationary_kernel_chart hm.1 W.nontrivial
  obtain ⟨R,hpos⟩ := E197.exists_kernel_rank_on_pure_strip e m he hm lo hi hlo (by linarith) W C
  let S := sites m W.character W.residues
  have fixed (h : angleKernel m W.character) (τ : ℝ) (i : ℤ)
      (hh : C.lift τ+(h : Phase) ∈ shiftOrbit m)
      (hl : 2*W.left-W.right < τ+i) (hr : τ+i < 2*W.right-W.left) :
      ∀ᵐ k ∂C.haar, k ∈ S → k+k-h ∈ S → R.rank (C.target i h k) ≤ R.rank k := by
    have hanchor : Attainable e m W.colour
        (C.lift τ+(h : Phase)+((0 : angleKernel m W.character) : Phase)) 0 := by
      simpa using attainable_zero_on_shiftOrbit he hm.1 W.colour hh
    have ht := E197.carry_order_at_sublinear_anchor e m he hm lo hi hlo hwide W C R h 0 τ 0 i
      mem_connectedComponent hanchor hl hr
    filter_upwards [ht,hpos] with k hk hpositive hks hts
    exact le_of_not_gt (fun hinc ↦ (hpositive hks).not_ge
      ((hk hks ((target_mem_sites C _ _ _ _).mpr hts)).1 hinc))
  have weak (h : angleKernel m W.character) (hh : (h : Phase) ∈ shiftOrbit m) :=
    fixed h 0 1 (by simpa using hh) (by push_cast; linarith) (by simpa using hright)
  obtain ⟨h,hh,hstrict,hinc⟩ := opposing_carries_on_strip hm.1 W hp C R weak
  have excludes (τ : ℝ) (hfixed : C.lift τ+(h : Phase) ∈ shiftOrbit m)
      (hl : 2*W.left-W.right < τ) (hr : τ < 2*W.right-W.left) : False := by
    apply hinc
    filter_upwards [fixed h τ 0 hfixed (by simpa using hl) (by simpa using hr)]
      with k hk ⟨hk₁,hk₂,hk₃⟩
    exact hk₃.not_ge (hk hk₁ hk₂)
  by_cases hinterior : 2*W.left-W.right < 0
  · exact excludes 0 (by simpa using hh) hinterior (by linarith)
  rcases hp with hirr | ⟨hshift,hsign⟩
  · apply excludes 1 _ (by linarith) hright
    exact (shiftGroup m).add_mem (hlift hirr 1) hh
  · obtain ⟨d,hd,hprop,-⟩ := E197.uniform_density_for_slices_and_anchors e he 1 3
      (by norm_num) (by norm_num)
    obtain ⟨τ,ρ,v,hτ,hv,hanchor⟩ := E197.exists_sublinear_anchor_in_kernel_coset e m he hm
      ⟨d,hd,hprop⟩ W.character C hshift hsign W.colour h hh (2*W.right-W.left-1) (by linarith)
    have test (i : ℤ) (hl : 2*W.left-W.right < τ+i) (hr : τ+i < 2*W.right-W.left) :=
      E197.carry_order_at_sublinear_anchor e m he hm lo hi hlo hwide W C R h v τ ρ i hv hanchor hl hr
    have htest₀ := test 0 (by push_cast; linarith [hτ.1]) (by push_cast; linarith [hτ.2])
    have htest₁ := test 1 (by push_cast; linarith [hτ.1]) (by push_cast; linarith [hτ.2])
    apply hinc
    filter_upwards [htest₀,htest₁,hstrict,measure_eq_zero_iff_ae_notMem.mp (R.atomless ρ)]
      with k h₀ h₁ hdec hdiff ⟨hks,hts,hup⟩
    have hle := (h₀ hks ((target_mem_sites C _ _ _ _).mpr hts)).1 hup
    have hge := (h₁ hks ((target_mem_sites C _ _ _ _).mpr hts)).2 (hdec hks hts)
    exact hdiff ⟨hks,le_antisymm hle hge⟩

end Submission.Obl.E197__stationary_half_arcs_null_on_band

theorem Submission.E197.stationary_half_arcs_null_on_band : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∀ lo hi : ℝ, 0 < lo → 2 * lo < hi → ∀ᵐ s ∂Submission.Lib.RankedDilation.Model.ordinaryHaar m, ∀ (γ : ℕ →₀ ℤ) (θ : AddCircle (1 : ℝ)), Submission.Lib.LayerHalfArcs.NontrivialOnConnected m γ → ¬ (∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo lo hi), Submission.Lib.LayerHalfArcs.ArcAt m s x γ θ) := by
  intro e m he hm lo hi hlo hwide
  apply Submission.Obl.E197__stationary_half_arcs_null_on_band.ae_no_arc_of_no_pure_strip hm lo hi
  exact Submission.Obl.E197__stationary_half_arcs_null_on_band.no_prepared_strip he hm hlo hwide
