import Submission.Lib.SublinearAnchors
import Submission.Lib.StationaryArcKernels
import Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues.Orbit

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open Set Filter MeasureTheory
open scoped Topology
open Submission.Lib.RankedDilation Submission.Lib.SublinearAnchors
open Submission.Lib.StationaryArcKernels
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues

/-- Fixed entries have limiting rank zero. Closure gives the same joint cluster
point at every shift in the closed orbit, with no choice of an anchor rank. -/
theorem attainable_zero_on_shiftOrbit {m : Model} {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    (hm : m.Realizes e) (c : Bool) {h : Phase} (hh : h ∈ shiftOrbit m) :
    Attainable e m c h 0 := by
  have hcover (v : ℕ) (hv : 0 < v) : ∃ c, v ∈ range (e c) := by
    have hmem : v ∈ range (e false) ∪ range (e true) := he.1.2.2.symm ▸ hv
    exact hmem.elim (fun hf ↦ ⟨false,hf⟩) (fun ht ↦ ⟨true,ht⟩)
  have hc := closure_range_nsmul_enumeration_tail_eq_of_not_hasMonotoneThreeTermAP
    m.shift hcover c (he.2 (!c)) 0
  have hmem : h ∈ closure (range (fun i ↦ e c i • m.shift)) := by
    simpa only [Nat.add_zero] using (hc.symm ▸ hh : h ∈ closure (range _))
  intro J
  let B : Set ((ℝ × Phase) × ℝ) := {z | ∃ j ≥ J, ∃ i : ℕ,
    z = (((e c i : ℝ) / m.scale j, e c i • m.frequency j), rankAt (e c) (m.scale j) i)}
  let embed (p : Phase) : (ℝ × Phase) × ℝ := ((0,p),0)
  have hcont : Continuous embed := (continuous_const.prodMk continuous_id).prodMk continuous_const
  apply (closure_minimal (t := embed ⁻¹' closure B) ?_ (isClosed_closure.preimage hcont)) hmem
  rintro _ ⟨i,rfl⟩
  have hnum := tendsto_const_nhds.div_atTop (a := (e c i : ℝ)) hm.2.1
  have hphase := (show Continuous (fun p : Phase ↦ e c i • p) by fun_prop).continuousAt.tendsto.comp
    hm.2.2.2.2.2.2.2.1
  have hr : Tendsto (fun j ↦ rankAt (e c) (m.scale j) i) atTop (𝓝 0) := by
    apply squeeze_zero (fun j ↦ div_nonneg (Finset.sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le))
        (hm.1 j).le) (fun j ↦ ?_) (tendsto_const_nhds.div_atTop (a := (i : ℝ)) hm.2.1)
    apply div_le_div_of_nonneg_right _ (hm.1 j).le
    calc
      _ ≤ ∑ _ ∈ Finset.range i, (1 : ℝ) := Finset.sum_le_sum (fun n _ ↦
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (hm.1 j).le))
      _ = i := by simp
  apply mem_closure_of_tendsto ((hnum.prodMk_nhds hphase).prodMk_nhds hr)
  exact (eventually_ge_atTop J).mono (fun j hj ↦ ⟨j,hj,i,rfl⟩)

end Submission.Obl.E197__stationary_half_arcs_null_on_band
