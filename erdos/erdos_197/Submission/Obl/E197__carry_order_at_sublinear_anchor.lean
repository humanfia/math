import Mathlib
import ChallengeDeps
import Submission.Lib.RankedDilation
import Submission.Lib.StationaryArcKernels
import Submission.Lib.SublinearAnchors
import Submission.Obl.E197__carry_order_at_sublinear_anchor.Limits
import Submission.Obl.E197__carry_order_at_sublinear_anchor.Strip
/-! Exclude ordered rank windows on the real and angular overlap, then
separate any proposed strict rank triple by rational cuts. -/

open MeasureTheory Filter Set ProbabilityTheory
open Submission.Lib.RankedDilation Submission.Lib.PhaseFibreGeometry
open Submission.Lib.StationaryArcKernels Submission.Lib.SublinearAnchors
open Submission.Obl.E197__exists_doubled_weight_bound_on_common_residues (anchorAffine)

namespace Submission.Obl.E197__carry_order_at_sublinear_anchor

set_option backward.isDefEq.respectTransparency false
noncomputable section

private theorem chart_reflection {m : Model} {γ : Coeff} (C : KernelChart m γ)
    (h v k : angleKernel m γ) (i : ℤ) (τ x t : ℝ) :
    anchorAffine (C.lift τ + (h : Phase) + (v : Phase)) (x,C.lift t+(k : Phase)) =
      (2*x, C.lift (2*t-(τ+(i : ℝ))) + ((C.target i h k - v : angleKernel m γ) : Phase)) := by
  refine Prod.ext rfl ?_
  change (2 : ℕ) • (C.lift t+(k : Phase)) - (C.lift τ+(h : Phase)+(v : Phase)) =
    C.lift (2*t-(τ+(i : ℝ))) + ((k : Phase)+k-h+i • C.lift 1-v)
  have hi : C.lift (i : ℝ) = i • C.lift 1 := by
    rw [← map_zsmul, zsmul_eq_mul, mul_one]
  rw [two_nsmul, two_mul, map_sub, map_add, map_add, hi]
  abel

/-- Both the source and its actual reflected target are pure for a positive
interval of layers and angles. The connected error translates the kernel
coordinate of the target without changing its eligibility or represented rank. -/
theorem exclude_strip_windows {e : Bool → ℕ → ℕ} {m : Model} (he : AvoidingPartition e)
    (hm : m.Full e) {lo hi : ℝ} (hlo : 0 < lo) (hwide : 2*lo < hi)
    (W : PureStrip m lo hi) (C : KernelChart m W.character) (R : KernelRank W C)
    (h v : angleKernel m W.character) {τ ρ : ℝ} (i : ℤ)
    (hv : v ∈ connectedComponent 0)
    (ha : Attainable e m W.colour (C.lift τ+(h : Phase)+(v : Phase)) ρ)
    (hleft : 2*W.left-W.right < τ+(i : ℝ)) (hright : τ+(i : ℝ) < 2*W.right-W.left)
    (l q : Label) (hl : l.colour = W.colour) (hq : q.colour = W.colour)
    (hpos : 0 < l.realLower) (hlI : Ioo lo hi ⊆ Ioo (l.realLower : ℝ) l.realUpper)
    (hqI : Ioo lo hi ⊆ Ioo (q.realLower : ℝ) q.realUpper)
    (ho : orderedWindows ρ l q) :
    ∀ᵐ k ∂C.haar, k ∈ sites m W.character W.residues →
      C.target i h k ∈ sites m W.character W.residues →
      R.rank k ∈ Ioo (l.rankLower : ℝ) l.rankUpper →
      R.rank (C.target i h k) ∉ Ioo (q.rankLower : ℝ) q.rankUpper := by
  let : C.haar.IsAddHaarMeasure := C.isHaar
  let D (k : angleKernel m W.character) := C.target i h k - v
  have hD : QuasiMeasurePreserving D C.haar C.haar :=
    (measurePreserving_sub_right C.haar v).quasiMeasurePreserving.comp
      ((measurePreserving_add_right C.haar (i • C.turn)).quasiMeasurePreserving.comp
        ((measurePreserving_sub_right C.haar h).quasiMeasurePreserving.comp C.double_nonsingular))
  let inc (k : angleKernel m W.character) : m.group := ⟨k, k.property.1⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hv' : inc v ∈ connectedComponent (0 : m.group) := hinc.mapsTo_connectedComponent 0 hv
  have hv0 : ordinaryProjection m (v : Phase) = 0 := (mem_ordinaryKernel_of_mem_component hm.1 hv').2
  have hdouble : QuasiMeasurePreserving (fun x : ℝ ↦ 2*x) volume volume :=
    (volume : Measure ℝ).quasiMeasurePreserving_smul (by norm_num : (2 : ℝ) ≠ 0)
  let b := τ+(i : ℝ)
  have htmap : QuasiMeasurePreserving (fun t : ℝ ↦ 2*t-b) volume volume :=
    (measurePreserving_sub_right volume b).quasiMeasurePreserving.comp hdouble
  have hxhit : ∃ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo lo (hi/2) :=
    frequently_ae_mem_iff.mpr (isOpen_Ioo.measure_ne_zero _ (nonempty_Ioo.mpr (by linarith)))
  have hs := strip_window_density hm hlo W C R l hl
  have ht := hdouble.ae (strip_window_density hm hlo W C R q hq)
  have hc := ae_chart hm.1 C (incompatible_full_windows he hm.1 ha hl hq hpos ho)
  obtain ⟨x,hx,h₁,h₂,h₃⟩ := (hxhit.and_eventually (hs.and (ht.and hc))).exists
  have hx₁ : x ∈ Ioo lo hi := ⟨hx.1, by linarith [hx.1,hx.2]⟩
  have hx₂ : 2*x ∈ Ioo lo hi := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hinterval : max W.left ((W.left+b)/2) < min W.right ((W.right+b)/2) := by
    dsimp only [b]
    have hwd := W.left_lt_right
    exact max_lt (lt_min hwd (by linarith)) (lt_min (by linarith) (by linarith))
  have hthit := frequently_ae_mem_iff.mpr
    (isOpen_Ioo.measure_ne_zero (volume : Measure ℝ) (nonempty_Ioo.mpr hinterval))
  obtain ⟨t,ht',hs,ht,hc⟩ := (hthit.and_eventually
    ((h₁ hx₁).and ((htmap.ae (h₂ hx₂)).and (h₃ (hlo.trans hx.1))))).exists
  have hlower := max_lt_iff.mp ht'.1
  have hupper := lt_min_iff.mp ht'.2
  have ht₁ : t ∈ Ioo W.left W.right := ⟨hlower.1,hupper.1⟩
  have ht₂ : 2*t-b ∈ Ioo W.left W.right := ⟨by linarith [hlower.2], by linarith [hupper.2]⟩
  filter_upwards [hs ht₁, hD.ae (ht ht₂), hc, hD.ae (R.invariant v hv)]
    with k hsrc hdst hcomp hr hk hk' hbin hbin'
  have hkd : D k ∈ sites m W.character W.residues := by
    change ordinaryProjection m ((C.target i h k : Phase) - (v : Phase)) ∈ W.residues
    rw [map_sub, hv0, sub_zero]
    exact hk'
  have heq := hr hkd
  change R.rank (C.target i h k - v + v) = R.rank (D k) at heq
  rw [sub_add_cancel] at heq
  apply hcomp (hsrc hk (hlI hx₁) hbin)
  rw [chart_reflection]
  exact hdst hkd (hqI hx₂) (heq ▸ hbin')

end
end Submission.Obl.E197__carry_order_at_sublinear_anchor

open Submission.Obl.E197__carry_order_at_sublinear_anchor

theorem Submission.E197.carry_order_at_sublinear_anchor : ∀ (e : Bool → ℕ → ℕ) (m : Submission.Lib.RankedDilation.Model), Submission.Lib.RankedDilation.AvoidingPartition e → Submission.Lib.RankedDilation.Model.Full m e → ∀ lo hi : ℝ, 0 < lo → 2*lo < hi → ∀ (W : Submission.Lib.StationaryArcKernels.PureStrip m lo hi) (C : Submission.Lib.StationaryArcKernels.KernelChart m W.character) (R : Submission.Lib.StationaryArcKernels.KernelRank W C) (h v : Submission.Lib.StationaryArcKernels.angleKernel m W.character) (τ ρ : ℝ) (i : ℤ), v ∈ connectedComponent 0 → Submission.Lib.SublinearAnchors.Attainable e m W.colour (C.lift τ + (h : Submission.Lib.RankedDilation.Phase) + (v : Submission.Lib.RankedDilation.Phase)) ρ → 2*W.left-W.right < τ+(i : ℝ) → τ+(i : ℝ) < 2*W.right-W.left → ∀ᵐ k ∂C.haar, k ∈ Submission.Lib.StationaryArcKernels.sites m W.character W.residues → C.target i h k ∈ Submission.Lib.StationaryArcKernels.sites m W.character W.residues → (R.rank k < R.rank (C.target i h k) → R.rank k ≤ ρ) ∧ (R.rank (C.target i h k) < R.rank k → ρ ≤ R.rank k) := by
  intro e m he hm lo hi hlo hwide W C R h v τ ρ i hv ha hleft hright
  obtain ⟨L,hL,hLlo⟩ := exists_rat_btwn hlo
  obtain ⟨U,hU⟩ := exists_rat_gt hi
  let window (b : ℚ × ℚ) : Label := ⟨W.colour,L,U,b.1,b.2⟩
  have band : Ioo lo hi ⊆ Ioo (L : ℝ) U := fun x hx ↦ ⟨hLlo.trans hx.1,hx.2.trans hU⟩
  have exclude (b d : ℚ × ℚ) : ∀ᵐ k ∂C.haar, orderedWindows ρ (window b) (window d) →
      k ∈ sites m W.character W.residues → C.target i h k ∈ sites m W.character W.residues →
      R.rank k ∈ Ioo (b.1 : ℝ) b.2 → R.rank (C.target i h k) ∉ Ioo (d.1 : ℝ) d.2 := by
    by_cases ho : orderedWindows ρ (window b) (window d)
    · exact (exclude_strip_windows he hm hlo hwide W C R h v i hv ha hleft hright
        (window b) (window d) rfl rfl (by exact_mod_cast hL) band band ho).mono fun k hk _ ↦ hk
    · exact .of_forall fun _ hh ↦ (ho hh).elim
  filter_upwards [ae_all_iff.mpr (fun b ↦ ae_all_iff.mpr (exclude b))] with k H hk hk'
  constructor
  · intro hlt
    by_contra! below
    obtain ⟨a,ha,hak⟩ := exists_rat_btwn below
    obtain ⟨b,hb,hbt⟩ := exists_rat_btwn hlt
    obtain ⟨d,hd⟩ := exists_rat_gt (R.rank (C.target i h k))
    exact H (a,b) (b,d) (Or.inl ⟨ha,le_rfl⟩) hk hk' ⟨hak,hb⟩ ⟨hbt,hd⟩
  · intro hlt
    by_contra! above
    obtain ⟨a,ha⟩ := exists_rat_lt (R.rank (C.target i h k))
    obtain ⟨b,hb,hbk⟩ := exists_rat_btwn hlt
    obtain ⟨d,hd,hdρ⟩ := exists_rat_btwn above
    exact H (b,d) (a,b) (Or.inr ⟨hdρ,le_rfl⟩) hk hk' ⟨hbk,hd⟩ ⟨ha,hb⟩
