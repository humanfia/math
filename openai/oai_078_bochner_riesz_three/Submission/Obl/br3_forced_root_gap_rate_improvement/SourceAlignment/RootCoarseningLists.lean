-- Adapted from this LOT tree, obligation o139, session x0595, commit 2109f78b175cba8dbe72a005a597dddcfcae3c94
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/RootCoarseningLists.lean
-- Earlier attributions are retained. Native o110 PacketSystem is unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.RootGridCoarsening
import Submission.Lib.BR3PacketCut.IntersectionEntropy
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

/-- The four integer coordinates of a rounded root-normal cap. -/
def rootNormalIndex (q : RootNormalLabel) : Fin 4 → ℤ :=
  ![q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2]

theorem rootNormalIndex_frame_injective : Function.Injective
    (fun q : RootNormalLabel => (q.1, rootNormalIndex q)) := by
  intro q q' hq
  have h0 := congrFun (congrArg Prod.snd hq) 0
  have h1 := congrFun (congrArg Prod.snd hq) 1
  have h2 := congrFun (congrArg Prod.snd hq) 2
  have h3 := congrFun (congrArg Prod.snd hq) 3
  have hf : q.1 = q'.1 := congrArg (fun x : (E2 →ₗᵢ[ℝ] E2) × (Fin 4 → ℤ) => x.1) hq
  exact Prod.ext hf
    (Prod.ext (Prod.ext h0 h1) (Prod.ext h2 h3))

/-- Rounding two normal coordinates within a fixed number of meshes
changes their integer labels by only a fixed number. -/
theorem roundIdx_difference_le {w C x y : ℝ} (hw : 0 < w) (hC : 0 ≤ C)
    (hxy : |x - y| ≤ C * w) :
    |(Tags.roundIdx w x : ℝ) - Tags.roundIdx w y| ≤ C + 2 := by
  have hx := Tags.abs_sub_roundIdx_le hw x
  have hy := Tags.abs_sub_roundIdx_le hw y
  have hid : 2 * w * ((Tags.roundIdx w x : ℝ) - Tags.roundIdx w y) =
      -(x - 2 * w * Tags.roundIdx w x) + (x - y) +
        (y - 2 * w * Tags.roundIdx w y) := by ring
  have htri := abs_add_le (-(x - 2 * w * Tags.roundIdx w x) + (x - y))
    (y - 2 * w * Tags.roundIdx w y)
  have htri' := abs_add_le (-(x - 2 * w * Tags.roundIdx w x)) (x - y)
  rw [← hid, abs_mul, abs_of_pos (by positivity : 0 < 2 * w)] at htri
  rw [abs_neg] at htri'
  nlinarith [abs_nonneg ((Tags.roundIdx w x : ℝ) - Tags.roundIdx w y)]

/-- A physical root-normal strip and bounded source domain give the
actual fixed conditional list for the rounded coarsening. The orientation
is recovered from the old aperture, so no entropy of all orientations or
all geometric localizers is charged. -/
theorem root_coarsening_conditional_entropy
    {Ω T D Q : Type*} [Fintype Ω] [Fintype T] [Fintype D] [Fintype Q]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (atom : Ω → T) (oldD : Ω → D) (coarse : Ω → Q) (V X : T → E2)
    (frame : D → E2 →ₗᵢ[ℝ] E2) (zv zx : D → E2)
    (decode : Q → RootNormalLabel) (hdecodeInj : Function.Injective decode)
    {ε j R C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hj : 0 ≤ j) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hdecode : ∀ ω, 0 < p ω → decode (coarse ω) = rootNormalLabel (ε ^ j)
      (frame (oldD ω)) (rootGridKey (ε ^ j) (V (atom ω)) (X (atom ω))))
    (hdomain : ∀ ω, 0 < p ω → ‖V (atom ω)‖ ≤ R ∧ ‖X (atom ω)‖ ≤ R)
    (hstrip : ∀ ω, 0 < p ω →
      |(frame (oldD ω) (V (atom ω) - zv (oldD ω))) 1| ≤ C * ε ^ j ∧
      |(frame (oldD ω) (X (atom ω) - zx (oldD ω))) 1| ≤ C * ε ^ j) :
    conditional (tableMeasure p) coarse oldD ≤
      4 * Real.log (2 * ⌈R + C + 4⌉₊ + 1 : ℕ) := by
  classical
  have hpPositive : 0 < ∑ ω, p ω := by rw [hsum]; norm_num
  obtain ⟨ω₀, -, hω₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun ω _ => hp ω)).mp hpPositive
  haveI : Nonempty Q := ⟨coarse ω₀⟩
  haveI : MeasureTheory.IsProbabilityMeasure (tableMeasure p) := tableMeasure_probability p hp hsum
  let w := ε ^ j
  let N := ⌈R + C + 4⌉₊
  have hw : 0 < w := Real.rpow_pos_of_pos hε _
  have hw1 : w ≤ 1 := Real.rpow_le_one hε.le hε1 hj
  have hN : R + C + 4 ≤ (N : ℝ) := Nat.le_ceil _
  let index (q : Q) := rootNormalIndex (decode q)
  let predict (d : D) : Fin 4 → ℤ :=
    ![0, Tags.roundIdx w ((frame d (zv d)) 1), 0, Tags.roundIdx w ((frame d (zx d)) 1)]
  have hinj : Function.Injective (fun q : Q => ((decode q).1, index q)) := by
    intro q q' hh
    exact hdecodeInj (rootNormalIndex_frame_injective hh)
  have hknown : ∀ᵐ ω ∂tableMeasure p, (decode (coarse ω)).1 = frame (oldD ω) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    rw [hdecode ω hω]
    rfl
  have point (U : E2 →ₗᵢ[ℝ] E2) (y z : E2) (hy : ‖y‖ ≤ R)
      (hstrip : |(U (y - z)) 1| ≤ C * w) :
      |Tags.roundIdx 1 ((U (rootGridMidpoint w (cellIdx w y))) 0)| ≤ (N : ℤ) ∧
      |Tags.roundIdx w ((U (rootGridMidpoint w (cellIdx w y))) 1) - Tags.roundIdx w ((U z) 1)| ≤ (N : ℤ) := by
    let m := rootGridMidpoint w (cellIdx w y)
    have hnear : ‖m - y‖ ≤ w := by rw [norm_sub_rev]; exact norm_sub_rootGridMidpoint_le hw y
    have hm : ‖m‖ ≤ R + 1 := by
      have hh := norm_add_le (m - y) y
      rw [sub_add_cancel] at hh
      linarith
    have hcoord (k : Fin 2) : |(U m) k - (U y) k| ≤ w := by
      have hh := abs_coord_le_norm (U (m - y)) k
      rw [U.norm_map, map_sub] at hh
      exact hh.trans hnear
    have hmid : |(U m) 1 - (U z) 1| ≤ (C + 1) * w := by
      have hh := abs_add_le ((U m) 1 - (U y) 1) ((U y) 1 - (U z) 1)
      have hstrip' : |(U y) 1 - (U z) 1| ≤ C * w := by simpa only [map_sub, PiLp.sub_apply] using hstrip
      have heq : (U m) 1 - (U z) 1 = ((U m) 1 - (U y) 1) + ((U y) 1 - (U z) 1) := by ring
      rw [heq]
      nlinarith [hcoord 1]
    have hbroad : |(Tags.roundIdx 1 ((U m) 0) : ℝ)| ≤ R + 1 := by
      apply Tags.abs_roundIdx_le zero_lt_one
      have hh := abs_coord_le_norm (U m) 0
      rw [U.norm_map] at hh
      simpa only [mul_one] using hh.trans hm
    have hnarrow := roundIdx_difference_le hw (show 0 ≤ C + 1 by linarith) hmid
    constructor
    · exact_mod_cast hbroad.trans (by linarith : R + 1 ≤ (N : ℝ))
    · exact_mod_cast hnarrow.trans (by linarith : C + 1 + 2 ≤ (N : ℝ))
  have herror : ∀ᵐ ω ∂tableMeasure p, ∀ k,
      |index (coarse ω) k - predict (oldD ω) k| ≤ (N : ℤ) := by
    filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive p hp] with ω hω
    have hv := point (frame (oldD ω)) (V (atom ω)) (zv (oldD ω)) (hdomain ω hω).1 (hstrip ω hω).1
    have hx := point (frame (oldD ω)) (X (atom ω)) (zx (oldD ω)) (hdomain ω hω).2 (hstrip ω hω).2
    intro k
    simp only [index, hdecode ω hω, rootNormalIndex, rootNormalLabel, rootGridKey, predict]
    fin_cases k
    · simpa [w] using hv.1
    · simpa [w] using hv.2
    · simpa [w] using hx.1
    · simpa [w] using hx.2
  have hbound := Submission.Lib.BR3PacketCut.Information.conditional_vector_entropy_of_known_label
    (tableMeasure p) coarse oldD index (fun q => (decode q).1) frame hinj hknown predict N herror
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hbound

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
