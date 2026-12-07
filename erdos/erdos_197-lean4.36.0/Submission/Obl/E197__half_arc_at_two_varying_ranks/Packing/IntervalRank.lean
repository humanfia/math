module

-- Adapted from the supplied Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/IntervalRank.lean.

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.Reflection
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.HaarBasic
import Submission.Obl.E197__half_arc_at_two_varying_ranks.Packing.OpenPos
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Order.Field

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Submission.Obl.E197__half_arc_at_two_varying_ranks

private theorem quasiMeasurePreserving_ladder_pair {first second : ℝ} (hne : first ≠ second) :
    QuasiMeasurePreserving (fun pair : ℝ × ℝ ↦
      (pair.1 + first * pair.2, pair.1 + second * pair.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) := by
  let fst := LinearMap.fst ℝ ℝ ℝ
  let snd := LinearMap.snd ℝ ℝ ℝ
  let ladder := (fst + first • snd).prod (fst + second • snd)
  have happly (pair : ℝ × ℝ) :
      ladder pair = (pair.1 + first * pair.2, pair.1 + second * pair.2) := rfl
  suffices hdet : ladder.det ≠ 0 from
    (Measure.LinearMap.quasiMeasurePreserving ((volume : Measure ℝ).prod volume) ladder hdet).congr
      (Filter.Eventually.of_forall fun pair ↦ (happly pair).symm)
  intro hzero
  apply (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero)
  apply LinearMap.ker_eq_bot.mpr
  intro pair other heq
  rw [happly, happly, Prod.mk.injEq] at heq
  have hmul : (first - second) * (pair.2 - other.2) = 0 := by
    linear_combination heq.1 - heq.2
  have hsecond := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))
  exact Prod.ext (by simpa only [hsecond, add_right_cancel_iff] using heq.1) hsecond

private theorem ae_compare_ladder {left right : ℝ} {rank : ℝ → ℝ}
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ Ioo left right → pair.2 ∈ Ioo left right →
        2 * pair.2 - pair.1 ∈ Ioo left right →
          compare (rank pair.2) (rank pair.1) =
            compare (rank pair.2) (rank (2 * pair.2 - pair.1))) :
    ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      ∀ (half : ℕ) (center stride : ℤ), 0 < stride →
        let point := fun index : ℤ ↦ pair.1 + (index : ℝ) * (pair.2 / (2 * half + 1))
        point (center - stride) ∈ Ioo left right → point center ∈ Ioo left right →
          point (center + stride) ∈ Ioo left right →
            compare (rank (point center)) (rank (point (center - stride))) =
              compare (rank (point center)) (rank (point (center + stride))) := by
  refine ae_all_iff.mpr fun half ↦ ae_all_iff.mpr fun center ↦ ae_all_iff.mpr fun stride ↦ ?_
  by_cases hstride : 0 < stride
  · have hdenom : (2 * (half : ℝ) + 1) ≠ 0 := by positivity
    have hne : ((center - stride : ℤ) : ℝ) / (2 * half + 1) ≠
        (center : ℝ) / (2 * half + 1) := by
      intro heq
      have hcast := (div_left_inj₀ hdenom).mp heq
      have hbad : center - stride = center := by exact_mod_cast hcast
      omega
    filter_upwards [(quasiMeasurePreserving_ladder_pair hne).ae hreflect] with pair hpair
    intro _ point hleft hcenter hright
    have heval (index : ℤ) :
        pair.1 + ((index : ℝ) / (2 * half + 1)) * pair.2 = point index := by
      dsimp [point]
      ring
    rw [heval (center - stride), heval center] at hpair
    have hthird : 2 * point center - point (center - stride) = point (center + stride) := by
      dsimp [point]
      push_cast
      ring
    rw [hthird] at hpair
    exact hpair hleft hcenter hright
  · exact Eventually.of_forall fun _ h ↦ (hstride h).elim

private theorem ladder_mem_Ioo {left right base step : ℝ} {half : ℕ} {index : ℤ}
    (hlower : left < base - 2 * |step|) (hupper : base + 2 * |step| < right)
    (hindexLower : -(2 * (half : ℤ) + 1) ≤ index)
    (hindexUpper : index ≤ 2 * (2 * (half : ℤ) + 1)) :
    base + (index : ℝ) * (step / (2 * half + 1)) ∈ Ioo left right := by
  have hdenom : 0 < 2 * (half : ℝ) + 1 := by positivity
  have hlower' : -(2 * (half : ℝ) + 1) ≤ (index : ℝ) := by exact_mod_cast hindexLower
  have hupper' : (index : ℝ) ≤ 2 * (2 * (half : ℝ) + 1) := by exact_mod_cast hindexUpper
  have habs : |(index : ℝ)| ≤ 2 * (2 * (half : ℝ) + 1) :=
    abs_le.mpr ⟨by linarith, hupper'⟩
  have hbound : |(index : ℝ) * (step / (2 * half + 1))| ≤ 2 * |step| := by
    rw [abs_mul, abs_div, abs_of_pos hdenom, ← mul_div_assoc, div_le_iff₀ hdenom]
    calc
      _ ≤ (2 * (2 * (half : ℝ) + 1)) * |step| :=
        mul_le_mul_of_nonneg_right habs (abs_nonneg step)
      _ = _ := by ring
  exact ⟨by linarith [(abs_le.mp hbound).1], by linarith [(abs_le.mp hbound).2]⟩

private theorem compare_ladder_endpoints {base step : ℝ} {rank : ℝ → ℝ} (half : ℕ)
    (hreflect : ∀ center stride : ℤ, 0 < stride →
      -(2 * (half : ℤ) + 1) ≤ center - stride → center + stride ≤ 2 * (2 * (half : ℤ) + 1) →
        let point := fun index : ℤ ↦ base + (index : ℝ) * (step / (2 * half + 1))
        compare (rank (point center)) (rank (point (center - stride))) =
          compare (rank (point center)) (rank (point (center + stride)))) :
    compare (rank base) (rank (base + step)) =
      compare (rank (base + step / (2 * half + 1) + step))
        (rank (base + step / (2 * half + 1))) := by
  let radius : ℤ := 2 * (half : ℤ) + 1
  let inc : ℝ := step / (2 * half + 1)
  let seq := fun index : ℤ ↦ rank (base + (index : ℝ) * inc)
  change ∀ center stride : ℤ, 0 < stride → -radius ≤ center - stride →
    center + stride ≤ 2 * radius →
      compare (seq center) (seq (center - stride)) =
        compare (seq center) (seq (center + stride)) at hreflect
  have hodd : Odd radius := ⟨half, rfl⟩
  have hpos : 0 < radius := by dsimp [radius]; omega
  have hzero := compare_add_eq_compare_add_one_of_odd_of_reflection
    (center := 0) hreflect hodd hpos (by omega) (by omega)
  have hone := compare_add_eq_compare_add_one_of_odd_of_reflection
    (center := 1) hreflect hodd hpos (by omega) (by omega)
  have hmiddle := hreflect 1 1 (by omega) (by omega) (by omega)
  simp only [zero_add, sub_self] at hzero hmiddle
  rw [← hmiddle] at hone
  have hreversed : compare (seq (1 + radius)) (seq 1) = compare (seq 0) (seq 1) := by
    calc
      _ = (compare (seq 1) (seq (1 + radius))).swap := Std.OrientedCmp.eq_swap
      _ = (compare (seq 1) (seq 0)).swap := congrArg Ordering.swap hone
      _ = _ := Std.OrientedCmp.eq_swap.symm
  have hrad : (radius : ℝ) * inc = step := by
    have hne : (2 * (half : ℝ) + 1) ≠ 0 := by positivity
    simp only [radius, inc, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      Int.cast_one]
    field_simp
  have hseqRadius : seq radius = rank (base + step) := by simp only [seq, hrad]
  have hseqShift : seq (1 + radius) = rank (base + inc + step) := by
    simp only [seq, Int.cast_add, Int.cast_one, add_mul, one_mul, hrad, add_assoc]
  have hseqZero : seq 0 = rank base := by simp [seq]
  have hseqOne : seq 1 = rank (base + inc) := by simp [seq]
  rw [← hseqZero, ← hseqOne, ← hseqRadius, ← hseqShift, hzero, hreversed]

private theorem ae_eq_of_ae_compare_shift {left right step : ℝ} {rank : ℝ → ℝ}
    (hrank : Measurable rank)
    (hcompare : ∀ᵐ base ∂(volume : Measure ℝ),
      left < base - 2 * |step| → base + 2 * |step| < right → ∀ half : ℕ,
        let inc := step / (2 * (half : ℝ) + 1)
        compare (rank base) (rank (base + step)) =
          compare (rank (base + inc + step)) (rank (base + inc))) :
    ∀ᵐ base ∂(volume : Measure ℝ),
      left < base - 2 * |step| → base + 2 * |step| < right → rank base = rank (base + step) := by
  let shift := fun half : ℕ ↦ step / (2 * (half : ℝ) + 1)
  have hshift : Tendsto shift atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  let band := Ioo (left + 2 * |step|) (right - 2 * |step|)
  have htranslate : Measurable (fun base ↦ rank (base + step)) :=
    hrank.comp (by fun_prop)
  let rising := band ∩ {base | rank base < rank (base + step)}
  let falling := band ∩ {base | rank (base + step) < rank base}
  have hrising : volume rising = 0 := by
    refine measure_eq_zero_of_ae_forall_notMem_add hshift
      (measurableSet_Ioo.inter (measurableSet_lt hrank htranslate)) ?_
    filter_upwards [hcompare] with base hbase hmem half hnext
    have h := hbase (by linarith [hmem.1.1]) (by linarith [hmem.1.2]) half
    have hlt := compare_lt_iff_lt.mp (h.symm.trans (compare_lt_iff_lt.mpr hmem.2))
    have hnextRise : rank (shift half + base) < rank (shift half + base + step) := hnext.2
    rw [add_comm (shift half) base] at hnextRise
    exact lt_asymm hlt hnextRise
  have hfalling : volume falling = 0 := by
    refine measure_eq_zero_of_ae_forall_notMem_add hshift
      (measurableSet_Ioo.inter (measurableSet_lt htranslate hrank)) ?_
    filter_upwards [hcompare] with base hbase hmem half hnext
    have h := hbase (by linarith [hmem.1.1]) (by linarith [hmem.1.2]) half
    have hgt := compare_gt_iff_gt.mp (h.symm.trans (compare_gt_iff_gt.mpr hmem.2))
    have hnextFall : rank (shift half + base + step) < rank (shift half + base) := hnext.2
    rw [add_comm (shift half) base] at hnextFall
    exact lt_asymm hgt hnextFall
  have hnotRise := measure_eq_zero_iff_ae_notMem.mp hrising
  have hnotFall := measure_eq_zero_iff_ae_notMem.mp hfalling
  filter_upwards [hnotRise, hnotFall] with base hrise hfall hlower hupper
  have hband : base ∈ band := ⟨by linarith, by linarith⟩
  exact le_antisymm (le_of_not_gt fun h ↦ hfall ⟨hband, h⟩)
    (le_of_not_gt fun h ↦ hrise ⟨hband, h⟩)

private theorem ae_eq_of_ae_reflection {left right : ℝ} {rank : ℝ → ℝ}
    (hrank : Measurable rank)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ Ioo left right → pair.2 ∈ Ioo left right →
        2 * pair.2 - pair.1 ∈ Ioo left right →
          compare (rank pair.2) (rank pair.1) =
            compare (rank pair.2) (rank (2 * pair.2 - pair.1))) :
    ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      left < pair.1 - 2 * |pair.2 - pair.1| → pair.1 + 2 * |pair.2 - pair.1| < right →
        rank pair.1 = rank pair.2 := by
  have h := ae_compare_ladder hreflect
  have hswapped := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))
  have hfubini := Measure.ae_ae_of_ae_prod (hswapped.quasiMeasurePreserving.ae h)
  have heq : ∀ᵐ step ∂(volume : Measure ℝ), ∀ᵐ base ∂(volume : Measure ℝ),
      left < base - 2 * |step| → base + 2 * |step| < right →
        rank base = rank (base + step) := by
    filter_upwards [hfubini] with step hstep
    apply ae_eq_of_ae_compare_shift hrank
    filter_upwards [hstep] with base hbase hlower hupper half
    apply compare_ladder_endpoints half
    intro center stride hstride hlowerIndex hupperIndex
    have hmem (index : ℤ) (hl : -(2 * (half : ℤ) + 1) ≤ index)
        (hu : index ≤ 2 * (2 * (half : ℤ) + 1)) :=
      ladder_mem_Ioo hlower hupper hl hu
    exact hbase half center stride hstride (hmem _ hlowerIndex (by omega))
      (hmem _ (by omega) (by omega)) (hmem _ (by omega) hupperIndex)
  have hprod : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      left < pair.2 - 2 * |pair.1| → pair.2 + 2 * |pair.1| < right →
        rank pair.2 = rank (pair.2 + pair.1) := by
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr heq
    have hleft : Measurable (fun pair : ℝ × ℝ ↦ pair.2 - 2 * |pair.1|) := by fun_prop
    have hright : Measurable (fun pair : ℝ × ℝ ↦ pair.2 + 2 * |pair.1|) := by fun_prop
    have hadd : Measurable (fun pair : ℝ × ℝ ↦ pair.2 + pair.1) := by fun_prop
    exact (measurableSet_lt measurable_const hleft).imp <|
      (measurableSet_lt hright measurable_const).imp <|
        measurableSet_eq_fun (hrank.comp measurable_snd) (hrank.comp hadd)
  have hshear := hswapped.comp (measurePreserving_prod_sub (volume : Measure ℝ) volume)
  filter_upwards [hshear.quasiMeasurePreserving.ae hprod] with pair hpair hlower hupper
  have heval : pair.1 + (pair.2 - pair.1) = pair.2 := by ring
  have hplain : rank pair.1 = rank (pair.1 + (pair.2 - pair.1)) := hpair hlower hupper
  rwa [heval] at hplain

private theorem exists_ae_eq_const_on_Ioo {left right : ℝ} {rank : ℝ → ℝ}
    (hnear : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      left < pair.1 - 2 * |pair.2 - pair.1| → pair.1 + 2 * |pair.2 - pair.1| < right →
        rank pair.1 = rank pair.2)
    (center : Ioo left right) :
    ∃ neighborhood : Set ℝ, IsOpen neighborhood ∧ (center : ℝ) ∈ neighborhood ∧
      neighborhood ⊆ Ioo left right ∧
      ∃ value : ℝ, ∀ᵐ point ∂volume.restrict neighborhood, rank point = value := by
  let radius := min ((center : ℝ) - left) (right - center) / 6
  let neighborhood := Ioo ((center : ℝ) - radius) ((center : ℝ) + radius)
  have hpos : 0 < radius := div_pos (lt_min (sub_pos.mpr center.2.1)
    (sub_pos.mpr center.2.2)) (by norm_num)
  have hleft : 6 * radius ≤ (center : ℝ) - left := by
    dsimp only [radius]
    linarith [min_le_left ((center : ℝ) - left) (right - center)]
  have hright : 6 * radius ≤ right - (center : ℝ) := by
    dsimp only [radius]
    linarith [min_le_right ((center : ℝ) - left) (right - center)]
  have hcenter : (center : ℝ) ∈ neighborhood := ⟨by linarith, by linarith⟩
  refine ⟨neighborhood, isOpen_Ioo, hcenter, fun point hpoint ↦ ?_, ?_⟩
  · exact ⟨by linarith [hpoint.1], by linarith [hpoint.2]⟩
  · have : (ae (volume.restrict neighborhood)).NeBot := ae_neBot.mpr <|
      mt Measure.restrict_eq_zero.mp (isOpen_Ioo.measure_pos volume ⟨_, hcenter⟩).ne'
    have hfirst := ae_mono (Measure.restrict_le_self (s := neighborhood))
      (Measure.ae_ae_of_ae_prod hnear)
    obtain ⟨first, hfirst, hcompare⟩ :=
      ((ae_restrict_mem (μ := volume) measurableSet_Ioo).and hfirst).exists
    refine ⟨rank first, ?_⟩
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
      ae_mono Measure.restrict_le_self hcompare] with second hsecond hsecondCompare
    have hdist : |second - first| < 2 * radius :=
      abs_lt.mpr ⟨by linarith [hfirst.2, hsecond.1], by linarith [hfirst.1, hsecond.2]⟩
    exact (hsecondCompare (by linarith [hfirst.1]) (by linarith [hfirst.2])).symm

theorem ae_eq_const_of_ae_reflection_rank {left right : ℝ} {rank : ℝ → ℝ}
    (hinterval : left < right) (hrank : Measurable rank)
    (hreflect : ∀ᵐ pair ∂(volume : Measure ℝ).prod volume,
      pair.1 ∈ Ioo left right → pair.2 ∈ Ioo left right →
        2 * pair.2 - pair.1 ∈ Ioo left right →
          (rank pair.1 = rank pair.2 ∧ rank pair.2 = rank (2 * pair.2 - pair.1)) ∨
          (rank pair.2 < rank pair.1 ∧ rank pair.2 < rank (2 * pair.2 - pair.1)) ∨
          (rank pair.1 < rank pair.2 ∧ rank (2 * pair.2 - pair.1) < rank pair.2)) :
    ∃ value : ℝ, ∀ᵐ point ∂volume.restrict (Ioo left right), rank point = value := by
  refine exists_ae_restrict_eq_const_of_locally_ae_restrict_eq_const isPreconnected_Ioo
    (nonempty_Ioo.mpr hinterval) fun center hcenter ↦
      exists_ae_eq_const_on_Ioo (ae_eq_of_ae_reflection hrank ?_) ⟨center, hcenter⟩
  filter_upwards [hreflect] with pair hpair hfirst hsecond hthird
  rcases hpair hfirst hsecond hthird with ⟨hleft, hright⟩ | ⟨hleft, hright⟩ | ⟨hleft, hright⟩
  · exact (compare_eq_iff_eq.mpr hleft.symm).trans (compare_eq_iff_eq.mpr hright).symm
  · exact (compare_lt_iff_lt.mpr hleft).trans (compare_lt_iff_lt.mpr hright).symm
  · exact (compare_gt_iff_gt.mpr hleft).trans (compare_gt_iff_gt.mpr hright).symm

end Submission.Obl.E197__half_arc_at_two_varying_ranks
