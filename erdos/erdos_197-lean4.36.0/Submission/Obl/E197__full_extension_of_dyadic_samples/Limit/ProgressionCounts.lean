module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Topology.Algebra.Order.Field

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionCounts.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Set
open scoped Topology

namespace Erdos197

@[expose]
def progressionReflection {α : Type*} [AddGroup α] (first middle : α) : α :=
  middle + middle - first

@[expose]
noncomputable def progressionCount (scale : ℝ) (first middle last : ℤ → ℝ) : ℝ :=
  (∑' pair : ℤ × ℤ,
    first pair.1 * middle pair.2 * last (progressionReflection pair.1 pair.2)) / scale ^ 2

theorem progressionCount_mono_of_support_div_mem_Ioc {scale upper : ℝ} (hscale : 0 < scale)
    {first middle last first' middle' last' : ℤ → ℝ}
    (hnonneg : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)), 0 ≤ weight)
    (hfirst : first ≤ first') (hmiddle : middle ≤ middle') (hlast : last ≤ last')
    (hband : ∀ weight ∈ ({first', middle', last'} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale ∈ Ioc 0 upper) :
    progressionCount scale first middle last ≤ progressionCount scale first' middle' last' := by
  classical
  let window := Finset.Icc (0 : ℤ) ⌊upper * scale⌋
  have hmem {weight : ℤ → ℝ} (hw : weight ∈ ({first', middle', last'} : Set (ℤ → ℝ)))
      {entry : ℤ} (hne : weight entry ≠ 0) : entry ∈ window := by
    obtain ⟨hpos, hle⟩ := hband weight hw entry hne
    exact Finset.mem_Icc.mpr
      ⟨by exact_mod_cast (div_pos_iff_of_pos_right hscale).mp hpos |>.le,
        Int.le_floor.mpr ((div_le_iff₀ hscale).mp hle)⟩
  have hzero {weight weight' : ℤ → ℝ} (hw : weight ∈ ({first, middle, last} : Set (ℤ → ℝ)))
      (hw' : weight' ∈ ({first', middle', last'} : Set (ℤ → ℝ))) (hle : weight ≤ weight')
      {entry : ℤ} (hout : entry ∉ window) : weight entry = 0 := by
    have heq : weight' entry = 0 := not_not.mp fun hne ↦ hout (hmem hw' hne)
    exact le_antisymm ((hle entry).trans_eq heq) (hnonneg weight hw entry)
  have hsums (left center right : ℤ → ℝ)
      (hleft : ∀ entry ∉ window, left entry = 0)
      (hcenter : ∀ entry ∉ window, center entry = 0) :
      (∑' pair : ℤ × ℤ,
        left pair.1 * center pair.2 * right (progressionReflection pair.1 pair.2)) =
        ∑ pair ∈ window ×ˢ window,
          left pair.1 * center pair.2 * right (progressionReflection pair.1 pair.2) := by
    apply tsum_eq_sum
    intro pair hp
    by_cases hleftMem : pair.1 ∈ window
    · have hrightMem : pair.2 ∉ window := fun hm ↦ hp (Finset.mem_product.mpr ⟨hleftMem, hm⟩)
      simp [hcenter _ hrightMem]
    · simp [hleft _ hleftMem]
  rw [progressionCount, progressionCount,
    hsums first middle last (fun _ ↦ hzero (by simp) (by simp) hfirst)
      (fun _ ↦ hzero (by simp) (by simp) hmiddle),
    hsums first' middle' last' (fun _ hout ↦ not_not.mp fun hne ↦ hout (hmem (by simp) hne))
      (fun _ hout ↦ not_not.mp fun hne ↦ hout (hmem (by simp) hne))]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun pair _ ↦ ?_) (sq_nonneg _)
  have hfirstNonneg := hnonneg first (by simp) pair.1
  have hmiddleNonneg := hnonneg middle (by simp) pair.2
  have hlastNonneg := hnonneg last (by simp) (progressionReflection pair.1 pair.2)
  exact mul_le_mul (mul_le_mul (hfirst _) (hmiddle _) hmiddleNonneg
    (hfirstNonneg.trans (hfirst _))) (hlast _) hlastNonneg
    (mul_nonneg (hfirstNonneg.trans (hfirst _)) (hmiddleNonneg.trans (hmiddle _)))

private noncomputable def entryWindow (bound : ℝ) : Finset ℤ := Finset.Icc 0 ⌊bound⌋

private theorem mem_entryWindow {entry : ℤ} {bound : ℝ} (hnonneg : 0 ≤ entry)
    (hle : (entry : ℝ) ≤ bound) : entry ∈ entryWindow bound :=
  Finset.mem_Icc.mpr ⟨hnonneg, Int.le_floor.mpr hle⟩

private theorem card_entryWindow_le {bound : ℝ} (hb : 0 ≤ bound) :
    ((entryWindow bound).card : ℝ) ≤ bound + 1 := by
  have hf : (0 : ℤ) ≤ ⌊bound⌋ := Int.floor_nonneg.mpr hb
  have hcast : ((entryWindow bound).card : ℤ) = ⌊bound⌋ + 1 := by
    simpa only [entryWindow, sub_zero] using Int.card_Icc_of_le (a := 0) (b := ⌊bound⌋) (by omega)
  calc
    ((entryWindow bound).card : ℝ) = (⌊bound⌋ : ℝ) + 1 := by exact_mod_cast hcast
    _ ≤ bound + 1 := add_le_add_left (Int.floor_le _) _

theorem progressionCount_sub_truncated_mem_Icc {scale upper cutoff : ℝ}
    (hscale : 0 < scale) (hcutoff : 0 < cutoff) (hupper : cutoff < upper)
    (first middle last : ℤ → ℝ)
    (hweight : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ∈ Icc 0 1)
    (hband : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale ∈ Ioc 0 upper) :
    let truncate := fun (weight : ℤ → ℝ) (entry : ℤ) ↦
      if cutoff ≤ (entry : ℝ) / scale then weight entry else 0
    progressionCount scale first middle last -
      progressionCount scale (truncate first) (truncate middle) (truncate last) ∈
      Icc 0 (3 * (cutoff + scale⁻¹) * (upper + scale⁻¹)) := by
  classical
  let truncate := fun (weight : ℤ → ℝ) (entry : ℤ) ↦
    if cutoff ≤ (entry : ℝ) / scale then weight entry else 0
  change progressionCount scale first middle last -
    progressionCount scale (truncate first) (truncate middle) (truncate last) ∈ Icc 0 _
  have hfirst : first ∈ ({first, middle, last} : Set (ℤ → ℝ)) := by simp
  have hmiddle : middle ∈ ({first, middle, last} : Set (ℤ → ℝ)) := by simp
  have hlast : last ∈ ({first, middle, last} : Set (ℤ → ℝ)) := by simp
  let small := entryWindow (cutoff * scale)
  let big := entryWindow (upper * scale)
  have hmem {weight : ℤ → ℝ} (hweightMem : weight ∈ ({first, middle, last} : Set (ℤ → ℝ)))
      {entry : ℤ} (hne : weight entry ≠ 0) : entry ∈ big := by
    obtain ⟨hpos, hle⟩ := hband weight hweightMem entry hne
    exact mem_entryWindow (by exact_mod_cast (div_pos_iff_of_pos_right hscale).mp hpos |>.le)
      ((div_le_iff₀ hscale).mp hle)
  have hmemSmall {weight : ℤ → ℝ}
      (hweightMem : weight ∈ ({first, middle, last} : Set (ℤ → ℝ)))
      {entry : ℤ} (hne : weight entry ≠ 0) (hlt : (entry : ℝ) / scale < cutoff) :
      entry ∈ small := by
    have hpos := (hband weight hweightMem entry hne).1
    exact mem_entryWindow (by exact_mod_cast (div_pos_iff_of_pos_right hscale).mp hpos |>.le)
      ((div_lt_iff₀ hscale).mp hlt).le
  let reflect := fun pair : ℤ × ℤ ↦ progressionReflection pair.1 pair.2
  let full := fun pair : ℤ × ℤ ↦ first pair.1 * middle pair.2 * last (reflect pair)
  let kept := fun pair : ℤ × ℤ ↦
    truncate first pair.1 * truncate middle pair.2 * truncate last (reflect pair)
  have hkept (pair : ℤ × ℤ) : kept pair =
      if cutoff ≤ (pair.1 : ℝ) / scale ∧ cutoff ≤ (pair.2 : ℝ) / scale ∧
        cutoff ≤ (reflect pair : ℝ) / scale then full pair else 0 := by
    simp only [kept, truncate, full]
    split_ifs <;> simp_all
  let rectangle := big ×ˢ big
  have hfull_zero (pair : ℤ × ℤ) (hout : pair ∉ rectangle) : full pair = 0 := by
    by_contra hne
    have hfirstNe : first pair.1 ≠ 0 := fun heq ↦ hne (by simp [full, heq])
    have hmiddleNe : middle pair.2 ≠ 0 := fun heq ↦ hne (by simp [full, heq])
    exact hout (Finset.mem_product.mpr ⟨hmem hfirst hfirstNe, hmem hmiddle hmiddleNe⟩)
  have hfull_sum : ∑' pair, full pair = ∑ pair ∈ rectangle, full pair :=
    tsum_eq_sum hfull_zero
  have hkept_sum : ∑' pair, kept pair = ∑ pair ∈ rectangle, kept pair :=
    tsum_eq_sum fun pair hout ↦ by simp [hkept pair, hfull_zero pair hout]
  let badFirst := rectangle.filter (fun pair ↦ pair.1 ∈ small)
  let badMiddle := rectangle.filter (fun pair ↦ pair.2 ∈ small)
  let badLast := rectangle.filter (fun pair ↦ reflect pair ∈ small)
  have hcardFirst : badFirst.card ≤ small.card * big.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card fun pair hp ↦ Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩
  have hcardMiddle : badMiddle.card ≤ big.card * small.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card fun pair hp ↦ Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
  have hcardLast : badLast.card ≤ big.card * small.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun pair ↦ (pair.1, reflect pair)) ?_ ?_
    · intro pair hp
      exact Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp hp).2⟩
    · intro pair _ other _ heq
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      change pair.1 = other.1 at hfst
      change progressionReflection pair.1 pair.2 = progressionReflection other.1 other.2 at hsnd
      exact Prod.ext hfst (by simp only [progressionReflection] at hsnd; omega)
  let bad := badFirst ∪ badMiddle ∪ badLast
  have hsubset : bad ⊆ rectangle := by
    exact Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hzero (pair : ℤ × ℤ) (hp : pair ∈ rectangle) (hnot : pair ∉ bad) :
      full pair - kept pair = 0 := by
    by_cases hne : full pair = 0
    · simp [hkept pair, hne]
    have hfirstNe : first pair.1 ≠ 0 := fun heq ↦ hne (by simp [full, heq])
    have hmiddleNe : middle pair.2 ≠ 0 := fun heq ↦ hne (by simp [full, heq])
    have hlastNe : last (reflect pair) ≠ 0 := fun heq ↦ hne (by simp [full, heq])
    have hkeepFirst : cutoff ≤ (pair.1 : ℝ) / scale := le_of_not_gt fun hlt ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hp, hmemSmall hfirst hfirstNe hlt⟩)))
    have hkeepMiddle : cutoff ≤ (pair.2 : ℝ) / scale := le_of_not_gt fun hlt ↦
      hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hp, hmemSmall hmiddle hmiddleNe hlt⟩)))
    have hkeepLast : cutoff ≤ (reflect pair : ℝ) / scale := le_of_not_gt fun hlt ↦
      hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hmemSmall hlast hlastNe hlt⟩))
    rw [hkept, ite_eq_left ⟨hkeepFirst, hkeepMiddle, hkeepLast⟩, sub_self]
  have hle_one (pair : ℤ × ℤ) : full pair - kept pair ≤ 1 := by
    have hfw := hweight first hfirst pair.1
    have hmw := hweight middle hmiddle pair.2
    have hlw := hweight last hlast (reflect pair)
    have hfull : full pair ≤ 1 := by
      change first pair.1 * middle pair.2 * last (reflect pair) ≤ 1
      calc
        _ ≤ (1 : ℝ) * 1 * 1 := mul_le_mul (mul_le_mul hfw.2 hmw.2 hmw.1 zero_le_one)
          hlw.2 hlw.1 (by positivity)
        _ = _ := by simp
    rw [hkept]
    split_ifs <;> linarith
  have hcardBad : bad.card ≤ 3 * (small.card * big.card) := by
    have hle := (Finset.card_union_le (badFirst ∪ badMiddle) badLast).trans
      (Nat.add_le_add (Finset.card_union_le badFirst badMiddle) (le_refl _))
    change bad.card ≤ _ at hle
    rw [Nat.mul_comm big.card small.card] at hcardMiddle hcardLast
    omega
  have hweights : (∑ pair ∈ rectangle, (full pair - kept pair)) ≤ (bad.card : ℝ) := by
    rw [← Finset.sum_subset hsubset hzero]
    calc
      (∑ pair ∈ bad, (full pair - kept pair)) ≤ ∑ _pair ∈ bad, (1 : ℝ) :=
        Finset.sum_le_sum fun pair _ ↦ hle_one pair
      _ = (bad.card : ℝ) := by simp
  have hfactor {bound : ℝ} : bound * scale + 1 = (bound + scale⁻¹) * scale := by
    rw [add_mul, inv_mul_cancel₀ hscale.ne']
  change (∑' pair, full pair) / scale ^ 2 - (∑' pair, kept pair) / scale ^ 2 ∈ Icc 0 _
  rw [hfull_sum, hkept_sum, ← sub_div, ← Finset.sum_sub_distrib]
  refine ⟨div_nonneg (Finset.sum_nonneg fun pair _ ↦ ?_) (sq_nonneg scale), ?_⟩
  · rw [hkept]
    split_ifs
    · simp
    · rw [sub_zero]
      exact mul_nonneg (mul_nonneg (hweight first hfirst pair.1).1
        (hweight middle hmiddle pair.2).1) (hweight last hlast (reflect pair)).1
  apply (div_le_iff₀ (pow_pos hscale 2)).2
  calc
    _ ≤ (bad.card : ℝ) := hweights
    _ ≤ 3 * ((small.card : ℝ) * (big.card : ℝ)) := by exact_mod_cast hcardBad
    _ ≤ 3 * ((cutoff * scale + 1) * (upper * scale + 1)) := by
      gcongr
      · exact card_entryWindow_le (mul_nonneg hcutoff.le hscale.le)
      · exact card_entryWindow_le (mul_nonneg (hcutoff.trans hupper).le hscale.le)
    _ = _ := by rw [hfactor (bound := cutoff), hfactor (bound := upper)]; ring

theorem progressionCount_sub_truncated_le {scale upper cutoff : ℝ}
    (hscale : 0 < scale) (hcutoff : 0 < cutoff) (hupper : cutoff < upper)
    (first middle last : ℤ → ℝ)
    (hweight : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ∈ Icc 0 1)
    (hband : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)),
      ∀ entry, weight entry ≠ 0 → (entry : ℝ) / scale ∈ Ioc 0 upper) :
    let truncate := fun (weight : ℤ → ℝ) (entry : ℤ) ↦
      if cutoff ≤ (entry : ℝ) / scale then weight entry else 0
    progressionCount scale first middle last -
      progressionCount scale (truncate first) (truncate middle) (truncate last) ≤
      3 * (cutoff + scale⁻¹) * (upper + scale⁻¹) :=
  (progressionCount_sub_truncated_mem_Icc hscale hcutoff hupper first middle last hweight hband).2

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
