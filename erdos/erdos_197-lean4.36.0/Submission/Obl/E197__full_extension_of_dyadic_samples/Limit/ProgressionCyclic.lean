module

public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.CyclicProgressionCount
public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.ProgressionCounts
public import Submission.Obl.E197__full_extension_of_dyadic_samples.Limit.CountableCharacterGroup
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Algebra.Order.Field

/-! Adapted from the supplied file `Submission/Erdos197/Analysis/Fourier/ProgressionCyclic.lean`. -/

public section

namespace Submission.Obl.E197__full_extension_of_dyadic_samples.Limit

open _root_.Filter
open Filter Finset
open scoped BigOperators Topology

namespace Erdos197

private theorem val_intCast_eq_of_mem_Ico {modulus : ℕ} [NeZero modulus] {entry : ℤ}
    (hnonneg : 0 ≤ entry) (hlt : entry < modulus) :
    ((entry : ZMod modulus).val : ℤ) = entry := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt hnonneg hlt]

theorem progressionCount_eq_progressionAverage {modulus : ℕ} [NeZero modulus]
    (scale : ℝ) (first middle last : ℤ → ℝ)
    (hsupport : ∀ weight ∈ ({first, middle, last} : Set (ℤ → ℝ)), ∀ entry,
      weight entry ≠ 0 → 0 ≤ entry ∧ 4 * entry < modulus) :
    (progressionCount scale first middle last : ℂ) =
      ((modulus : ℂ) / (scale : ℂ)) ^ 2 * ZMod.progressionAverage (modulus := modulus)
        (fun entry ↦ first entry.val) (fun entry ↦ middle entry.val)
        (fun entry ↦ last entry.val) := by
  classical
  let liftPair : ZMod modulus × ZMod modulus → ℤ × ℤ :=
    fun pair ↦ (pair.1.val, pair.2.val)
  have hlift : Function.Injective liftPair := by
    intro left right heq
    apply Prod.ext
    · apply ZMod.val_injective modulus
      exact Int.ofNat.inj (congrArg Prod.fst heq)
    · apply ZMod.val_injective modulus
      exact Int.ofNat.inj (congrArg Prod.snd heq)
  let full : ℤ × ℤ → ℝ := fun pair ↦
    first pair.1 * middle pair.2 * last (progressionReflection pair.1 pair.2)
  have hsum : ∑' pair, full pair = ∑ pair : ZMod modulus × ZMod modulus, full (liftPair pair) := by
    refine (tsum_eq_sum (s := univ.image liftPair) ?_).trans
      (sum_image (fun _ _ _ _ heq ↦ hlift heq))
    intro pair hout
    by_contra hfull
    have hf : first pair.1 ≠ 0 := fun hz ↦ hfull (by simp [full, hz])
    have hm : middle pair.2 ≠ 0 := fun hz ↦ hfull (by simp [full, hz])
    obtain ⟨hf₀, hf₁⟩ := hsupport first (by simp) pair.1 hf
    obtain ⟨hm₀, hm₁⟩ := hsupport middle (by simp) pair.2 hm
    apply hout
    exact mem_image.mpr ⟨((pair.1 : ZMod modulus), (pair.2 : ZMod modulus)), mem_univ _,
      Prod.ext (val_intCast_eq_of_mem_Ico hf₀ (by omega))
        (val_intCast_eq_of_mem_Ico hm₀ (by omega))⟩
  have hterm (leftEntry middleEntry : ZMod modulus) :
      full (liftPair (leftEntry, middleEntry)) = first leftEntry.val * middle middleEntry.val *
        last (middleEntry + middleEntry - leftEntry : ZMod modulus).val := by
    change first leftEntry.val * middle middleEntry.val *
      last (progressionReflection (leftEntry.val : ℤ) (middleEntry.val : ℤ)) = _
    by_cases hf : first leftEntry.val = 0
    · simp only [hf, zero_mul]
    by_cases hm : middle middleEntry.val = 0
    · simp only [hm, mul_zero, zero_mul]
    have hfbound := (hsupport first (by simp) _ hf).2
    have hmbound := (hsupport middle (by simp) _ hm).2
    let reflected : ℤ := progressionReflection (leftEntry.val : ℤ) (middleEntry.val : ℤ)
    have hcast : (reflected : ZMod modulus) = middleEntry + middleEntry - leftEntry := by
      simp only [reflected, progressionReflection, Int.cast_sub, Int.cast_add, Int.cast_natCast,
        ZMod.natCast_zmod_val]
    have hbounds : -(modulus : ℤ) < reflected ∧ reflected < modulus := by
      dsimp only [reflected, progressionReflection]
      omega
    by_cases hr : 0 ≤ reflected
    · rw [← hcast, val_intCast_eq_of_mem_Ico hr hbounds.2]
    · have hz : last reflected = 0 := by
        by_contra hne
        exact hr (hsupport last (by simp) _ hne).1
      have hres : ((reflected : ZMod modulus).val : ℤ) = reflected + modulus := by
        rw [ZMod.val_intCast, Int.emod_eq_add_self_emod,
          Int.emod_eq_of_lt (by omega) (by omega)]
      have hzr : last ((middleEntry + middleEntry - leftEntry : ZMod modulus).val : ℤ) = 0 := by
        rw [← hcast, hres]
        by_contra hne
        have hspan := (hsupport last (by simp) _ hne).2
        dsimp only [reflected, progressionReflection] at hspan
        omega
      change _ * _ * last reflected = _
      simp only [hz, hzr, mul_zero]
  rw [progressionCount]
  change (((∑' pair, full pair) / scale ^ 2 : ℝ) : ℂ) = _
  rw [hsum, Fintype.sum_prod_type]
  simp only [hterm, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sum, Complex.ofReal_mul,
    ZMod.progressionAverage]
  by_cases hscale : scale = 0
  · simp [hscale]
  have hs : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale
  have hm : (modulus : ℂ) ≠ 0 := NeZero.ne _
  field_simp

@[expose]
noncomputable def progressionModulus (length : ℕ) (scale : ℝ) : ℕ :=
  ⌈(length : ℝ) * scale⌉₊ + 1

scoped instance (length : ℕ) (scale : ℝ) : NeZero (progressionModulus length scale) :=
  ⟨Nat.succ_ne_zero _⟩

theorem tendsto_progressionModulus_div (length : ℕ) {scale : ℕ → ℝ}
    (hscale : ∀ index, 0 < scale index) (hdiverge : Tendsto scale atTop atTop) :
    Tendsto (fun index ↦ (progressionModulus length (scale index) : ℝ) / scale index)
      atTop (𝓝 (length : ℝ)) := by
  have hinv : Tendsto (fun index ↦ (scale index)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdiverge
  have hupper : Tendsto (fun index ↦ (length : ℝ) + 2 * (scale index)⁻¹)
      atTop (𝓝 (length : ℝ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hinv.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro index
    rw [le_div_iff₀ (hscale index), progressionModulus, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (by linarith)
  · intro index
    rw [div_le_iff₀ (hscale index), progressionModulus, Nat.cast_add, Nat.cast_one,
      add_mul, mul_assoc, inv_mul_cancel₀ (hscale index).ne', mul_one]
    have hceil := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg length) (hscale index).le)
    linarith

theorem four_mul_lt_progressionModulus {length : ℕ} {scale upper : ℝ} {entry : ℤ}
    (hscale : 0 < scale) (hlength : 4 * upper < length) (hentry : (entry : ℝ) / scale ≤ upper) :
    4 * entry < progressionModulus length scale := by
  have hlt : 4 * (entry : ℝ) < (progressionModulus length scale : ℝ) := calc
    4 * (entry : ℝ) ≤ (4 * upper) * scale := by
      have := (div_le_iff₀ hscale).mp hentry
      linarith
    _ < (length : ℝ) * scale := mul_lt_mul_of_pos_right hlength hscale
    _ ≤ _ := by
      rw [progressionModulus, Nat.cast_add, Nat.cast_one]
      exact (Nat.le_ceil _).trans (by linarith)
  exact_mod_cast hlt

end Erdos197

namespace ZMod

open _root_.ZMod

variable {modulus : ℕ} [NeZero modulus]

noncomputable def rankedDftFrequency (weight : ZMod modulus → ℂ) : Fin modulus ≃ ZMod modulus :=
  (Tuple.sort (fun rank ↦ -‖normalizedDft weight (finEquiv modulus rank)‖)).trans
    (finEquiv modulus).toEquiv

theorem antitone_norm_normalizedDft_rankedDftFrequency (weight : ZMod modulus → ℂ) :
    Antitone (fun rank ↦ ‖normalizedDft weight (rankedDftFrequency weight rank)‖) := by
  intro lower upper horder
  exact neg_le_neg_iff.mp
    (Tuple.monotone_sort (fun rank ↦ -‖normalizedDft weight (finEquiv modulus rank)‖) horder)

end ZMod

namespace Erdos197

@[expose]
noncomputable def progressionSpectralSeed {Label : Type*} (scale : ℕ → ℝ)
    (label : ℕ → Label → ℤ → ℝ) (length : ℕ) (tag : Label) (rank index : ℕ) :
    AddCircle (1 : ℝ) :=
  let modulus := progressionModulus length (scale index)
  if hrank : rank < modulus then
    ZMod.toAddCircle (ZMod.rankedDftFrequency (fun entry : ZMod modulus ↦
      (label index tag entry.val : ℂ)) ⟨rank, hrank⟩)
  else 0

theorem exists_progressionSpectralSeed_coordinates {Label : Type*} [Countable Label]
    (scale : ℕ → ℝ) (label : ℕ → Label → ℤ → ℝ) (prescribed : ℕ → PhaseProduct) :
    ∃ (raw : ℕ → PhaseProduct) (coordinate : ℕ ⊕ (ℕ × Label × ℕ) → ℕ),
      Function.Injective coordinate ∧
      (∀ index original, raw index (coordinate (.inl original)) = prescribed index original) ∧
      (∀ index length tag rank, raw index (coordinate (.inr (length, tag, rank))) =
        progressionSpectralSeed scale label length tag rank index) := by
  obtain ⟨coordinate, hinj⟩ := Countable.exists_injective_nat (ℕ ⊕ (ℕ × Label × ℕ))
  let seed (index : ℕ) : ℕ ⊕ (ℕ × Label × ℕ) → AddCircle (1 : ℝ) :=
    Sum.elim (prescribed index) (fun triple ↦
      progressionSpectralSeed scale label triple.1 triple.2.1 triple.2.2 index)
  refine ⟨fun index ↦ Function.extend coordinate (seed index) (fun _ ↦ 0), coordinate, hinj,
    fun index original ↦ hinj.extend_apply _ _ (.inl original),
    fun index length tag rank ↦ hinj.extend_apply _ _ (.inr (length, tag, rank))⟩

end Erdos197

end Submission.Obl.E197__full_extension_of_dyadic_samples.Limit
