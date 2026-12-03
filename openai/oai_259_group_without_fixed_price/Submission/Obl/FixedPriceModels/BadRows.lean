import Submission.Obl.FixedPriceModels.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Field

/-!
# Short fixed-point witnesses for bad rows

Every repeated column or pair of overlapping rows is witnessed by one
nonidentity word in a fixed finite set of words of length at most four.
-/

set_option maxRecDepth 2048

namespace Submission.Obl.FixedPriceModels

theorem rowLetter_injective : Function.Injective rowLetter := by
  intro i j h
  by_cases hi : i = 0
  · subst i
    by_contra hj
    simp [rowLetter, Ne.symm hj] at h
  · by_cases hj : j = 0
    · subst j
      simp [rowLetter, hi] at h
    · exact FreeGroup.of_injective (by simpa [rowLetter, hi, hj] using h)

/-- The exponent sum of a selected generator. -/
def exponent (a : Fin 100) : FreeGroup (Fin 100) →* Multiplicative ℤ :=
  FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = a then 1 else 0))

@[simp] theorem exponent_rowLetter (a i : Fin 100) (ha : a ≠ 0) :
    (exponent a (rowLetter i)).toAdd = if i = a then 1 else 0 := by
  by_cases hi : i = 0
  · subst i
    simp [rowLetter, Ne.symm ha]
  · simp [rowLetter, hi, exponent]

/-- Alternating four-letter words arising from distinct shared columns
cannot be the identity. An exponent sum already detects them. -/
theorem overlap_word_ne_one (i j k l : Fin 100)
    (hij : i ≠ j) (hil : i ≠ l) (hjk : j ≠ k) (_hkl : k ≠ l) :
    rowLetter i * (rowLetter j)⁻¹ * rowLetter k * (rowLetter l)⁻¹ ≠ 1 := by
  intro h
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 0 := Ne.symm hij
    have he := congrArg (fun g => (exponent j g).toAdd) h
    simp only [map_mul, map_inv, toAdd_mul,
      toAdd_inv, exponent_rowLetter _ _ hj, map_one,
      toAdd_one] at he
    simp only [Ne.symm hj, Ne.symm hjk, if_false, if_true] at he
    split_ifs at he <;> omega
  · have he := congrArg (fun g => (exponent i g).toAdd) h
    simp only [map_mul, map_inv, toAdd_mul,
      toAdd_inv, exponent_rowLetter _ _ hi, map_one,
      toAdd_one] at he
    simp only [Ne.symm hij, Ne.symm hil, if_false, if_true] at he
    split_ifs at he <;> omega

/-- All possible short witnesses, with the identity removed. -/
noncomputable def obstructionWords : Finset (FreeGroup (Fin 100)) := by
  classical
  exact (Finset.univ.image (fun p : Fin 100 × Fin 100 × Fin 100 × Fin 100 =>
    rowLetter p.1 * (rowLetter p.2.1)⁻¹ *
      rowLetter p.2.2.1 * (rowLetter p.2.2.2)⁻¹)).erase 1

@[simp] theorem mem_obstructionWords_ne_one {g : FreeGroup (Fin 100)}
    (hg : g ∈ obstructionWords) : g ≠ 1 := by
  classical
  exact (Finset.mem_erase.mp hg).1

theorem word_mem_obstructionWords (i j k l : Fin 100)
    (h : rowLetter i * (rowLetter j)⁻¹ * rowLetter k * (rowLetter l)⁻¹ ≠ 1) :
    rowLetter i * (rowLetter j)⁻¹ * rowLetter k * (rowLetter l)⁻¹ ∈ obstructionWords := by
  classical
  apply Finset.mem_erase.mpr
  refine ⟨h, Finset.mem_image.mpr ?_⟩
  exact ⟨(i, j, k, l), Finset.mem_univ _, rfl⟩

private theorem move_eq_of_inverse_eq {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n))
    (p q : FreeGroup (Fin 100)) (x y : Fin n)
    (h : σ p⁻¹ x = σ q⁻¹ y) : σ (q * p⁻¹) x = y := by
  have he := congrArg (fun z => σ q z) h
  simpa only [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, Equiv.Perm.one_apply] using he

/-- Rows whose columns repeat or meet another row in two distinct columns. -/
def badRows {n : ℕ} (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) : Set (Fin n) :=
  {v | ¬ Function.Injective (fun i : Fin 100 => σ ((rowLetter i)⁻¹) v) ∨
    ∃ y : Fin n, y ≠ v ∧ 2 ≤ Set.ncard
      (Set.range (fun i : Fin 100 => σ ((rowLetter i)⁻¹) v) ∩
        Set.range (fun i : Fin 100 => σ ((rowLetter i)⁻¹) y))}

/-- A bad row is fixed by a nonidentity word from the finite witness list. -/
theorem badRows_subset_fixed {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) :
    badRows σ ⊆ ⋃ g ∈ obstructionWords, {v : Fin n | σ g v = v} := by
  classical
  intro v hv
  rcases hv with hrepeat | ⟨y, hyv, hoverlap⟩
  · obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hrepeat
    have hne : rowLetter j * (rowLetter i)⁻¹ ≠ 1 := by
      intro h
      exact hij (rowLetter_injective (mul_inv_eq_one.mp h).symm)
    have hmem : rowLetter j * (rowLetter i)⁻¹ ∈ obstructionWords := by
      simpa using word_mem_obstructionWords j i 0 0 (by simpa using hne)
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hmem,
      move_eq_of_inverse_eq σ (rowLetter i) (rowLetter j) v v he⟩⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (by toFinite_tac)).mp (lt_of_lt_of_le (by decide : 1 < 2) hoverlap)
    rcases ha with ⟨⟨i, hia⟩, ⟨k, hka⟩⟩
    rcases hb with ⟨⟨j, hjb⟩, ⟨l, hlb⟩⟩
    have hik := hia.trans hka.symm
    have hjl := hjb.trans hlb.symm
    have hij : i ≠ j := by
      rintro rfl
      exact hab (hia.symm.trans hjb)
    have hkl : k ≠ l := by
      rintro rfl
      exact hab (hka.symm.trans hlb)
    have hik_ne : i ≠ k := by
      rintro rfl
      exact hyv ((σ ((rowLetter i)⁻¹)).injective hik).symm
    have hjl_ne : j ≠ l := by
      rintro rfl
      exact hyv ((σ ((rowLetter j)⁻¹)).injective hjl).symm
    have hmem := word_mem_obstructionWords j l k i
      (overlap_word_ne_one j l k i hjl_ne hij.symm hkl.symm hik_ne.symm)
    have hfix : σ (rowLetter j * (rowLetter l)⁻¹ * rowLetter k *
        (rowLetter i)⁻¹) v = v := by
      calc
        _ = σ (rowLetter j * (rowLetter l)⁻¹)
            (σ (rowLetter k * (rowLetter i)⁻¹) v) := by
          simp only [map_mul, Equiv.Perm.mul_apply]
        _ = σ (rowLetter j * (rowLetter l)⁻¹) y := by
          rw [move_eq_of_inverse_eq σ (rowLetter i) (rowLetter k) v y hik]
        _ = v := move_eq_of_inverse_eq σ (rowLetter l) (rowLetter j) y v hjl.symm
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨hmem, hfix⟩⟩

/-- The number of bad rows is bounded by the sum of their fixed-point witnesses. -/
theorem badRows_ncard_le {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) :
    (badRows σ).ncard ≤ ∑ g ∈ obstructionWords, Set.ncard {v : Fin n | σ g v = v} := by
  exact (Set.ncard_le_ncard (badRows_subset_fixed σ)).trans
    (obstructionWords.set_ncard_biUnion_le _)

/-- Asymptotic freeness forces the fraction of bad rows to tend to zero. -/
theorem badRows_fraction_tendsto_zero (n : ℕ → ℕ)
    (σ : (k : ℕ) → FreeGroup (Fin 100) →* Equiv.Perm (Fin (n k)))
    (hfree : ∀ g : FreeGroup (Fin 100), g ≠ 1 →
      Filter.Tendsto (fun k => fixedFraction (σ k) g) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => ((badRows (σ k)).ncard : ℝ) / (n k : ℝ))
      Filter.atTop (nhds 0) := by
  classical
  have hsum : Filter.Tendsto
      (fun k => ∑ g ∈ obstructionWords, fixedFraction (σ k) g)
      Filter.atTop (nhds 0) := by
    simpa using tendsto_finsetSum obstructionWords
      (fun g hg => hfree g (mem_obstructionWords_ne_one hg))
  apply squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun k => ?_) hsum
  have hc : ((badRows (σ k)).ncard : ℝ) ≤
      ∑ g ∈ obstructionWords, (Set.ncard {v : Fin (n k) | σ k g v = v} : ℝ) := by
    exact_mod_cast badRows_ncard_le (σ k)
  simpa only [fixedFraction, Finset.sum_div] using
    div_le_div_of_nonneg_right hc (Nat.cast_nonneg (n k) : (0 : ℝ) ≤ n k)

end Submission.Obl.FixedPriceModels
