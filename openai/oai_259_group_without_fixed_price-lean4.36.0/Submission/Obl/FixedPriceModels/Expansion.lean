import Submission.Obl.FixedPriceModels.RandomModel
import Submission.Obl.FixedPriceModels.PermutationCounts
import Submission.Obl.FixedPriceModels.Binomial
import Submission.Obl.FixedPriceModels.Estimates
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin

set_option maxRecDepth 10000

/-! # Small-set expansion in the uniform permutation model -/

namespace Submission.Obl.FixedPriceModels

open scoped BigOperators Classical

/-- A uniform permutation sends a selected set into C with the expected bound. -/
theorem probability_finset_mapsTo_le {n : ℕ} (T C : Finset (Fin n)) :
    probability (fun p : Equiv.Perm (Fin n) => ∀ x ∈ T, p x ∈ C) ≤
      ((C.card : ℝ) / n) ^ T.card := by
  classical
  let a : T ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : probability (fun p : Equiv.Perm (Fin n) => ∀ x ∈ T, p x ∈ C) =
      probability (fun p : Equiv.Perm (Fin n) => ∀ x : T, p (a x) ∈ C) := by
    apply probability_congr
    intro p
    exact ⟨fun h x => h x x.property, fun h x hx => h ⟨x, hx⟩⟩
  rw [heq]
  simpa using probability_mapsTo_le a C

/-- The 99 nonidentity columns are independent. -/
theorem probability_columns {n : ℕ} (T C : Finset (Fin n)) :
    probability (fun p : Fin 100 → Equiv.Perm (Fin n) =>
      ∀ i : Fin 100, i ≠ 0 → ∀ x ∈ T, p i x ∈ C) =
      probability (fun τ : Equiv.Perm (Fin n) => ∀ x ∈ T, τ x ∈ C) ^ 99 := by
  classical
  rw [probability_forall_pi (fun (i : Fin 100) (τ : Equiv.Perm (Fin n)) =>
    i ≠ 0 → ∀ x ∈ T, τ x ∈ C)]
  rw [Fin.prod_univ_succ]
  have hzero : probability
      (fun τ : Equiv.Perm (Fin n) => (0 : Fin 100) ≠ 0 → ∀ x ∈ T, τ x ∈ C) = 1 := by
    simp [probability]
  rw [hzero, one_mul]
  have heq (i : Fin 99) :
      probability (fun τ : Equiv.Perm (Fin n) => i.succ ≠ 0 → ∀ x ∈ T, τ x ∈ C) =
        probability (fun τ : Equiv.Perm (Fin n) => ∀ x ∈ T, τ x ∈ C) := by
    apply probability_congr
    intro τ
    exact ⟨fun h => h (Fin.succ_ne_zero i), fun h _ => h⟩
  simp_rw [heq]
  simp

/-- The finite column-neighborhood of a set of rows. -/
noncomputable def neighbors {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    Finset (Fin n) := by
  classical
  exact T.biUnion (fun z => Finset.univ.image (fun i : Fin 100 => σ ((rowLetter i)⁻¹) z))

@[simp] theorem mem_neighbors {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) (T : Finset (Fin n)) (v : Fin n) :
    v ∈ neighbors σ T ↔ ∃ z ∈ T, ∃ i : Fin 100, σ ((rowLetter i)⁻¹) z = v := by
  classical
  simp [neighbors]

@[simp] theorem neighbors_card {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    (neighbors σ T).card = Set.ncard
      {v : Fin n | ∃ z ∈ T, ∃ i : Fin 100, σ ((rowLetter i)⁻¹) z = v} := by
  classical
  rw [← Set.ncard_coe_finset]
  congr 1
  ext v
  exact mem_neighbors σ T v

theorem subset_neighbors {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    T ⊆ neighbors σ T := by
  intro v hv
  exact (mem_neighbors σ T v).mpr ⟨v, hv, 0, by simp⟩

/-- Every nonexpanding set is contained in a candidate column set T∪D
with precisely 95 extra columns. -/
theorem expansion_failure_witness {n : ℕ}
    (σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (hbad : (neighbors σ T).card ≤ 96 * T.card) (hsize : 96 * T.card ≤ n) :
    ∃ D ∈ Finset.powersetCard (95 * T.card) (Finset.univ : Finset (Fin n)),
      ∀ x ∈ T, ∀ i : Fin 100, σ ((rowLetter i)⁻¹) x ∈ T ∪ D := by
  classical
  obtain ⟨C, hNC, hCuniv, hCcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (neighbors σ T)) hbad (by simpa using hsize)
  have hTC : T ⊆ C := (subset_neighbors σ T).trans hNC
  refine ⟨C \ T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
  · rw [Finset.card_sdiff_of_subset hTC, hCcard]
    omega
  · intro x hx i
    have hcol : σ ((rowLetter i)⁻¹) x ∈ C :=
      hNC ((mem_neighbors σ T _).mpr ⟨x, hx, i, rfl⟩)
    by_cases hT : σ ((rowLetter i)⁻¹) x ∈ T
    · exact Finset.mem_union.mpr (Or.inl hT)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hcol, hT⟩))

/-- One prescribed pair T,D has exponentially small containment probability. -/
theorem probability_columns_le {n s : ℕ} (T D : Finset (Fin n))
    (hT : T.card = s) (hD : D.card = 95 * s) :
    probability (fun p : Fin 100 → Equiv.Perm (Fin n) =>
      ∀ i : Fin 100, i ≠ 0 → ∀ x ∈ T, p i x ∈ T ∪ D) ≤
        ((96 : ℝ) * s / n) ^ (99 * s) := by
  classical
  have hcard : (T ∪ D).card ≤ 96 * s := by
    have := Finset.card_union_le T D
    omega
  have hcardreal : ((T ∪ D).card : ℝ) ≤ 96 * s := by exact_mod_cast hcard
  have hsingle : probability (fun τ : Equiv.Perm (Fin n) => ∀ x ∈ T, τ x ∈ T ∪ D) ≤
      ((96 : ℝ) * s / n) ^ s := by
    apply (probability_finset_mapsTo_le T (T ∪ D)).trans
    rw [hT]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hcardreal (Nat.cast_nonneg n)) s
  rw [probability_columns]
  calc
    _ ≤ (((96 : ℝ) * s / n) ^ s) ^ 99 :=
      pow_le_pow_left₀ (probability_nonneg _) hsingle 99
    _ = ((96 : ℝ) * s / n) ^ (99 * s) := by
      rw [← pow_mul, Nat.mul_comm s 99]

/-- Union bound over all bad sets of one prescribed cardinality. -/
theorem probability_expansion_size_le (n s : ℕ) (hsize : 96 * s ≤ n) :
    probability (fun p : Fin 100 → Equiv.Perm (Fin n) =>
      ∃ T : Finset (Fin n), T.card = s ∧ (neighbors (randomModel p) T).card ≤ 96 * s) ≤
      (n.choose s : ℝ) * (n.choose (95 * s) : ℝ) *
        ((96 : ℝ) * s / n) ^ (99 * s) := by
  classical
  let TS := Finset.powersetCard s (Finset.univ : Finset (Fin n))
  let DS := Finset.powersetCard (95 * s) (Finset.univ : Finset (Fin n))
  have hsub : probability (fun p : Fin 100 → Equiv.Perm (Fin n) =>
      ∃ T : Finset (Fin n), T.card = s ∧ (neighbors (randomModel p) T).card ≤ 96 * s) ≤
      probability (fun p : Fin 100 → Equiv.Perm (Fin n) =>
        ∃ T ∈ TS, ∃ D ∈ DS,
          ∀ i : Fin 100, i ≠ 0 → ∀ x ∈ T, p i x ∈ T ∪ D) := by
    apply probability_mono
    intro p hp
    obtain ⟨T, hTcard, hbad⟩ := hp
    obtain ⟨D, hD, hcol⟩ := expansion_failure_witness (randomModel p) T
      (by simpa only [hTcard] using hbad) (by simpa only [hTcard] using hsize)
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩,
      D, by simpa only [DS, hTcard] using hD, ?_⟩
    intro i hi x hx
    simpa only [randomModel_row_ne_zero p hi] using hcol x hx i
  apply hsub.trans
  apply (probability_exists_le TS (fun T (p : Fin 100 → Equiv.Perm (Fin n)) => ∃ D ∈ DS,
    ∀ i : Fin 100, i ≠ 0 → ∀ x ∈ T, p i x ∈ T ∪ D)).trans
  calc
    _ ≤ ∑ T ∈ TS, ∑ D ∈ DS, ((96 : ℝ) * s / n) ^ (99 * s) := by
      apply Finset.sum_le_sum
      intro T hT
      apply (probability_exists_le DS (fun D (p : Fin 100 → Equiv.Perm (Fin n)) =>
        ∀ i : Fin 100, i ≠ 0 → ∀ x ∈ T, p i x ∈ T ∪ D)).trans
      apply Finset.sum_le_sum
      intro D hD
      exact probability_columns_le T D (Finset.mem_powersetCard.mp hT).2
        (Finset.mem_powersetCard.mp hD).2
    _ = (n.choose s : ℝ) * (n.choose (95 * s) : ℝ) *
        ((96 : ℝ) * s / n) ^ (99 * s) := by
      simp [TS, DS, Finset.card_powersetCard, mul_assoc]

/-- The admissible positive sizes of small sets of rows. -/
noncomputable def smallSizes (α : ℝ) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + 1)).filter (fun s => 0 < s ∧ (s : ℝ) ≤ α * (n : ℝ))

@[simp] theorem mem_smallSizes {α : ℝ} {n s : ℕ} :
    s ∈ smallSizes α n ↔ s ≤ n ∧ 0 < s ∧ (s : ℝ) ≤ α * (n : ℝ) := by
  simp only [smallSizes, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- The probability of expansion failure is bounded by the cubic-geometric sum. -/
theorem probability_not_expands_le (α : ℝ) (hα : α < 1 / 200)
    (n : ℕ) (hn : 0 < n) :
    probability (fun p : Fin 100 → Equiv.Perm (Fin n) => ¬ Expands α (randomModel p)) ≤
      ∑ s ∈ smallSizes α n, (expansionConstant * ((s : ℝ) / n) ^ 3) ^ s := by
  classical
  have hsub : probability
      (fun p : Fin 100 → Equiv.Perm (Fin n) => ¬ Expands α (randomModel p)) ≤
      probability (fun p : Fin 100 → Equiv.Perm (Fin n) =>
        ∃ s ∈ smallSizes α n, ∃ T : Finset (Fin n),
          T.card = s ∧ (neighbors (randomModel p) T).card ≤ 96 * s) := by
    apply probability_mono
    intro p hp
    unfold Expands at hp
    push Not at hp
    obtain ⟨T, hTpos, hTsize, hbad⟩ := hp
    refine ⟨T.card, mem_smallSizes.mpr ⟨by simpa using Finset.card_le_univ T,
      by omega, hTsize⟩, T, rfl, ?_⟩
    simpa only [neighbors_card] using hbad
  apply hsub.trans
  apply (probability_exists_le (smallSizes α n) (fun s (p : Fin 100 → Equiv.Perm (Fin n)) =>
    ∃ T : Finset (Fin n), T.card = s ∧ (neighbors (randomModel p) T).card ≤ 96 * s)).trans
  apply Finset.sum_le_sum
  intro s hs
  obtain ⟨hsn, hspos, hssize⟩ := mem_smallSizes.mp hs
  have h96 : 96 * s ≤ n := by
    have h96α : (96 : ℝ) * α ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right h96α
      (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hreal : (96 : ℝ) * s ≤ n := by nlinarith
    exact_mod_cast hreal
  exact (probability_expansion_size_le n s h96).trans
    (expansion_coefficient_bound n s hn hspos)

/-- Expansion holds with probability tending to one. -/
theorem expansion_probability_tendsto_zero (α : ℝ) (hαpos : 0 ≤ α)
    (hαsmall : α < 1 / 200) (hq : expansionConstant * α ^ 3 < 1) :
    Filter.Tendsto (fun n : ℕ => probability
      (fun p : Fin 100 → Equiv.Perm (Fin n) => ¬ Expands α (randomModel p)))
      Filter.atTop (nhds 0) := by
  have hsum := expansion_sum_tendsto_zero expansionConstant α (by
    unfold expansionConstant
    positivity) hαpos hq (smallSizes α)
    (fun n s hs => ⟨(mem_smallSizes.mp hs).2.1, (mem_smallSizes.mp hs).2.2⟩)
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => probability_nonneg _) ?_ hsum
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact probability_not_expands_le α hαsmall n hn

/-- One positive alpha works for the expansion part of Proposition 5.2. -/
theorem exists_expansion_scale : ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧
    Filter.Tendsto (fun n : ℕ => probability
      (fun p : Fin 100 → Equiv.Perm (Fin n) => ¬ Expands α (randomModel p)))
      Filter.atTop (nhds 0) := by
  obtain ⟨α, hαpos, hαsmall, hq⟩ := exists_small_alpha expansionConstant (by
    unfold expansionConstant
    positivity)
  refine ⟨α, hαpos, hαsmall, expansion_probability_tendsto_zero α hαpos.le hαsmall ?_⟩
  linarith

end Submission.Obl.FixedPriceModels
