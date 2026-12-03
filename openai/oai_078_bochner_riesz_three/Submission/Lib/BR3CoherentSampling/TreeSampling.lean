/-
Adapted from: here:o191
Own finite coherent sampling proof, session x0712, commits c9b2f43 through
3691e05. Original file: Submission/Obl/br3_rw_lower_edge_fine_collision/TreeSampling.lean.
Only module and namespace paths changed for this shared library.
-/
import Submission.Lib.BR3AffineGain.SamplingCore.Finite

namespace Submission.Lib.BR3CoherentSampling.TreeSampling

open Finset
open Submission.Lib.BR3AffineGain.SamplingCore

variable {X : Type*} [DecidableEq X]

private theorem weight_insert_selected (G W : Finset X) (p : ℝ) (a : X)
    (ha : a ∉ G) (hW : W ⊆ G) :
    weight (insert a G) p (insert a W) = p * weight G p W := by
  have haW : a ∉ W := fun h => ha (hW h)
  simp only [weight, card_insert_of_notMem ha, card_insert_of_notMem haW,
    Nat.add_sub_add_right, pow_succ]
  ring

private theorem weight_insert_unselected (G W : Finset X) (p : ℝ) (a : X)
    (ha : a ∉ G) (hW : W ⊆ G) :
    weight (insert a G) p W = (1 - p) * weight G p W := by
  have hc := card_le_card hW
  have hn : G.card + 1 - W.card = G.card - W.card + 1 := by omega
  simp only [weight, card_insert_of_notMem ha, hn, pow_succ]
  ring

/-- The probability that every node in a prescribed finite path is selected. -/
theorem expected_path (G A : Finset X) (hA : A ⊆ G) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W * (if A ⊆ W then 1 else 0)) =
      p ^ A.card := by
  induction G using Finset.induction_on generalizing A with
  | empty =>
    have hAz : A = ∅ := subset_empty.mp hA
    subst A
    simp [weight]
  | @insert a G ha ih =>
    rw [sum_powerset_insert ha]
    by_cases haA : a ∈ A
    · have hAG : A.erase a ⊆ G := by
        intro x hx
        have hxA := (mem_erase.mp hx).2
        rcases mem_insert.mp (hA hxA) with hxa | hxG
        · exact False.elim ((mem_erase.mp hx).1 hxa)
        · exact hxG
      have hzero : (∑ W ∈ G.powerset,
          weight (insert a G) p W * (if A ⊆ W then 1 else 0)) = 0 := by
        apply sum_eq_zero
        intro W hW
        have hnot : ¬ A ⊆ W := fun hh => ha ((mem_powerset.mp hW) (hh haA))
        simp [hnot]
      rw [hzero, zero_add]
      have heq : (∑ W ∈ G.powerset,
          weight (insert a G) p (insert a W) * (if A ⊆ insert a W then 1 else 0)) =
          p * ∑ W ∈ G.powerset, weight G p W *
            (if A.erase a ⊆ W then 1 else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro W hW
        rw [weight_insert_selected G W p a ha (mem_powerset.mp hW)]
        have hiff : A ⊆ insert a W ↔ A.erase a ⊆ W := by
          constructor
          · intro h x hx
            rcases mem_insert.mp (h (mem_erase.mp hx).2) with hxa | hxW
            · exact False.elim ((mem_erase.mp hx).1 hxa)
            · exact hxW
          · intro h x hx
            by_cases hxa : x = a
            · simp [hxa]
            · exact mem_insert_of_mem (h (mem_erase.mpr ⟨hxa, hx⟩))
        simp only [hiff]
        ring
      rw [heq, ih (A.erase a) hAG]
      have hcard : A.card = (A.erase a).card + 1 := by
        exact (card_erase_add_one haA).symm
      rw [hcard, pow_succ]
      ring
    · have hAG : A ⊆ G := by
        intro x hx
        rcases mem_insert.mp (hA hx) with hxa | hxG
        · exact False.elim (haA (hxa ▸ hx))
        · exact hxG
      have hfirst : (∑ W ∈ G.powerset,
          weight (insert a G) p W * (if A ⊆ W then 1 else 0)) =
          (1 - p) * ∑ W ∈ G.powerset, weight G p W *
            (if A ⊆ W then 1 else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro W hW
        rw [weight_insert_unselected G W p a ha (mem_powerset.mp hW)]
        ring
      have hsecond : (∑ W ∈ G.powerset,
          weight (insert a G) p (insert a W) * (if A ⊆ insert a W then 1 else 0)) =
          p * ∑ W ∈ G.powerset, weight G p W *
            (if A ⊆ W then 1 else 0) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro W hW
        rw [weight_insert_selected G W p a ha (mem_powerset.mp hW)]
        have hiff : A ⊆ insert a W ↔ A ⊆ W := by
          constructor
          · intro h x hx
            rcases mem_insert.mp (h hx) with hxa | hxW
            · exact False.elim (haA (hxa ▸ hx))
            · exact hxW
          · exact fun h => h.trans (subset_insert a W)
        simp only [hiff]
        ring
      rw [hfirst, hsecond, ih A hAG]
      ring

variable {Y : Type*}

/-- Objects are retained together whenever their finite sets of required nodes
are contained in the same global sample. -/
def mass (S : Finset Y) (f : Y → ℝ) (path : Y → Finset X) (W : Finset X) : ℝ :=
  ∑ y ∈ S, f y * (if path y ⊆ W then 1 else 0)

theorem expected_mass (G : Finset X) (S : Finset Y) (f : Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W * mass S f path W) =
      ∑ y ∈ S, f y * p ^ (path y).card := by
  simp only [mass, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  calc
    _ = f y * ∑ W ∈ G.powerset, weight G p W *
        (if path y ⊆ W then 1 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      ring
    _ = _ := by rw [expected_path G (path y) (hpath y hy) p]

theorem expected_mass_of_length (G : Finset X) (S : Finset Y) (f : Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G)
    (n : ℕ) (hlen : ∀ y ∈ S, (path y).card = n) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W * mass S f path W) =
      p ^ n * ∑ y ∈ S, f y := by
  rw [expected_mass G S f path hpath p, mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [hlen y hy, mul_comm]

/-- The exact second moment retains the shared part of the two paths;
the node selections are independent, while the objects need not be. -/
theorem expected_mass_sq (G : Finset X) (S : Finset Y) (f : Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W * (mass S f path W) ^ 2) =
      ∑ y ∈ S, ∑ z ∈ S, f y * f z * p ^ (path y ∪ path z).card := by
  have hsquare (W : Finset X) : (mass S f path W) ^ 2 =
      ∑ y ∈ S, ∑ z ∈ S, f y * f z *
        (if path y ∪ path z ⊆ W then 1 else 0) := by
    rw [pow_two]
    simp only [mass, sum_mul, mul_sum]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro z _
    simp only [union_subset_iff]
    by_cases hy : path y ⊆ W <;> by_cases hz : path z ⊆ W <;> simp [hy, hz] <;> ring
  simp_rw [hsquare, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  calc
    _ = (f y * f z) * ∑ W ∈ G.powerset, weight G p W *
        (if path y ∪ path z ⊆ W then 1 else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro W _
      ring
    _ = _ := by
      rw [expected_path G (path y ∪ path z)
        (union_subset (hpath y hy) (hpath z hz)) p]

/-- Equal path lengths turn the covariance into precisely the inverse
selection weight of their common prefix. -/
theorem expected_mass_sq_of_length (G : Finset X) (S : Finset Y) (f : Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G)
    (n : ℕ) (hlen : ∀ y ∈ S, (path y).card = n)
    {p : ℝ} (hp : 0 < p) :
    (∑ W ∈ G.powerset, weight G p W * (mass S f path W) ^ 2) =
      p ^ (2 * n) * ∑ y ∈ S, ∑ z ∈ S,
        f y * f z / p ^ (path y ∩ path z).card := by
  rw [expected_mass_sq G S f path hpath p, mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [mul_sum]
  apply sum_congr rfl
  intro z hz
  have hcard : (path y ∪ path z).card + (path y ∩ path z).card = 2 * n := by
    rw [card_union_add_card_inter, hlen y hy, hlen z hz]
    omega
  have hpne : p ^ (path y ∩ path z).card ≠ 0 := pow_ne_zero _ hp.ne'
  rw [← mul_div_assoc]
  apply (eq_div_iff hpne).mpr
  rw [mul_assoc, ← pow_add, hcard]
  ring

/-- Prefix population bounds control the covariance of coherent thinning.
For a source of dimension `c`, `q` is the population decay per block and
`p` is the probability of retaining each block; their ratio is the decay
corresponding to the remaining positive dimension. -/
theorem expected_mass_sq_le_prefix (G : Finset X) (S : Finset Y) (f : Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G)
    (n : ℕ) (hlen : ∀ y ∈ S, (path y).card = n)
    {p q C M : ℝ} (hp : 0 < p) (hf : ∀ y ∈ S, 0 ≤ f y)
    (hmass : ∑ y ∈ S, f y = M)
    (hprefix : ∀ y ∈ S, ∀ k, k ≤ n →
      (∑ z ∈ S.filter (fun z => k ≤ (path y ∩ path z).card), f z) ≤
        C * q ^ k * M) :
    (∑ W ∈ G.powerset, weight G p W * (mass S f path W) ^ 2) ≤
      p ^ (2 * n) * (C * M ^ 2 * ∑ k ∈ range (n + 1), (q / p) ^ k) := by
  have hrow (y : Y) (hy : y ∈ S) :
      (∑ z ∈ S, f z / p ^ (path y ∩ path z).card) ≤
        C * M * ∑ k ∈ range (n + 1), (q / p) ^ k := by
    calc
      _ ≤ ∑ z ∈ S, ∑ k ∈ range (n + 1),
          if k ≤ (path y ∩ path z).card then f z / p ^ k else 0 := by
        apply sum_le_sum
        intro z hz
        have hfz := hf z hz
        have hbound : (path y ∩ path z).card ≤ n :=
          (card_le_card inter_subset_left).trans (hlen y hy).le
        have hk : (path y ∩ path z).card ∈ range (n + 1) := mem_range.mpr (by omega)
        have hs := single_le_sum
          (s := range (n + 1))
          (f := fun k => if k ≤ (path y ∩ path z).card then f z / p ^ k else 0)
          (fun k _ => by split_ifs <;> positivity) hk
        simpa using hs
      _ = ∑ k ∈ range (n + 1),
          (∑ z ∈ S.filter (fun z => k ≤ (path y ∩ path z).card), f z) / p ^ k := by
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        simp only [sum_filter, sum_div]
        apply sum_congr rfl
        intro z _
        split_ifs <;> simp
      _ ≤ ∑ k ∈ range (n + 1), (C * q ^ k * M) / p ^ k := by
        apply sum_le_sum
        intro k hk
        exact div_le_div_of_nonneg_right
          (hprefix y hy k (by have := mem_range.mp hk; omega)) (pow_nonneg hp.le _)
      _ = C * M * ∑ k ∈ range (n + 1), (q / p) ^ k := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k _
        rw [div_pow]
        ring
  rw [expected_mass_sq_of_length G S f path hpath n hlen hp]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
  calc
    _ = ∑ y ∈ S, f y * ∑ z ∈ S, f z / p ^ (path y ∩ path z).card := by
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    _ ≤ ∑ y ∈ S, f y * (C * M * ∑ k ∈ range (n + 1), (q / p) ^ k) :=
      sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left (hrow y hy) (hf y hy))
    _ = _ := by rw [← sum_mul, hmass]; ring

/-- The common-prefix potential of a weighted population. -/
theorem prefix_energy_le (G : Finset X) (S : Finset Y) (f : Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G)
    (n : ℕ) (hlen : ∀ y ∈ S, (path y).card = n)
    {r q C M : ℝ} (hr : 0 < r) (hf : ∀ y ∈ S, 0 ≤ f y)
    (hmass : ∑ y ∈ S, f y = M)
    (hprefix : ∀ y ∈ S, ∀ k, k ≤ n →
      (∑ z ∈ S.filter (fun z => k ≤ (path y ∩ path z).card), f z) ≤
        C * q ^ k * M) :
    (∑ y ∈ S, ∑ z ∈ S, f y * f z / r ^ (path y ∩ path z).card) ≤
      C * M ^ 2 * ∑ k ∈ range (n + 1), (q / r) ^ k := by
  have hh := expected_mass_sq_le_prefix G S f path hpath n hlen hr hf hmass hprefix
  rw [expected_mass_sq_of_length G S f path hpath n hlen hr] at hh
  exact (mul_le_mul_iff_right₀ (pow_pos hr (2 * n))).mp hh

/-- The same coherent selection can test an arbitrary nonnegative pair
potential, not only the square of the selected mass. -/
theorem expected_pair_mass (G : Finset X) (S : Finset Y) (K : Y → Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G) (p : ℝ) :
    (∑ W ∈ G.powerset, weight G p W *
      (∑ y ∈ S, ∑ z ∈ S, K y z * (if path y ∪ path z ⊆ W then 1 else 0))) =
      ∑ y ∈ S, ∑ z ∈ S, K y z * p ^ (path y ∪ path z).card := by
  have hh := expected_mass G (S.product S) (fun yz => K yz.1 yz.2)
    (fun yz => path yz.1 ∪ path yz.2) (by
      intro yz hyz
      obtain ⟨hy, hz⟩ := mem_product.mp hyz
      exact union_subset (hpath yz.1 hy) (hpath yz.2 hz)) p
  simpa only [mass, product_eq_sprod, sum_product] using hh

/-- The selected critical potential is linear in the tree depth. Choosing
the remaining-dimension decay `r=q/p` cancels the sampling covariance against
the source population decay `q` exactly. -/
theorem expected_critical_energy_le (G : Finset X) (S : Finset Y) (f : Y → ℝ)
    (path : Y → Finset X) (hpath : ∀ y ∈ S, path y ⊆ G)
    (n : ℕ) (hlen : ∀ y ∈ S, (path y).card = n)
    {p q C M : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hf : ∀ y ∈ S, 0 ≤ f y) (hmass : ∑ y ∈ S, f y = M)
    (hprefix : ∀ y ∈ S, ∀ k, k ≤ n →
      (∑ z ∈ S.filter (fun z => k ≤ (path y ∩ path z).card), f z) ≤
        C * q ^ k * M) :
    (∑ W ∈ G.powerset, weight G p W *
      (∑ y ∈ S, ∑ z ∈ S, (f y * f z / (q / p) ^ (path y ∩ path z).card) *
        (if path y ∪ path z ⊆ W then 1 else 0))) ≤
      p ^ (2 * n) * (C * M ^ 2 * (n + 1)) := by
  rw [expected_pair_mass G S _ path hpath p]
  have heq : (∑ y ∈ S, ∑ z ∈ S,
      (f y * f z / (q / p) ^ (path y ∩ path z).card) *
        p ^ (path y ∪ path z).card) =
      p ^ (2 * n) * ∑ y ∈ S, ∑ z ∈ S,
        f y * f z / q ^ (path y ∩ path z).card := by
    rw [mul_sum]
    apply sum_congr rfl
    intro y hy
    rw [mul_sum]
    apply sum_congr rfl
    intro z hz
    have hcard : (path y ∪ path z).card + (path y ∩ path z).card = 2 * n := by
      rw [card_union_add_card_inter, hlen y hy, hlen z hz]
      omega
    have hpadd : p ^ (path y ∪ path z).card * p ^ (path y ∩ path z).card =
        p ^ (2 * n) := by rw [← pow_add, hcard]
    calc
      _ = (f y * f z * (p ^ (path y ∪ path z).card *
          p ^ (path y ∩ path z).card)) / q ^ (path y ∩ path z).card := by
        rw [div_pow, div_div_eq_mul_div]
        ring
      _ = _ := by rw [hpadd]; ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hp.le _)
  have hh := prefix_energy_le G S f path hpath n hlen hq hf hmass hprefix
  simpa only [div_self hq.ne', one_pow, sum_const, card_range, nsmul_eq_mul,
    mul_one, Nat.cast_add, Nat.cast_one] using hh

end Submission.Lib.BR3CoherentSampling.TreeSampling
