import Submission.Obl.k4_general_parent_projected_layers.GroupCounting
import Submission.Obl.k4_general_parent_projected_layers.FiniteSupport

namespace Submission.Obl.k4_general_parent_projected_layers

open Set MeasureTheory
open Submission.Lib.K4MovingMeshBoxes

abbrev GroupCode := (Fin 2 → ℤ) × (Fin 2 → ℤ)

noncomputable def groupCell {α : Type*} (b : α → Fin 6 → ℝ) (sigma g : ℝ) (h : GroupCode)
    (p : α × ℝ) : Fin 2 → ℤ :=
  projectedCell sigma g ((h.2 0 : ℝ) * g) ((h.2 1 : ℝ) * g) (b p.1) p.2

/-- One original true entry supplies a finite scalar support table in every
projected group, using only two native signal branches. -/
theorem packet_support_table {α : Type*} (b : α → Fin 6 → ℝ) (value : α × ℝ → ℝ)
    (E : Fin 2 → Set (α × ℝ)) (c : Fin 5 → ℝ) (h : GroupCode)
    {K q g chi sigma a t₀ H : ℝ}
    (hK : 1 ≤ K) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g)
    (hc : 0 < chi) (hs : 0 < sigma) (ha : 0 < a) (hH : 0 ≤ H)
    (hcqg : chi ≤ q * g) (hsq : sigma ≤ q) (hc₄ : |c 4| ≤ K)
    (htime : ∀ i p, p ∈ E i → p.2 ∈ Icc (0 : ℝ) 1 ∧ |p.2 - t₀| ≤ q)
    (hfit : ∀ i p, p ∈ E i → baseFit c K q g (b p.1) p.2)
    (hosc : ∀ i p, p ∈ E i → ∀ p', p' ∈ E i →
      group (b p.1) chi g h.1 h.2 → group (b p'.1) chi g h.1 h.2 →
      groupCell b sigma g h p = groupCell b sigma g h p' → |value p - value p'| ≤ H * a) :
    ∃ F : Finset ((Fin 2 → ℤ) × ℤ),
      (F.card : ℝ) * sigma ^ 2 ≤ 512 * K ^ 2 * q ^ 2 * 2 * (2 * H + 5) ∧
      ∀ i p, p ∈ E i → group (b p.1) chi g h.1 h.2 →
        (groupCell b sigma g h p, ⌊value p / a⌋) ∈ F := by
  let D := fun i => E i ∩ {p | group (b p.1) chi g h.1 h.2}
  obtain ⟨F, hF, hmem⟩ := finite_support_of_sets_oscillation D (groupCell b sigma g h) value
    (packetCells c K q g chi sigma t₀ h.1 h.2) ha hH (by
      intro i p hp p' hp' heq
      exact hosc i p hp.1 p' hp'.1 hp.2 hp'.2 heq)
  refine ⟨F, ?_, ?_⟩
  · have hcBound := card_packetCells c (g := g) (chi := chi) (t₀ := t₀) h.1 h.2 hK hq hs hsq
    calc
      _ ≤ (((packetCells c K q g chi sigma t₀ h.1 h.2).card : ℝ) * 2 * (2 * H + 5)) * sigma ^ 2 :=
        mul_le_mul_of_nonneg_right hF (sq_nonneg _)
      _ = ((packetCells c K q g chi sigma t₀ h.1 h.2).card : ℝ) * sigma ^ 2 * (2 * (2 * H + 5)) := by ring
      _ ≤ (512 * K ^ 2 * q ^ 2) * (2 * (2 * H + 5)) :=
        mul_le_mul_of_nonneg_right hcBound (by positivity)
      _ = _ := by ring
  · intro i p hp hgroup
    apply hmem i p ⟨hp, hgroup⟩
    exact mem_packetCells hK hq hq1 hg hc hs hcqg (htime i p hp).1 (htime i p hp).2
      hc₄ (hfit i p hp) hgroup

/-- Tables are set to empty outside the packet's finite compatible menu.
This preserves support at every genuine original occurrence. -/
theorem packet_support_family {α : Type*} (b : α → Fin 6 → ℝ) (value : α × ℝ → ℝ)
    (E : Fin 2 → Set (α × ℝ)) (c : Fin 5 → ℝ)
    {K q g chi sigma a t₀ H : ℝ}
    (hK : 1 ≤ K) (hq : 0 < q) (hq1 : q ≤ 1) (hg : 0 < g) (hg1 : g ≤ 1)
    (hc : 0 < chi) (hs : 0 < sigma) (ha : 0 < a) (hH : 0 ≤ H)
    (hcqg : chi ≤ q * g) (hsq : sigma ≤ q) (hc₁ : |c 1| ≤ K) (hc₄ : |c 4| ≤ K)
    (htime : ∀ i p, p ∈ E i → p.2 ∈ Icc (0 : ℝ) 1 ∧ |p.2 - t₀| ≤ q)
    (hvel : ∀ i p, p ∈ E i → |b p.1 3| ≤ K)
    (hfit : ∀ i p, p ∈ E i → baseFit c K q g (b p.1) p.2)
    (hosc : ∀ (h : GroupCode) i p, p ∈ E i → ∀ p', p' ∈ E i →
      group (b p.1) chi g h.1 h.2 → group (b p'.1) chi g h.1 h.2 →
      groupCell b sigma g h p = groupCell b sigma g h p' → |value p - value p'| ≤ H * a) :
    ∃ F : GroupCode → Finset ((Fin 2 → ℤ) × ℤ),
      (∀ h, h ∉ packetGroups c K q g chi t₀ (h.1 0) → F h = ∅) ∧
      (∀ h, ((F h).card : ℝ) * sigma ^ 2 ≤ 512 * K ^ 2 * q ^ 2 * 2 * (2 * H + 5)) ∧
      ∀ h i p, p ∈ E i → group (b p.1) chi g h.1 h.2 →
        (groupCell b sigma g h p, ⌊value p / a⌋) ∈ F h := by
  classical
  have hcq : chi ≤ q := hcqg.trans (by nlinarith)
  have hc1 : chi ≤ 1 := hcq.trans hq1
  have hcg : chi ≤ g := hcqg.trans (by nlinarith)
  have hlocal (h : GroupCode) : ∃ F : Finset ((Fin 2 → ℤ) × ℤ),
      (h ∉ packetGroups c K q g chi t₀ (h.1 0) → F = ∅) ∧
      (F.card : ℝ) * sigma ^ 2 ≤ 512 * K ^ 2 * q ^ 2 * 2 * (2 * H + 5) ∧
      ∀ i p, p ∈ E i → group (b p.1) chi g h.1 h.2 →
        (groupCell b sigma g h p, ⌊value p / a⌋) ∈ F := by
    by_cases hm : h ∈ packetGroups c K q g chi t₀ (h.1 0)
    · obtain ⟨F, hcard, hmem⟩ := packet_support_table b value E c h hK hq hq1 hg hc hs ha hH hcqg hsq hc₄ htime hfit (hosc h)
      exact ⟨F, fun hn => (hn hm).elim, hcard, hmem⟩
    · refine ⟨∅, fun _ => rfl, ?_, ?_⟩
      · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
        positivity
      · intro i p hp hgroup
        have hmem := mem_packetGroups hK hq1 hg hc hcq hc1 hcg
          (htime i p hp).1 (htime i p hp).2 (hvel i p hp) hc₁ hc₄ (hfit i p hp) hgroup
        exact (hm hmem).elim
  choose F hzero hcard hmem using hlocal
  exact ⟨F, hzero, hcard, hmem⟩

/-- The weighted support contribution of one whole true entry. -/
theorem packet_support_weighted_sum (π : Measure ℝ) [IsProbabilityMeasure π]
    (c : Fin 5 → ℝ) {K q g chi sigma t₀ H : ℝ}
    (hK : 1 ≤ K) (hg : 0 < g) (hc : 0 < chi) (hcq : chi ≤ q) (hH : 0 ≤ H)
    (U : Finset GroupCode) (V : Finset ℤ) (hU : ∀ h ∈ U, h.1 0 ∈ V)
    (F : GroupCode → Finset ((Fin 2 → ℤ) × ℤ))
    (hzero : ∀ h, h ∉ packetGroups c K q g chi t₀ (h.1 0) → F h = ∅)
    (hcard : ∀ h, ((F h).card : ℝ) * sigma ^ 2 ≤ 512 * K ^ 2 * q ^ 2 * 2 * (2 * H + 5)) :
    (∑ h ∈ U, (chi * g * Submission.Obl.k4_row_cell_regularization.binWeight π chi (h.1 0)) *
      (((F h).card : ℝ) * sigma ^ 2)) ≤ 16777216 * K ^ 8 * q ^ 3 * g * (2 * H + 5) := by
  classical
  let S := U.filter (fun h => h ∈ packetGroups c K q g chi t₀ (h.1 0))
  have heq : (∑ h ∈ U, (chi * g * Submission.Obl.k4_row_cell_regularization.binWeight π chi (h.1 0)) *
      (((F h).card : ℝ) * sigma ^ 2)) =
      ∑ h ∈ S, (chi * g * Submission.Obl.k4_row_cell_regularization.binWeight π chi (h.1 0)) *
        (((F h).card : ℝ) * sigma ^ 2) := by
    apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro h hh hn
    have hnot : h ∉ packetGroups c K q g chi t₀ (h.1 0) := by simpa only [S, Finset.mem_filter, hh, true_and] using hn
    rw [hzero h hnot]
    simp
  rw [heq]
  have Hbound := weighted_packet_groups π c hK hg hc hcq (by positivity : 0 ≤ 512 * K ^ 2 * q ^ 2 * 2 * (2 * H + 5))
    V S (fun h => ((F h).card : ℝ) * sigma ^ 2)
    (fun h hh => ⟨hU h (Finset.mem_filter.mp hh).1, (Finset.mem_filter.mp hh).2⟩)
    (fun h _ => hcard h)
  convert Hbound using 1 <;> ring

end Submission.Obl.k4_general_parent_projected_layers
