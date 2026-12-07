-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/FiniteCut/CapPartition.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.CapClasses
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.MeshBins

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut

open scoped BigOperators
open Submission.Lib.BR3PacketScore

/-- A nonempty class must meet the isotropic cap centered at any one of
its atoms. Thus its cap parameter is at least the full isotropic weight. -/
theorem isotropic_weight_le_cap_parameter {n : ℕ} (V X : Fin n → E2)
    (cls : Finset (Fin n)) (hne : cls.Nonempty) {ε ℓ γ H g : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hH : 0 ≤ H)
    (hcount : ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b a : ℝ),
      0 ≤ b → b ≤ a → a ≤ H →
      ((capAtoms V X cls U z w (ε ^ b) (ε ^ a)).card : ℝ) ≤
        Real.exp ((g - apWeight γ b a) * ℓ)) : 2 * H ≤ g := by
  classical
  obtain ⟨i, hi⟩ := hne
  have hmem : i ∈ capAtoms V X cls LinearIsometry.id (V i) (X i) (ε ^ H) (ε ^ H) := by
    apply Finset.mem_filter.mpr
    exact ⟨hi, by simp [InRect, (Real.rpow_pos_of_pos hε H).le]⟩
  have hcard : (1 : ℝ) ≤
      ((capAtoms V X cls LinearIsometry.id (V i) (X i) (ε ^ H) (ε ^ H)).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨i, hmem⟩
  have hh := hcard.trans (hcount LinearIsometry.id (V i) (X i) H H hH le_rfl le_rfl)
  have hexp : 0 ≤ (g - 2 * H) * ℓ := by
    apply Real.one_le_exp_iff.mp
    simpa [apWeight, show (1 + γ) * H + (1 - γ) * H = 2 * H by ring] using hh
  nlinarith

/-- Actual greedy classes with a cap-maximum alphabet fixed before the
population is chosen. Each whole class contains every assigned fiber of
each of its members. -/
theorem exists_bounded_greedy_partition {n : ℕ} (V X : Fin n → E2)
    (pop : Finset (Fin n)) {ε ℓ γ H Hbar ξ Q : ℝ}
    (hℓ : 0 < ℓ) (hH : 0 ≤ H) (hHbar : H ≤ Hbar) (hξ : 0 < ξ)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsize : Real.log (pop.card : ℝ) / ℓ ≤ Q) :
    ∃ (E : Fin n → CapKey n)
      (tag : Fin n → Fin (⌈(Q + 2 * Hbar) / ξ⌉₊ + 1)),
      (∀ i ∈ pop, E i ∈ meshMenu V X pop ε ξ H ∧ i ∈ (E i).1) ∧
      (∀ i ∈ pop, ∀ j ∈ pop, E i = E j → tag i = tag j) ∧
      ∀ k : Fin (⌈(Q + 2 * Hbar) / ξ⌉₊ + 1),
        let cls := pop.filter (fun i => tag i = k)
        let g := (k.val : ℝ) * ξ
        (∀ F ∈ meshMenu V X pop ε ξ H, (cls ∩ F.1).Nonempty →
          Real.log ((cls ∩ F.1).card : ℝ) / ℓ + keyWeight γ ξ F ≤ g) ∧
        (∀ i ∈ cls, pop.filter (fun j => E j = E i) ⊆ cls ∧
          g - ξ - keyWeight γ ξ (E i) <
            Real.log ((pop.filter (fun j => E j = E i)).card : ℝ) / ℓ) := by
  classical
  obtain ⟨E, M, hE, hM, hcount⟩ := greedy_cap_assignment hℓ
    (meshMenu V X pop ε ξ H) (fun F => F.1) (keyWeight γ ξ) pop
    (meshMenu_cover V X pop hH)
  have hsame (i j : Fin n) (hi : i ∈ pop) (hj : j ∈ pop) (hij : E i = E j) :
      M i = M j := by rw [hM i hi, hM j hj, hij]
  have hbounds (i : Fin n) (hi : i ∈ pop) : 0 ≤ M i ∧ M i ≤ Q + 2 * Hbar := by
    have hfib : (pop.filter (fun j => E j = E i)).Nonempty := ⟨i, by simp [hi]⟩
    have hcard : (1 : ℝ) ≤ ((pop.filter (fun j => E j = E i)).card : ℝ) := by
      exact_mod_cast hfib.card_pos
    have hlog : 0 ≤ Real.log ((pop.filter (fun j => E j = E i)).card : ℝ) :=
      Real.log_nonneg hcard
    have hlogle : Real.log ((pop.filter (fun j => E j = E i)).card : ℝ) / ℓ ≤ Q :=
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity)
          (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ pop))) hℓ.le).trans hsize
    have hm := (hE i hi).1
    simp only [meshMenu, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hm
    have hb : 0 ≤ ((E i).2.1 : ℝ) * ξ := by positivity
    have hba : ((E i).2.1 : ℝ) * ξ ≤ ((E i).2.2 : ℝ) * ξ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm.2.1) hξ.le
    have ha : ((E i).2.2 : ℝ) * ξ ≤ H := by
      have hle : (E i).2.2 ≤ ⌊H / ξ⌋₊ := by omega
      have h1 : ((E i).2.2 : ℝ) ≤ (⌊H / ξ⌋₊ : ℝ) := by exact_mod_cast hle
      have h2 := Nat.floor_le (div_nonneg hH hξ.le)
      calc
        _ ≤ (H / ξ) * ξ := mul_le_mul_of_nonneg_right (h1.trans h2) hξ.le
        _ = H := div_mul_cancel₀ _ hξ.ne'
    have hw0 : 0 ≤ keyWeight γ ξ (E i) := apWeight_nonneg hγ hγ1 hb (hb.trans hba)
    have hwH : keyWeight γ ξ (E i) ≤ 2 * H :=
      (apWeight_le hγ hγ1 hba).trans (by linarith)
    rw [hM i hi]
    exact ⟨add_nonneg (div_nonneg hlog hℓ.le) hw0, by linarith⟩
  let tag := fun i => boundedMeshTag (Q + 2 * Hbar) ξ (M i)
  refine ⟨E, tag, hE, fun i hi j hj hij => congrArg (boundedMeshTag (Q + 2 * Hbar) ξ)
    (hsame i j hi hj hij), ?_⟩
  intro k
  dsimp only
  let cls := pop.filter (fun i => tag i = k)
  let g := (k.val : ℝ) * ξ
  have hbin (i : Fin n) (hi : i ∈ cls) : g - ξ < M i ∧ M i ≤ g := by
    obtain ⟨hip, hit⟩ := Finset.mem_filter.mp hi
    have hh := boundedMeshTag_spec hξ (hbounds i hip).1 (hbounds i hip).2
    change ((tag i).val : ℝ) * ξ - ξ < M i ∧ M i ≤ ((tag i).val : ℝ) * ξ at hh
    simpa only [hit] using hh
  constructor
  · intro F hF hne
    have hsub : cls ∩ F.1 ⊆ (pop.filter (fun i => M i ≤ g)) ∩ F.1 := by
      intro i hi
      obtain ⟨hic, hiF⟩ := Finset.mem_inter.mp hi
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hic).1, (hbin i hic).2⟩, hiF⟩
    have hh := hcount g F hF (hne.mono hsub)
    have hlog := log_card_div_le hne hsub hℓ
    linarith
  · intro i hi
    have hip := (Finset.mem_filter.mp hi).1
    have htag := (Finset.mem_filter.mp hi).2
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨hjp, hjE⟩ := Finset.mem_filter.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨hjp, ?_⟩
      have heq : tag j = tag i := congrArg (boundedMeshTag (Q + 2 * Hbar) ξ)
        (hsame j i hjp hip hjE)
      exact heq.trans htag
    · have hh := (hbin i hi).1
      rw [hM i hip] at hh
      linarith

end Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut
