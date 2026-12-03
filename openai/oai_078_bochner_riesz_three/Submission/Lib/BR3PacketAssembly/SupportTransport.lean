/-
Adapted from: here:o033
Finite packet assembly developed by session x0111.
-/

import Submission.Lib.BR3PacketCredit.FaithfulTransport

/-!
Unused labels in a finite cut need not have admissible geometric data. Repair
zero rows at the origin and send zero columns to one positive column. The
latter choice preserves time separation, including all repeated-time fibers.
-/

namespace Submission.Lib.BR3PacketAssembly

open scoped BigOperators Classical
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit

/-- Changing weights and time values only on zero entries leaves the exact
transport functional unchanged, including its repeated-time term. -/
theorem transportScore_congr_on_support
    {I J X : Type*} [Fintype I] [Fintype J] [DecidableEq X]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j) (mu : I → ℝ)
    (e : ℝ) (w w' : J → ℝ) (c c' : J → X)
    (hw : ∀ i j, 0 < p i j → w j = w' j)
    (hc : ∀ i j, 0 < p i j → c j = c' j) :
    transportScore e w p mu c = transportScore e w' p mu c' := by
  have hweight : (∑ i, ∑ j, p i j * w j) = ∑ i, ∑ j, p i j * w' j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases (hp i j).eq_or_lt with hz | hpos
    · simp [← hz]
    · rw [hw i j hpos]
  have htime :
      (∑ i, ∑ j, p i j * Real.log (fiberMass (p i) c (c j) / mu i)) =
      ∑ i, ∑ j, p i j * Real.log (fiberMass (p i) c' (c' j) / mu i) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rcases (hp i j).eq_or_lt with hz | hpos
    · simp [← hz]
    · have hfiber : fiberMass (p i) c (c j) = fiberMass (p i) c' (c' j) := by
        unfold fiberMass
        apply Finset.sum_congr rfl
        intro k _
        rcases (hp i k).eq_or_lt with hk | hk
        · simp [← hk]
        · rw [hc i k hk, hc i j hpos]
      rw [hfiber]
  unfold transportScore
  rw [hweight, htime]

/-- Root tests only see particles of positive marginal mass. The accepted
support-count entropy bound therefore needs counts only on that support. -/
theorem rootBound_of_positive_support_counts
    {n : ℕ} (mu : Fin n → ℝ) (V A : Fin n → ℂ)
    {e gamma L g : ℝ} (he : 0 < e) (he1 : e < 1)
    (hmu : (∑ i, mu i) = 1)
    (hcap : ∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ L →
      ∀ r z w : ℂ, ‖r‖ = 1 →
        (((rootCap e V A b a r z w).filter (fun i => 0 < mu i)).card : ℝ) ≤
          (1 / e) ^ (g - apertureWeight gamma b a)) :
    RootBound e gamma L mu V A (g - massEntropy mu / Real.log (1 / e)) := by
  intro m q b a r z w hq hrow hshape hcompat
  let cap (j : Fin m) := (rootCap e V A (b j) (a j) (r j) (z j) (w j)).filter
    (fun i => 0 < mu i)
  have hprob : (∑ i, ∑ j, q i j) = 1 := by simp_rw [hrow]; exact hmu
  have hs : ∀ i j, 0 < q i j → i ∈ cap j := by
    intro i j hij
    have hi : 0 < mu i := by
      rw [← hrow]
      exact hij.trans_le (Finset.single_le_sum (fun k _ => hq i k) (Finset.mem_univ j))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompat i j hij⟩, hi⟩
  have hc (j : Fin m) : ((cap j).card : ℝ) ≤
      (1 / e) ^ (g - apertureWeight gamma (b j) (a j)) :=
    hcap (b j) (a j) (hshape j).1 (hshape j).2.1 (hshape j).2.2.1
      (r j) (z j) (w j) (hshape j).2.2.2
  have hscore := table_score_le_of_cap_support q hq hprob cap
    (fun j => apertureWeight gamma (b j) (a j)) hs ((one_lt_div he).mpr he1) hc
  rw [tableInformation_eq_sum q hq] at hscore
  simp_rw [hrow] at hscore
  simpa only [mul_sub, ← mul_div_assoc, Finset.sum_sub_distrib, ← Finset.sum_div] using hscore

/-- The faithful classical estimate requires row domain bounds, aperture
admissibility and time separation only on positive marginal support. Its
root counts concern the original positive support, before any repairs. -/
theorem faithful_classical_bound_on_support (htransport : PositiveTransport)
    (gamma kappa K tau D : ℝ)
    (hgamma : 0 < gamma) (hgamma1 : gamma < 1) (hkappa : 0 < kappa)
    (htau : 0 < tau) (htauK : tau ≤ K) (hD : 1 ≤ D) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      ∀ t L : ℝ, tau ≤ t → t ≤ L → L ≤ K →
      ∀ n m : ℕ, ∀ (p : Fin n → Fin m → ℝ) (mu : Fin n → ℝ)
        (nu : Fin m → ℝ) (V A : Fin n → ℂ) (b a c : Fin m → ℝ)
        (r z w : Fin m → ℂ) (g : ℝ),
      (∀ i j, 0 ≤ p i j) → (∑ i, ∑ j, p i j) = 1 →
      (∀ i, mu i = ∑ j, p i j) → (∀ j, nu j = ∑ i, p i j) →
      (∀ i, 0 < mu i → ‖V i‖ ≤ D ∧ ‖A i‖ ≤ D) →
      (∀ j, 0 < nu j → 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L ∧
        c j ∈ Set.Icc (0 : ℝ) 1 ∧ ‖r j‖ = 1) →
      (∀ j k, 0 < nu j → 0 < nu k → c j ≠ c k → e ^ t ≤ |c j - c k|) →
      (∀ i j, 0 < p i j →
        InRectangle (V i) (z j) (r j) (e ^ b j) (e ^ a j) ∧
        InRectangle (A i + c j • V i) (w j) (r j)
          (e ^ (b j + t)) (e ^ (a j + t))) →
      (∀ b0 a0 : ℝ, 0 ≤ b0 → b0 ≤ a0 → a0 ≤ L →
        ∀ r0 z0 w0 : ℂ, ‖r0‖ = 1 →
          (((rootCap e V A b0 a0 r0 z0 w0).filter (fun i => 0 < mu i)).card : ℝ) ≤
            (1 / e) ^ (g - apertureWeight gamma b0 a0)) →
      transportScore e (fun j => apertureWeight gamma (b j) (a j)) p mu c +
        massEntropy mu / Real.log (1 / e) ≤ g + gamma * t + kappa := by
  classical
  obtain ⟨e0, he0, htr⟩ := htransport gamma kappa K tau D
    hgamma hgamma1 hkappa htau htauK hD
  refine ⟨e0, he0, ?_⟩
  intro e he heSmall t L ht htL hLK n m p mu nu V A b a c r z w g
    hp hprob hrow hcol hbounds hshape hsep hcompat hcounts
  have he1 : e < 1 := heSmall.trans_le (min_le_right _ _)
  have hmusum : ∑ i, mu i = 1 := by simp_rw [hrow]; exact hprob
  have hnusum : ∑ j, nu j = 1 := by simp_rw [hcol]; rw [Finset.sum_comm, hprob]
  have hpSupport (i : Fin n) (j : Fin m) (hij : 0 < p i j) :
      0 < mu i ∧ 0 < nu j := by
    constructor
    · rw [hrow]
      exact hij.trans_le (Finset.single_le_sum (fun k _ => hp i k) (Finset.mem_univ j))
    · rw [hcol]
      exact hij.trans_le (Finset.single_le_sum (fun k _ => hp k j) (Finset.mem_univ i))
  have hex : ∃ j, 0 < nu j := by
    by_contra! hnone
    have hs := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hnone j)
    linarith
  obtain ⟨j0, hj0⟩ := hex
  let active (j : Fin m) := if 0 < nu j then j else j0
  have hactive (j : Fin m) : 0 < nu (active j) := by
    dsimp [active]
    split_ifs with hj
    · exact hj
    · exact hj0
  have hactiveEq (i : Fin n) (j : Fin m) (hij : 0 < p i j) : active j = j := by
    simp only [active, ite_eq_left (hpSupport i j hij).2]
  let V' (i : Fin n) := if 0 < mu i then V i else 0
  let A' (i : Fin n) := if 0 < mu i then A i else 0
  have hbounds' (i : Fin n) : ‖V' i‖ ≤ D ∧ ‖A' i‖ ≤ D := by
    by_cases hi : 0 < mu i
    · simpa only [V', A', ite_eq_left hi] using hbounds i hi
    · simp only [V', A', ite_eq_right hi, norm_zero]
      constructor <;> linarith
  have hroot := rootBound_of_positive_support_counts mu V A he he1 hmusum hcounts
  have hroot' : ∀ k : ℕ, ∀ (q : Fin n → Fin k → ℝ)
      (b0 a0 : Fin k → ℝ) (r0 z0 w0 : Fin k → ℂ),
      (∀ i j, 0 ≤ q i j) → (∀ i, ∑ j, q i j = mu i) →
      (∀ j, 0 ≤ b0 j ∧ b0 j ≤ a0 j ∧ a0 j ≤ L ∧ ‖r0 j‖ = 1) →
      (∀ i j, 0 < q i j →
        |((V' i - z0 j) * r0 j).re| ≤ e ^ b0 j ∧
        |((V' i - z0 j) * r0 j).im| ≤ e ^ a0 j ∧
        |((A' i - w0 j) * r0 j).re| ≤ e ^ b0 j ∧
        |((A' i - w0 j) * r0 j).im| ≤ e ^ a0 j) →
      (∑ i, ∑ j, q i j * (apertureWeight gamma (b0 j) (a0 j) -
        Real.log (q i j / (mu i * ∑ l, q l j)) / Real.log (1 / e))) ≤
          g - massEntropy mu / Real.log (1 / e) := by
    intro k q b0 a0 r0 z0 w0 hq hqrow hqshape hqcompat
    apply hroot k q b0 a0 r0 z0 w0 hq hqrow hqshape
    intro i j hij
    have hi : 0 < mu i := by
      rw [← hqrow]
      exact hij.trans_le (Finset.single_le_sum (fun k _ => hq i k) (Finset.mem_univ j))
    simpa only [V', A', ite_eq_left hi, InRectangle, and_assoc] using hqcompat i j hij
  have hcompat' : ∀ i j, 0 < p i j →
      |((V' i - z (active j)) * r (active j)).re| ≤ e ^ b (active j) ∧
      |((V' i - z (active j)) * r (active j)).im| ≤ e ^ a (active j) ∧
      |((A' i + c (active j) • V' i - w (active j)) * r (active j)).re| ≤
        e ^ (b (active j) + t) ∧
      |((A' i + c (active j) • V' i - w (active j)) * r (active j)).im| ≤
        e ^ (a (active j) + t) := by
    intro i j hij
    simpa only [V', A', ite_eq_left (hpSupport i j hij).1, hactiveEq i j hij,
      InRectangle, and_assoc] using hcompat i j hij
  have hraw := htr e he heSmall t L ht htL hLK n m p mu nu V' A'
    (b ∘ active) (a ∘ active) (c ∘ active) (r ∘ active) (z ∘ active) (w ∘ active)
    (g - massEntropy mu / Real.log (1 / e)) hp hprob hrow hcol hbounds'
    (fun j => hshape (active j) (hactive j))
    (fun j k => hsep (active j) (active k) (hactive j) (hactive k)) hcompat' hroot'
  let weight (j : Fin m) := apertureWeight gamma (b (active j)) (a (active j))
  have hweight : (∑ j, nu j * weight j) = ∑ i, ∑ j, p i j * weight j := by
    simp_rw [hcol]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  have hMI : tableInformation p =
      ∑ i, ∑ j, p i j * Real.log (p i j / (mu i * nu j)) := by
    rw [tableInformation_eq_sum p hp]
    simp_rw [← hrow, ← hcol]
  have hsplit :
      (∑ i, ∑ j, p i j * (Real.log (p i j / (mu i * nu j)) +
        2 * Real.log ((∑ k, if c (active k) = c (active j) then p i k else 0) / mu i))) =
      tableInformation p + 2 *
        (∑ i, ∑ j, p i j * Real.log (fiberMass (p i) (c ∘ active) (c (active j)) / mu i)) := by
    rw [hMI]
    simp only [fiberMass, Function.comp_apply, mul_add, Finset.sum_add_distrib,
      mul_left_comm, Finset.mul_sum]
  change (∑ j, nu j * weight j) - _ / Real.log (1 / e) ≤ _ at hraw
  simp only [Function.comp_apply] at hraw
  rw [hweight, hsplit, add_div] at hraw
  have hscore : transportScore e weight p mu (c ∘ active) +
      massEntropy mu / Real.log (1 / e) ≤ g + gamma * t + kappa := by
    unfold transportScore
    simp only [Function.comp_apply, mul_div_assoc] at hraw ⊢
    linarith
  rw [transportScore_congr_on_support p hp mu e weight
    (fun j => apertureWeight gamma (b j) (a j)) (c ∘ active) c
    (fun i j hij => by simp only [weight, hactiveEq i j hij])
    (fun i j hij => by simp only [Function.comp_apply, hactiveEq i j hij])] at hscore
  exact hscore

end Submission.Lib.BR3PacketAssembly
