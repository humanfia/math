import Submission.Obl.br3_affine_block_law_closure_rules.PinRestriction
import Submission.Obl.br3_affine_block_law_closure_rules.ParameterCorners

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

def frameX (vertical : Bool) (u v : ℝ) : ℝ := if vertical then v else u
def frameY (vertical : Bool) (u v : ℝ) : ℝ := if vertical then u else v

theorem dominant_frame {u v sep : ℝ} (vertical : Bool)
    (hc : decide (|u| < |v|) = vertical) (hs : sep ≤ max |u| |v|) :
    sep ≤ |frameX vertical u v| ∧ |frameY vertical u v| ≤ |frameX vertical u v| := by
  cases vertical
  · have h : |v| ≤ |u| := not_lt.mp (of_decide_eq_false hc)
    simpa only [frameX, frameY, Bool.false_eq_true, ite_false, max_eq_left h] using And.intro hs h
  · have h : |u| ≤ |v| := (of_decide_eq_true hc).le
    simpa only [frameX, frameY, ite_true, max_eq_right h] using And.intro hs h

/-- One spatial parent and one separated common pin chart. All retained
laws below are the literal normalized restrictions of the selected pair. -/
structure LocalPairChart {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ) (q : Fin D.M → Fin D.M → ℝ) (b : ℕ) (sep : ℝ) where
  anchor : Fin D.M
  original_pos : 0 < D.parameterMass b anchor
  current_pos : 0 < pairMass q (D.parameterParent b anchor)
  reference_heavy : D.parameterMass b anchor ≤ pairMass q (D.parameterParent b anchor)
  vertical : Bool
  pins : Finset (Fin D.M)
  mass_lower : 1 / 4 ≤ ∑ a, ∑ k ∈ pins, parentPair q (D.parameterParent b anchor) a k
  separated : ∀ k ∈ pins,
    sep ≤ |frameX vertical (D.g k - D.parameterCorner D.g b anchor)
      (D.e k - D.parameterCorner D.e b anchor)| ∧
    |frameY vertical (D.g k - D.parameterCorner D.g b anchor)
      (D.e k - D.parameterCorner D.e b anchor)| ≤
    |frameX vertical (D.g k - D.parameterCorner D.g b anchor)
      (D.e k - D.parameterCorner D.e b anchor)|

namespace GroupedBlockLaw

variable {n : ℕ} {r : Fin 4 → Fin n} {A : Fin n → ℝ} {s σ ρ κ : ℝ}
    (D : GroupedBlockLaw r A s σ ρ κ)

theorem exists_localPairChart (hρ : 0 < ρ) (q : Fin D.M → Fin D.M → ℝ)
    (hq : ∀ a k, 0 ≤ q a k) (hq1 : ∑ a, ∑ k, q a k = 1)
    {C : ℝ} (hC : 0 ≤ C) (hdom : ∀ a k, q a k ≤ C * D.parameterPair a k)
    (b : ℕ) {sep : ℝ} (hρsep : ρ ≤ sep)
    (hsmall : (C * ρ ^ (-κ)) * (ρ ^ (-κ) * sep ^ s) ≤ 1 / 2) :
    Nonempty (LocalPairChart D q b sep) := by
  classical
  obtain ⟨k₀, hM, hQ, hret⟩ := D.exists_pair_parent q hq hq1 hC hdom b
  let p := parentPair q (D.parameterParent b k₀)
  have hp : ∀ a k, 0 ≤ p a k := parentPair_nonneg q hq _
  have hp1 : ∑ a, ∑ k, p a k = 1 := parentPair_total q _ hQ
  let u := fun k => D.g k - D.parameterCorner D.g b k₀
  let v := fun k => D.e k - D.parameterCorner D.e b k₀
  let good := fun k => sep ≤ max |u k| |v k|
  let chart := fun k => decide (|u k| < |v k|)
  have hνbad : ∑ k ∈ univ.filter (fun k => ¬ good k), D.ν k ≤ ρ ^ (-κ) * sep ^ s := by
    apply le_trans _ (D.parameter_caps (D.parameterCorner D.g b k₀) sep hρsep).1
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have h := lt_of_not_ge (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_univ k, (le_max_left _ _).trans h.le⟩
    · intro k _ _
      exact D.label_nonneg k
  have hbad : ∑ a, ∑ k ∈ univ.filter (fun k => ¬ good k), p a k ≤ 1 / 2 := by
    apply le_trans (pair_label_event_bound p (D.localLaw b k₀) D.ν (D.localLaw_total b k₀ hM)
      (D.parentPair_product hρ q hC hdom b k₀ hM hret) _) ?_
    exact (mul_le_mul_of_nonneg_left hνbad
      (mul_nonneg hC (Real.rpow_nonneg hρ.le _))).trans hsmall
  obtain ⟨c, hc⟩ := exists_heavy_pin_chart p hp hp1 good chart hbad
  refine ⟨{
    anchor := k₀, original_pos := hM, current_pos := hQ, reference_heavy := hret
    vertical := c, pins := univ.filter (fun k => good k ∧ chart k = c)
    mass_lower := hc, separated := ?_ }⟩
  intro k hk
  obtain ⟨hg, hchart⟩ := (mem_filter.mp hk).2
  exact dominant_frame c hchart hg

end GroupedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
