/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/TwoEnds.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.Bound

/-!
# Two ends inside a point cell

Within a square cell (centre `z`, side `w`) with no point excess, the rescaled lines
are grouped into bins (cells of side `h` of the rescaled line parameters). The line
mass of a bin is the number of pairs `(x, l)` with `x` a point of the cell and `l` a line of
its pencil in that bin. The `R` bound, applied to the sub-configuration of rich bins,
shows that the bins of mass at least `Λ` carry at most an `ε` fraction of all pencil
lines of the cell, as soon as `Λ` exceeds
`#S m · 128 J A h^s / (ca (3h)^(-b+α))`. Because the bins have side `h` in rescaled
units, this bounds the number of points of the cell sharing a line, for all but an
`ε` fraction of incidences. This is the two-ends condition at the scale of the cell.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell)

/-- The bin of a line in the rescaled cell. -/
noncomputable def lbin (z : Plane) (w h : ℝ) (l : Plane) : ℤ × ℤ := cell h (lnMap z w l)

/-- The line mass of a bin: the pencil lines of the points of `S` lying in it. -/
noncomputable def binMass (S : Finset Plane) (T : Plane → Finset Plane) (z : Plane) (w h : ℝ)
    (c : ℤ × ℤ) : ℕ :=
  ∑ x ∈ S, ((T x).filter (fun l => lbin z w h l = c)).card

/-- The pencil lines of `x` lying in bins of mass at least `Λ`. -/
noncomputable def richLines (S : Finset Plane) (T : Plane → Finset Plane) (z : Plane)
    (w h Λ : ℝ) (x : Plane) : Finset Plane :=
  (T x).filter (fun l => Λ ≤ (binMass S T z w h (lbin z w h l) : ℝ))

/-- The total mass of any family of bins is at most the total number of pencil lines. -/
theorem sum_binMass_le (S : Finset Plane) (T : Plane → Finset Plane) (z : Plane) (w h : ℝ)
    (B : Finset (ℤ × ℤ)) :
    (∑ c ∈ B, binMass S T z w h c) ≤ ∑ x ∈ S, (T x).card := by
  classical
  unfold binMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hdisj : (B : Set (ℤ × ℤ)).PairwiseDisjoint
      (fun c => (T x).filter (fun l => lbin z w h l = c)) := by
    intro c _ c' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_filter]
    intro l _ h1 h2
    exact hne (h1.symm.trans h2)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro l hl
  obtain ⟨c, -, hl⟩ := Finset.mem_biUnion.mp hl
  exact (Finset.mem_filter.mp hl).1

/-- Two ends: bins of large mass carry few pencil lines. -/
theorem two_ends_mass {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d)
    (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {ρ η w h A lam ε Λ : ℝ} {J m : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hρw : ρ ≤ w) (hw4 : w ≤ 1 / 4)
    (hδh : ρ / (2 * w) ≤ h) (h3 : 3 * h < ρa)
    (hJ : 1 ≤ J) (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * h) ^ (-ηa))
    (hlam : 0 < lam) (hε : 0 < ε) (hm : 0 < m)
    (hAP : 8 * ρ ^ (-η) / (ε * lam) ≤ A) (hAL : 26 * ρ ^ (-η) / ε ≤ A) (hA1 : 1 ≤ A)
    (z : Plane) (hz : |z 0| ≤ 2)
    (P : Finset Plane)
    (hPfrost : ∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ d * P.card)
    (S : Finset Plane) (hSP : S ⊆ P)
    (hScell : ∀ x ∈ S, |x 0 - z 0| ≤ w / 2 ∧ |x 1 - z 1| ≤ w / 2)
    (hSmass : lam * w ^ d * P.card ≤ S.card)
    (hScard : S.card < 2 ^ J)
    (T : Plane → Finset Plane)
    (hT : ∀ x ∈ S, (T x).card = m ∧ m < 2 ^ J ∧ (∀ l ∈ T x, |l 0| ≤ 1) ∧
      (∀ (c : Plane) (r : ℝ), ρ ≤ r → r ≤ 1 →
        (((T x).filter (fun l => dist l c ≤ r)).card : ℝ) ≤ ρ ^ (-η) * r ^ s * m) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (hΛ : (S.card : ℝ) * m * (128 * J * A * h ^ s) < Λ * (ca * (3 * h) ^ (-b + α))) :
    ((∑ x ∈ S, (richLines S T z w h Λ x).card : ℕ) : ℝ) ≤ ε * S.card * m := by
  classical
  by_contra hcon
  push Not at hcon
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set R := richLines S T z w h Λ with hRdef
  have hRsub : ∀ x, R x ⊆ T x := fun x => Finset.filter_subset _ _
  have hRm : ∀ x ∈ S, (R x).card ≤ m := fun x hx => (hT x hx).1 ▸ Finset.card_le_card (hRsub x)
  -- the points with a large rich part
  let S' := S.filter (fun x => ε * m / 2 ≤ ((R x).card : ℝ))
  have hsplit : ((∑ x ∈ S, (R x).card : ℕ) : ℝ) ≤ S'.card * m + S.card * (ε * m / 2) := by
    push_cast
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x => ε * m / 2 ≤ ((R x).card : ℝ))]
    have h1 : (∑ x ∈ S', ((R x).card : ℝ)) ≤ S'.card * m := by
      calc (∑ x ∈ S', ((R x).card : ℝ)) ≤ ∑ _x ∈ S', (m : ℝ) := by
            apply Finset.sum_le_sum
            intro x hx
            exact_mod_cast hRm x (Finset.mem_filter.mp hx).1
        _ = S'.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (∑ x ∈ S.filter (fun x => ¬ ε * m / 2 ≤ ((R x).card : ℝ)), ((R x).card : ℝ)) ≤
        S.card * (ε * m / 2) := by
      calc (∑ x ∈ S.filter (fun x => ¬ ε * m / 2 ≤ ((R x).card : ℝ)), ((R x).card : ℝ)) ≤
          ∑ _x ∈ S.filter (fun x => ¬ ε * m / 2 ≤ ((R x).card : ℝ)), ε * m / 2 := by
            apply Finset.sum_le_sum
            intro x hx
            exact le_of_lt (not_le.mp (Finset.mem_filter.mp hx).2)
        _ = (S.filter (fun x => ¬ ε * m / 2 ≤ ((R x).card : ℝ))).card * (ε * m / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S.card * (ε * m / 2) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.card_filter_le _ _
    linarith
  have hS'big : ε / 2 * S.card < S'.card := by
    have h := hcon.trans_le hsplit
    have : ε * S.card * m - S.card * (ε * m / 2) = (ε / 2 * S.card) * m := by ring
    have h' : (ε / 2 * S.card) * m < S'.card * m := by linarith
    exact lt_of_mul_lt_mul_right h' hmR.le
  have hS'ne : S'.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S'.card := lt_of_le_of_lt (by positivity) hS'big
    exact_mod_cast this
  have hS'S : S' ⊆ S := Finset.filter_subset _ _
  -- the localized bound for the rich sub-configuration
  have hloc := localized_bound (s := s) (d := d) (b := b) (α := α) hs hs1 hd hd2 hB hca
    (μ := ε * m / 2) (m := (m : ℝ)) (lam := ε / 2 * lam)
    hρ hρ1 hη hρw hw4 hδh h3 hJ hloss (by positivity) (by positivity)
    (by
      have e : 4 * ρ ^ (-η) / (ε / 2 * lam) = 8 * ρ ^ (-η) / (ε * lam) := by
        field_simp; ring
      rw [e]; exact hAP)
    (by
      have e : 13 * ρ ^ (-η) * m / (ε * m / 2) = 26 * ρ ^ (-η) / ε := by
        field_simp; ring
      rw [e]; exact hAL)
    hA1 z hz P hPfrost S' (hS'S.trans hSP) hS'ne
    (fun x hx => hScell x (hS'S hx))
    (by
      have : ε / 2 * lam * w ^ d * P.card = ε / 2 * (lam * w ^ d * P.card) := by ring
      rw [this]
      calc ε / 2 * (lam * w ^ d * P.card) ≤ ε / 2 * S.card :=
            mul_le_mul_of_nonneg_left hSmass (by positivity)
        _ ≤ S'.card := hS'big.le)
    ((Finset.card_le_card hS'S).trans_lt hScard) R
    (by
      intro x hx
      have hxS := hS'S hx
      obtain ⟨hTm, hmJ, hTbox, hTfrost, hTinc⟩ := hT x hxS
      refine ⟨(Finset.card_le_card (hRsub x)).trans_lt (hTm ▸ hmJ), (Finset.mem_filter.mp hx).2,
        by exact_mod_cast hRm x hxS, fun l hl => hTbox l (hRsub x hl), ?_,
        fun l hl => hTinc l (hRsub x hl)⟩
      intro c r hr hr1
      calc (((R x).filter (fun l => dist l c ≤ r)).card : ℝ) ≤
          (((T x).filter (fun l => dist l c ≤ r)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hRsub x))
        _ ≤ ρ ^ (-η) * r ^ s * m := hTfrost c r hr hr1)
  -- every bin of the rich lines has mass at least Λ
  set Bins := ((S'.biUnion R).image (lnMap z w)).image (cell h) with hBins
  have hrich : ∀ c ∈ Bins, Λ ≤ (binMass S T z w h c : ℝ) := by
    intro c hc
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨x, -, hlx⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_filter.mp hlx).2
  have htotal : ((∑ c ∈ Bins, binMass S T z w h c : ℕ) : ℝ) ≤ S.card * m := by
    have h1 := sum_binMass_le S T z w h Bins
    have h2 : (∑ x ∈ S, (T x).card) = S.card * m := by
      rw [Finset.sum_congr rfl (fun x hx => (hT x hx).1), Finset.sum_const, smul_eq_mul]
    rw [h2] at h1
    exact_mod_cast h1
  have hlower : Λ * Bins.card ≤ ((∑ c ∈ Bins, binMass S T z w h c : ℕ) : ℝ) := by
    push_cast
    calc Λ * Bins.card = ∑ _c ∈ Bins, Λ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ c ∈ Bins, (binMass S T z w h c : ℝ) := Finset.sum_le_sum hrich
  -- combine
  have hw : 0 < w := hρ.trans_le hρw
  have hh : 0 < h := lt_of_lt_of_le (div_pos hρ (by linarith)) hδh
  have hΛpos : 0 < Λ := by
    by_contra hneg
    push Not at hneg
    have h1 : Λ * (ca * (3 * h) ^ (-b + α)) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg hneg
      exact mul_nonneg hca (Real.rpow_nonneg (by linarith) _)
    have h2 : (0 : ℝ) ≤ (S.card : ℝ) * m * (128 * J * A * h ^ s) := by
      have : 0 ≤ h ^ s := Real.rpow_nonneg hh.le _
      have : (0 : ℝ) ≤ J := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ A := by linarith
      positivity
    linarith
  have hden : 0 < 128 * J * A * h ^ s := by
    have : (0 : ℝ) < J := by exact_mod_cast hJ
    have : 0 < h ^ s := Real.rpow_pos_of_pos hh s
    positivity
  have hfinal : Λ * (ca * (3 * h) ^ (-b + α) / (128 * J * A * h ^ s)) ≤ S.card * m :=
    (mul_le_mul_of_nonneg_left hloc hΛpos.le).trans (hlower.trans htotal)
  have : Λ * (ca * (3 * h) ^ (-b + α)) ≤ S.card * m * (128 * J * A * h ^ s) := by
    have e : Λ * (ca * (3 * h) ^ (-b + α) / (128 * J * A * h ^ s)) =
        Λ * (ca * (3 * h) ^ (-b + α)) / (128 * J * A * h ^ s) := by ring
    rw [e, div_le_iff₀ hden] at hfinal
    linarith
  linarith

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
