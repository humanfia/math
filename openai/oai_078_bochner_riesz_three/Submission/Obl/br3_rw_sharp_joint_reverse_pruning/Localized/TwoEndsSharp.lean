/-
Adapted from this LOT tree, obligation o146, branch x0662, commit 3c39980.
Source: Submission/Obl/br3_rw_fibre_prefix_excess_gain/Localized/TwoEndsSharp.lean.
The source and its existing attribution comments are retained, with the local
module and namespace changed for o203.
-/
import Mathlib
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.BoundPop
import Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized.TwoEnds

/-!
# Sharp two ends inside a point cell

Bins are cells of side `H` of the rescaled lines in one of four grids, shifted by
`(0,0)`, `(H/2,0)`, `(0,H/2)`, `(H/2,H/2)`. Each line `l` has a good grid in which its
rescaled point is at distance at least `H/4` from the bin boundaries.

Suppose the pencils have exact populations `M` in the cells `cf` of a fine original
grid of side `c₀` with `2 c₀ ≤ H` and `c₀ + 4ρ/w ≤ H`. For every point `y` with `l ∈ T y`,
the `M` lines of `T y` in the fine cell of `l` all pass through `y`, so they lie in the
bin of `l` in its good grid. Hence the mass of that bin is at least `M · #{y : l ∈ T y}`.

The `R` bound with a population cap (`localized_bound_pop`), applied to the rich bins of
each grid, then shows the following. All but `4 ε #S m` pencil lines `l` of the cell are
shared by fewer than `Λ / M` points of the cell, where `#S · 128 J Mc < Λ ca (3H)^(-b+α) ε`.
With `Mc ≍ M` this is `#S H^t` up to losses, i.e. the sharp two-ends exponent `d - t`.
-/

namespace Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized

open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_critical_endpoint.Boot (cell)

/-- The bin of a line in the grid shifted by `(a, b)`. -/
noncomputable def lbinS (z : Plane) (w H a b : ℝ) (l : Plane) : ℤ × ℤ :=
  cell H (lnMapS z w a b l)

/-- The line mass of a shifted bin. -/
noncomputable def binMassS (S : Finset Plane) (T : Plane → Finset Plane) (z : Plane)
    (w H a b : ℝ) (c : ℤ × ℤ) : ℕ :=
  ∑ x ∈ S, ((T x).filter (fun l => lbinS z w H a b l = c)).card

/-- The lines of `x` in rich shifted bins. -/
noncomputable def richLinesS (S : Finset Plane) (T : Plane → Finset Plane) (z : Plane)
    (w H a b Λ : ℝ) (x : Plane) : Finset Plane :=
  (T x).filter (fun l => Λ ≤ (binMassS S T z w H a b (lbinS z w H a b l) : ℝ))

theorem sum_binMassS_le (S : Finset Plane) (T : Plane → Finset Plane) (z : Plane)
    (w H a b : ℝ) (B : Finset (ℤ × ℤ)) :
    (∑ c ∈ B, binMassS S T z w H a b c) ≤ ∑ x ∈ S, (T x).card := by
  classical
  unfold binMassS
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have hdisj : (B : Set (ℤ × ℤ)).PairwiseDisjoint
      (fun c => (T x).filter (fun l => lbinS z w H a b l = c)) := by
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

/-- Two ends in mass form for one shifted grid, with a population cap. -/
theorem two_ends_mass_shift {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d)
    (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {ρ η w H A lam ε Λ Mc a₀ b₀ : ℝ} {J m : ℕ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hρw : ρ ≤ w / 2) (hw4 : w ≤ 1 / 4)
    (hδh : ρ / (2 * w) ≤ H) (h3 : 3 * H < ρa)
    (hJ : 1 ≤ J) (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * H) ^ (-ηa))
    (hlam : 0 < lam) (hε : 0 < ε) (hm : 0 < m) (hMc : 0 < Mc)
    (hAP : 288 * ρ ^ (-η) / (ε * lam) ≤ A) (hAL : 26 * ρ ^ (-η) / ε ≤ A) (hA9 : 9 ≤ A)
    (ha₀ : |a₀| ≤ 1 / 4) (hb₀ : |b₀| ≤ 1 / 4)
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
    (hcap : ∀ x ∈ S, ∀ c : ℤ × ℤ,
      (((T x).filter (fun l => cell H (lnMapS z w a₀ b₀ l) = c)).card : ℝ) ≤ Mc)
    (hΛ : (S.card : ℝ) * (128 * J * Mc) < Λ * (ca * (3 * H) ^ (-b + α)) * ε) :
    ((∑ x ∈ S, (richLinesS S T z w H a₀ b₀ Λ x).card : ℕ) : ℝ) ≤ ε * S.card * m := by
  classical
  by_contra hcon
  push Not at hcon
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  set R := richLinesS S T z w H a₀ b₀ Λ with hRdef
  have hRsub : ∀ x, R x ⊆ T x := fun x => Finset.filter_subset _ _
  have hRm : ∀ x ∈ S, (R x).card ≤ m := fun x hx => (hT x hx).1 ▸ Finset.card_le_card (hRsub x)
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
    have h' : (ε / 2 * S.card) * m < S'.card * m := by nlinarith
    exact lt_of_mul_lt_mul_right h' hmR.le
  have hS'ne : S'.Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < S'.card := lt_of_le_of_lt (by positivity) hS'big
    exact_mod_cast this
  have hS'S : S' ⊆ S := Finset.filter_subset _ _
  have hloc := localized_bound_pop (s := s) (d := d) (b := b) (α := α) hs hs1 hd hd2 hB hca
    (μ := ε * m / 2) (m := (m : ℝ)) (lam := ε / 2 * lam) (Mc := Mc) (a₀ := a₀) (b₀ := b₀)
    hρ hρ1 hη hρw hw4 hδh h3 hJ hloss (by positivity) (by positivity) hMc
    (by
      have e : 144 * ρ ^ (-η) / (ε / 2 * lam) = 288 * ρ ^ (-η) / (ε * lam) := by
        field_simp; ring
      rw [e]; exact hAP)
    (by
      have e : 13 * ρ ^ (-η) * m / (ε * m / 2) = 26 * ρ ^ (-η) / ε := by
        field_simp; ring
      rw [e]; exact hAL)
    hA9 ha₀ hb₀ z hz P hPfrost S' (hS'S.trans hSP) hS'ne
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
    (by
      intro x hx c
      calc (((R x).filter (fun l => cell H (lnMapS z w a₀ b₀ l) = c)).card : ℝ) ≤
          (((T x).filter (fun l => cell H (lnMapS z w a₀ b₀ l) = c)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (hRsub x))
        _ ≤ Mc := hcap x (hS'S hx) c)
  set Bins := ((S'.biUnion R).image (lnMapS z w a₀ b₀)).image (cell H) with hBins
  have hrich : ∀ c ∈ Bins, Λ ≤ (binMassS S T z w H a₀ b₀ c : ℝ) := by
    intro c hc
    obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
    obtain ⟨x, -, hlx⟩ := Finset.mem_biUnion.mp hl
    exact (Finset.mem_filter.mp hlx).2
  have htotal : ((∑ c ∈ Bins, binMassS S T z w H a₀ b₀ c : ℕ) : ℝ) ≤ S.card * m := by
    have h1 := sum_binMassS_le S T z w H a₀ b₀ Bins
    have h2 : (∑ x ∈ S, (T x).card) = S.card * m := by
      rw [Finset.sum_congr rfl (fun x hx => (hT x hx).1), Finset.sum_const, smul_eq_mul]
    rw [h2] at h1
    exact_mod_cast h1
  have hlower : Λ * Bins.card ≤ ((∑ c ∈ Bins, binMassS S T z w H a₀ b₀ c : ℕ) : ℝ) := by
    push_cast
    calc Λ * Bins.card = ∑ _c ∈ Bins, Λ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ c ∈ Bins, (binMassS S T z w H a₀ b₀ c : ℝ) := Finset.sum_le_sum hrich
  have hw : 0 < w := by linarith
  have hH : 0 < H := lt_of_lt_of_le (div_pos hρ (by linarith)) hδh
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hΛpos : 0 < Λ := by
    by_contra hneg
    push Not at hneg
    have h1 : Λ * (ca * (3 * H) ^ (-b + α)) * ε ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hε.le
      apply mul_nonpos_of_nonpos_of_nonneg hneg
      exact mul_nonneg hca (Real.rpow_nonneg (by linarith) _)
    have h2 : (0 : ℝ) ≤ (S.card : ℝ) * (128 * J * Mc) := by positivity
    linarith
  have hden : 0 < 64 * J * Mc := by positivity
  have hfinal : Λ * (ca * (3 * H) ^ (-b + α) * (ε * m / 2) / (64 * J * Mc)) ≤ S.card * m :=
    (mul_le_mul_of_nonneg_left hloc hΛpos.le).trans (hlower.trans htotal)
  have e : Λ * (ca * (3 * H) ^ (-b + α) * (ε * m / 2) / (64 * J * Mc)) =
      (Λ * (ca * (3 * H) ^ (-b + α)) * ε) * m / (128 * J * Mc) := by
    field_simp; ring
  rw [e, div_le_iff₀ (by positivity)] at hfinal
  have : (Λ * (ca * (3 * H) ^ (-b + α)) * ε) * m ≤ (S.card * (128 * J * Mc)) * m := by
    nlinarith
  have := le_of_mul_le_mul_right this hmR
  linarith

/-- In one of the two grids shifted by `0` and `H/2`, a real number is at distance at least
`H/4` from the cell boundaries: every point within `H/4` of it lies in its cell. -/
theorem exists_good_shift {H u : ℝ} (hH : 0 < H) :
    ∃ σ ∈ ({0, H / 2} : Finset ℝ), ∀ v : ℝ, |v - u| ≤ H / 4 →
      ⌊(v - σ) / H⌋ = ⌊(u - σ) / H⌋ := by
  set k := ⌊u / H⌋ with hk
  have hk1 : (k : ℝ) ≤ u / H := Int.floor_le _
  have hk2 : u / H < k + 1 := Int.lt_floor_add_one _
  by_cases hlow : u / H - k < 1 / 4 ∨ 3 / 4 ≤ u / H - k
  · -- use the shifted grid
    refine ⟨H / 2, by simp, ?_⟩
    intro v hv
    have hv' : |v / H - u / H| ≤ 1 / 4 := by
      rw [show v / H - u / H = (v - u) / H by ring, abs_div, abs_of_pos hH, div_le_iff₀ hH]
      linarith
    obtain ⟨hv1, hv2⟩ := abs_le.mp hv'
    have e1 : (v - H / 2) / H = v / H - 1 / 2 := by field_simp
    have e2 : (u - H / 2) / H = u / H - 1 / 2 := by field_simp
    rw [e1, e2]
    rcases hlow with h | h
    · -- `u/H - 1/2` lies in `[k - 1/2, k - 1/4)`, so both floors are `k - 1`
      have hu : ⌊u / H - 1 / 2⌋ = k - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      have hvv : ⌊v / H - 1 / 2⌋ = k - 1 := by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
      rw [hu, hvv]
    · have hu : ⌊u / H - 1 / 2⌋ = k := by
        rw [Int.floor_eq_iff]; constructor <;> linarith
      have hvv : ⌊v / H - 1 / 2⌋ = k := by
        rw [Int.floor_eq_iff]; constructor <;> linarith
      rw [hu, hvv]
  · push Not at hlow
    refine ⟨0, by simp, ?_⟩
    intro v hv
    have hv' : |v / H - u / H| ≤ 1 / 4 := by
      rw [show v / H - u / H = (v - u) / H by ring, abs_div, abs_of_pos hH, div_le_iff₀ hH]
      linarith
    obtain ⟨hv1, hv2⟩ := abs_le.mp hv'
    simp only [sub_zero]
    have hvv : ⌊v / H⌋ = k := by
      rw [Int.floor_eq_iff]; constructor <;> linarith [hlow.1, hlow.2]
    rw [hvv]

/-- For lines through a common point of the cell, in a common fine cell of slope width
`c₀`, the rescaled coordinates differ by at most `c₀/2` and `c₀/4 + ρ/w`. -/
theorem lnMap_close_of_common_point {z y l l' : Plane} {w ρ c₀ : ℝ} (hw : 0 < w)
    (hy : |y 0 - z 0| ≤ w / 2)
    (hl : |y 1 - l 0 * y 0 - l 1| ≤ ρ) (hl' : |y 1 - l' 0 * y 0 - l' 1| ≤ ρ)
    (h0 : |l' 0 - l 0| ≤ c₀) :
    |lnMap z w l' 0 - lnMap z w l 0| ≤ c₀ / 2 ∧
      |lnMap z w l' 1 - lnMap z w l 1| ≤ c₀ / 4 + ρ / w := by
  simp only [lnMap_zero, lnMap_one]
  constructor
  · rw [show l' 0 / 2 - l 0 / 2 = (l' 0 - l 0) / 2 by ring, abs_div]
    norm_num
    linarith
  · have hw2 : 0 < 2 * w := by positivity
    have e : (l' 1 + l' 0 * z 0 - z 1) / (2 * w) - (l 1 + l 0 * z 0 - z 1) / (2 * w) =
        ((l' 0 - l 0) * (z 0 - y 0) - ((y 1 - l' 0 * y 0 - l' 1) - (y 1 - l 0 * y 0 - l 1))) /
          (2 * w) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos hw2, div_le_iff₀ hw2]
    have hprod : |(l' 0 - l 0) * (z 0 - y 0)| ≤ c₀ * (w / 2) := by
      rw [abs_mul, abs_sub_comm (z 0) (y 0)]
      exact mul_le_mul h0 hy (abs_nonneg _) (le_trans (abs_nonneg _) h0)
    have hres := abs_sub (y 1 - l' 0 * y 0 - l' 1) (y 1 - l 0 * y 0 - l 1)
    have htot := abs_sub ((l' 0 - l 0) * (z 0 - y 0))
      ((y 1 - l' 0 * y 0 - l' 1) - (y 1 - l 0 * y 0 - l 1))
    have hc0 : 0 ≤ c₀ := le_trans (abs_nonneg _) h0
    have : (c₀ / 4 + ρ / w) * (2 * w) = c₀ * (w / 2) + 2 * ρ := by field_simp; ring
    rw [this]
    linarith

/-- Sharp two ends in one cell: all but `4 ε #S m` pencil lines are shared by fewer than
`Λ / M` points of the cell. -/
theorem two_ends_sharp {s d b α ηa ρa ca : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hd : 0 ≤ d)
    (hd2 : d ≤ 2)
    (hB : ∀ ρ : ℝ, 0 < ρ → ρ < ρa → ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      LCfg ρ ηa s d P m T → ca * ρ ^ (-b + α) * m ≤ ((P.biUnion T).card : ℝ))
    (hca : 0 ≤ ca)
    {ρ η w H A lam ε Λ Mc c₀ : ℝ} {J m M : ℕ} {D : Type*} [DecidableEq D]
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hη : 0 ≤ η) (hρw : ρ ≤ w / 2) (hw4 : w ≤ 1 / 4)
    (hδh : ρ / (2 * w) ≤ H) (h3 : 3 * H < ρa) (hH2 : H ≤ 1 / 2)
    (hJ : 1 ≤ J) (hloss : 128 * ((J : ℝ) * J) * A ≤ (3 * H) ^ (-ηa))
    (hlam : 0 < lam) (hε : 0 < ε) (hm : 0 < m) (hMc : 0 < Mc)
    (hAP : 288 * ρ ^ (-η) / (ε * lam) ≤ A) (hAL : 26 * ρ ^ (-η) / ε ≤ A) (hA9 : 9 ≤ A)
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
    (hcap : ∀ a ∈ ({0, H / 2} : Finset ℝ), ∀ b ∈ ({0, H / 2} : Finset ℝ), ∀ x ∈ S,
      ∀ c : ℤ × ℤ, (((T x).filter (fun l => cell H (lnMapS z w a b l) = c)).card : ℝ) ≤ Mc)
    (cf : Plane → D)
    (hcf : ∀ x ∈ S, ∀ l ∈ T x, ((T x).filter (fun l' => cf l' = cf l)).card = M)
    (hcfsmall : ∀ l l' : Plane, cf l = cf l' → |l' 0 - l 0| ≤ c₀)
    (hc₀ : 2 * c₀ ≤ H) (hc₀ρ : c₀ + 4 * (ρ / w) ≤ H)
    (hΛ : (S.card : ℝ) * (128 * J * Mc) < Λ * (ca * (3 * H) ^ (-b + α)) * ε) :
    ∃ G : Plane → Finset Plane, (∀ x ∈ S, G x ⊆ T x) ∧
      (S.card : ℝ) * m - ((∑ x ∈ S, (G x).card : ℕ) : ℝ) ≤ 4 * ε * S.card * m ∧
      ∀ x ∈ S, ∀ l ∈ G x, (((S.filter (fun y => l ∈ T y)).card : ℝ)) * M < Λ := by
  classical
  have hw : 0 < w := by linarith
  have hH : 0 < H := lt_of_lt_of_le (div_pos hρ (by linarith)) hδh
  -- the good shifts of a line
  have hgood : ∀ l : Plane, ∃ a ∈ ({0, H / 2} : Finset ℝ), ∃ b ∈ ({0, H / 2} : Finset ℝ),
      ∀ v : Plane, |v 0 - lnMap z w l 0| ≤ H / 4 → |v 1 - lnMap z w l 1| ≤ H / 4 →
        cell H (WithLp.toLp 2 ![v 0 - a, v 1 - b]) = lbinS z w H a b l := by
    intro l
    obtain ⟨a, ha, hav⟩ := exists_good_shift (u := lnMap z w l 0) hH
    obtain ⟨b, hb, hbv⟩ := exists_good_shift (u := lnMap z w l 1) hH
    refine ⟨a, ha, b, hb, ?_⟩
    intro v hv0 hv1
    simp only [lbinS, cell, lnMapS_zero, lnMapS_one]
    simp only [Prod.mk.injEq]
    constructor
    · simpa using hav (v 0) hv0
    · simpa using hbv (v 1) hv1
  choose ga hga gb hgb hgv using hgood
  have hshift_small : ∀ a ∈ ({0, H / 2} : Finset ℝ), |a| ≤ 1 / 4 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp
    · rw [abs_of_pos (by positivity)]; linarith
  -- retained lines: the good bin of the line is not rich
  let G : Plane → Finset Plane := fun x => (T x).filter (fun l =>
    (binMassS S T z w H (ga l) (gb l) (lbinS z w H (ga l) (gb l) l) : ℝ) < Λ)
  refine ⟨G, fun x _ => Finset.filter_subset _ _, ?_, ?_⟩
  · -- discarded mass, grid by grid
    have hmesh : ∀ a ∈ ({0, H / 2} : Finset ℝ), ∀ b ∈ ({0, H / 2} : Finset ℝ),
        ((∑ x ∈ S, (richLinesS S T z w H a b Λ x).card : ℕ) : ℝ) ≤ ε * S.card * m := by
      intro a ha b hb
      exact two_ends_mass_shift hs hs1 hd hd2 hB hca hρ hρ1 hη hρw hw4 hδh h3 hJ hloss hlam hε hm
        hMc hAP hAL hA9 (hshift_small a ha) (hshift_small b hb) z hz P hPfrost S hSP hScell
        hSmass hScard T hT (hcap a ha b hb) hΛ
    have hdisc : ∀ x ∈ S, ((T x).card : ℝ) - (G x).card ≤
        ∑ a ∈ ({0, H / 2} : Finset ℝ), ∑ b ∈ ({0, H / 2} : Finset ℝ),
          ((richLinesS S T z w H a b Λ x).card : ℝ) := by
      intro x _
      have hsub : T x \ G x ⊆ ({0, H / 2} : Finset ℝ).biUnion (fun a =>
          ({0, H / 2} : Finset ℝ).biUnion (fun b => richLinesS S T z w H a b Λ x)) := by
        intro l hl
        obtain ⟨hlT, hlG⟩ := Finset.mem_sdiff.mp hl
        have hge : Λ ≤ (binMassS S T z w H (ga l) (gb l) (lbinS z w H (ga l) (gb l) l) : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact hlG (Finset.mem_filter.mpr ⟨hlT, hlt⟩)
        exact Finset.mem_biUnion.mpr ⟨ga l, hga l, Finset.mem_biUnion.mpr ⟨gb l, hgb l,
          Finset.mem_filter.mpr ⟨hlT, hge⟩⟩⟩
      have h1 : ((T x \ G x).card : ℝ) ≤ ∑ a ∈ ({0, H / 2} : Finset ℝ),
          ∑ b ∈ ({0, H / 2} : Finset ℝ), ((richLinesS S T z w H a b Λ x).card : ℝ) := by
        calc ((T x \ G x).card : ℝ) ≤ (((({0, H / 2} : Finset ℝ).biUnion (fun a =>
              ({0, H / 2} : Finset ℝ).biUnion (fun b => richLinesS S T z w H a b Λ x)))).card :
                ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ ∑ a ∈ ({0, H / 2} : Finset ℝ), ((({0, H / 2} : Finset ℝ).biUnion
                (fun b => richLinesS S T z w H a b Λ x)).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ _ := by
              apply Finset.sum_le_sum
              intro a _
              exact_mod_cast Finset.card_biUnion_le
      have h3 : ((T x \ G x).card : ℝ) = (T x).card - (G x).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
        push_cast [Finset.card_le_card (Finset.filter_subset _ _)]
        ring
      linarith
    have htot : (S.card : ℝ) * m = ∑ x ∈ S, ((T x).card : ℝ) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(hT x hx).1]), Finset.sum_const,
        nsmul_eq_mul]
    have hpair : (({0, H / 2} : Finset ℝ).card : ℝ) ≤ 2 := by
      exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)
    calc (S.card : ℝ) * m - ((∑ x ∈ S, (G x).card : ℕ) : ℝ) =
        ∑ x ∈ S, (((T x).card : ℝ) - (G x).card) := by
          rw [htot]; push_cast; rw [Finset.sum_sub_distrib]
      _ ≤ ∑ x ∈ S, ∑ a ∈ ({0, H / 2} : Finset ℝ), ∑ b ∈ ({0, H / 2} : Finset ℝ),
          ((richLinesS S T z w H a b Λ x).card : ℝ) := Finset.sum_le_sum hdisc
      _ = ∑ a ∈ ({0, H / 2} : Finset ℝ), ∑ b ∈ ({0, H / 2} : Finset ℝ),
          ∑ x ∈ S, ((richLinesS S T z w H a b Λ x).card : ℝ) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_comm]
      _ ≤ ∑ _a ∈ ({0, H / 2} : Finset ℝ), ∑ _b ∈ ({0, H / 2} : Finset ℝ), ε * S.card * m := by
          apply Finset.sum_le_sum
          intro a ha
          apply Finset.sum_le_sum
          intro b hb
          have := hmesh a ha b hb
          push_cast at this
          exact this
      _ = (({0, H / 2} : Finset ℝ).card : ℝ) * ((({0, H / 2} : Finset ℝ).card : ℝ) *
          (ε * S.card * m)) := by
          rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ 2 * (2 * (ε * S.card * m)) := by
          have h0 : 0 ≤ ε * S.card * m := by positivity
          have hc0 : (0 : ℝ) ≤ (({0, H / 2} : Finset ℝ).card : ℝ) := Nat.cast_nonneg _
          have := mul_le_mul_of_nonneg_right hpair h0
          nlinarith
      _ = 4 * ε * S.card * m := by ring
  · -- the sharp count
    intro x hx l hl
    have hlT : l ∈ T x := (Finset.mem_filter.mp hl).1
    have hlt : (binMassS S T z w H (ga l) (gb l) (lbinS z w H (ga l) (gb l) l) : ℝ) < Λ :=
      (Finset.mem_filter.mp hl).2
    have hcount : (S.filter (fun y => l ∈ T y)).card * M ≤
        binMassS S T z w H (ga l) (gb l) (lbinS z w H (ga l) (gb l) l) := by
      unfold binMassS
      calc (S.filter (fun y => l ∈ T y)).card * M =
          ∑ y ∈ S.filter (fun y => l ∈ T y), ((T y).filter (fun l' => cf l' = cf l)).card := by
            rw [Finset.sum_congr rfl (fun y hy => hcf y (Finset.mem_filter.mp hy).1 l
              (Finset.mem_filter.mp hy).2), Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ y ∈ S.filter (fun y => l ∈ T y),
            ((T y).filter (fun l' => lbinS z w H (ga l) (gb l) l' =
              lbinS z w H (ga l) (gb l) l)).card := by
            apply Finset.sum_le_sum
            intro y hy
            obtain ⟨hyS, hly⟩ := Finset.mem_filter.mp hy
            apply Finset.card_le_card
            intro l' hl'
            obtain ⟨hl'T, hl'c⟩ := Finset.mem_filter.mp hl'
            refine Finset.mem_filter.mpr ⟨hl'T, ?_⟩
            obtain ⟨-, -, -, -, hinc⟩ := hT y hyS
            have hclose := lnMap_close_of_common_point (z := z) hw (hScell y hyS).1
              (hinc l hly) (hinc l' hl'T) (hcfsmall l l' hl'c.symm)
            have hv0 : |lnMap z w l' 0 - lnMap z w l 0| ≤ H / 4 := by linarith [hclose.1]
            have hv1 : |lnMap z w l' 1 - lnMap z w l 1| ≤ H / 4 := by
              have : c₀ / 4 + ρ / w ≤ H / 4 := by linarith
              linarith [hclose.2]
            have := hgv l (lnMap z w l') hv0 hv1
            rw [← this]
            simp only [lbinS, lnMapS]
        _ ≤ ∑ y ∈ S, ((T y).filter (fun l' => lbinS z w H (ga l) (gb l) l' =
              lbinS z w H (ga l) (gb l) l)).card := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro _ _ _
            exact Nat.zero_le _
    calc (((S.filter (fun y => l ∈ T y)).card : ℝ)) * M =
        (((S.filter (fun y => l ∈ T y)).card * M : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (binMassS S T z w H (ga l) (gb l) (lbinS z w H (ga l) (gb l) l) : ℝ) := by
          exact_mod_cast hcount
      _ < Λ := hlt

end Submission.Obl.br3_rw_sharp_joint_reverse_pruning.Localized
