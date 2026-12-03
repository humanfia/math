import Submission.Obl.br3_near_extremizer_coarse_angle_selection.PairInformation

/-!
# The two-copy lower bound for twice the particle-label information

Written by session x0272 from Mathlib and the accepted lib.
-/

namespace Submission.Obl.br3_near_extremizer_coarse_angle_selection

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel

section TwoCopy

variable {γ ρ a : ℝ} (F : FiniteCapData γ ρ a)

/-- The exponent of the two-copy test function at a pair of labels. -/
noncomputable def pairExp (j l : Fin F.m) : ℝ :=
  (1 + γ) * bdep a (lev F j l) + (1 - γ) * a + (1 - γ) * (lev F j l : ℝ) - 2 * F.h

lemma nu_nonneg (l : Fin F.m) : 0 ≤ F.ν l := by
  rw [F.col l]
  exact sum_nonneg (fun i _ => F.nonneg i l)

lemma sum_nu : ∑ l, F.ν l = 1 := by
  simp_rw [F.col]
  rw [sum_comm]
  exact F.prob

/-- The reference mass of the two-copy test is bounded independently of the
alphabets and of the cap level. -/
lemma test_mass_le (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 ≤ a) :
    ∑ i, ∑ j, ∑ l, (if 0 < F.p i j ∧ 0 < F.p i l then
      F.μ i * F.ν j * F.ν l * ρ ^ (-pairExp F j l) else 0) ≤
      640000 * ((⌊a⌋₊ : ℝ) + 1) := by
  classical
  set N := ⌊a⌋₊ with hN
  let compat : Fin F.m → Fin F.m → Prop := fun j l => ∃ i, 0 < F.p i j ∧ 0 < F.p i l
  let f : Fin F.m → Fin F.m → ℝ := fun j l =>
    if compat j l then F.ν l * ρ ^ (F.h - (1 - γ) * (lev F j l : ℝ)) else 0
  have hf0 : ∀ j l, 0 ≤ f j l := by
    intro j l
    simp only [f]
    split_ifs
    · exact mul_nonneg (nu_nonneg F l) (Real.rpow_nonneg hρ.le _)
    · exact le_rfl
  -- Claim A: for each `j`, the partners have bounded weighted mass.
  have hA : ∀ j, ∑ l, f j l ≤ 2500 * ((N : ℝ) + 1) := by
    intro j
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (N + 1)) (g := lev F j)
      (fun l _ => mem_range.mpr (Nat.lt_succ_of_le (lev_le F j l)))]
    calc ∑ t ∈ range (N + 1), ∑ l ∈ univ.filter (fun l => lev F j l = t), f j l
        ≤ ∑ _t ∈ range (N + 1), (2500 : ℝ) := by
          apply sum_le_sum
          intro t ht
          have htN : t ≤ N := Nat.lt_succ_iff.mp (mem_range.mp ht)
          have hle : ∑ l ∈ univ.filter (fun l => lev F j l = t), f j l ≤
              ρ ^ (F.h - (1 - γ) * (t : ℝ)) *
                ∑ l ∈ univ.filter (fun l => compat j l ∧ ang F j l ≤ ρ ^ (t : ℝ)),
                  F.ν l := by
            rw [mul_sum, sum_filter, sum_filter]
            apply sum_le_sum
            intro l _
            by_cases hlt : lev F j l = t
            · simp only [f, hlt, if_true]
              by_cases hc : compat j l
              · have hang : ang F j l ≤ ρ ^ (t : ℝ) := hlt ▸ ang_le_lev F j l
                simp only [hc, hang, and_self, if_true]
                rw [mul_comm]
              · simp only [hc, false_and, if_false]
                exact le_rfl
            · simp only [hlt, if_false]
              split_ifs
              · exact mul_nonneg (Real.rpow_nonneg hρ.le _) (nu_nonneg F l)
              · exact le_rfl
          have hcm := common_mass_le F hρ hρ1 ha j t htN
          calc _ ≤ _ := hle
            _ ≤ ρ ^ (F.h - (1 - γ) * (t : ℝ)) * (2500 * ρ ^ ((1 - γ) * t - F.h)) :=
                mul_le_mul_of_nonneg_left hcm (Real.rpow_nonneg hρ.le _)
            _ = 2500 := by
                rw [mul_left_comm, ← Real.rpow_add hρ]
                ring_nf
                simp
      _ = 2500 * ((N : ℝ) + 1) := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  -- Claim B: each pair of labels contributes at most `256 ν_j f j l`.
  have hB : ∀ j l, (∑ i, if 0 < F.p i j ∧ 0 < F.p i l then
      F.μ i * F.ν j * F.ν l * ρ ^ (-pairExp F j l) else 0) ≤ 256 * F.ν j * f j l := by
    intro j l
    have hrw : (∑ i, if 0 < F.p i j ∧ 0 < F.p i l then
        F.μ i * F.ν j * F.ν l * ρ ^ (-pairExp F j l) else 0) =
        F.ν j * F.ν l * ρ ^ (-pairExp F j l) *
          ∑ i ∈ univ.filter (fun i => 0 < F.p i j ∧ 0 < F.p i l), F.μ i := by
      rw [mul_sum, sum_filter]
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    rw [hrw]
    by_cases hc : compat j l
    · have hpm := pair_mass_le F hρ hρ1 ha j l
      have hcoef : 0 ≤ F.ν j * F.ν l * ρ ^ (-pairExp F j l) :=
        mul_nonneg (mul_nonneg (nu_nonneg F j) (nu_nonneg F l)) (Real.rpow_nonneg hρ.le _)
      calc _ ≤ F.ν j * F.ν l * ρ ^ (-pairExp F j l) *
            (256 * ρ ^ ((1 + γ) * bdep a (lev F j l) + (1 - γ) * a - F.h)) :=
            mul_le_mul_of_nonneg_left hpm hcoef
        _ = 256 * F.ν j * (F.ν l * (ρ ^ (-pairExp F j l) *
            ρ ^ ((1 + γ) * bdep a (lev F j l) + (1 - γ) * a - F.h))) := by ring
        _ = 256 * F.ν j * f j l := by
            rw [← Real.rpow_add hρ]
            simp only [f, hc, if_true]
            congr 3
            unfold pairExp
            ring
    · have hempty : univ.filter (fun i => 0 < F.p i j ∧ 0 < F.p i l) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro i _ hi
        exact hc ⟨i, hi⟩
      rw [hempty, sum_empty, mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (nu_nonneg F j)) (hf0 j l)
  calc ∑ i, ∑ j, ∑ l, (if 0 < F.p i j ∧ 0 < F.p i l then
        F.μ i * F.ν j * F.ν l * ρ ^ (-pairExp F j l) else 0)
      = ∑ j, ∑ l, ∑ i, (if 0 < F.p i j ∧ 0 < F.p i l then
        F.μ i * F.ν j * F.ν l * ρ ^ (-pairExp F j l) else 0) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        exact sum_comm
    _ ≤ ∑ j, ∑ l, 256 * F.ν j * f j l := sum_le_sum (fun j _ => sum_le_sum (fun l _ => hB j l))
    _ = ∑ j, 256 * F.ν j * ∑ l, f j l := by
        apply sum_congr rfl
        intro j _
        rw [mul_sum]
    _ ≤ ∑ j, 256 * F.ν j * (2500 * ((N : ℝ) + 1)) := by
        apply sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (hA j)
          (mul_nonneg (by norm_num) (nu_nonneg F j))
    _ = 640000 * ((N : ℝ) + 1) := by
        rw [← sum_mul, ← mul_sum, sum_nu]
        ring

/-- Two labels sampled independently given the particle. -/
noncomputable def pairW (i : Fin F.n) (j l : Fin F.m) : ℝ := F.p i j * F.p i l / F.μ i

lemma pairW_nonneg (i : Fin F.n) (j l : Fin F.m) : 0 ≤ pairW F i j l :=
  div_nonneg (mul_nonneg (F.nonneg i j) (F.nonneg i l)) (mu_nonneg F i)

lemma p_le_mu (i : Fin F.n) (j : Fin F.m) : F.p i j ≤ F.μ i := by
  rw [F.row i]
  exact single_le_sum (fun l _ => F.nonneg i l) (mem_univ j)

lemma sum_pairW_right (i : Fin F.n) (j : Fin F.m) : ∑ l, pairW F i j l = F.p i j := by
  unfold pairW
  rw [← sum_div, ← mul_sum, ← F.row i]
  by_cases hμ : F.μ i = 0
  · have : F.p i j = 0 := le_antisymm (hμ ▸ p_le_mu F i j) (F.nonneg i j)
    simp [this]
  · field_simp

lemma sum_pairW_left (i : Fin F.n) (l : Fin F.m) : ∑ j, pairW F i j l = F.p i l := by
  unfold pairW
  rw [← sum_div, ← sum_mul, ← F.row i]
  by_cases hμ : F.μ i = 0
  · have : F.p i l = 0 := le_antisymm (hμ ▸ p_le_mu F i l) (F.nonneg i l)
    simp [this]
  · field_simp

lemma sum_pairW : ∑ i, ∑ j, ∑ l, pairW F i j l = 1 := by
  simp_rw [sum_pairW_right]
  exact F.prob

lemma pairW_pos_iff (i : Fin F.n) (j l : Fin F.m) :
    0 < pairW F i j l ↔ 0 < F.p i j ∧ 0 < F.p i l := by
  constructor
  · intro h
    by_contra hn
    rw [not_and_or] at hn
    have hz : F.p i j * F.p i l = 0 := by
      rcases hn with hn | hn
      · rw [le_antisymm (not_lt.mp hn) (F.nonneg i j), zero_mul]
      · rw [le_antisymm (not_lt.mp hn) (F.nonneg i l), mul_zero]
    simp [pairW, hz] at h
  · rintro ⟨hj, hl⟩
    exact div_pos (mul_pos hj hl) (hj.trans_le (p_le_mu F i j))

/-- **Two-copy inequality.** Twice the particle-label information is at least
the expected pair exponent, up to a logarithmic constant depending only on
the aspect. -/
theorem two_copy_lower (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a) :
    Real.log (1 / ρ) * (∑ i, ∑ j, ∑ l, pairW F i j l * pairExp F j l) -
      Real.log (640000 * ((⌊a⌋₊ : ℝ) + 1)) ≤
      2 * ∑ i, ∑ j, F.p i j * Real.log (F.p i j / (F.μ i * F.ν j)) := by
  classical
  set ℓ := Real.log (1 / ρ) with hℓ
  have hlogρ : Real.log ρ = -ℓ := by rw [hℓ, one_div, Real.log_inv, neg_neg]
  let π : Fin F.n × Fin F.m × Fin F.m → ℝ := fun x => pairW F x.1 x.2.1 x.2.2
  let Q : Fin F.n × Fin F.m × Fin F.m → ℝ := fun x =>
    F.μ x.1 * F.ν x.2.1 * F.ν x.2.2 * ρ ^ (-pairExp F x.2.1 x.2.2)
  have hπ0 : ∀ x, 0 ≤ π x := fun x => pairW_nonneg F _ _ _
  have hπ1 : ∑ x, π x = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    exact sum_pairW F
  have hQpos : ∀ x, 0 < π x → 0 < Q x := by
    intro x hx
    obtain ⟨hj, hl⟩ := (pairW_pos_iff F _ _ _).mp hx
    have hμ := hj.trans_le (p_le_mu F x.1 x.2.1)
    have hνj : 0 < F.ν x.2.1 := hj.trans_le (by
      rw [F.col]; exact single_le_sum (fun i _ => F.nonneg i _) (mem_univ x.1))
    have hνl : 0 < F.ν x.2.2 := hl.trans_le (by
      rw [F.col]; exact single_le_sum (fun i _ => F.nonneg i _) (mem_univ x.1))
    exact mul_pos (mul_pos (mul_pos hμ hνj) hνl) (Real.rpow_pos_of_pos hρ _)
  have hg := gibbs_fintype π Q hπ0 hπ1 hQpos
  -- the reference mass
  set X := ∑ x, if 0 < π x then Q x else 0 with hX
  have hXeq : X = ∑ i, ∑ j, ∑ l, (if 0 < F.p i j ∧ 0 < F.p i l then
      F.μ i * F.ν j * F.ν l * ρ ^ (-pairExp F j l) else 0) := by
    rw [hX, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro l _
    simp only [π, Q, pairW_pos_iff]
  have hXle : X ≤ 640000 * ((⌊a⌋₊ : ℝ) + 1) := hXeq ▸ test_mass_le F hρ hρ1.le ha
  have hX0 : 0 ≤ X := sum_nonneg (fun x _ => by
    split_ifs with h
    · exact (hQpos x h).le
    · exact le_rfl)
  have hC1 : (1 : ℝ) ≤ 640000 * ((⌊a⌋₊ : ℝ) + 1) := by
    have : (0 : ℝ) ≤ ⌊a⌋₊ := Nat.cast_nonneg _
    nlinarith
  have hlogX : Real.log X ≤ Real.log (640000 * ((⌊a⌋₊ : ℝ) + 1)) := by
    rcases hX0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hC1
    · exact Real.log_le_log hpos hXle
  -- the termwise identity
  have hterm : ∀ x, π x * Real.log (π x / Q x) =
      π x * Real.log (F.p x.1 x.2.1 / (F.μ x.1 * F.ν x.2.1)) +
      π x * Real.log (F.p x.1 x.2.2 / (F.μ x.1 * F.ν x.2.2)) -
      ℓ * (π x * pairExp F x.2.1 x.2.2) := by
    intro x
    rcases (hπ0 x).eq_or_lt with h0 | hpos
    · rw [← h0]; ring
    obtain ⟨hj, hl⟩ := (pairW_pos_iff F _ _ _).mp hpos
    have hμ := hj.trans_le (p_le_mu F x.1 x.2.1)
    have hνj : 0 < F.ν x.2.1 := hj.trans_le (by
      rw [F.col]; exact single_le_sum (fun i _ => F.nonneg i _) (mem_univ x.1))
    have hνl : 0 < F.ν x.2.2 := hl.trans_le (by
      rw [F.col]; exact single_le_sum (fun i _ => F.nonneg i _) (mem_univ x.1))
    have hΨ : 0 < ρ ^ (-pairExp F x.2.1 x.2.2) := Real.rpow_pos_of_pos hρ _
    have hsplit : π x / Q x = (F.p x.1 x.2.1 / (F.μ x.1 * F.ν x.2.1)) *
        (F.p x.1 x.2.2 / (F.μ x.1 * F.ν x.2.2)) / ρ ^ (-pairExp F x.2.1 x.2.2) := by
      simp only [π, Q, pairW]
      field_simp
    rw [hsplit, Real.log_div (by positivity) hΨ.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hρ, hlogρ]
    ring
  have hsum : ∑ x, π x * Real.log (π x / Q x) =
      2 * (∑ i, ∑ j, F.p i j * Real.log (F.p i j / (F.μ i * F.ν j))) -
      ℓ * (∑ i, ∑ j, ∑ l, pairW F i j l * pairExp F j l) := by
    simp_rw [hterm]
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp only [Fintype.sum_prod_type, π]
    have h1 : ∑ i, ∑ j, ∑ l, pairW F i j l * Real.log (F.p i j / (F.μ i * F.ν j)) =
        ∑ i, ∑ j, F.p i j * Real.log (F.p i j / (F.μ i * F.ν j)) := by
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      rw [← sum_mul, sum_pairW_right]
    have h2 : ∑ i, ∑ j, ∑ l, pairW F i j l * Real.log (F.p i l / (F.μ i * F.ν l)) =
        ∑ i, ∑ l, F.p i l * Real.log (F.p i l / (F.μ i * F.ν l)) := by
      apply sum_congr rfl; intro i _
      rw [sum_comm]
      apply sum_congr rfl; intro l _
      rw [← sum_mul, sum_pairW_left]
    rw [h1, h2]
    ring
  rw [hsum] at hg
  linarith

end TwoCopy

end Submission.Obl.br3_near_extremizer_coarse_angle_selection
