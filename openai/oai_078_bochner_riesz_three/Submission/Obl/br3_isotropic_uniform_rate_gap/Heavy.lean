import Submission.Obl.br3_isotropic_uniform_rate_gap.Star
import Submission.Obl.br3_isotropic_uniform_rate_gap.TableUniv

/-!
# Heavy velocity cells

`heavyLabel P O U η ω` says that the cell `U ω` has conditional mass at least `η` given
`O = O ω`.  Two conditionally independent copies given `O` have adjacent cells with
probability at most `9 η` plus the mass of heavy cells.  On the heavy part, the cell given
any column that determines `O` takes at most `1/η` values.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open Obs

/-- The cell `U ω` is heavy given `O = O ω`. -/
noncomputable def heavyLabel {Ω κ υ : Type*} [Fintype Ω] [DecidableEq κ] [DecidableEq υ]
    (P : Ω → ℝ) (O : Ω → κ) (U : Ω → υ) (η : ℝ) : Ω → Bool :=
  fun ω => decide (η * fiberMass P O (O ω) ≤ fiberMass P (fun ω' => (U ω', O ω')) (U ω, O ω))

/-- Two cells of `ℤ × ℤ` are adjacent when both coordinates differ by at most one. -/
def Adjacent (u v : ℤ × ℤ) : Prop := |u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1

/-- `star2` is nonnegative (directly from its definition). -/
private theorem star2_nonneg_aux {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) (O : Ω → κ) (x : Ω × Ω) : 0 ≤ star2 P O x := by
  unfold star2
  split_ifs
  · exact div_nonneg (mul_nonneg (hP _) (hP _)) (fiberMass_nonneg P O hP _)
  · exact le_rfl

/-- Summing `star2` over the first copy gives at most `P` of the second copy. -/
private theorem sum_star2_fst_le {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) (O : Ω → κ) (b : Ω) : ∑ a, star2 P O (a, b) ≤ P b := by
  have h : ∑ a, star2 P O (a, b) =
      P b / fiberMass P O (O b) * ∑ a, (if O a = O b then P a else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a _
    unfold star2
    by_cases ha : O a = O b
    · simp only [ha, if_true]
      ring
    · simp only [ha, if_false, mul_zero]
  rw [h]
  have hF : (∑ a, if O a = O b then P a else 0) = fiberMass P O (O b) := rfl
  rw [hF]
  rcases (fiberMass_nonneg P O hP (O b)).eq_or_lt with h0 | hpos
  · rw [← h0]
    simp [hP b]
  · rw [div_mul_cancel₀ _ hpos.ne']

/-- A cell that is light given `O = o` carries at most `η` times the mass of the fiber. -/
private theorem cell_light_le {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) (O : Ω → κ) (U : Ω → ℤ × ℤ) {η : ℝ} (hη : 0 < η)
    (v : ℤ × ℤ) (o : κ) :
    (∑ ω, if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0) ≤
      η * fiberMass P O o := by
  by_cases hh : η * fiberMass P O o ≤ fiberMass P (fun ω' => (U ω', O ω')) (v, o)
  · have hz : ∀ ω, (if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0) =
        0 := by
      intro ω
      rw [if_neg]
      rintro ⟨hU, hO, hY⟩
      have ht : heavyLabel P O U η ω = true := by
        simp only [heavyLabel, hU, hO, decide_eq_true_eq]
        exact hh
      rw [ht] at hY
      exact Bool.noConfusion hY
    rw [sum_congr rfl fun ω _ => hz ω, sum_const_zero]
    exact mul_nonneg hη.le (fiberMass_nonneg P O hP o)
  · push_neg at hh
    calc (∑ ω, if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0)
        ≤ ∑ ω, (if (U ω, O ω) = (v, o) then P ω else 0) := by
          apply sum_le_sum
          intro ω _
          by_cases hc : (U ω, O ω) = (v, o)
          · rw [if_pos hc]
            split_ifs
            · exact le_rfl
            · exact hP ω
          · have hn : ¬ (U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false) := by
              rintro ⟨h1, h2, -⟩
              exact hc (by rw [h1, h2])
            rw [if_neg hn, if_neg hc]
      _ = fiberMass P (fun ω' => (U ω', O ω')) (v, o) := rfl
      _ ≤ η * fiberMass P O o := hh.le

/-- The light cells adjacent to a given cell carry at most `9 η` times the fiber mass. -/
private theorem light_adjacent_le {Ω κ : Type*} [Fintype Ω] [DecidableEq κ] {P : Ω → ℝ}
    (hP : ∀ ω, 0 ≤ P ω) (O : Ω → κ) (U : Ω → ℤ × ℤ) {η : ℝ} (hη : 0 < η)
    (u : ℤ × ℤ) (o : κ) :
    (∑ ω, if (|u.1 - (U ω).1| ≤ 1 ∧ |u.2 - (U ω).2| ≤ 1) ∧ O ω = o ∧
      heavyLabel P O U η ω = false then P ω else 0) ≤ 9 * (η * fiberMass P O o) := by
  set box : Finset (ℤ × ℤ) := (Icc (u.1 - 1) (u.1 + 1)) ×ˢ (Icc (u.2 - 1) (u.2 + 1))
    with hboxdef
  have hbox : box.card = 9 := by
    simp only [hboxdef, card_product, Int.card_Icc]
    have h (z : ℤ) : (z + 1 + 1 - (z - 1)).toNat = 3 := by omega
    rw [h, h]
  have hmem : ∀ v : ℤ × ℤ, (|u.1 - v.1| ≤ 1 ∧ |u.2 - v.2| ≤ 1) → v ∈ box := by
    intro v hv
    obtain ⟨h1, h2⟩ := hv
    rw [abs_le] at h1 h2
    simp only [hboxdef, mem_product, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have hnn : ∀ ω v, 0 ≤ (if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω
      else 0) := by
    intro ω v
    split_ifs
    · exact hP ω
    · exact le_rfl
  have hpt : ∀ ω, (if (|u.1 - (U ω).1| ≤ 1 ∧ |u.2 - (U ω).2| ≤ 1) ∧ O ω = o ∧
      heavyLabel P O U η ω = false then P ω else 0) ≤ ∑ v ∈ box,
        (if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0) := by
    intro ω
    by_cases hc : (|u.1 - (U ω).1| ≤ 1 ∧ |u.2 - (U ω).2| ≤ 1) ∧ O ω = o ∧
        heavyLabel P O U η ω = false
    · rw [if_pos hc]
      have hv := hmem _ hc.1
      have hsingle := single_le_sum (f := fun v =>
        if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0)
        (fun v _ => hnn ω v) hv
      have heq : (if U ω = U ω ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0) =
          P ω := if_pos ⟨rfl, hc.2.1, hc.2.2⟩
      rw [heq] at hsingle
      exact hsingle
    · rw [if_neg hc]
      exact sum_nonneg fun v _ => hnn ω v
  calc (∑ ω, if (|u.1 - (U ω).1| ≤ 1 ∧ |u.2 - (U ω).2| ≤ 1) ∧ O ω = o ∧
        heavyLabel P O U η ω = false then P ω else 0)
      ≤ ∑ ω, ∑ v ∈ box,
          (if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0) :=
        sum_le_sum fun ω _ => hpt ω
    _ = ∑ v ∈ box, ∑ ω,
          (if U ω = v ∧ O ω = o ∧ heavyLabel P O U η ω = false then P ω else 0) := sum_comm
    _ ≤ ∑ _v ∈ box, η * fiberMass P O o :=
        sum_le_sum fun v _ => cell_light_le hP O U hη v o
    _ = 9 * (η * fiberMass P O o) := by
        rw [sum_const, hbox, nsmul_eq_mul]
        norm_num

theorem collision_le_heavy {Ω κ : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq κ]
    {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1) (O : Ω → κ) (U : Ω → ℤ × ℤ)
    {η : ℝ} (hη : 0 < η) (E : Ω × Ω → Prop) [DecidablePred E]
    (hE : ∀ x, E x → Adjacent (U x.1) (U x.2)) :
    (∑ x, if E x then star2 P O x else 0) ≤
      9 * η + ∑ ω, if heavyLabel P O U η ω = true then P ω else 0 := by
  set Y := heavyLabel P O U η with hYdef
  -- pointwise domination by a heavy part and a light part
  have hpt : ∀ x : Ω × Ω, (if E x then star2 P O x else 0) ≤
      (if Y x.2 = true then star2 P O x else 0) +
        P x.1 / fiberMass P O (O x.1) *
          (if (|(U x.1).1 - (U x.2).1| ≤ 1 ∧ |(U x.1).2 - (U x.2).2| ≤ 1) ∧ O x.2 = O x.1 ∧
            Y x.2 = false then P x.2 else 0) := by
    intro x
    have hs := star2_nonneg_aux hP O x
    have hq : 0 ≤ P x.1 / fiberMass P O (O x.1) :=
      div_nonneg (hP _) (fiberMass_nonneg P O hP _)
    have hA : 0 ≤ (if Y x.2 = true then star2 P O x else 0) := by
      split_ifs
      · exact hs
      · exact le_rfl
    have hB : 0 ≤ P x.1 / fiberMass P O (O x.1) *
        (if (|(U x.1).1 - (U x.2).1| ≤ 1 ∧ |(U x.1).2 - (U x.2).2| ≤ 1) ∧ O x.2 = O x.1 ∧
            Y x.2 = false then P x.2 else 0) := by
      apply mul_nonneg hq
      split_ifs
      · exact hP _
      · exact le_rfl
    by_cases hEx : E x
    · rw [if_pos hEx]
      have hadj := hE x hEx
      by_cases hy : Y x.2 = true
      · rw [if_pos hy]
        linarith
      · have hy' : Y x.2 = false := by
          cases h : Y x.2
          · rfl
          · exact absurd h hy
        rw [if_neg hy, zero_add]
        by_cases hO : O x.1 = O x.2
        · rw [if_pos ⟨hadj, hO.symm, hy'⟩]
          unfold star2
          rw [if_pos hO]
          ring_nf
          exact le_rfl
        · unfold star2
          rw [if_neg hO]
          exact hB
    · rw [if_neg hEx]
      linarith
  -- the heavy part
  have hheavy : (∑ x : Ω × Ω, if Y x.2 = true then star2 P O x else 0) ≤
      ∑ ω, if Y ω = true then P ω else 0 := by
    rw [Fintype.sum_prod_type, sum_comm]
    apply sum_le_sum
    intro b _
    by_cases hb : Y b = true
    · simp only [hb, if_true]
      exact sum_star2_fst_le hP O b
    · have hb' : Y b = false := by simpa using hb
      simp [hb']
  -- the light part
  have hlight : (∑ x : Ω × Ω, P x.1 / fiberMass P O (O x.1) *
      (if (|(U x.1).1 - (U x.2).1| ≤ 1 ∧ |(U x.1).2 - (U x.2).2| ≤ 1) ∧ O x.2 = O x.1 ∧
            Y x.2 = false then P x.2 else 0)) ≤
      9 * η := by
    rw [Fintype.sum_prod_type]
    calc (∑ a, ∑ b, P (a, b).1 / fiberMass P O (O (a, b).1) *
          (if (|(U (a, b).1).1 - (U (a, b).2).1| ≤ 1 ∧ |(U (a, b).1).2 - (U (a, b).2).2| ≤ 1) ∧
            O (a, b).2 = O (a, b).1 ∧ Y (a, b).2 = false then P (a, b).2 else 0))
        = ∑ a, P a / fiberMass P O (O a) *
            ∑ b, (if (|(U a).1 - (U b).1| ≤ 1 ∧ |(U a).2 - (U b).2| ≤ 1) ∧ O b = O a ∧
              Y b = false then P b else 0) := by
          apply sum_congr rfl
          intro a _
          rw [mul_sum]
      _ ≤ ∑ a, P a / fiberMass P O (O a) * (9 * (η * fiberMass P O (O a))) := by
          apply sum_le_sum
          intro a _
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (hP _) (fiberMass_nonneg P O hP _))
          exact light_adjacent_le hP O U hη (U a) (O a)
      _ ≤ ∑ a, 9 * η * P a := by
          apply sum_le_sum
          intro a _
          rcases (fiberMass_nonneg P O hP (O a)).eq_or_lt with h0 | hpos
          · rw [← h0]
            simp only [div_zero, mul_zero]
            exact mul_nonneg (mul_nonneg (by norm_num) hη.le) (hP a)
          · have : P a / fiberMass P O (O a) * (9 * (η * fiberMass P O (O a))) =
                9 * η * P a := by
              field_simp
            rw [this]
      _ = 9 * η := by rw [← mul_sum, hP1, mul_one]
  calc (∑ x, if E x then star2 P O x else 0)
      ≤ ∑ x : Ω × Ω, ((if Y x.2 = true then star2 P O x else 0) +
          P x.1 / fiberMass P O (O x.1) *
            (if (|(U x.1).1 - (U x.2).1| ≤ 1 ∧ |(U x.1).2 - (U x.2).2| ≤ 1) ∧ O x.2 = O x.1 ∧
            Y x.2 = false then P x.2
              else 0)) := sum_le_sum fun x _ => hpt x
    _ = (∑ x : Ω × Ω, if Y x.2 = true then star2 P O x else 0) +
          ∑ x : Ω × Ω, P x.1 / fiberMass P O (O x.1) *
            (if (|(U x.1).1 - (U x.2).1| ≤ 1 ∧ |(U x.1).2 - (U x.2).2| ≤ 1) ∧ O x.2 = O x.1 ∧
            Y x.2 = false then P x.2
              else 0) := sum_add_distrib
    _ ≤ (∑ ω, if Y ω = true then P ω else 0) + 9 * η := add_le_add hheavy hlight
    _ = 9 * η + ∑ ω, if heavyLabel P O U η ω = true then P ω else 0 := by
        rw [add_comm]

/-- Floors of two reals at distance less than the mesh differ by at most one. -/
private theorem floor_div_sub_abs_le {s a b : ℝ} (hs : 0 < s) (h : |a - b| < s) :
    |⌊a / s⌋ - ⌊b / s⌋| ≤ 1 := by
  have h1 : |a / s - b / s| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hs, div_lt_one hs]
    exact h
  rw [abs_lt] at h1
  have ha := Int.floor_le (a / s)
  have ha' := Int.lt_floor_add_one (a / s)
  have hb := Int.floor_le (b / s)
  have hb' := Int.lt_floor_add_one (b / s)
  have c1 : (⌊b / s⌋ : ℝ) < ⌊a / s⌋ + 2 := by linarith
  have c2 : (⌊a / s⌋ : ℝ) < ⌊b / s⌋ + 2 := by linarith
  have d1 : ⌊b / s⌋ < ⌊a / s⌋ + 2 := by exact_mod_cast c1
  have d2 : ⌊a / s⌋ < ⌊b / s⌋ + 2 := by exact_mod_cast c2
  rw [abs_le]
  constructor <;> omega

/-- Close velocities lie in adjacent cells. -/
theorem adjacent_of_close {s : ℝ} (hs : 0 < s) {v v' : ℂ} (h : ‖v - v'‖ < s) :
    Adjacent (Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex s v)
      (Submission.Obl.br3_fixed_shape_cap_standardization.gridIndex s v') := by
  have hre : |v.re - v'.re| < s := by
    have := Complex.abs_re_le_norm (v - v')
    rw [Complex.sub_re] at this
    linarith
  have him : |v.im - v'.im| < s := by
    have := Complex.abs_im_le_norm (v - v')
    rw [Complex.sub_im] at this
    linarith
  exact ⟨floor_div_sub_abs_le hs hre, floor_div_sub_abs_le hs him⟩

/-- On the heavy part, the cell given the column takes at most `1/η` values. -/
theorem heavy_condEnt_le {Ω ι κ υ : Type*} [Fintype Ω] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq υ] {P : Ω → ℝ} (hP : ∀ ω, 0 ≤ P ω) (J : Ω → ι) (O : Ω → κ) (U : Ω → υ)
    (hO : ∀ ω ω', J ω = J ω' → O ω = O ω') {η : ℝ} (hη : 0 < η)
    (hm : 0 < fiberMass P (heavyLabel P O U η) true) :
    condEnt (condLaw P (heavyLabel P O U η) true) U J ≤ Real.log (1 / η) := by
  classical
  set Y := heavyLabel P O U η with hYdef
  set Q := condLaw P Y true with hQdef
  have hQ : ∀ ω, 0 ≤ Q ω := condLaw_nonneg hP Y true
  have hQ1 : ∑ ω, Q ω = 1 := sum_condLaw (P := P) Y hm.ne'
  -- support of `Q`
  have hsupp : ∀ ω, 0 < Q ω → Y ω = true ∧ 0 < P ω := by
    intro ω hω
    simp only [hQdef, condLaw] at hω
    split_ifs at hω with h
    · exact ⟨h, (div_pos_iff_of_pos_right hm).mp hω⟩
    · exact absurd hω (lt_irrefl 0)
  have hbound := condEnt_le_log_of_card hQ U J (N := 1 / η) (by
    intro ω hω
    obtain ⟨-, hPω⟩ := hsupp ω hω
    set o := O ω with hodef
    set S := (univ.filter fun ω' => 0 < Q ω' ∧ J ω' = J ω).image U with hSdef
    -- every value in `S` is a heavy cell at `o`
    have hheavy : ∀ u ∈ S,
        η * fiberMass P O o ≤ fiberMass P (fun ω' => (U ω', O ω')) (u, o) := by
      intro u hu
      obtain ⟨ω', hω', rfl⟩ := mem_image.mp hu
      simp only [mem_filter, mem_univ, true_and] at hω'
      obtain ⟨hY', -⟩ := hsupp ω' hω'.1
      have hO' : O ω' = o := hO ω' ω hω'.2
      have h2 := hY'
      simp only [hYdef, heavyLabel, decide_eq_true_eq] at h2
      rw [hO'] at h2
      exact h2
    -- the cells are disjoint inside the fiber of `o`
    have hsum : ∑ u ∈ S, fiberMass P (fun ω' => (U ω', O ω')) (u, o) ≤
        fiberMass P O o := by
      unfold fiberMass
      rw [sum_comm]
      apply sum_le_sum
      intro ω'' _
      have hnn : 0 ≤ (if O ω'' = o then P ω'' else 0) := by
        split_ifs
        · exact hP ω''
        · exact le_rfl
      by_cases hU : U ω'' ∈ S
      · rw [sum_eq_single (U ω'')]
        · by_cases hOo : O ω'' = o
          · simp [hOo]
          · have : ¬ ((U ω'', O ω'') = (U ω'', o)) := fun h => hOo (Prod.mk.inj h).2
            rw [if_neg this]
            exact hnn
        · intro b _ hb
          have : ¬ ((U ω'', O ω'') = (b, o)) := fun h => hb (Prod.mk.inj h).1.symm
          rw [if_neg this]
        · intro h
          exact absurd hU h
      · rw [sum_eq_zero]
        · exact hnn
        · intro b hb
          have : ¬ ((U ω'', O ω'') = (b, o)) := by
            intro h
            apply hU
            rw [(Prod.mk.inj h).1]
            exact hb
          rw [if_neg this]
    have hFpos : 0 < fiberMass P O o := hPω.trans_le (le_fiberMass P O hP ω)
    have hcard : (S.card : ℝ) * (η * fiberMass P O o) ≤ fiberMass P O o := by
      calc (S.card : ℝ) * (η * fiberMass P O o) = ∑ _u ∈ S, η * fiberMass P O o := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ S, fiberMass P (fun ω' => (U ω', O ω')) (u, o) := sum_le_sum hheavy
        _ ≤ fiberMass P O o := hsum
    rw [le_div_iff₀ hη]
    have h3 : (S.card : ℝ) * η * fiberMass P O o ≤ 1 * fiberMass P O o := by
      rw [one_mul, mul_assoc]
      exact hcard
    exact le_of_mul_le_mul_right h3 hFpos)
  rw [hQ1, mul_one] at hbound
  exact hbound

end Submission.Obl.br3_isotropic_uniform_rate_gap
