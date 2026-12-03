import Submission.Obl.br3_regular_iterated_sumset_saturation.Grid
import Submission.Obl.br3_regular_iterated_sumset_saturation.Toolkit.SumEntropy
import Submission.Obl.br3_regular_iterated_sumset_saturation.Toolkit.ProductConditioning

namespace Submission.Obl.br3_regular_iterated_sumset_saturation

open Finset
open Submission.Lib.BR3Transport
open Submission.Obl.br3_isotropic_uniform_rate_gap

/-- The concentration hypothesis of o196 for a fixed constant `C`, verbatim. -/
def ConcentrationBound (C : ℝ) : Prop :=
  ∀ (n t : ℕ) (p : Fin t → Fin n → ℝ) (x : Fin t → Fin n → ℝ) (R : ℝ), 0 < R →
    (∀ i a, 0 ≤ p i a) → (∀ i, ∑ a : Fin n, p i a = 1) → (∀ i a b, |x i a - x i b| ≤ R) →
    ∀ V : ℝ, V = ∑ i : Fin t, ∑ a : Fin n, ∑ b : Fin n, p i a * p i b * (x i a - x i b)^2 →
    0 < V → ∀ c : ℝ, (∑ ω ∈ Finset.univ.filter (fun ω : Fin t → Fin n =>
      |(∑ i : Fin t, x i (ω i)) - c| ≤ R), ∏ i : Fin t, p i (ω i)) ≤ C * R / Real.sqrt V

/-- The concentration bound for rows on any finite type, when the values are only
controlled on the support of each row. -/
theorem concentration_of_support {C : ℝ} (hC : ConcentrationBound C)
    {Ω : Type*} [Fintype Ω] (t : ℕ) (p x : Fin t → Ω → ℝ) {R : ℝ} (hR : 0 < R)
    (hp : ∀ i a, 0 ≤ p i a) (hp1 : ∀ i, ∑ a, p i a = 1)
    (hx : ∀ i a b, p i a ≠ 0 → p i b ≠ 0 → |x i a - x i b| ≤ R)
    (hV : 0 < ∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) (c : ℝ) :
    (∑ w ∈ (univ : Finset (Fin t → Ω)).filter (fun w => |(∑ i, x i (w i)) - c| ≤ R),
        ∏ i, p i (w i)) ≤
      C * R / Real.sqrt (∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2) := by
  classical
  have hsupp : ∀ i, ∃ a, p i a ≠ 0 := by
    intro i
    by_contra h
    push Not at h
    have h1 := hp1 i
    simp [h] at h1
  choose a₀ ha₀ using hsupp
  let x' : Fin t → Ω → ℝ := fun i a => if p i a ≠ 0 then x i a else x i (a₀ i)
  have hx'_eq : ∀ i a, p i a ≠ 0 → x' i a = x i a := by
    intro i a ha
    simp only [x', ne_eq, ha, not_false_eq_true, ↓reduceIte]
  have hx'_diam : ∀ i a b, |x' i a - x' i b| ≤ R := by
    intro i a b
    simp only [x']
    split_ifs with ha hb hb
    · exact hx i a b ha hb
    · exact hx i a (a₀ i) ha (ha₀ i)
    · exact hx i (a₀ i) b (ha₀ i) hb
    · exact hx i (a₀ i) (a₀ i) (ha₀ i) (ha₀ i)
  have hVeq : (∑ i, ∑ a, ∑ b, p i a * p i b * (x' i a - x' i b) ^ 2) =
      ∑ i, ∑ a, ∑ b, p i a * p i b * (x i a - x i b) ^ 2 := by
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases ha : p i a = 0
    · simp [ha]
    by_cases hb : p i b = 0
    · simp [hb]
    rw [hx'_eq i a ha, hx'_eq i b hb]
  have hSeq : (∑ w ∈ (univ : Finset (Fin t → Ω)).filter
        (fun w => |(∑ i, x i (w i)) - c| ≤ R), ∏ i, p i (w i)) =
      ∑ w ∈ (univ : Finset (Fin t → Ω)).filter
        (fun w => |(∑ i, x' i (w i)) - c| ≤ R), ∏ i, p i (w i) := by
    rw [sum_filter, sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases hw : ∏ i, p i (w i) = 0
    · simp [hw]
    have hall : ∀ i, p i (w i) ≠ 0 := fun i => (prod_ne_zero_iff.mp hw) i (mem_univ i)
    have hsum : (∑ i, x' i (w i)) = ∑ i, x i (w i) :=
      sum_congr rfl (fun i _ => hx'_eq i _ (hall i))
    rw [hsum]
  rw [hSeq, ← hVeq]
  -- transport to `Fin n`
  let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let E : (Fin t → Fin (Fintype.card Ω)) ≃ (Fin t → Ω) := Equiv.piCongrRight (fun _ => e.symm)
  have key := hC (Fintype.card Ω) t (fun i k => p i (e.symm k)) (fun i k => x' i (e.symm k)) R hR
    (fun i k => hp i _) (fun i => by rw [e.symm.sum_comp (p i)]; exact hp1 i)
    (fun i a b => hx'_diam i _ _) _ rfl
  have hVe : (∑ i : Fin t, ∑ a : Fin (Fintype.card Ω), ∑ b : Fin (Fintype.card Ω),
      p i (e.symm a) * p i (e.symm b) * (x' i (e.symm a) - x' i (e.symm b)) ^ 2) =
      ∑ i, ∑ a, ∑ b, p i a * p i b * (x' i a - x' i b) ^ 2 := by
    apply sum_congr rfl
    intro i _
    rw [← e.symm.sum_comp (fun a => ∑ b, p i a * p i b * (x' i a - x' i b) ^ 2)]
    apply sum_congr rfl
    intro a _
    exact e.symm.sum_comp (fun b => p i (e.symm a) * p i b * (x' i (e.symm a) - x' i b) ^ 2)
  rw [hVe, hVeq] at key
  rw [hVeq]
  refine le_trans (le_of_eq ?_) (key hV c)
  rw [sum_filter, sum_filter, ← E.sum_comp]
  rfl

/-- In a set whose child cells all have the same size, an occupied parent cell has
size (number of children) times (common child size). -/
theorem card_filter_eq_children_mul {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (par ch : α → β) (hnest : ∀ y y', ch y = ch y' → par y = par y')
    (hreg : ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => ch z = ch x)).card = (B.filter (fun z => ch z = ch y)).card)
    {x : α} (hx : x ∈ B) (b : β) :
    (B.filter (fun y => par y = b)).card =
      ((B.filter (fun y => par y = b)).image ch).card * (B.filter (fun z => ch z = ch x)).card := by
  rw [card_eq_sum_card_image ch (B.filter (fun y => par y = b))]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro c hc
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
  have hyB := (mem_filter.mp hy).1
  have hyb := (mem_filter.mp hy).2
  rw [← hreg y hyB x hx, filter_filter]
  congr 1
  apply filter_congr
  intro z _
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨(hnest z y h).trans hyb, h⟩

/-- In a set regular at a parent level and at the following child level, every
occupied parent cell has the same number of children. -/
theorem children_card_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (B : Finset α) (par ch : α → β) (hnest : ∀ y y', ch y = ch y' → par y = par y')
    (hregc : ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => ch z = ch x)).card = (B.filter (fun z => ch z = ch y)).card)
    (hregp : ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => par z = par x)).card = (B.filter (fun z => par z = par y)).card)
    {x y : α} (hx : x ∈ B) (hy : y ∈ B) :
    ((B.filter (fun z => par z = par x)).image ch).card =
      ((B.filter (fun z => par z = par y)).image ch).card := by
  have h1 := card_filter_eq_children_mul B par ch hnest hregc hx (par x)
  have h2 := card_filter_eq_children_mul B par ch hnest hregc hx (par y)
  have hpos : 0 < (B.filter (fun z => ch z = ch x)).card :=
    card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have h3 := hregp x hx y hy
  rw [h1, h2] at h3
  exact Nat.eq_of_mul_eq_mul_right hpos h3

/-- Child cells nest in parent cells. -/
theorem blockIndex_succ_div (m l j : ℕ) (hjl : j < l) (y : ℤ) :
    blockIndex m l (j + 1) y / (2 : ℤ) ^ m = blockIndex m l j y := by
  unfold blockIndex
  rw [Int.ediv_ediv_of_nonneg (by positivity), ← pow_add]
  congr 2
  have : l - j = (l - (j + 1)) + 1 := by omega
  rw [this, Nat.mul_add, Nat.mul_one]

/-- An occupied cell has at most `2^m` children. -/
theorem children_card_le (B : Finset ℤ) (m l j : ℕ) (hjl : j < l) (z : ℤ) :
    ((B.filter (fun y => blockIndex m l j y = z)).image (blockIndex m l (j + 1))).card ≤
      2 ^ m := by
  have hpos : (0 : ℤ) < 2 ^ m := by positivity
  have hsub : (B.filter (fun y => blockIndex m l j y = z)).image (blockIndex m l (j + 1)) ⊆
      Ico (z * 2 ^ m) ((z + 1) * 2 ^ m) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
    have hyz := (mem_filter.mp hy).2
    rw [← blockIndex_succ_div m l j hjl y] at hyz
    rw [mem_Ico]
    constructor
    · rw [← hyz]
      exact Int.ediv_mul_le _ hpos.ne'
    · rw [← hyz]
      exact Int.lt_ediv_add_one_mul_self _ hpos
  have h := card_le_card hsub
  rw [Int.card_Ico] at h
  have hlen : (z + 1) * 2 ^ m - z * 2 ^ m = (2 : ℤ) ^ m := by ring
  rw [hlen] at h
  have h2 : ((2 : ℤ) ^ m).toNat = 2 ^ m := by
    rw [show (2 : ℤ) ^ m = ((2 ^ m : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  omega


/-- The uniform weight on the points of `B`. -/
noncomputable def unifRow (B : Finset ℤ) : B → ℝ := fun _ => ((B.card : ℝ))⁻¹

theorem card_univ_filter_coe (B : Finset ℤ) (f : ℤ → Prop) [DecidablePred f] :
    ((univ : Finset B).filter (fun a : B => f a)).card = (B.filter f).card := by
  rw [card_filter, card_filter]
  exact sum_coe_sort B (fun x => if f x then 1 else 0)

theorem image_univ_filter_coe (B : Finset ℤ) (f : ℤ → Prop) [DecidablePred f] (g : ℤ → ℤ) :
    ((univ : Finset B).filter (fun a : B => f a)).image (fun a : B => g a) =
      (B.filter f).image g := by
  ext c
  simp only [mem_image, mem_filter, mem_univ, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, hfa, rfl⟩
    exact ⟨a, ⟨ha, hfa⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hfa⟩, rfl⟩
    exact ⟨a, ha, hfa, rfl⟩

theorem fiberMass_unifRow (B : Finset ℤ) (f : ℤ → ℤ) (z : ℤ) :
    fiberMass (unifRow B) (fun a : B => f a) z =
      ((B.filter (fun y => f y = z)).card : ℝ) * ((B.card : ℝ))⁻¹ := by
  unfold fiberMass unifRow
  rw [sum_coe_sort B (fun y => if f y = z then ((B.card : ℝ))⁻¹ else 0)]
  rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem filter_card_pos_of_fiberMass_pos (B : Finset ℤ) (f : ℤ → ℤ) (z : ℤ)
    (hz : 0 < fiberMass (unifRow B) (fun a : B => f a) z) :
    0 < (B.filter (fun y => f y = z)).card := by
  rw [fiberMass_unifRow] at hz
  by_contra h
  have h0 : (B.filter (fun y => f y = z)).card = 0 := by omega
  rw [h0] at hz
  simp at hz

/-- The conditional uniform law of a cell gives a sub-event the relative count. -/
theorem condLaw_unifRow_sum (B : Finset ℤ) (f : ℤ → ℤ) (z : ℤ)
    (hz : 0 < fiberMass (unifRow B) (fun a : B => f a) z)
    (g : ℤ → Prop) [DecidablePred g] (hg : ∀ y, g y → f y = z) :
    ∑ ω ∈ (univ : Finset B).filter (fun ω : B => g ω),
        Obs.condLaw (unifRow B) (fun a : B => f a) z ω =
      ((B.filter g).card : ℝ) / (B.filter (fun y => f y = z)).card := by
  have hcard := filter_card_pos_of_fiberMass_pos B f z hz
  have hB : 0 < B.card := lt_of_lt_of_le hcard (card_filter_le _ _)
  rw [sum_filter]
  have hterm : ∀ ω : B, (if g ω then Obs.condLaw (unifRow B) (fun a : B => f a) z ω else 0) =
      if g ω then ((B.card : ℝ))⁻¹ / fiberMass (unifRow B) (fun a : B => f a) z else 0 := by
    intro ω
    split_ifs with h
    · simp only [Obs.condLaw, hg _ h, ↓reduceIte, unifRow]
    · rfl
  rw [sum_congr rfl (fun ω _ => hterm ω)]
  rw [sum_coe_sort B (fun y => if g y then ((B.card : ℝ))⁻¹ /
    fiberMass (unifRow B) (fun a : B => f a) z else 0)]
  rw [← sum_filter, sum_const, nsmul_eq_mul, fiberMass_unifRow]
  have h1 : (0 : ℝ) < B.card := by exact_mod_cast hB
  have h2 : (0 : ℝ) < (B.filter (fun y => f y = z)).card := by exact_mod_cast hcard
  field_simp


/-- The conditional uniform law of a cell with at least three equally heavy children
(the children of a regular set) has a definite pairwise variance. -/
theorem row_pairwise_variance_lower (B : Finset ℤ) (m l j : ℕ) (hjl : j < l)
    (hregc : ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun w => blockIndex m l (j + 1) w = blockIndex m l (j + 1) x)).card =
        (B.filter (fun w => blockIndex m l (j + 1) w = blockIndex m l (j + 1) y)).card)
    (z : ℤ) (hz : 0 < fiberMass (unifRow B) (fun a : B => blockIndex m l j a) z)
    (h3 : 3 ≤ ((B.filter (fun y => blockIndex m l j y = z)).image
      (blockIndex m l (j + 1))).card) :
    ((2 : ℝ) ^ (m * (l - (j + 1))) / (2 : ℝ) ^ m) ^ 2 ≤
      ∑ a, ∑ b, Obs.condLaw (unifRow B) (fun a : B => blockIndex m l j a) z a *
        Obs.condLaw (unifRow B) (fun a : B => blockIndex m l j a) z b *
          (((a : ℤ) : ℝ) - ((b : ℤ) : ℝ)) ^ 2 := by
  classical
  set r := Obs.condLaw (unifRow B) (fun a : B => blockIndex m l j a) z with hr
  have hunif : ∀ ω, 0 ≤ unifRow B ω := fun ω => by unfold unifRow; positivity
  have hP : ∀ ω, 0 ≤ r ω := Obs.condLaw_nonneg hunif _ z
  have hP1 : ∑ ω, r ω = 1 := Obs.sum_condLaw _ hz.ne'
  have hDpos : (0 : ℤ) < (2 : ℤ) ^ (m * (l - (j + 1))) := by positivity
  have hδ : (0 : ℝ) < (2 : ℝ) ^ (m * (l - (j + 1))) := by positivity
  have hq : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  apply selected_grid_cells_pairwise_variance_lower r (fun a : B => ((a : ℤ) : ℝ)) hP hP1
    (fun a : B => blockIndex m l (j + 1) a)
    ((univ : Finset B).filter (fun a : B => blockIndex m l j a = z)) hδ hq
  · intro ω _
    have h1 := Int.ediv_mul_le (ω : ℤ) hDpos.ne'
    have h2 := Int.lt_ediv_add_one_mul_self (ω : ℤ) hDpos
    have hcast : (((2 : ℤ) ^ (m * (l - (j + 1))) : ℤ) : ℝ) = (2 : ℝ) ^ (m * (l - (j + 1))) := by
      push_cast; rfl
    constructor
    · have := (Int.cast_le (R := ℝ)).mpr h1
      push_cast at this
      simpa [blockIndex] using this
    · have := (Int.cast_lt (R := ℝ)).mpr h2
      push_cast at this
      simpa [blockIndex] using this
  · intro c hc
    obtain ⟨y₀, hy₀, rfl⟩ := mem_image.mp hc
    have hy₀z : blockIndex m l j y₀ = z := (mem_filter.mp hy₀).2
    rw [filter_filter]
    rw [condLaw_unifRow_sum B (blockIndex m l j) z hz
      (fun y => blockIndex m l j y = z ∧ blockIndex m l (j + 1) y = blockIndex m l (j + 1) y₀)
      (fun y hy => hy.1)]
    have hsame : B.filter (fun y => blockIndex m l j y = z ∧
        blockIndex m l (j + 1) y = blockIndex m l (j + 1) y₀) =
        B.filter (fun y => blockIndex m l (j + 1) y = blockIndex m l (j + 1) y₀) := by
      apply filter_congr
      intro y _
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [← hy₀z, ← blockIndex_succ_div m l j hjl y, ← blockIndex_succ_div m l j hjl y₀, h]
    rw [hsame]
    have hmul := card_filter_eq_children_mul B (blockIndex m l j) (blockIndex m l (j + 1))
      (fun y y' h => by
        rw [← blockIndex_succ_div m l j hjl y, ← blockIndex_succ_div m l j hjl y', h])
      hregc y₀.2 z
    rw [hmul]
    have hd := children_card_le B m l j hjl z
    have hN : 0 < (B.filter (fun w => blockIndex m l (j + 1) w =
        blockIndex m l (j + 1) y₀)).card := card_pos.mpr ⟨y₀, mem_filter.mpr ⟨y₀.2, rfl⟩⟩
    set d := ((B.filter (fun y => blockIndex m l j y = z)).image (blockIndex m l (j + 1))).card
    set N := (B.filter (fun w => blockIndex m l (j + 1) w = blockIndex m l (j + 1) y₀)).card
    have hd0 : 0 < d := by omega
    have hdR : (d : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hd
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hd0R : (0 : ℝ) < d := by exact_mod_cast hd0
    push_cast
    rw [show (N : ℝ) / (d * N) = 1 / d by field_simp]
    exact one_div_le_one_div_of_le hd0R hdR
  · rw [image_univ_filter_coe B (fun y => blockIndex m l j y = z) (blockIndex m l (j + 1))]
    exact h3


/-- Every occupied level-`j` cell of a regular set has as many children as any other,
so one cell with more than three children forces more than three everywhere. -/
theorem three_lt_children (B : Finset ℤ) (m l j : ℕ) (hjl : j < l)
    (hreg : ∀ k : ℕ, k ≤ l → ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = x / (2 : ℤ) ^ (m*(l-k)))).card =
        (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = y / (2 : ℤ) ^ (m*(l-k)))).card)
    (hbig : ∃ z : ℤ, 3 < ((B.filter (fun y => y / (2 : ℤ) ^ (m*(l-j)) = z)).image
      (fun y => y / (2 : ℤ) ^ (m*(l-(j+1))))).card)
    {x : ℤ} (hx : x ∈ B) :
    3 < ((B.filter (fun y => blockIndex m l j y = blockIndex m l j x)).image
      (blockIndex m l (j + 1))).card := by
  obtain ⟨z₀, hz₀⟩ := hbig
  have hne : ((B.filter (fun y => y / (2 : ℤ) ^ (m*(l-j)) = z₀)).image
      (fun y => y / (2 : ℤ) ^ (m*(l-(j+1))))).Nonempty := card_pos.mp (by omega)
  obtain ⟨c, hc⟩ := hne
  obtain ⟨y₀, hy₀, -⟩ := mem_image.mp hc
  have hy₀B := (mem_filter.mp hy₀).1
  have hy₀z : blockIndex m l j y₀ = z₀ := (mem_filter.mp hy₀).2
  have heq := children_card_eq B (blockIndex m l j) (blockIndex m l (j + 1))
    (fun y y' h => by
      rw [← blockIndex_succ_div m l j hjl y, ← blockIndex_succ_div m l j hjl y', h])
    (fun x hx y hy => hreg (j + 1) hjl x hx y hy) (fun x hx y hy => hreg j hjl.le x hx y hy)
    hx hy₀B
  rw [heq, hy₀z]
  exact hz₀

/-- **Local increment.** Conditionally on the level-`j` cells of all `t` summands, the
`t`-fold sum of uniform points of a regular set gains almost a full block of entropy
between the grids of levels `j - 1` and `j`, at every level with more than three
children. -/
theorem local_increment {C : ℝ} (hC : 0 < C) (hconc : ConcentrationBound C)
    {m t l : ℕ} (ht : 2 * 2 ^ (6 * m) ≤ t) {B : Finset ℤ}
    (hreg : ∀ k : ℕ, k ≤ l → ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = x / (2 : ℤ) ^ (m*(l-k)))).card =
        (B.filter (fun z => z / (2 : ℤ) ^ (m*(l-k)) = y / (2 : ℤ) ^ (m*(l-k)))).card)
    {j : ℕ} (hj1 : 1 ≤ j) (hjl : j < l)
    (hbig : ∃ z : ℤ, 3 < ((B.filter (fun y => y / (2 : ℤ) ^ (m*(l-j)) = z)).image
      (fun y => y / (2 : ℤ) ^ (m*(l-(j+1))))).card)
    (z : Fin t → ℤ)
    (hz : 0 < fiberMass (fun _ : Fin t → B => ∏ _i : Fin t, ((B.card : ℝ))⁻¹)
      (fun w i => blockIndex m l j (w i)) z) :
    Real.log ((2 : ℝ) ^ m) - (Real.log (8 * C) + 1) ≤
      Obs.ent (Obs.condLaw (fun _ : Fin t → B => ∏ _i : Fin t, ((B.card : ℝ))⁻¹)
          (fun w i => blockIndex m l j (w i)) z)
          (fun w => blockIndex m l j (∑ i, (w i : ℤ))) -
      Obs.ent (Obs.condLaw (fun _ : Fin t → B => ∏ _i : Fin t, ((B.card : ℝ))⁻¹)
          (fun w i => blockIndex m l j (w i)) z)
          (fun w => blockIndex m l (j - 1) (∑ i, (w i : ℤ))) := by
  classical
  set r : Fin t → B → ℝ :=
    fun i => Obs.condLaw (unifRow B) (fun a : B => blockIndex m l j a) (z i) with hr
  have hunif : ∀ ω, 0 ≤ unifRow B ω := fun ω => by unfold unifRow; positivity
  have hlaw : Obs.condLaw (fun _ : Fin t → B => ∏ _i : Fin t, ((B.card : ℝ))⁻¹)
      (fun w i => blockIndex m l j (w i)) z = fun w => ∏ i, r i (w i) := by
    funext w
    exact product_condLaw (fun _ => unifRow B) (fun _ a => blockIndex m l j a) z w
  have hzi : ∀ i, 0 < fiberMass (unifRow B) (fun a : B => blockIndex m l j a) (z i) :=
    product_tag_coordinate_pos (fun _ => unifRow B) (fun _ => hunif)
      (fun _ a => blockIndex m l j a) z hz
  have hp : ∀ i a, 0 ≤ r i a := fun i a => Obs.condLaw_nonneg hunif _ (z i) a
  have hp1 : ∀ i, ∑ a, r i a = 1 := fun i => Obs.sum_condLaw _ (hzi i).ne'
  -- every cell `z i` has more than three children
  have h3 : ∀ i, 3 ≤ ((B.filter (fun y => blockIndex m l j y = z i)).image
      (blockIndex m l (j + 1))).card := by
    intro i
    have hpos := filter_card_pos_of_fiberMass_pos B (blockIndex m l j) (z i) (hzi i)
    obtain ⟨a, ha⟩ := card_pos.mp hpos
    have haB := (mem_filter.mp ha).1
    have haz : blockIndex m l j a = z i := (mem_filter.mp ha).2
    have h := three_lt_children B m l j hjl hreg hbig haB
    rw [haz] at h
    omega
  -- the per-row pairwise variance
  set δ : ℝ := (2 : ℝ) ^ (m * (l - (j + 1))) with hδdef
  set q : ℝ := (2 : ℝ) ^ m with hqdef
  set R : ℝ := (2 : ℝ) ^ (m * (l - j)) with hRdef
  have hδ : 0 < δ := by positivity
  have hq : 0 < q := by positivity
  have hRqδ : R = q * δ := by
    rw [hRdef, hqdef, hδdef, ← pow_add]
    congr 1
    have : l - j = (l - (j + 1)) + 1 := by omega
    rw [this, Nat.mul_add, Nat.mul_one, add_comm]
  have hR : 0 < R := by positivity
  let X : Fin t → B → ℝ := fun _ a => ((a : ℤ) : ℝ)
  have hrow : ∀ i, (δ / q) ^ 2 ≤ ∑ a, ∑ b, r i a * r i b * (X i a - X i b) ^ 2 := fun i =>
    row_pairwise_variance_lower B m l j hjl (fun x hx y hy => hreg (j + 1) hjl x hx y hy)
      (z i) (hzi i) (h3 i)
  have hrowvar : ∀ i, (δ / q) ^ 2 / 2 ≤ ∑ a, r i a * (X i a - ∑ b, r i b * X i b) ^ 2 := by
    intro i
    have h := hrow i
    rw [pairwise_second_moment (r i) (X i) (hp1 i)] at h
    linarith
  have htq : 2 * q ^ 6 ≤ (t : ℝ) := by
    have : (2 : ℝ) * q ^ 6 = ((2 * 2 ^ (6 * m) : ℕ) : ℝ) := by
      rw [hqdef]; push_cast; rw [← pow_mul, mul_comm m 6]
    rw [this]
    exact_mod_cast ht
  have htpos : (0 : ℝ) < t := by
    have : (0 : ℝ) < 2 * q ^ 6 := by positivity
    linarith
  have hspread : (q * R) ^ 2 ≤ ∑ i, ∑ a, r i a * (X i a - ∑ b, r i b * X i b) ^ 2 := by
    calc (q * R) ^ 2 ≤ (t : ℝ) * ((δ / q) ^ 2 / 2) := by
          rw [hRqδ, div_pow]
          have hq2 : 0 < q ^ 2 := by positivity
          rw [show q * (q * δ) = q ^ 2 * δ by ring, mul_pow]
          rw [show (t : ℝ) * (δ ^ 2 / q ^ 2 / 2) = (t / (2 * q ^ 2)) * δ ^ 2 by
            field_simp]
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg δ)
          rw [le_div_iff₀ (by positivity)]
          nlinarith [htq]
      _ = ∑ _i : Fin t, (δ / q) ^ 2 / 2 := by simp
      _ ≤ _ := sum_le_sum (fun i _ => hrowvar i)
  have hVpos : 0 < ∑ i, ∑ a, ∑ b, r i a * r i b * (X i a - X i b) ^ 2 := by
    have hlow : (t : ℝ) * (δ / q) ^ 2 ≤ ∑ i, ∑ a, ∑ b, r i a * r i b * (X i a - X i b) ^ 2 := by
      calc (t : ℝ) * (δ / q) ^ 2 = ∑ _i : Fin t, (δ / q) ^ 2 := by simp
        _ ≤ _ := sum_le_sum (fun i _ => hrow i)
    have : 0 < (t : ℝ) * (δ / q) ^ 2 := by positivity
    linarith
  have hsupp : ∀ i a b, r i a ≠ 0 → r i b ≠ 0 → |X i a - X i b| ≤ R := by
    intro i a b ha hb
    have hcell : ∀ c : B, r i c ≠ 0 → blockIndex m l j c = z i := by
      intro c hc
      by_contra hne
      apply hc
      simp only [hr, Obs.condLaw, hne, ↓reduceIte]
    have hLpos : (0 : ℤ) < (2 : ℤ) ^ (m * (l - j)) := by positivity
    have hcast : (((2 : ℤ) ^ (m * (l - j)) : ℤ) : ℝ) = R := by rw [hRdef]; push_cast; rfl
    have hbounds : ∀ c : B, r i c ≠ 0 →
        (z i : ℝ) * R ≤ ((c : ℤ) : ℝ) ∧ ((c : ℤ) : ℝ) < ((z i : ℝ) + 1) * R := by
      intro c hc
      have hcz := hcell c hc
      have h1 := Int.ediv_mul_le (c : ℤ) hLpos.ne'
      have h2 := Int.lt_ediv_add_one_mul_self (c : ℤ) hLpos
      unfold blockIndex at hcz
      rw [hcz] at h1 h2
      constructor
      · have := (Int.cast_le (R := ℝ)).mpr h1
        push_cast at this
        rw [← hcast]; push_cast; exact this
      · have := (Int.cast_lt (R := ℝ)).mpr h2
        push_cast at this
        rw [← hcast]; push_cast; exact this
    obtain ⟨ha1, ha2⟩ := hbounds a ha
    obtain ⟨hb1, hb2⟩ := hbounds b hb
    simp only [X]
    rw [abs_le]
    constructor <;> nlinarith
  have hinc := product_sum_entropy_increment t r X hp hp1 hq hR hC hspread
    (concentration_of_support hconc t r X hR hp hp1 hsupp hVpos)
  rw [hlaw]
  have hfine : (fun w : Fin t → B => blockIndex m l j (∑ i, (w i : ℤ))) =
      fun w => ⌊(∑ i, X i (w i)) / R⌋ := by
    funext w
    rw [blockIndex_floor]
    simp only [X, hRdef]
    push_cast
    rfl
  have hcoarse : (fun w : Fin t → B => blockIndex m l (j - 1) (∑ i, (w i : ℤ))) =
      fun w => ⌊(∑ i, X i (w i)) / (q * R)⌋ := by
    funext w
    rw [blockIndex_previous_floor m l j hj1 hjl.le]
    simp only [X, hRdef, hqdef]
    push_cast
    rfl
  rw [hfine, hcoarse]
  exact hinc

end Submission.Obl.br3_regular_iterated_sumset_saturation
