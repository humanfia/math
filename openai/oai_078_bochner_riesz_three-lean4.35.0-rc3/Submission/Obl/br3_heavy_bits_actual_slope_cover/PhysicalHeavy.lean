import Submission.Obl.br3_heavy_bits_actual_slope_cover.HeavyEndpoint
import Submission.Lib.BR3ScalarExpansion.Part0

/-!
# Heavy fine blocks of a Frostman set

For a finite `B ⊆ [0,1]` write `cellCount B t` for the number of occupied
dyadic cells `⌊2^t y⌋` of depth `t`, exactly as in the frozen statement.
A Frostman bound at a resolution below depth `n` gives
`2^(b t) ≤ F * cellCount B t`, while one more bit at most doubles the count.
The logarithmic block branching therefore satisfies the hypotheses of the
accepted `heavyProfile_bit_prefix_lower`, and its heavy blocks satisfy the
frozen heavy-bit condition.
-/

namespace Submission.Obl.br3_heavy_bits_actual_slope_cover

open Submission.Lib.BR3ABCEnergy Submission.Lib.BR3SpatialTrees
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP

/-- Occupied dyadic cells of depth `t`. -/
noncomputable def cellCount (B : Finset ℝ) (t : ℕ) : ℕ :=
  (B.image (fun y => ⌊(2 : ℝ)^t*y⌋)).card

/-- Logarithmic branching of the `j`-th block of `r` bits. -/
noncomputable def blockEntropy (B : Finset ℝ) (r j : ℕ) : ℝ :=
  Real.logb 2 (cellCount B (r*(j+1))) - Real.logb 2 (cellCount B (r*j))

theorem cellCount_pos {B : Finset ℝ} (hB : B.Nonempty) (t : ℕ) : 0 < cellCount B t := by
  unfold cellCount
  exact Finset.card_pos.mpr (hB.image _)

/-- `s` more bits at most multiply the number of occupied cells by `2^s`. -/
theorem cellCount_add_le (B : Finset ℝ) (t s : ℕ) :
    cellCount B (t+s) ≤ cellCount B t*2^s := by
  classical
  unfold cellCount
  have hdiv : ∀ y : ℝ, ⌊(2 : ℝ)^(t+s)*y⌋/((2^s : ℕ) : ℤ) = ⌊(2 : ℝ)^t*y⌋ := by
    intro y
    have he : (2 : ℝ)^(t+s)*y = ((2^s : ℕ) : ℝ)*((2 : ℝ)^t*y) := by
      push_cast
      rw [pow_add]
      ring
    rw [he]
    exact Int.natCast_mul_floor_div_cancel (by positivity) _
  apply image_card_le_parents_mul_branch B B (Finset.Subset.refl _)
    (fun y => ⌊(2 : ℝ)^t*y⌋) (fun y => ⌊(2 : ℝ)^(t+s)*y⌋) (2^s)
  intro x _
  have hsub : ((B.filter (fun y => ⌊(2 : ℝ)^t*y⌋ = ⌊(2 : ℝ)^t*x⌋)).image
      (fun y => ⌊(2 : ℝ)^(t+s)*y⌋)) ⊆
      Finset.Ico (((2^s : ℕ) : ℤ)*⌊(2 : ℝ)^t*x⌋) (((2^s : ℕ) : ℤ)*⌊(2 : ℝ)^t*x⌋+((2^s : ℕ) : ℤ)) := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    have hyx := (Finset.mem_filter.mp hy).2
    have hd := hdiv y
    rw [hyx] at hd
    have hpos : (0 : ℤ) < ((2^s : ℕ) : ℤ) := by positivity
    have h1 := Int.ediv_mul_le ⌊(2 : ℝ)^(t+s)*y⌋ hpos.ne'
    have h2 := Int.lt_ediv_add_one_mul_self ⌊(2 : ℝ)^(t+s)*y⌋ hpos
    rw [hd] at h1 h2
    exact Finset.mem_Ico.mpr ⟨by linarith, by linarith⟩
  have hc := Finset.card_le_card hsub
  simp only [Int.card_Ico, add_sub_cancel_left, Int.toNat_natCast] at hc
  exact hc

/-- A subset of `[0,1]` occupies at most two cells at depth zero. -/
theorem cellCount_zero_le {B : Finset ℝ} (hbox : ∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1) :
    cellCount B 0 ≤ 2 := by
  classical
  unfold cellCount
  have hsub : B.image (fun y => ⌊(2 : ℝ)^(0 : ℕ)*y⌋) ⊆ Finset.Icc (0 : ℤ) 1 := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h0, h1⟩ := hbox y hy
    simp only [pow_zero, one_mul, Finset.mem_Icc]
    constructor
    · exact Int.floor_nonneg.mpr h0
    · have h := Int.floor_mono h1
      simpa only [Int.floor_one] using h
  have hc := Finset.card_le_card hsub
  simpa using hc

/-- Two points in one dyadic cell of depth `t` are closer than `2^-t`. -/
theorem dist_lt_of_same_cell {t : ℕ} {x y : ℝ}
    (h : ⌊(2 : ℝ)^t*x⌋ = ⌊(2 : ℝ)^t*y⌋) : |x-y| < 1/(2 : ℝ)^t := by
  have hp : (0 : ℝ) < 2^t := by positivity
  have hxlo := Int.floor_le ((2 : ℝ)^t*x)
  have hxhi := Int.lt_floor_add_one ((2 : ℝ)^t*x)
  have hylo := Int.floor_le ((2 : ℝ)^t*y)
  have hyhi := Int.lt_floor_add_one ((2 : ℝ)^t*y)
  rw [h] at hxlo hxhi
  have ha : |(2 : ℝ)^t*(x-y)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hp] at ha
  rw [lt_div_iff₀ hp]
  linarith

/-- The Frostman bound forces many occupied cells at every depth above the
resolution. -/
theorem rpow_le_mul_cellCount {B : Finset ℝ} (hB : B.Nonempty) {ρ F b : ℝ}
    (hNC : RealFiniteFrostman ρ F b B) {t : ℕ} (hρt : ρ ≤ 1/(2 : ℝ)^t) :
    (2 : ℝ)^(b*t) ≤ F*cellCount B t := by
  classical
  have hBc : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  set q : ℝ → ℤ := fun y => ⌊(2 : ℝ)^t*y⌋ with hq
  have hcell : ∀ v ∈ B.image q, ((B.filter (fun y => q y = v)).card : ℝ) ≤
      F*(1/(2 : ℝ)^t)^b*B.card := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    have hsub : B.filter (fun y => q y = q x) ⊆ B.filter (fun a => dist a x ≤ 1/(2 : ℝ)^t) := by
      intro y hy
      obtain ⟨hyB, hyx⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hyB, ?_⟩
      rw [Real.dist_eq]
      exact (dist_lt_of_same_cell hyx).le
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hNC x _ hρt)
  have hsum : (B.card : ℝ) = ∑ v ∈ B.image q, ((B.filter (fun y => q y = v)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image q B
  have hle : (B.card : ℝ) ≤ (cellCount B t : ℝ)*(F*(1/(2 : ℝ)^t)^b*B.card) := by
    calc
      (B.card : ℝ) = ∑ v ∈ B.image q, ((B.filter (fun y => q y = v)).card : ℝ) := hsum
      _ ≤ ∑ v ∈ B.image q, F*(1/(2 : ℝ)^t)^b*B.card := Finset.sum_le_sum hcell
      _ = ((B.image q).card : ℝ)*(F*(1/(2 : ℝ)^t)^b*B.card) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (cellCount B t : ℝ)*(F*(1/(2 : ℝ)^t)^b*B.card) := rfl
  have hpow : (1/(2 : ℝ)^t)^b*(2 : ℝ)^(b*t) = 1 := by
    have h1 : (1/(2 : ℝ)^t) = (2 : ℝ)^(-(t : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
    rw [h1, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    have : -(t : ℝ)*b+b*t = 0 := by ring
    rw [this, Real.rpow_zero]
  have hpos : (0 : ℝ) < (2 : ℝ)^(b*t) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 1 ≤ (cellCount B t : ℝ)*(F*(1/(2 : ℝ)^t)^b) := by
    have := hle
    have hh : (B.card : ℝ)*1 ≤ (B.card : ℝ)*((cellCount B t : ℝ)*(F*(1/(2 : ℝ)^t)^b)) := by
      nlinarith
    exact le_of_mul_le_mul_left hh hBc
  calc
    (2 : ℝ)^(b*t) = 1*(2 : ℝ)^(b*t) := by ring
    _ ≤ (cellCount B t : ℝ)*(F*(1/(2 : ℝ)^t)^b)*(2 : ℝ)^(b*t) :=
        mul_le_mul_of_nonneg_right h2 hpos.le
    _ = F*cellCount B t*((1/(2 : ℝ)^t)^b*(2 : ℝ)^(b*t)) := by ring
    _ = F*cellCount B t := by rw [hpow, mul_one]

/-- One block carries at most its own number of bits. -/
theorem blockEntropy_le {B : Finset ℝ} (hB : B.Nonempty) (r j : ℕ) :
    blockEntropy B r j ≤ r := by
  unfold blockEntropy
  have hpos := cellCount_pos hB (r*j)
  have hle := cellCount_add_le B (r*j) r
  rw [show r*j+r = r*(j+1) by ring] at hle
  have hle' : (cellCount B (r*(j+1)) : ℝ) ≤ (cellCount B (r*j) : ℝ)*(2 : ℝ)^r := by
    exact_mod_cast hle
  have hpos' : (0 : ℝ) < cellCount B (r*(j+1)) := by exact_mod_cast cellCount_pos hB _
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos' hle'
  rw [Real.logb_mul (by exact_mod_cast hpos.ne') (by positivity),
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  linarith

/-- Block branchings telescope to the total logarithmic count. -/
theorem sum_blockEntropy (B : Finset ℝ) (r k : ℕ) :
    ∑ j ∈ Finset.range k, blockEntropy B r j =
      Real.logb 2 (cellCount B (r*k)) - Real.logb 2 (cellCount B 0) := by
  unfold blockEntropy
  have h := Finset.sum_range_sub (fun j => Real.logb 2 (cellCount B (r*j))) k
  simpa only [mul_zero] using h

/-- A heavy block in logarithmic form is heavy in the frozen multiplicative form. -/
theorem heavy_of_blockEntropy {B : Finset ℝ} (hB : B.Nonempty) {r j : ℕ} {β : ℝ}
    (h : β*r ≤ blockEntropy B r j) :
    (2 : ℝ)^(β*(r : ℝ))*(cellCount B (r*j) : ℝ) ≤ (cellCount B (r*(j+1)) : ℝ) := by
  unfold blockEntropy at h
  have hp0 : (0 : ℝ) < cellCount B (r*j) := by exact_mod_cast cellCount_pos hB _
  have hp1 : (0 : ℝ) < cellCount B (r*(j+1)) := by exact_mod_cast cellCount_pos hB _
  have hmono := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) h
  rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hp1,
    Real.rpow_logb (by norm_num) (by norm_num) hp0, le_div_iff₀ hp0] at hmono
  exact hmono

/-- Bits of complete blocks below `n/r` lie below `n`. -/
theorem blockBits_subset_range {r n : ℕ} {H : Finset ℕ} (hH : H ⊆ Finset.range (n/r)) :
    blockBits r H ⊆ Finset.range n := by
  intro x hx
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨_, hx1⟩ := Finset.mem_Ico.mp hx
  have hjn : j+1 ≤ n/r := Finset.mem_range.mp (hH hj)
  have hmul := Nat.mul_le_mul_left r hjn
  have hdiv : r*(n/r) ≤ n := Nat.mul_div_le n r
  exact Finset.mem_range.mpr (by omega)

/-- A bit of a listed block recovers the block as its quotient. -/
theorem div_eq_of_mem_blockBits {r k : ℕ} {H : Finset ℕ} (hr : 0 < r)
    (hk : k ∈ blockBits r H) : k/r ∈ H := by
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨hx0, hx1⟩ := Finset.mem_Ico.mp hx
  have hkj : k/r = j := by
    apply Nat.div_eq_of_lt_le
    · simpa only [mul_comm] using hx0
    · simpa only [mul_comm] using hx1
  exact hkj ▸ hj

/-- **Physical heavy profile.** A Frostman set at a resolution finer than
depth `n` has a set of complete heavy `r`-blocks below `n` whose bits have
prefix density `b-β` at every depth up to `n`, and each of those bits
satisfies the frozen heavy-bit inequality. -/
theorem physical_heavy_profile (B : Finset ℝ) (hB : B.Nonempty)
    (hbox : ∀ x ∈ B, x ∈ Set.Icc (0 : ℝ) 1)
    {ρ F b β : ℝ} (hF : 0 < F) (hb : b ≤ 1) (hβ : 0 ≤ β)
    (r n : ℕ) (hr : 0 < r) (hρn : ρ ≤ 1/(2 : ℝ)^n)
    (hNC : RealFiniteFrostman ρ F b B) :
    ∃ H ⊆ Finset.range (n/r),
      (∀ k ∈ blockBits r H, (2 : ℝ)^(β*(r : ℝ))*((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r))*y⌋)).card : ℝ) ≤
        ((B.image (fun y => ⌊(2 : ℝ)^(r*(k/r+1))*y⌋)).card : ℝ)) ∧
      ∀ t : ℕ, t ≤ n → (b-β)*t-(Real.logb 2 F+1)-2*r-1 ≤
        ((positivePrefix (blockBits r H) t).card : ℝ) := by
  classical
  let f := blockEntropy B r
  let H := heavyProfile f (n/r) r β
  have hH : H ⊆ Finset.range (n/r) := Finset.filter_subset _ _
  refine ⟨H, hH, ?_, ?_⟩
  · intro k hk
    have hkH := div_eq_of_mem_blockBits hr hk
    have hheavy : β*r ≤ f (k/r) := (Finset.mem_filter.mp hkH).2
    exact heavy_of_blockEntropy hB hheavy
  · apply heavyProfile_bit_prefix_lower_total f n r hr hβ hb
    · intro j _
      exact blockEntropy_le hB r j
    · intro k hk
      have hrk : r*k ≤ n := by
        have := Nat.mul_le_mul_left r hk
        exact this.trans (Nat.mul_div_le n r)
      have hρk : ρ ≤ 1/(2 : ℝ)^(r*k) := by
        apply hρn.trans
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hrk
      have hlow := rpow_le_mul_cellCount hB hNC hρk
      have hpos : (0 : ℝ) < cellCount B (r*k) := by exact_mod_cast cellCount_pos hB _
      have hlogF : Real.logb 2 ((2 : ℝ)^(b*((r*k : ℕ) : ℝ))) ≤ Real.logb 2 (F*cellCount B (r*k)) :=
        Real.logb_le_logb_of_le (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hlow
      rw [Real.logb_rpow (by norm_num) (by norm_num), Real.logb_mul hF.ne' hpos.ne'] at hlogF
      have h0 : Real.logb 2 (cellCount B 0) ≤ 1 := by
        have h0' : (cellCount B 0 : ℝ) ≤ 2 := by exact_mod_cast cellCount_zero_le hbox
        have hp0 : (0 : ℝ) < cellCount B 0 := by exact_mod_cast cellCount_pos hB _
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hp0 h0'
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have hsum := sum_blockEntropy B r k
      change b*r*k-(Real.logb 2 F+1) ≤ ∑ j ∈ Finset.range k, blockEntropy B r j
      rw [hsum]
      push_cast at hlogF
      nlinarith

end Submission.Obl.br3_heavy_bits_actual_slope_cover
