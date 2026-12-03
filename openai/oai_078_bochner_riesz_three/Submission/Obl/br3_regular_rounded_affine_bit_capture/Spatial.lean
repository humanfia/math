import Mathlib
import Submission.Obl.br3_regular_rounded_affine_bit_capture.SpatialWindow
import Submission.Obl.br3_regular_rounded_affine_bit_capture.Profile

set_option linter.unusedVariables false

/-!
# The spatial entropy budget

Let `G` be the set of source points whose rounded affine image lands in `T`.
The hull mass `V k` (source points in depth-`r k` cells hit by `G`) is antitone in
`k`, at least `#G`, and at most `#B`; under exact regularity
`V k * N k = Z k * #B`, where `N k` counts occupied cells and `Z k` hit cells.
For a non-full level `j` the inner window of block depths
`innerStart j ≤ innerEnd j` sees at most `4 * 2^(σ m)` times more hit cells
(`window_hit_cells`).  Chaining these windows gives

  `∏_{j ∉ J} N (innerEnd j) / N (innerStart j) ≤ 2^(σ m l) * (4 * 2^(σ m))^l`,

and the outer windows `(m j - p) / r ≤ (m (j+1) - p) / r` used by the heavy-bit
accounting differ from the inner ones by at most `2 r + u` bits per level.
-/

namespace Submission.Obl.br3_regular_rounded_affine_bit_capture

open Finset
open Submission.Obl.br3_abc_uniform_bad_relations

/-- Chain the window bounds along the levels. -/
theorem chain_bound {V N : ℕ → ℝ} (hV : Antitone V) (hV0 : ∀ k, 0 ≤ V k)
    (hN : ∀ k, 0 < N k) {K : ℝ} (hK : 1 ≤ K) (a b : ℕ → ℕ) (hab : ∀ j, a j ≤ b j)
    (hba : ∀ j, b j ≤ a (j + 1)) (J : Finset ℕ) (L : ℕ)
    (hstep : ∀ j < L, j ∉ J → V (b j) * N (b j) ≤ K * (V (a j) * N (a j))) :
    V (a L) * ∏ j ∈ Finset.range L \ J, (N (b j) / N (a j)) ≤ K ^ L * V (a 0) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have ih' := ih (fun j hj hjJ => hstep j (by omega) hjJ)
    have hPpos : 0 ≤ ∏ j ∈ Finset.range L \ J, (N (b j) / N (a j)) :=
      Finset.prod_nonneg (fun j _ => (div_pos (hN _) (hN _)).le)
    have hK0 : 0 ≤ K := by linarith
    have hVa0 := hV0 (a 0)
    have hKL : K ^ L ≤ K ^ (L + 1) := pow_le_pow_right₀ hK (Nat.le_succ L)
    rw [Finset.range_add_one]
    by_cases hL : L ∈ J
    · rw [Finset.insert_sdiff_of_mem _ hL]
      have hmono : V (a (L + 1)) ≤ V (a L) := hV ((hab L).trans (hba L))
      calc V (a (L + 1)) * ∏ j ∈ Finset.range L \ J, (N (b j) / N (a j))
          ≤ V (a L) * ∏ j ∈ Finset.range L \ J, (N (b j) / N (a j)) :=
            mul_le_mul_of_nonneg_right hmono hPpos
        _ ≤ K ^ L * V (a 0) := ih'
        _ ≤ K ^ (L + 1) * V (a 0) := mul_le_mul_of_nonneg_right hKL hVa0
    · rw [Finset.insert_sdiff_of_notMem _ hL]
      have hnot : L ∉ Finset.range L \ J := by simp
      rw [Finset.prod_insert hnot]
      have hmono : V (a (L + 1)) ≤ V (b L) := hV (hba L)
      have hs := hstep L (by omega) hL
      have hNa := hN (a L)
      have hNb := hN (b L)
      set P := ∏ j ∈ Finset.range L \ J, (N (b j) / N (a j)) with hPdef
      have hX : 0 ≤ N (b L) / N (a L) * P := mul_nonneg (div_pos hNb hNa).le hPpos
      calc V (a (L + 1)) * (N (b L) / N (a L) * P)
          ≤ V (b L) * (N (b L) / N (a L) * P) := mul_le_mul_of_nonneg_right hmono hX
        _ = (V (b L) * N (b L)) / N (a L) * P := by ring
        _ ≤ (K * (V (a L) * N (a L))) / N (a L) * P := by
            apply mul_le_mul_of_nonneg_right _ hPpos
            exact div_le_div_of_nonneg_right hs hNa.le
        _ = K * (V (a L) * P) := by
            rw [div_mul_eq_mul_div, div_eq_iff hNa.ne']
            ring
        _ ≤ K * (K ^ L * V (a 0)) := mul_le_mul_of_nonneg_left ih' hK0
        _ = K ^ (L + 1) * V (a 0) := by ring

/-- First block index of the inner window of level `j`: `⌈(m j - p) / r⌉`. -/
def innerStart (m p r j : ℕ) : ℕ := (m * j - p + (r - 1)) / r

/-- Last block index of the inner window of level `j`. -/
def innerEnd (m p r u j : ℕ) : ℕ := max (innerStart m p r j) ((m * (j + 1) - p - u) / r)

theorem innerStart_le_innerEnd (m p r u j : ℕ) : innerStart m p r j ≤ innerEnd m p r u j :=
  le_max_left _ _

theorem innerEnd_le_innerStart_succ (m p r u j : ℕ) :
    innerEnd m p r u j ≤ innerStart m p r (j + 1) := by
  have hmj : m * j ≤ m * (j + 1) := Nat.mul_le_mul_left m (Nat.le_succ j)
  apply max_le
  · apply Nat.div_le_div_right
    omega
  · apply Nat.div_le_div_right
    omega

theorem innerStart_depth {m p r : ℕ} (hr : 0 < r) (j : ℕ) :
    m * j ≤ p + r * innerStart m p r j := by
  have h1 := Nat.div_add_mod (m * j - p + (r - 1)) r
  have h2 := Nat.mod_lt (m * j - p + (r - 1)) hr
  unfold innerStart
  omega

theorem innerEnd_depth {m p r u j : ℕ}
    (h : innerStart m p r j < (m * (j + 1) - p - u) / r) :
    r * ((m * (j + 1) - p - u) / r) + p + u ≤ m * (j + 1) := by
  have h1 := Nat.mul_div_le (m * (j + 1) - p - u) r
  have h3 : (m * (j + 1) - p - u) / r ≤ m * (j + 1) - p - u := Nat.div_le_self _ _
  omega

theorem innerStart_le_floor_succ {m p r : ℕ} (hr : 0 < r) (j : ℕ) :
    innerStart m p r j ≤ (m * j - p) / r + 1 := by
  unfold innerStart
  calc (m * j - p + (r - 1)) / r ≤ (m * j - p + r) / r := Nat.div_le_div_right (by omega)
    _ = (m * j - p) / r + 1 := Nat.add_div_right _ hr

theorem floor_le_innerStart (m p r j : ℕ) : (m * j - p) / r ≤ innerStart m p r j := by
  unfold innerStart
  exact Nat.div_le_div_right (by omega)

theorem outer_end_le {m p r u : ℕ} (hr : 0 < r) (j : ℕ) :
    r * ((m * (j + 1) - p) / r) ≤ r * innerEnd m p r u j + r + u := by
  have e1 := Nat.mul_div_le (m * (j + 1) - p) r
  have e2 := Nat.div_add_mod (m * (j + 1) - p - u) r
  have e3 := Nat.mod_lt (m * (j + 1) - p - u) hr
  have e4 : (m * (j + 1) - p - u) / r ≤ innerEnd m p r u j := le_max_right _ _
  have e5 : r * ((m * (j + 1) - p - u) / r) ≤ r * innerEnd m p r u j :=
    Nat.mul_le_mul_left r e4
  omega

/-- **Spatial entropy budget.**  For an exactly `r`-regular source set and a rounded
signed affine copy retaining mass `2^(-σ m l)` in a translated `m`-tree whose levels
outside `J` branch at most `2^(σ m)`, the source profile increases by at most
`2 σ m l + (3 r + u + 3) l` across the shifted windows of the levels outside `J`. -/
theorem window_entropy_budget {η σ δ μ : ℝ} {r m l p u : ℕ} (hη : 0 < η)
    (hu : 2 / η ≤ (2 : ℝ) ^ u) (hr : 0 < r) (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (B : Finset ℝ) (hB : B.Nonempty)
    (hreg : ∀ k : ℕ, ∀ x ∈ B, ∀ y ∈ B,
      (B.filter (fun z => ⌊(2 : ℝ) ^ (r * k) * z⌋ = ⌊(2 : ℝ) ^ (r * k) * x⌋)).card =
        (B.filter (fun z => ⌊(2 : ℝ) ^ (r * k) * z⌋ = ⌊(2 : ℝ) ^ (r * k) * y⌋)).card)
    (hμlo : η * (δ * (2 : ℝ) ^ (m * l)) / (2 : ℝ) ^ (p + 1) ≤ |μ|)
    (hμhi : |μ| ≤ (δ * (2 : ℝ) ^ (m * l)) / (2 : ℝ) ^ p)
    (T : Finset ℤ) (s : ℤ) (J : Finset ℕ)
    (htree : ∀ j ∈ Finset.range l, j ∉ J → ∀ z : ℤ,
      (((T.filter (fun y => (y + s) / (2 : ℤ) ^ (m * (l - j)) = z)).image
        (fun y => (y + s) / (2 : ℤ) ^ (m * (l - (j + 1))))).card : ℝ) ≤ (2 : ℝ) ^ (σ * m))
    (t : ℤ)
    (hmass : (2 : ℝ) ^ (-σ * (m * l)) * B.card ≤
      ((B.filter (fun y => ⌊μ * y / δ⌋ + t ∈ T)).card : ℝ)) :
    ∑ j ∈ Finset.range l \ J,
        (sourceProfile r B ((m * (j + 1) - p) / r) - sourceProfile r B ((m * j - p) / r)) ≤
      2 * σ * (m * l) + (3 * r + u + 3) * l := by
  classical
  set G := B.filter (fun y => ⌊μ * y / δ⌋ + t ∈ T) with hGdef
  have hGB : G ⊆ B := Finset.filter_subset _ _
  have hGT : ∀ y ∈ G, ⌊μ * y / δ⌋ + t ∈ T := fun y hy => (Finset.mem_filter.mp hy).2
  let A : ℕ → ℕ := fun j => innerStart m p r j
  let E : ℕ → ℕ := fun j => innerEnd m p r u j
  let V : ℕ → ℝ := fun k => ((hull r B G k).card : ℝ)
  let N : ℕ → ℝ := fun k => (sourceCount r B k : ℝ)
  let K : ℝ := 4 * (2 : ℝ) ^ (σ * m)
  have hK : 1 ≤ K := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (σ * m) := Real.one_le_rpow (by norm_num) (by positivity)
    show 1 ≤ 4 * (2 : ℝ) ^ (σ * m)
    linarith
  have hVanti : Antitone V := fun a b hab => by
    show ((hull r B G b).card : ℝ) ≤ (hull r B G a).card
    exact_mod_cast hull_card_antitone r B G hab
  have hV0 : ∀ k, 0 ≤ V k := fun k => Nat.cast_nonneg _
  have hNpos : ∀ k, 0 < N k := fun k => by
    show (0 : ℝ) < (sourceCount r B k : ℝ)
    exact_mod_cast sourceCount_pos r hB k
  have hid : ∀ k, V k * N k = ((G.image (scalarGrid r k)).card : ℝ) * B.card := by
    intro k
    have h := hull_card_mul_count r hGB k (fun x hx y hy => hreg k x hx y hy)
    show ((hull r B G k).card : ℝ) * (sourceCount r B k : ℝ) =
      ((G.image (scalarGrid r k)).card : ℝ) * B.card
    unfold sourceCount
    exact_mod_cast h
  have hstep : ∀ j < l, j ∉ J → V (E j) * N (E j) ≤ K * (V (A j) * N (A j)) := by
    intro j hjl hjJ
    by_cases hcase : (m * (j + 1) - p - u) / r ≤ innerStart m p r j
    · have hE' : E j = A j := max_eq_left hcase
      rw [hE']
      have := mul_nonneg (hV0 (A j)) (hNpos (A j)).le
      nlinarith
    · replace hcase := lt_of_not_ge hcase
      have hE' : E j = (m * (j + 1) - p - u) / r := max_eq_right hcase.le
      rw [hE', hid, hid]
      have ha : m * j ≤ p + r * A j := innerStart_depth hr j
      have hb := innerEnd_depth hcase
      have hwin := window_hit_cells hδ hη hu hμlo hμhi (by omega) ha hb G
        (treeLabel_children_le T G hGT (htree j (Finset.mem_range.mpr hjl) hjJ))
      have hBc : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
      calc ((G.image (scalarGrid r ((m * (j + 1) - p - u) / r))).card : ℝ) * B.card
          ≤ (K * (G.image (scalarGrid r (A j))).card) * B.card :=
            mul_le_mul_of_nonneg_right hwin hBc
        _ = K * ((G.image (scalarGrid r (A j))).card * B.card) := by ring
  have hchain := chain_bound hVanti hV0 hNpos hK A E
    (fun j => innerStart_le_innerEnd m p r u j)
    (fun j => innerEnd_le_innerStart_succ m p r u j) J l hstep
  -- compare with the mass hypothesis
  have hGV : (G.card : ℝ) ≤ V (A l) := by
    show (G.card : ℝ) ≤ ((hull r B G (A l)).card : ℝ)
    exact_mod_cast card_le_hull_card r hGB (A l)
  have hVB : V (A 0) ≤ B.card := by
    show ((hull r B G (A 0)).card : ℝ) ≤ B.card
    exact_mod_cast hull_card_le r B G (A 0)
  set P := ∏ j ∈ Finset.range l \ J, (N (E j) / N (A j)) with hPdef
  have hPpos : 0 < P := Finset.prod_pos (fun j _ => div_pos (hNpos _) (hNpos _))
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hKl : 0 ≤ K ^ l := pow_nonneg (by linarith) l
  have hmass' : (2 : ℝ) ^ (-σ * (m * l)) * P * B.card ≤ K ^ l * B.card := by
    calc (2 : ℝ) ^ (-σ * (m * l)) * P * B.card
        = (2 : ℝ) ^ (-σ * (m * l)) * B.card * P := by ring
      _ ≤ G.card * P := mul_le_mul_of_nonneg_right hmass hPpos.le
      _ ≤ V (A l) * P := mul_le_mul_of_nonneg_right hGV hPpos.le
      _ ≤ K ^ l * V (A 0) := hchain
      _ ≤ K ^ l * B.card := mul_le_mul_of_nonneg_left hVB hKl
  have h3 : (2 : ℝ) ^ (-σ * (m * l)) * P ≤ K ^ l := le_of_mul_le_mul_right hmass' hBpos
  have h2 : (2 : ℝ) ^ (σ * (m * l)) * (2 : ℝ) ^ (-σ * (m * l)) = 1 := by
    rw [← Real.rpow_add (by norm_num)]
    simp
  have hPle : P ≤ (2 : ℝ) ^ (σ * (m * l)) * K ^ l := by
    calc P = (2 : ℝ) ^ (σ * (m * l)) * ((2 : ℝ) ^ (-σ * (m * l)) * P) := by
          rw [← mul_assoc, h2, one_mul]
      _ ≤ (2 : ℝ) ^ (σ * (m * l)) * K ^ l :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hlogP : Real.logb 2 P =
      ∑ j ∈ Finset.range l \ J, (sourceProfile r B (E j) - sourceProfile r B (A j)) := by
    rw [hPdef, Real.logb_prod _ _ (fun j _ => (div_pos (hNpos _) (hNpos _)).ne')]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.logb_div (hNpos _).ne' (hNpos _).ne']
    rfl
  have hlog4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlogK : Real.logb 2 ((2 : ℝ) ^ (σ * (m * l)) * K ^ l) =
      σ * (m * l) + l * (2 + σ * m) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow]
    show σ * (m * l) + l * Real.logb 2 (4 * (2 : ℝ) ^ (σ * m)) = σ * (m * l) + l * (2 + σ * m)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_rpow (by norm_num) (by norm_num),
      hlog4]
  have hinner : ∑ j ∈ Finset.range l \ J,
      (sourceProfile r B (E j) - sourceProfile r B (A j)) ≤ 2 * σ * (m * l) + 2 * l := by
    rw [← hlogP]
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hPpos hPle
    rw [hlogK] at this
    linarith
  -- outer windows versus inner windows
  have houter : ∀ j, sourceProfile r B ((m * (j + 1) - p) / r) -
      sourceProfile r B ((m * j - p) / r) ≤
      (sourceProfile r B (E j) - sourceProfile r B (A j)) + (2 * r + u) := by
    intro j
    have hmono := sourceProfile_mono r hB
    have hκA : (m * j - p) / r ≤ A j := floor_le_innerStart m p r j
    have hAκ : A j ≤ (m * j - p) / r + 1 := innerStart_le_floor_succ hr j
    have h1 : sourceProfile r B (A j) - sourceProfile r B ((m * j - p) / r) ≤ r := by
      have hinc := sourceProfile_increment_le r hB hκA
      have hd : ((A j : ℕ) : ℝ) - (((m * j - p) / r : ℕ) : ℝ) ≤ 1 := by
        have : ((A j : ℕ) : ℝ) ≤ (((m * j - p) / r : ℕ) : ℝ) + 1 := by exact_mod_cast hAκ
        linarith
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have h2 : sourceProfile r B ((m * (j + 1) - p) / r) - sourceProfile r B (E j) ≤ r + u := by
      by_cases hc : (m * (j + 1) - p) / r ≤ E j
      · have := hmono hc
        have : (0 : ℝ) ≤ r + u := by positivity
        linarith
      · replace hc := lt_of_not_ge hc
        have hinc := sourceProfile_increment_le r hB hc.le
        have hκE : r * ((m * (j + 1) - p) / r) ≤ r * E j + r + u := outer_end_le hr j
        have e1 : (r : ℝ) * (((m * (j + 1) - p) / r : ℕ) : ℝ) ≤ r * ((E j : ℕ) : ℝ) + r + u := by
          exact_mod_cast hκE
        nlinarith
    have hAE : A j ≤ E j := innerStart_le_innerEnd m p r u j
    linarith
  have hcard : ((Finset.range l \ J).card : ℝ) ≤ l := by
    have := (Finset.card_le_card (Finset.sdiff_subset (s := Finset.range l) (t := J))).trans_eq
      (Finset.card_range l)
    exact_mod_cast this
  have hcoef : (0 : ℝ) ≤ 2 * r + u := by positivity
  calc ∑ j ∈ Finset.range l \ J,
        (sourceProfile r B ((m * (j + 1) - p) / r) - sourceProfile r B ((m * j - p) / r))
      ≤ ∑ j ∈ Finset.range l \ J,
        ((sourceProfile r B (E j) - sourceProfile r B (A j)) + (2 * r + u)) :=
        Finset.sum_le_sum (fun j _ => houter j)
    _ = (∑ j ∈ Finset.range l \ J, (sourceProfile r B (E j) - sourceProfile r B (A j))) +
        ((Finset.range l \ J).card : ℝ) * (2 * r + u) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * σ * (m * l) + 2 * l) + (l : ℝ) * (2 * r + u) := by
        gcongr
    _ ≤ 2 * σ * (m * l) + (3 * r + u + 3) * l := by
        have : (0 : ℝ) ≤ (r : ℝ) * l := by positivity
        nlinarith

end Submission.Obl.br3_regular_rounded_affine_bit_capture
