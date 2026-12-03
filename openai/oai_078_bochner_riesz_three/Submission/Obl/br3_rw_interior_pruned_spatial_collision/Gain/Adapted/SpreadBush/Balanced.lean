import Mathlib
import Submission.Lib.BR3Incidence
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o168 (br3_rw_saturated_spatial_collision), branch x0620, file Submission/Obl/br3_rw_saturated_spatial_collision/Adapted/SpreadBush/Balanced.lean (commit c4314ea; own code of sessions x0618/x0620 on o168, first written by x0620; files under Adapted/ say where their own code came from). Only the namespace and module paths were changed (to Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain).
-- Adapted from LOT tree oai_078_bochner_riesz_three, obligation o141 (br3_rw_ahlfors_two_scale_gain), branch x0514, file Submission/Lib/BR3SpreadBush/Balanced.lean (commit 2e096d0, x0514's pending lib contribution Submission.Lib.BR3SpreadBush; own code of session x0514, first written under Submission/Obl/br3_rw_ahlfors_two_scale_gain/). Only the namespace was changed; to be replaced by an import once it is in lib.


/-!
# The balanced two-scale count

Adapted from: here:o141 (own code of session x0514, first written on o141 branch x0514
under `Submission/Obl/br3_rw_ahlfors_two_scale_gain/`).

At mesh `Δ` with `Δ * Δ ≤ ρ`, partition points into `Δ`-cells and
line parameters into `Δ`-cells. For a line cell `τ` and a point cell `Q`, the
`τ`-users of `Q` are the points of `Q` with an attached line in `τ`; their heights
`x 1 - (τ.1 Δ) x 0` are binned at width `6ρ`. Lines of the `3 × 3` block around `τ`
through users in non-adjacent bins are distinct, and every user carries the
`Δ`-ball of its own fibre. Summing over line cells (each line lies in at most nine
blocks) gives

`#(P.biUnion T) * 18 ≥ (∑_{τ ∈ D} max_Q hcount Q τ) * (min fibre population in a block)`.
-/

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush

open Finset
open Submission.Lib.BR3Incidence (Plane residual)

/-- Point cell at mesh `Δ`. -/
noncomputable def pcell (Δ : ℝ) (x : Plane) : ℤ × ℤ := (⌊x 0 / Δ⌋, ⌊x 1 / Δ⌋)

/-- Line-parameter cell at mesh `Δ`. -/
noncomputable def lcell (Δ : ℝ) (l : Plane) : ℤ × ℤ := (⌊l 0 / Δ⌋, ⌊l 1 / Δ⌋)

/-- `l` lies in the `3 × 3` block of line cells around `τ`. -/
def Near (Δ : ℝ) (τ : ℤ × ℤ) (l : Plane) : Prop :=
  |⌊l 0 / Δ⌋ - τ.1| ≤ 1 ∧ |⌊l 1 / Δ⌋ - τ.2| ≤ 1

open Classical in
/-- The `τ`-users of the point cell `Q`. -/
noncomputable def users (Δ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane)
    (Q τ : ℤ × ℤ) : Finset Plane :=
  P.filter (fun x => pcell Δ x = Q ∧ ∃ l ∈ T x, lcell Δ l = τ)

/-- Height bin of `x` relative to the reference slope of `τ`. -/
noncomputable def heightBin (ρ Δ : ℝ) (τ : ℤ × ℤ) (x : Plane) : ℤ :=
  ⌊(x 1 - ((τ.1 : ℝ) * Δ) * x 0) / (6 * ρ)⌋

/-- Number of occupied height bins of the `τ`-users of `Q`. -/
noncomputable def hcount (ρ Δ : ℝ) (P : Finset Plane) (T : Plane → Finset Plane)
    (Q τ : ℤ × ℤ) : ℕ :=
  ((users Δ P T Q τ).image (heightBin ρ Δ τ)).card

theorem coord_le_dist (x y : Plane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  have h := Submission.Lib.BR3Incidence.plane_dist_sq x y
  have hd := dist_nonneg (x := x) (y := y)
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]
    apply abs_le_of_sq_le_sq _ hd
    · nlinarith [sq_nonneg (x 1 - y 1)]
  · simp only [Fin.mk_one, Fin.isValue]
    apply abs_le_of_sq_le_sq _ hd
    · nlinarith [sq_nonneg (x 0 - y 0)]

theorem floor_close {a b c : ℝ} (hc : 0 < c) (h : |a - b| < c) :
    |⌊a / c⌋ - ⌊b / c⌋| ≤ 1 := by
  have h1 : |a / c - b / c| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hc, div_lt_one hc]; exact h
  have ha := Int.floor_le (a / c)
  have ha' := Int.lt_floor_add_one (a / c)
  have hb := Int.floor_le (b / c)
  have hb' := Int.lt_floor_add_one (b / c)
  rw [abs_lt] at h1
  have hlt : ((⌊a / c⌋ - ⌊b / c⌋ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have hgt : (-2 : ℝ) < ((⌊a / c⌋ - ⌊b / c⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hlt' : ⌊a / c⌋ - ⌊b / c⌋ < 2 := by exact_mod_cast hlt
  have hgt' : -2 < ⌊a / c⌋ - ⌊b / c⌋ := by exact_mod_cast hgt
  rw [abs_le]; constructor <;> omega

theorem floor_close_of_le {a b c : ℝ} (hc : 0 < c) (h : |a - b| ≤ c) :
    |⌊a / c⌋ - ⌊b / c⌋| ≤ 1 := by
  have h1 : |a / c - b / c| ≤ 1 := by
    rw [← sub_div, abs_div, abs_of_pos hc, div_le_one hc]; exact h
  have ha := Int.floor_le (a / c)
  have ha' := Int.lt_floor_add_one (a / c)
  have hb := Int.floor_le (b / c)
  have hb' := Int.lt_floor_add_one (b / c)
  rw [abs_le] at h1
  have hlt : ((⌊a / c⌋ - ⌊b / c⌋ : ℤ) : ℝ) < 2 := by push_cast; linarith
  have hgt : (-2 : ℝ) < ((⌊a / c⌋ - ⌊b / c⌋ : ℤ) : ℝ) := by push_cast; linarith
  have hlt' : ⌊a / c⌋ - ⌊b / c⌋ < 2 := by exact_mod_cast hlt
  have hgt' : -2 < ⌊a / c⌋ - ⌊b / c⌋ := by exact_mod_cast hgt
  rw [abs_le]; constructor <;> omega

theorem near_slope_bound {Δ : ℝ} (hΔ : 0 < Δ) {τ : ℤ × ℤ} {l : Plane}
    (h : Near Δ τ l) : |l 0 - (τ.1 : ℝ) * Δ| ≤ 2 * Δ := by
  have h1 := h.1
  rw [abs_le] at h1
  have hf := Int.floor_le (l 0 / Δ)
  have hf' := Int.lt_floor_add_one (l 0 / Δ)
  have hlo : ((τ.1 : ℤ) : ℝ) - 1 ≤ ((⌊l 0 / Δ⌋ : ℤ) : ℝ) := by
    have : τ.1 - 1 ≤ ⌊l 0 / Δ⌋ := by omega
    exact_mod_cast this
  have hhi : ((⌊l 0 / Δ⌋ : ℤ) : ℝ) ≤ ((τ.1 : ℤ) : ℝ) + 1 := by
    have : ⌊l 0 / Δ⌋ ≤ τ.1 + 1 := by omega
    exact_mod_cast this
  have hlΔ : l 0 = (l 0 / Δ) * Δ := by field_simp
  rw [abs_le]
  constructor
  · have : (τ.1 : ℝ) - 1 ≤ l 0 / Δ := le_trans hlo hf
    have := mul_le_mul_of_nonneg_right this hΔ.le
    nlinarith
  · have : l 0 / Δ < (τ.1 : ℝ) + 2 := by linarith
    have := mul_lt_mul_of_pos_right this hΔ
    nlinarith

theorem pcell_coord {Δ : ℝ} (hΔ : 0 < Δ) {x y : Plane}
    (h : pcell Δ x = pcell Δ y) : |x 0 - y 0| < Δ := by
  have h0 : ⌊x 0 / Δ⌋ = ⌊y 0 / Δ⌋ := congrArg Prod.fst h
  have hf := Int.abs_sub_lt_one_of_floor_eq_floor h0
  rw [← sub_div, abs_div, abs_of_pos hΔ, div_lt_one hΔ] at hf
  exact hf

/-- Two points of one cell on a common line of the block `τ*` lie in adjacent
height bins. -/
theorem heightBin_close {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ ≤ ρ)
    {τ : ℤ × ℤ} {x y l : Plane} (hxy : pcell Δ x = pcell Δ y) (hl : Near Δ τ l)
    (hx : |residual x l| ≤ ρ) (hy : |residual y l| ≤ ρ) :
    |heightBin ρ Δ τ x - heightBin ρ Δ τ y| ≤ 1 := by
  unfold heightBin
  apply floor_close (by positivity)
  have hres := Submission.Lib.BR3Incidence.residual_diff_bound hx hy
  have hslope := near_slope_bound hΔ hl
  have hcoord := pcell_coord hΔ hxy
  set θ : ℝ := (τ.1 : ℝ) * Δ
  have hsplit : (x 1 - θ * x 0) - (y 1 - θ * y 0) =
      ((x 1 - y 1) - l 0 * (x 0 - y 0)) + (l 0 - θ) * (x 0 - y 0) := by ring
  rw [hsplit]
  calc |((x 1 - y 1) - l 0 * (x 0 - y 0)) + (l 0 - θ) * (x 0 - y 0)|
      ≤ |(x 1 - y 1) - l 0 * (x 0 - y 0)| + |(l 0 - θ) * (x 0 - y 0)| := abs_add_le _ _
    _ ≤ 2 * ρ + 2 * Δ * Δ := by
        rw [abs_mul]
        have : |l 0 - θ| * |x 0 - y 0| ≤ 2 * Δ * Δ :=
          mul_le_mul hslope hcoord.le (abs_nonneg _) (by positivity)
        linarith
    _ < 6 * ρ := by nlinarith

open Classical in
/-- Each line lies in at most nine blocks. -/
theorem sum_near_card_le (Δ : ℝ) (L : Finset Plane) (D : Finset (ℤ × ℤ)) :
    ∑ τ ∈ D, (L.filter (Near Δ τ)).card ≤ 9 * L.card := by
  have hswap : ∑ τ ∈ D, (L.filter (Near Δ τ)).card =
      ∑ l ∈ L, (D.filter (fun τ => Near Δ τ l)).card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  rw [hswap, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro l _
  -- the admissible `τ` lie in a 3 × 3 box
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (⌊l 0 / Δ⌋ - 1) (⌊l 0 / Δ⌋ + 1)) ×ˢ (Finset.Icc (⌊l 1 / Δ⌋ - 1) (⌊l 1 / Δ⌋ + 1))
  have hsub : D.filter (fun τ => Near Δ τ l) ⊆ box := by
    intro τ hτ
    have hn := (mem_filter.mp hτ).2
    obtain ⟨h1, h2⟩ := hn
    rw [abs_le] at h1 h2
    simp only [box, mem_product, mem_Icc]
    omega
  calc (D.filter (fun τ => Near Δ τ l)).card ≤ box.card := card_le_card hsub
    _ = 9 := by
      have e1 : (⌊l 0 / Δ⌋ + 1 + 1 - (⌊l 0 / Δ⌋ - 1)).toNat = 3 := by omega
      have e2 : (⌊l 1 / Δ⌋ + 1 + 1 - (⌊l 1 / Δ⌋ - 1)).toNat = 3 := by omega
      simp only [box, card_product, Int.card_Icc, e1, e2]

open Classical in
/-- One parity class of height bins yields pairwise disjoint fibre blocks. -/
theorem parity_class_lower {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ ≤ ρ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (Q τ : ℤ × ℤ) {K : ℝ}
    (hK : ∀ x ∈ users Δ P T Q τ, K ≤ (((T x).filter (Near Δ τ)).card : ℝ))
    (B : Finset ℤ) (hB : B ⊆ (users Δ P T Q τ).image (heightBin ρ Δ τ))
    (hpar : ∀ b ∈ B, ∀ b' ∈ B, b % 2 = b' % 2) :
    (B.card : ℝ) * K ≤ (((P.biUnion T).filter (Near Δ τ)).card : ℝ) := by
  have hex : ∀ b ∈ B, ∃ x ∈ users Δ P T Q τ, heightBin ρ Δ τ x = b := by
    intro b hb
    exact mem_image.mp (hB hb)
  choose! rep hrep_mem hrep_eq using hex
  let S : ℤ → Finset Plane := fun b => (T (rep b)).filter (Near Δ τ)
  have hdisj : (B : Set ℤ).PairwiseDisjoint S := by
    intro b hb b' hb' hbb'
    rw [Function.onFun, Finset.disjoint_left]
    intro l hl hl'
    have hb_mem := hrep_mem b hb
    have hb'_mem := hrep_mem b' hb'
    have hbP := (mem_filter.mp hb_mem).1
    have hb'P := (mem_filter.mp hb'_mem).1
    have hcellb := (mem_filter.mp hb_mem).2.1
    have hcellb' := (mem_filter.mp hb'_mem).2.1
    have hlT := (mem_filter.mp hl).1
    have hlT' := (mem_filter.mp hl').1
    have hnear := (mem_filter.mp hl).2
    have hclose := heightBin_close hρ hΔ hΔρ (hcellb.trans hcellb'.symm) hnear
      (hinc _ hbP l hlT) (hinc _ hb'P l hlT')
    rw [hrep_eq b hb, hrep_eq b' hb'] at hclose
    have hp := hpar b hb b' hb'
    have hne : b ≠ b' := hbb'
    rw [abs_le] at hclose
    omega
  have hsub : B.biUnion S ⊆ (P.biUnion T).filter (Near Δ τ) := by
    intro l hl
    obtain ⟨b, hb, hlS⟩ := mem_biUnion.mp hl
    have hlT := (mem_filter.mp hlS).1
    have hnear := (mem_filter.mp hlS).2
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨rep b, (mem_filter.mp (hrep_mem b hb)).1, hlT⟩, hnear⟩
  have hcardU : (B.biUnion S).card = ∑ b ∈ B, (S b).card := card_biUnion hdisj
  have hsum : (B.card : ℝ) * K ≤ ∑ b ∈ B, ((S b).card : ℝ) := by
    have hconst : ∑ _b ∈ B, K = (B.card : ℝ) * K := by rw [sum_const, nsmul_eq_mul]
    rw [← hconst]
    apply sum_le_sum
    intro b hb
    exact hK _ (hrep_mem b hb)
  calc (B.card : ℝ) * K ≤ ∑ b ∈ B, ((S b).card : ℝ) := hsum
    _ = ((B.biUnion S).card : ℝ) := by rw [hcardU]; push_cast; rfl
    _ ≤ _ := by exact_mod_cast card_le_card hsub

open Classical in
/-- The `τ`-block of the union carries at least half the height bins of any cell,
each weighted by a common fibre lower bound. -/
theorem tube_lower {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ ≤ ρ)
    (P : Finset Plane) (T : Plane → Finset Plane)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (Q τ : ℤ × ℤ) {K : ℝ}
    (hK : ∀ x ∈ users Δ P T Q τ, K ≤ (((T x).filter (Near Δ τ)).card : ℝ)) :
    (hcount ρ Δ P T Q τ : ℝ) * K ≤ 2 * (((P.biUnion T).filter (Near Δ τ)).card : ℝ) := by
  set bins := (users Δ P T Q τ).image (heightBin ρ Δ τ)
  let B0 := bins.filter (fun b => b % 2 = 0)
  let B1 := bins.filter (fun b => ¬ b % 2 = 0)
  have hsplit : B0.card + B1.card = bins.card :=
    card_filter_add_card_filter_not (s := bins) (fun b => b % 2 = 0)
  have h0 := parity_class_lower hρ hΔ hΔρ P T hinc Q τ hK B0 (filter_subset _ _)
    (by
      intro b hb b' hb'
      rw [(mem_filter.mp hb).2, (mem_filter.mp hb').2])
  have h1 := parity_class_lower hρ hΔ hΔρ P T hinc Q τ hK B1 (filter_subset _ _)
    (by
      intro b hb b' hb'
      have := (mem_filter.mp hb).2
      have := (mem_filter.mp hb').2
      omega)
  have hcount_eq : (hcount ρ Δ P T Q τ : ℝ) = (B0.card : ℝ) + B1.card := by
    unfold hcount; rw [← hsplit]; push_cast; rfl
  rw [hcount_eq]
  linarith

open Classical in
/-- A user of `τ` carries the `Δ`-ball of its own fibre inside the block `τ*`. -/
theorem users_fibre_lower {ρ η s Δ : ℝ} (hΔ : 0 < Δ) (hρΔ : ρ ≤ Δ) (hΔ1 : Δ ≤ 1)
    {T : Finset Plane} {m : ℕ}
    (hlow : ∀ l ∈ T, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ ((T.filter (fun v => dist v l ≤ r)).card : ℝ))
    {τ : ℤ × ℤ} {l0 : Plane} (hl0 : l0 ∈ T) (hτ : lcell Δ l0 = τ) :
    ρ ^ η * Δ ^ s * m ≤ ((T.filter (Near Δ τ)).card : ℝ) := by
  classical
  refine (hlow l0 hl0 Δ hρΔ hΔ1).trans ?_
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨hvT, hvd⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hvT, ?_⟩
  have h0 := floor_close_of_le hΔ ((coord_le_dist v l0 0).trans hvd)
  have h1 := floor_close_of_le hΔ ((coord_le_dist v l0 1).trans hvd)
  have hτ1 : ⌊l0 0 / Δ⌋ = τ.1 := congrArg Prod.fst hτ
  have hτ2 : ⌊l0 1 / Δ⌋ = τ.2 := congrArg Prod.snd hτ
  rw [hτ1] at h0
  rw [hτ2] at h1
  exact ⟨h0, h1⟩

open Classical in
/-- **Balanced two-scale count.** If every chosen line cell has a point cell whose
users occupy at least `H0` height bins, the union of the fibres has at least
`(ρ^η Δ^s m / 18) H0` elements per chosen cell. -/
theorem balanced_count {ρ η s Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hΔρ : Δ * Δ ≤ ρ)
    (hρΔ : ρ ≤ Δ) (hΔ1 : Δ ≤ 1)
    (P : Finset Plane) (T : Plane → Finset Plane) (m : ℕ)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hlow : ∀ x ∈ P, ∀ l ∈ T x, ∀ r : ℝ, ρ ≤ r → r ≤ 1 →
      ρ ^ η * r ^ s * m ≤ (((T x).filter (fun v => dist v l ≤ r)).card : ℝ))
    {Cell : Type*} (cells : Finset Cell) (cellOf : Cell → ℤ × ℤ)
    (G : Cell → Finset (ℤ × ℤ)) (H0 : ℝ)
    (hG : ∀ Q ∈ cells, ∀ τ ∈ G Q, H0 ≤ (hcount ρ Δ P T (cellOf Q) τ : ℝ)) :
    (ρ ^ η * Δ ^ s * m / 18) * H0 * ((cells.biUnion G).card : ℝ) ≤
      ((P.biUnion T).card : ℝ) := by
  set K : ℝ := ρ ^ η * Δ ^ s * m with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  by_cases hH0 : H0 ≤ 0
  · have : (K / 18) * H0 * ((cells.biUnion G).card : ℝ) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hH0
    exact this.trans (by positivity)
  push Not at hH0
  set D := cells.biUnion G
  have hper : ∀ τ ∈ D, H0 * K ≤ 2 * (((P.biUnion T).filter (Near Δ τ)).card : ℝ) := by
    intro τ hτ
    obtain ⟨Q, hQ, hτQ⟩ := mem_biUnion.mp hτ
    have hcountQ := hG Q hQ τ hτQ
    have hKusers : ∀ x ∈ users Δ P T (cellOf Q) τ,
        K ≤ (((T x).filter (Near Δ τ)).card : ℝ) := by
      intro x hx
      obtain ⟨hxP, _, l0, hl0, hl0τ⟩ := mem_filter.mp hx
      exact users_fibre_lower hΔ hρΔ hΔ1 (hlow x hxP) hl0 hl0τ
    have htube := tube_lower hρ hΔ hΔρ P T hinc (cellOf Q) τ hKusers
    calc H0 * K ≤ (hcount ρ Δ P T (cellOf Q) τ : ℝ) * K :=
          mul_le_mul_of_nonneg_right hcountQ hK0
      _ ≤ _ := htube
  have hsum : ((D.card : ℝ)) * (H0 * K) ≤
      2 * ∑ τ ∈ D, (((P.biUnion T).filter (Near Δ τ)).card : ℝ) := by
    have hconst : ∑ _τ ∈ D, H0 * K = (D.card : ℝ) * (H0 * K) := by
      rw [sum_const, nsmul_eq_mul]
    rw [← hconst, mul_sum]
    exact sum_le_sum hper
  have hnine : ∑ τ ∈ D, (((P.biUnion T).filter (Near Δ τ)).card : ℝ) ≤
      9 * ((P.biUnion T).card : ℝ) := by
    exact_mod_cast sum_near_card_le Δ (P.biUnion T) D
  have : (K / 18) * H0 * (D.card : ℝ) = (D.card : ℝ) * (H0 * K) / 18 := by ring
  rw [this]
  linarith

end Submission.Obl.br3_rw_interior_pruned_spatial_collision.Gain.Adapted.SpreadBush
