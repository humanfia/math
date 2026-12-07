import Mathlib
import Submission.Lib.BR3CoarseKaufman.Estimate
import Submission.Lib.BR3CoarseKaufman.Kaufman

/-!
# Two-scale bound: coarse estimate times the Kaufman bound in every tube

The union is the disjoint union of its parts in the occupied level-`k` line cells.  The
number of those cells is bounded by `coarse_estimate_cells`; the part in each cell `c`
contains the union of the tube configuration `(tubePoints, tubeLines)`, bounded by
`Kaufman.tube_kaufman`, which needs only two-endedness of the tube points along the tube
and slope nonconcentration of the attached lines (see `Kaufman.slope_nc_of_levels`).
-/

namespace Submission.Lib.BR3CoarseKaufman

open scoped BigOperators
open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3CoarseKaufman.Kaufman

/-- The corner of a line cell of side `1 / M`. -/
noncomputable def cellAnchor (M : ℝ) (c : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 ![(c 0 : ℝ) / M, (c 1 : ℝ) / M]

theorem cellAnchor_apply (M : ℝ) (c : Fin 2 → ℤ) (i : Fin 2) :
    cellAnchor M c i = (c i : ℝ) / M := by
  fin_cases i <;> rfl

theorem sub_cellAnchor {M : ℝ} (hM : 0 < M) {g : Plane → Fin 2 → ℤ}
    (hg : ∀ x i, g x i = ⌊M * x i⌋) (l : Plane) (i : Fin 2) :
    0 ≤ l i - cellAnchor M (g l) i ∧ l i - cellAnchor M (g l) i < 1 / M := by
  rw [cellAnchor_apply, hg]
  have h1 := Int.floor_le (M * l i)
  have h2 := Int.lt_floor_add_one (M * l i)
  constructor
  · rw [sub_nonneg, div_le_iff₀ hM]
    linarith
  · have h3 : 1 / M + (↑⌊M * l i⌋ : ℝ) / M = (↑⌊M * l i⌋ + 1) / M := by ring
    rw [sub_lt_iff_lt_add, h3, lt_div_iff₀ hM]
    linarith

/-- The points with an attached line in the cell `c`. -/
noncomputable def tubePoints (g : Plane → Fin 2 → ℤ) (P : Finset Plane)
    (T : Plane → Finset Plane) (c : Fin 2 → ℤ) : Finset Plane := by
  classical
  exact P.filter (fun x => c ∈ (T x).image g)

/-- The attached lines in the cell `c`. -/
noncomputable def tubeLines (g : Plane → Fin 2 → ℤ) (T : Plane → Finset Plane)
    (c : Fin 2 → ℤ) (x : Plane) : Finset Plane := by
  classical
  exact (T x).filter (fun l => g l = c)

/-- **Two-scale Kaufman bound.** -/
theorem two_scale_kaufman {q : ℕ → Plane → Fin 2 → ℤ} {N k : ℕ}
    {ρ ηc sc dc bc α Dc cc B σ v Cs Ce : ℝ}
    {P : Finset Plane} {m : ℕ} {T : Plane → Finset Plane}
    (hN : 0 < N) (hq : ∀ j x i, q j x i = ⌊(2 : ℝ) ^ (N * j) * x i⌋)
    (hRc : ∀ ρ' : ℝ, 0 < ρ' → ρ' < Dc → ∀ (P' : Finset Plane) (m' : ℕ)
      (T' : Plane → Finset Plane), Cfg ρ' ηc sc dc P' m' T' →
        cc * ρ' ^ (-bc + α) * m' ≤ ((P'.biUnion T').card : ℝ))
    (hcc : 0 ≤ cc) (hsc0 : 0 ≤ sc) (hsc1 : sc ≤ 1) (hdc0 : 0 ≤ dc) (hdc2 : dc ≤ 2)
    (hB : 1 ≤ B)
    (hσ : 0 ≤ σ) (hvσ : σ < v) (hCs : 0 ≤ Cs) (hCe : 0 ≤ Ce)
    (hρ0 : 0 < ρ) (hPne : P.Nonempty) (hPbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) (hm : 0 < m)
    (hT : ∀ x ∈ P, (T x).card = m ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ))
    (hPreg : ∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P,
      (P.filter (fun z => q j z = q j x)).card = (P.filter (fun z => q j z = q j y)).card)
    (hTreg : ∀ j ≤ k, ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
      ((T x).filter (fun z => q j z = q j l)).card = ((T y).filter (fun z => q j z = q j l')).card)
    (hPlev : ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ dc ≤ B * (P.image (q j)).card)
    (hTlev : ∀ x ∈ P, ∀ j ≤ k, ((2 : ℝ) ^ (N * j)) ^ sc ≤ B * ((T x).image (q j)).card)
    (hρ : ρ ≤ 4 / (2 : ℝ) ^ (N * k)) (hρw : 2 * ρ ≤ 1 / (2 : ℝ) ^ (N * k))
    (hD : 6 / (2 : ℝ) ^ (N * k) < Dc)
    (hη : 128 * (36 * B * (2 : ℝ) ^ ((N : ℝ) * 2)) ≤ (6 / (2 : ℝ) ^ (N * k)) ^ (-ηc))
    (hslope : ∀ c ∈ (P.biUnion T).image (q k), ∀ x ∈ tubePoints (q k) P T c, ∀ (a r : ℝ), ρ ≤ r →
      (((tubeLines (q k) T c x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
        Cs * (r / (1 / (2 : ℝ) ^ (N * k))) ^ σ * (tubeLines (q k) T c x).card)
    (hspread : ∀ c ∈ (P.biUnion T).image (q k), ∀ x ∈ tubePoints (q k) P T c, ∀ t : ℝ,
      2 * ρ / (1 / (2 : ℝ) ^ (N * k)) ≤ t →
      (((tubePoints (q k) P T c).filter (fun y => |y 0 - x 0| < t)).card : ℝ) ≤
        Ce * t ^ v * (tubePoints (q k) P T c).card) :
    (cc / 64) * (6 / (2 : ℝ) ^ (N * k)) ^ (-bc + α) * m ≤
      (Ce * (2 * ρ / (1 / (2 : ℝ) ^ (N * k))) ^ σ * (1 + Cs * dyadicConst σ v)) *
        ((P.biUnion T).card : ℝ) := by
  classical
  set M : ℝ := (2 : ℝ) ^ (N * k) with hMdef
  have hM : 0 < M := by positivity
  set w : ℝ := 1 / M with hwdef
  have hw : 0 < w := by positivity
  set g := q k with hgdef
  set L := P.biUnion T with hL
  set K := Ce * (2 * ρ / w) ^ σ * (1 + Cs * dyadicConst σ v) with hKdef
  obtain ⟨x₀, hx₀⟩ := hPne
  have hT0 : (T x₀).Nonempty := by
    apply card_pos.mp
    rw [(hT x₀ hx₀).1]
    exact hm
  obtain ⟨l₀, hl₀⟩ := hT0
  set μ := ((T x₀).filter (fun z => g z = g l₀)).card with hμdef
  have hμ : ∀ x ∈ P, ∀ l ∈ T x, ((T x).filter (fun z => g z = g l)).card = μ :=
    fun x hx l hl => hTreg k le_rfl x hx x₀ hx₀ l hl l₀ hl₀
  have hμpos : 0 < μ := by
    rw [hμdef]
    exact card_pos.mpr ⟨l₀, mem_filter.mpr ⟨hl₀, rfl⟩⟩
  set F := ((T x₀).image g).card with hFdef
  have hFμ : F * μ = m := by
    rw [← (hT x₀ hx₀).1, card_eq_sum_card_image g (T x₀), ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro c hc
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hc
    exact (hμ x₀ hx₀ l hl).symm
  have hcoarse := coarse_estimate_cells hN hq hRc hcc hsc0 hsc1 hdc0 hdc2 hB ⟨x₀, hx₀⟩ hPbox hm
    hT hPreg hTreg hPlev hTlev hρ hD hη x₀ hx₀
  -- every tube
  have htube : ∀ c ∈ L.image g, (μ : ℝ) ≤ K * ((L.filter (fun l => g l = c)).card : ℝ) := by
    intro c hc
    obtain ⟨l₁, hl₁L, hl₁c⟩ := mem_image.mp hc
    obtain ⟨x₁, hx₁, hl₁⟩ := mem_biUnion.mp hl₁L
    have hx₁c : x₁ ∈ tubePoints g P T c := by
      simp only [tubePoints, mem_filter]
      exact ⟨hx₁, mem_image.mpr ⟨l₁, hl₁, hl₁c⟩⟩
    have hmemP : ∀ x ∈ tubePoints g P T c, x ∈ P ∧ ∃ l ∈ T x, g l = c := by
      intro x hx
      simp only [tubePoints, mem_filter, mem_image] at hx
      exact hx
    have hmemL : ∀ x l, l ∈ tubeLines g T c x → l ∈ T x ∧ g l = c := by
      intro x l hl
      simp only [tubeLines, mem_filter] at hl
      exact hl
    have hcard : ∀ x ∈ tubePoints g P T c, (tubeLines g T c x).card = μ := by
      intro x hx
      obtain ⟨hxP, l, hl, hlc⟩ := hmemP x hx
      have := hμ x hxP l hl
      rw [hlc] at this
      exact this
    have hslope' : ∀ x ∈ tubePoints g P T c, ∀ (a r : ℝ), ρ ≤ r →
        (((tubeLines g T c x).filter (fun l => |l 0 - a| ≤ r)).card : ℝ) ≤
          Cs * (r / w) ^ σ * μ := by
      intro x hx a r hr
      have h := hslope c hc x hx a r hr
      rw [hcard x hx] at h
      exact h
    have hk := tube_kaufman (S := tubePoints g P T c) (A := tubeLines g T c) (μ := μ)
      hρ0 hw hρw hσ hvσ hCs hCe ⟨x₁, hx₁c⟩ hμpos hcard
      (fun x hx l hl => (hT x (hmemP x hx).1).2.2 l (hmemL x l hl).1) hslope'
      (fun x hx => (hPbox x (hmemP x hx).1).1) (hspread c hc)
    have hsub : (tubePoints g P T c).biUnion (tubeLines g T c) ⊆ L.filter (fun l => g l = c) := by
      intro l hl
      obtain ⟨x, hx, hlx⟩ := mem_biUnion.mp hl
      obtain ⟨hlT, hlc⟩ := hmemL x l hlx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨x, (hmemP x hx).1, hlT⟩, hlc⟩
    have hK0 : 0 ≤ K := by
      have := dyadicConst_nonneg hvσ
      positivity
    calc (μ : ℝ) ≤ K * (((tubePoints g P T c).biUnion (tubeLines g T c)).card : ℝ) := hk
      _ ≤ K * ((L.filter (fun l => g l = c)).card : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ hK0
          exact_mod_cast card_le_card hsub
  have hsum : ((L.image g).card : ℝ) * μ ≤ K * (L.card : ℝ) := by
    have hpart : (L.card : ℝ) = ∑ c ∈ L.image g, ((L.filter (fun l => g l = c)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image g L
    rw [hpart, mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum htube
  have hFle : cc * (6 / M) ^ (-bc + α) * (F : ℝ) ≤ 64 * ((L.image g).card : ℝ) := hcoarse
  have hmμ : (m : ℝ) = F * μ := by exact_mod_cast hFμ.symm
  calc (cc / 64) * (6 / M) ^ (-bc + α) * m
      = (cc * (6 / M) ^ (-bc + α) * F) * μ / 64 := by rw [hmμ]; ring
    _ ≤ (64 * ((L.image g).card : ℝ)) * μ / 64 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hFle (Nat.cast_nonneg _)
    _ = ((L.image g).card : ℝ) * μ := by ring
    _ ≤ K * (L.card : ℝ) := hsum

end Submission.Lib.BR3CoarseKaufman
