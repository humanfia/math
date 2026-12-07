-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PositivePencilTubePower.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.FiniteTubePower
import Submission.Obl.br3_ren_wang.WeightedChart.TubePencilRounding

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior
open ProfileSelection (gridLogProfile)
open scoped Classical

/-- A fixed dimension mesh gives a finite positive pencil catalog from
below, retaining every dimension above that mesh within its full width. -/
theorem exists_positive_pencil_catalog {ν : ℝ} (hν : 0 < ν) :
    ∃ A : Finset ℝ, (∀ p ∈ A, 0 < p ∧ p ≤ 1) ∧
      ∀ p : ℝ, ν ≤ p → p ≤ 1 → ∃ p' ∈ A, p' ≤ p ∧ p - p' ≤ ν := by
  let A := (Icc 1 ⌊1 / ν⌋₊ : Finset ℕ).image (fun i : ℕ => (i : ℝ) * ν)
  refine ⟨A, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨hi1, hiM⟩ := mem_Icc.mp hi
    have hip : (0 : ℝ) < i := Nat.cast_pos.mpr (by omega)
    have hib : (i : ℝ) ≤ 1 / ν :=
      (Nat.cast_le.mpr hiM).trans (Nat.floor_le (by positivity))
    exact ⟨mul_pos hip hν, (le_div_iff₀ hν).mp hib⟩
  · intro p hνp hp1
    let i := ⌊p / ν⌋₊
    have hp : 0 ≤ p := hν.le.trans hνp
    have hi1 : 1 ≤ i := (Nat.le_floor_iff (div_nonneg hp hν.le)).mpr
      ((le_div_iff₀ hν).mpr (by simpa only [Nat.cast_one, one_mul] using hνp))
    have hiM : i ≤ ⌊1 / ν⌋₊ := Nat.floor_mono (div_le_div_of_nonneg_right hp1 hν.le)
    have hil : (i : ℝ) * ν ≤ p :=
      (le_div_iff₀ hν).mp (Nat.floor_le (div_nonneg hp hν.le))
    have hiu := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (p / ν)) hν
    rw [div_mul_cancel₀ _ hν.ne'] at hiu
    refine ⟨(i : ℝ) * ν, mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi1, hiM⟩, rfl⟩, hil, ?_⟩
    dsimp only [i] at *
    nlinarith only [hiu]

/-- Uniform S1 power realization for EVERY coarse/fine dimension in
[g,1]. Its positive allowance depends on the reported gain and precedes
both pencil dimensions, N, the profiles and the original source. A fixed
finite catalog absorbs dimension rounding, so compactness may use one
positive certificate slack at each positive reported gain. -/
theorem uniform_positive_pencil_tube_power {γ s t g : ℝ}
    (hγ : 0 < γ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hbase : Supercritical.GlobalRate γ) (hend : EndpointFamily)
    (ht : 0 ≤ t) (hg : 0 < g) :
    ∃ η : ℝ, 0 < η ∧ ∀ N : ℕ, 0 < N → ∃ Δ : ℝ, 0 < Δ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < Δ → ρ < 1 →
      ∀ n H : ℕ, mesh N n ≤ ρ / 4 → 3 ≤ H → H ≤ n → n ≤ H + 3 → ρ ≤ mesh N H →
      ∀ (d : ℝ) (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      d ≤ 2 → Supercritical.Source ρ η s d N n P m T →
      ∀ α β : ℝ, g ≤ α → α ≤ 1 → g ≤ β → β ≤ 1 →
      ∀ a k : ℕ, a + k ≤ H → g * H ≤ (H : ℝ) - a - k →
      ∀ x₀ ∈ P,
      (∀ j ≤ k, α * j ≤ gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + η * H) →
      (∀ u : ℕ, k ≤ u → a + u ≤ H →
        β * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + η * H) →
      ∀ (h : ℕ → ℝ) (C : ℝ),
      (∀ j ≤ H, ((N : ℝ) * Real.log 2) * h j =
        Real.log (((P.image (blockGrid N j)).card : ℝ)) - C) →
      (∀ oP oQ u v p q r z : ℕ,
        oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ H →
        a + u ≤ p → p ≤ q → q ≤ a + u + k →
        a + v ≤ r → r ≤ z → z ≤ a + v + k →
        (t + g) * H ≤ fullIntegerBallCost h s α γ (β / 2 - γ) H a k oP oQ u v p q r z) →
      Real.exp (-3 * (t + 3 * g / 4) * ((N : ℝ) * Real.log 2)) *
        ρ ^ (-(t + g / 2)) * m ≤ ((P.biUnion T).card : ℝ) := by
  let ν := g / 32
  have hν : 0 < ν := by dsimp only [ν]; positivity
  obtain ⟨A, hA, hround⟩ := exists_positive_pencil_catalog hν
  obtain ⟨η, hη, hfamily⟩ := uniform_finite_tube_power_from_integer_cost A A hA hA
    hγ hs hs1 hbase hend ht (show 0 < 3 * g / 4 by positivity)
  refine ⟨η, hη, ?_⟩
  intro N hN
  obtain ⟨Δ, hΔ, hcount⟩ := hfamily N hN
  refine ⟨Δ, hΔ, ?_⟩
  intro ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d P m T hd src
    α β hgα hα1 hgβ hβ1 a k hfit hlength x₀ hx₀ hcoarse htail h C hmatch hgain
  obtain ⟨α', hα'A, hα'le, hα'diff⟩ := hround α (by dsimp only [ν]; linarith only [hgα, hg]) hα1
  obtain ⟨β', hβ'A, hβ'le, hβ'diff⟩ := hround β (by dsimp only [ν]; linarith only [hgβ, hg]) hβ1
  have hcoarse' : ∀ j ≤ k, α' * j ≤
      gridLogProfile N (T x₀) j - gridLogProfile N (T x₀) 0 + η * H := by
    intro j hj
    exact (mul_le_mul_of_nonneg_right hα'le (Nat.cast_nonneg j)).trans (hcoarse j hj)
  have htail' : ∀ u : ℕ, k ≤ u → a + u ≤ H →
      β' * (u - k : ℕ) ≤ gridLogProfile N (T x₀) u - gridLogProfile N (T x₀) k + η * H := by
    intro u hku huH
    exact (mul_le_mul_of_nonneg_right hβ'le (Nat.cast_nonneg (u - k))).trans (htail u hku huH)
  have hlength' : (3 * g / 4) * H ≤ (H : ℝ) - a - k := by
    have hh := mul_le_mul_of_nonneg_right (show 3 * g / 4 ≤ g by linarith only [hg])
      (Nat.cast_nonneg H)
    exact hh.trans hlength
  have hgain' : ∀ oP oQ u v p q r z : ℕ,
      oP ≤ oQ → oQ ≤ a → u ≤ v → a + v + k ≤ H →
      a + u ≤ p → p ≤ q → q ≤ a + u + k →
      a + v ≤ r → r ≤ z → z ≤ a + v + k →
      (t + 3 * g / 4) * H ≤ fullIntegerBallCost h s α' γ (β' / 2 - γ) H a k oP oQ u v p q r z := by
    intro oP oQ u v p q r z hoPQ hoQa huv hvH hup hpq hq hvr hrz hz
    have hcost := fullIntegerBallCost_pencil_loss (h := h) (s := s) (γ := γ) (oP := oP) (oQ := oQ)
      (hg.trans_le hgα) (hA α' hα'A).1
      hα'le hα'diff hβ'diff hν.le huv hvH hup hpq hq hvr hrz hz
    have hh := hgain oP oQ u v p q r z hoPQ hoQa huv hvH hup hpq hq hvr hrz hz
    have hrem := mul_nonneg hg.le (Nat.cast_nonneg H)
    dsimp only [ν] at hcost
    nlinarith only [hcost, hh, hrem]
  have hbound := hcount ρ hρ hρΔ hρ1 n H hscale hH hHn hnH hρH d P m T hd src
    α' hα'A β' hβ'A a k hfit hlength' x₀ hx₀ hcoarse' htail' h C hmatch hgain'
  have heq : t + 3 * (3 * g / 4) / 4 = t + 9 * g / 16 := by ring
  rw [heq] at hbound
  have hpow : ρ ^ (-(t + g / 2)) ≤ ρ ^ (-(t + 9 * g / 16)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hg])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le)
    (Nat.cast_nonneg m)).trans hbound

end Submission.Obl.br3_ren_wang.WeightedChart
