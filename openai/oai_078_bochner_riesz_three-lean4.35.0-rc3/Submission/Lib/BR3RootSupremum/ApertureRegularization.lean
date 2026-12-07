/-
Adapted from: here:o063
Finite root suprema, conditional compositions, and limiting saturation.
Written in this workspace. No saturated predecessor or coherent path is asserted.
-/

import Submission.Lib.BR3RootSupremum.ApertureData

namespace Submission.Lib.BR3RootSupremum

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel (CapMassBound)
open Submission.Lib.BR3CapRoot

/-- Uniform cap estimates extend to every stochastic root benchmark, at
arbitrary duration and column shapes, on the same compact parameter range. -/
theorem uniform_aperture_root_estimate (Hreg : FiniteCapRegularization)
    {γ β K τ κ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hτ : 0 < τ) (hτK : τ ≤ K)
    (hκ : 0 < κ) (Hcap : UniformApertureEstimate γ β K τ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < min ρ₀ 1 →
    ∀ t L : ℝ, τ ≤ t → t ≤ L → L ≤ K → ∀ F : ApertureData ρ t L,
    ∀ h : ℝ, RootBound ρ γ L F.μ F.V F.A₀ h → F.score γ ≤ h + β * t + κ := by
  classical
  obtain ⟨ρ₁, hρ₁, Hρ₁⟩ := Hcap (κ / 2) (by positivity)
  obtain ⟨ρ₂, hρ₂, Hρ₂⟩ := Hreg (κ / 2) (2 * K) (by positivity)
    (by linarith) 16 (by norm_num)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_⟩
  intro ρ hρ hsmall t L hτt htL hLK F h Hroot
  have hρsmall₁ : ρ < min ρ₁ 1 :=
    hsmall.trans_le (min_le_min_right 1 (min_le_left _ _))
  have hρsmall₂ : ρ < min ρ₂ 1 :=
    hsmall.trans_le (min_le_min_right 1 (min_le_right _ _))
  have hL : 0 ≤ L := by linarith
  let R : Finset (Fin F.n) → ℝ → Prop := CapRelation ρ γ L F.V F.A₀
  have hweight (S : Finset (Fin F.n)) (v : ℝ) (hv : R S v) : 0 ≤ v ∧ v ≤ 2 * K := by
    have hh := capRelation_weight hγ hγ1 hv
    exact ⟨hh.1, hh.2.trans (by linarith)⟩
  have hdown (S T : Finset (Fin F.n)) (v : ℝ) (hTS : T ⊆ S) (hv : R S v) : R T v :=
    capRelation_down hTS hv
  have hcover : ∃ d : Fin 16 → Finset (Fin F.n),
      (∀ j, R (d j) 0) ∧ ∀ i, ∃ j, i ∈ d j :=
    capRelation_zero_cover hL F.V F.A₀ F.norm
  obtain ⟨k, π, q, H, hπ, hπsum, hq, hqsum, hmix, hcaps, hH, hscore⟩ :=
    Hρ₂ ρ hρ hρsmall₂ F.n F.m F.p F.μ (fun j => apertureWeight γ (F.b j) (F.a j))
      F.c h R (apertureTableScore γ ρ F.b F.a F.c) F.nonneg F.prob F.row
      hweight hdown hcover
      (capRelation_root_test F.μ F.V F.A₀ Hroot) (fun _ => rfl)
  have hsupport (l : Fin k) (i : Fin F.n) (j : Fin F.m) (hij : 0 < q l i j) :
      0 < F.p i j := by
    have hterm : 0 < π l * q l i j := mul_pos (hπ l) hij
    have hle := single_le_sum (s := univ) (f := fun v => π v * q v i j)
      (fun v _ => mul_nonneg (hπ v).le (hq v i j)) (mem_univ l)
    rw [← hmix] at hle
    exact hterm.trans_le hle
  let G (l : Fin k) := F.reweight (q l) (hq l) (hqsum l) (hsupport l)
  have hcap (l : Fin k) : CapMassBound ρ γ L (G l).μ F.V F.A₀ (H l) := by
    intro B A r Z W hB hBA hAL hr
    exact hcaps l (univ.filter (fun i =>
      |((F.V i - Z) * r).re| ≤ ρ ^ B ∧ |((F.V i - Z) * r).im| ≤ ρ ^ A ∧
      |((F.A₀ i - W) * r).re| ≤ ρ ^ B ∧ |((F.A₀ i - W) * r).im| ≤ ρ ^ A))
      (apertureWeight γ B A)
      ⟨B, A, r, Z, W, hB, hBA, hAL, hr, rfl, fun i hi => by
        simpa only [InRectangle, and_assoc] using (mem_filter.mp hi).2⟩
  have hlocal (l : Fin k) : apertureTableScore γ ρ F.b F.a F.c (q l) ≤
      H l + β * t + κ / 2 :=
    Hρ₁ ρ hρ hρsmall₁ t L hτt htL hLK (G l) (H l) (hcap l)
  have havg := sum_le_sum (s := univ) (fun l _ =>
    mul_le_mul_of_nonneg_left (hlocal l) (hπ l).le)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hπsum, one_mul] at havg
  exact hscore.trans (by linarith only [havg, hH])

end Submission.Lib.BR3RootSupremum
