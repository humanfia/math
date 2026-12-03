import Submission.Obl.br3_ren_wang.DominatedWindow
import Submission.Obl.br3_ren_wang.WindowPowerBudgets
import Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI.Robust

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.DominatedWindow

open Finset MeasureTheory
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI
open scoped Classical

local instance powerWindowPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

local instance powerWindowTripleMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass ((IΩ P T × IΩ P T) × IΩ P T) :=
  Prod.instMeasurableSingletonClass

/-- An actual incidence bound on the original ordinary window gives a
rate bound on every power-dominated retained law. Original geometric
regularity is sufficient; the retained law may have arbitrary zeros.
The tolerances precede the block length and the source configuration. -/
theorem exists_dominated_window_information {ℓ ε η B : ℝ}
    (hℓ : 0 < ℓ) (hε : 0 < ε) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧ ∀ c : ℝ, 0 < c →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
        ∀ N i j : ℕ, i ≤ j → ρ / 4 ≤ wmesh N i j → wmesh N i j ≤ ρ ^ ℓ →
        ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane)
          [Nonempty (IΩ P T)], P.Nonempty → 0 < m →
          (∀ x ∈ P, (T x).card = m) → RegAt N j P →
          ∀ A σ v r : ℝ, r ≤ 2 → A ≤ ρ ^ (-a) → ρ ^ B ≤ unif P m →
            (∀ (Q : Finset Plane) (m' : ℕ) (V : Plane → Finset Plane),
              Adm (wmesh N i j) η 8 σ v Q m' V →
                c * (wmesh N i j) ^ (-r) * m' ≤ ((Q.biUnion V).card : ℝ)) →
            (∀ x₀ ∈ P, WCfg (wmesh N i j) A 8 σ v (wY N i j P x₀)
              (wSp N i j P T x₀) (wν N i j P T m x₀)) →
            ∀ q : IΩ P T → ℝ, (∀ ω, 0 ≤ q ω) → (∑ ω, q ω) = 1 →
              (∀ ω, q ω ≤ ρ ^ (-ζ) * unif P m) →
              (r - ε) * Real.log (1 / wmesh N i j) ≤
                information (tableMeasure q) (gLab N i j P T) (cLab N j P T) (cLab N i P T) := by
  obtain ⟨a, ζ, ha, hζ, hparams⟩ := exists_dominated_window_budgets hℓ hε hη hB
  refine ⟨a, ζ, ha, hζ, ?_⟩
  intro c hc
  obtain ⟨D, hD, hparamsD⟩ := hparams c hc
  refine ⟨min D 1, by positivity, ?_⟩
  intro ρ hρ hρD N i j hij hδlo hδhi P m T _ hP hm hcard hreg A σ v r hr hA hu hbound hW q hq hq1 hdom
  let δ := wmesh N i j
  have hδ : 0 < δ := by
    dsimp only [δ, wmesh, Submission.Obl.br3_rw_multiscale_of_expansion.mesh]
    positivity
  have hρ1 : ρ < 1 := hρD.trans_le (min_le_right _ _)
  have hδ1 : δ ≤ 1 := hδhi.trans (Real.rpow_le_one hρ.le hρ1.le hℓ.le)
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ1)
  by_cases hsmall : r ≤ ε / 2
  · have := tableMeasure_probability q hq hq1
    have hi := information_nonneg (tableMeasure q)
      (X := gLab N i j P T) (Y := cLab N j P T) (Z := cLab N i P T)
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hsmall, hε]) hlog).trans hi
  have hu1 : unif P m ≤ 1 := by
    have hP1 : (1 : ℝ) ≤ P.card := Nat.one_le_cast.mpr hP.card_pos
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    unfold unif
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < P.card * m)).mpr
    nlinarith only [mul_le_mul hP1 hm1 (by norm_num) (Nat.cast_nonneg P.card)]
  obtain ⟨J, hgeo, hsample, hrate⟩ := hparamsD ρ δ r A (unif P m) hρ
    (hρD.trans_le (min_le_left _ _)) hδlo hδhi (le_of_not_ge hsmall) hr hA hu hu1
  let L := (r - ε / 2) * Real.log (1 / δ)
  let β := (J : ℝ) * ρ ^ a + 36 / δ ^ 2 * (1 / 2 : ℝ) ^ J
  have hL : 0 ≤ L := mul_nonneg (by linarith only [hsmall]) hlog
  have hβ : ∀ x₀ ∈ P, ∑ y ∈ wY N i j P x₀,
      ∑ l ∈ (wSp N i j P T x₀ y).filter (fun l =>
        Real.exp (-L) * wν N i j P T m x₀ y l <
          νbar (wY N i j P x₀) (wSp N i j P T x₀) (wν N i j P T m x₀) l),
        wν N i j P T m x₀ y l ≤ β * (wY N i j P x₀).card := by
    intro x₀ hx₀
    exact bad_mass_le hδ hδ1 (Real.exp_pos (-L)) (Real.rpow_pos_of_pos hρ a)
      (fun _ => True) (fun _ _ _ _ => trivial)
      (fun Q m' V hV _ => hbound Q m' V hV) (hW x₀ hx₀) trivial hgeo hsample J
  have hinfo := window_information_ge_dominated hij hP hm hcard hreg hL
    (Real.rpow_pos_of_pos hρ (-ζ)) q hq hq1 hdom hβ
  dsimp only [δ, L, β] at hinfo hrate ⊢
  nlinarith only [hinfo, hrate]

end Submission.Obl.br3_ren_wang.DominatedWindow
