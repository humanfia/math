import Submission.Lib.K4XInterface.Charts
import Submission.Lib.K4ChartLifting.Normalize

/-!
# A native full-block plank is a literal output chart

The original residual, depth and time block are kept. The frame and its center are the actual
physical lift through the normalization frame, using the accepted exact frame-lift identity.
The source incidences may be restricted; assignments must still have a proved whole-block fit.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface Submission.Lib.K4ChartLifting
open scoped BigOperators

noncomputable section

/-- Reframe an actual original chart by a native plank. All geometric and polynomial-format
bounds in the conclusion concern these very lifted constants and these very assignments. -/
theorem chart_of_native_plank
    {N : ℝ} {M M' D D' T : ℕ} {κ κ' j r B : ℝ}
    {E : Set ((ℕ × (Fin 6 → ℝ)) × ℝ)}
    {c u : EuclideanSpace ℝ (Fin 2)} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    {R : MvPolynomial (Fin 4) ℝ} {A A' : Set (ℕ × (Fin 6 → ℝ))}
    {F F' : Set ((ℕ × (Fin 6 → ℝ)) × ℝ)} {ex : Prop}
    (h : gchart N M D κ T j r B E c u Q R A F ex)
    (hN : 1 ≤ N) (hM : M ≤ M') (hD : D ≤ D')
    (hκ : 0 < κ) (hκκ : κ ≤ κ') (hB : 0 ≤ B)
    (fr : Frame) (hclock : fr.t₀ = j / (2 : ℝ) ^ T) (hscale : fr.q = 1 / (2 : ℝ) ^ T)
    (hfr : fr.D.det ≠ 0)
    (cp up : EuclideanSpace ℝ (Fin 2)) (Qp : Matrix (Fin 2) (Fin 2) ℝ)
    (hQp : Qp.det ≠ 0)
    (hcu : ‖fr.liftCenter cp up‖ + ‖fr.liftSpeed up‖ ≤ N ^ M')
    (hbudget : (∑ i : Fin 2, ∑ k : Fin 2,
      (|(fr.D * Qp) i k| + |(fr.D * Qp)⁻¹ i k|)) ≤ N ^ M')
    (hsize : (∑ i : Fin 2, ∑ k : Fin 2, |(fr.D * Qp) i k|) ≤ κ' / (2 : ℝ) ^ T)
    (hA : A' ⊆ A) (hF : F' ⊆ F) (hFA : ∀ p ∈ F', p.1 ∈ A')
    (hmA : MeasurableSet A') (hmF : MeasurableSet F')
    (hfmt : ∀ i, gfmt 6 (N ^ M') D' {x | (i, x) ∈ A'} ∧
      gfmt 7 (N ^ M') D' {x : Fin 7 → ℝ |
        ((i, fun k : Fin 6 => x k.castSucc), x 6) ∈ F'})
    (hfit : ∀ l ∈ A', ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖Matrix.toEuclideanLin Qp⁻¹ (gy (fr.normTraj l) τ - cp - τ • up)‖ ≤ κ') :
    gchart N M' D' κ' T j r B E (fr.liftCenter cp up) (fr.liftSpeed up)
      (fr.D * Qp) R A' F' True := by
  have hm := gchart_mono h hN hM hD hκ hκκ hB (fun _ => True.intro)
  obtain ⟨-, -, -, -, hdeg, hcoef, -, -, -, hAl, hFp, -⟩ := hm
  have hq : 0 < fr.q := by rw [hscale]; positivity
  have hdet : (fr.D * Qp).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hfr hQp
  refine ⟨hdet, hcu, hbudget, hsize, hdeg, hcoef, hmA, hmF, hfmt, ?_, ?_, True.intro⟩
  · intro l hl
    obtain ⟨hi, hc, htest⟩ := hAl l (hA hl)
    refine ⟨hi, hc, fun t ht => ⟨?_, (htest t ht).2⟩⟩
    have ht0 : fr.t₀ ≤ t := by rw [hclock]; exact ht.1
    have ht1 : t ≤ fr.t₀ + fr.q := by
      calc
        t ≤ (j + 1) / (2 : ℝ) ^ T := ht.2
        _ = fr.t₀ + fr.q := by rw [hclock, hscale]; ring
    have hτ : (t - fr.t₀) / fr.q ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht0) hq.le,
        (div_le_iff₀ hq).mpr (by linarith)⟩
    have he := fr.frame_lift hq.ne' (isUnit_iff_ne_zero.mpr hfr) Qp cp up l t
    change Matrix.toEuclideanLin (fr.D * Qp)⁻¹
      (gy l t - fr.liftCenter cp up - t • fr.liftSpeed up) =
      Matrix.toEuclideanLin Qp⁻¹
        (gy (fr.normTraj l) ((t - fr.t₀) / fr.q) - cp - ((t - fr.t₀) / fr.q) • up) at he
    rw [he]
    exact hfit l hl _ hτ
  · intro p hp
    obtain ⟨he, -, ht, hd⟩ := hFp p (hF hp)
    exact ⟨he, hFA p hp, ht, hd⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
