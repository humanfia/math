import Submission.Obl.k4_profile_adapted_degree_reduction.AtlasReplacement
import Submission.Lib.K4PotentialStripAtlas.NativeQuadraticApproximation

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting
open Submission.Lib.K4PotentialPlaneMenus

noncomputable section

/-- The actual original frame of an atlas chart. -/
def AtlasData.frameOf {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) : Frame where
  t₀ := (j (d.Χ b) : ℝ) / (2 : ℝ) ^ T d.i
  q := ((2 : ℝ) ^ T d.i)⁻¹
  c := d.c₂ b
  u := d.u₂ b
  D := d.Q₂ b

/-- Quadratic truncations expressed back in the original coordinates. -/
def AtlasData.quadraticModels {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (b : Fin d.C₂) : MvPolynomial (Fin 3) ℝ :=
  NativeQuadraticApproximation.quadratic (d.frameOf T j b) (d.P₂ b)

/-- The full own-intercept error from replacing a potential by its quadratic
truncation; both evaluations use the same original line and start time. -/
def AtlasData.tailError {W C : ℕ} (d : AtlasData W C) (T : ℕ → ℕ)
    (j : Fin C → ℕ) (Nk α : ℝ) (q : ℕ) (b : Fin d.C₂) : ℝ :=
  2 * coeffL1 (PlaneTailTransport.higherPart
    (NormalizedPotentialTests.normPotential (d.frameOf T j b) (d.P₂ b))) *
    (2 * Nk ^ α) ^ q

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q Mf' Df' : ℕ} {α α' e e' : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The small higher-part branch gives a literal quadratic atlas with the
same parent map, frames, assignments, residual intersections, and lists. -/
theorem AtlasData.Valid.quadratic_of_small_tail
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 1 ≤ Nk) (hκ : 0 ≤ κ) (hB : ∀ w, 0 ≤ B w)
    (hM : Mf ≤ Mf') (hD : Df ≤ Df') (hα0 : 0 ≤ α) (hα : α ≤ α') (hq : 2 ≤ q)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
    (hcoef : ∀ b,
      3 * coeffL1 (d.P₂ b) * (d.frameOf T j b).unsubstBound ^ (d.P₂ b).totalDegree *
        (d.frameOf T j b).substBound ^ 2 ≤ Nk ^ Mf')
    (herror : ∀ b,
      Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk)) +
        d.tailError T j Nk α q b ≤
      Nk ^ α' * δ Nk (r d.i + e' * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))) :
    ({d with P₂ := d.quadraticModels T j}).Valid Nk L W ω ν E B m s r T nw gain κ
      Mf' Df' 2 α' e' C lev γ j R A F H := by
  have hold := hd
  rcases hold with ⟨hi, hslo, hshi, hβ, hβ', hcount, hdisj, hlst, hcharts, hdeeper, hmass⟩
  apply hd.map_models hN hκ hB hM hD hα (d.quadraticModels T j)
  · intro b
    exact NativeQuadraticApproximation.quadratic_degree _ _
  · intro b a
    exact (abs_coeff_le_coeffL1 _ _).trans
      ((NativeQuadraticApproximation.quadratic_mass _ _).trans (hcoef b))
  · intro b l hl t ht
    let p : Submission.Lib.K4PotentialStripAtlas.Narrowing.StripParent W (T d.i) :=
      { world := γ (d.Χ b)
        timeIndex := ⟨j (d.Χ b), hj b⟩
        center := d.c₂ b
        velocity := d.u₂ b
        frame := d.Q₂ b
        test := R (d.Χ b)
        trajectories := d.A₂ b
        incidences := d.F₂ b }
    have hp : p.Valid Nk Mf Df (Nk ^ α) (r d.i) B E :=
      Submission.Lib.K4XInterface.gchart_mono (hcharts b).2.1 hN le_rfl le_rfl
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) α) le_rfl (hB _)
        (fun _ => True.intro)
    have hk1 : 1 ≤ Nk ^ α := Real.one_le_rpow hN hα0
    have hend : p.start + ((2 : ℝ)^T d.i)⁻¹ =
        ((j (d.Χ b) : ℝ) + 1) / (2 : ℝ)^T d.i := by
      change (j (d.Χ b) : ℝ) / (2 : ℝ)^T d.i + ((2 : ℝ)^T d.i)⁻¹ = _
      ring
    have hdeg : (d.P₂ b).totalDegree ≤ q := (hcharts b).2.2.2.2.2.2.1
    have hfitold : OwnFit (R (d.Χ b)) (d.P₂ b) (d.A₂ b) (T d.i) (j (d.Χ b))
        (Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk))) :=
      (hcharts b).2.2.2.2.2.2.2.2
    have ht' : t ∈ Set.Icc p.start (p.start + ((2 : ℝ)^T d.i)⁻¹) := by
      rw [hend]
      exact ht
    have hfitline : ∀ t ∈ Set.Icc p.start (p.start + ((2 : ℝ)^T d.i)⁻¹),
        |(eval (point l t) p.test - eval (fun a : Fin 3 => point l t a.castSucc) (d.P₂ b)) -
          (eval (point l p.start) p.test -
            eval (fun a : Fin 3 => point l p.start a.castSucc) (d.P₂ b))| ≤
        Nk ^ α * δ Nk (r d.i + e * (Real.log ((2 : ℝ)^T d.i) / Real.log Nk)) := by
      intro t ht
      rw [hend] at ht
      exact hfitold l hl t ht
    have hb := Submission.Lib.K4PotentialStripAtlas.NativeQuadraticApproximation.original_own_fit_of_valid
      p hp hk1 (d.P₂ b) hdeg hq l hl hfitline t ht'
    exact hb.trans (herror b)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
