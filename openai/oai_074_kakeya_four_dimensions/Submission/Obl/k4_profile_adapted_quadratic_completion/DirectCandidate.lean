import Submission.Lib.K4ContactNormalization.HomogeneousCorrection
import Submission.Lib.K4XInterface.Basic
import Submission.Lib.K4PotentialGroupSources.OwnInterceptMenus
set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_quadratic_completion
open MvPolynomial MeasureTheory Set
open Submission.Lib.K4ContactNormalization
open Submission.Lib.K4XInterface
noncomputable section

/-- The literal quadratic test associated to a common original intercept. -/
def interceptTest (R : MvPolynomial (Fin 4) ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (center : ℝ) : MvPolynomial (Fin 4) ℝ :=
  baseCalibratedTest R (P + C center)

theorem interceptTest_degree {R : MvPolynomial (Fin 4) ℝ} {P : MvPolynomial (Fin 3) ℝ}
    (center : ℝ) (hR : R.totalDegree ≤ 2) (hP : P.totalDegree ≤ 2) :
    (interceptTest R P center).totalDegree ≤ 2 := by
  exact baseCalibratedTest_degree hR ((totalDegree_add _ _).trans (max_le hP (by simp)))

theorem eval_interceptTest (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (center : ℝ) (z : Fin 4 → ℝ) :
    eval z (interceptTest R P center) =
      eval z R - eval (fun i : Fin 3 => z i.castSucc) P - center := by
  simp only [interceptTest, eval_baseCalibratedTest, map_add, eval_C]
  change eval z R - (eval (fun i : Fin 3 => z i.castSucc) P + center) = _
  ring

theorem coeff_interceptTest_le (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (center : ℝ) {KR KP : ℝ} (hKR : 0 ≤ KR) (hKP : 0 ≤ KP)
    (hR : ∀ e, |R.coeff e| ≤ KR) (hP : ∀ e, |P.coeff e| ≤ KP)
    (e : Fin 4 →₀ ℕ) :
    |(interceptTest R P center).coeff e| ≤ KR + KP + |center| := by
  have hc (d : Fin 3 →₀ ℕ) : |(P + C center).coeff d| ≤ KP + |center| := by
    calc
      _ ≤ |P.coeff d| + |(C center : MvPolynomial (Fin 3) ℝ).coeff d| := by
        simpa using abs_add_le (P.coeff d) ((C center : MvPolynomial (Fin 3) ℝ).coeff d)
      _ ≤ KP + |center| := add_le_add (hP d) (by
        simp only [coeff_C]
        split_ifs <;> simp)
  have hr := coeff_rename_base_le (P + C center) (by positivity : 0 ≤ KP + |center|) hc e
  calc
    _ ≤ |R.coeff e| + |(rename Fin.castSucc (P + C center)).coeff e| := by
      simpa only [interceptTest, baseCalibratedTest, coeff_sub] using
        abs_sub (R.coeff e) ((rename Fin.castSucc (P + C center)).coeff e)
    _ ≤ KR + (KP + |center|) := add_le_add (hR e) hr
    _ = _ := by ring


/-- The native hidden derivatives are exactly those of the original test. -/
theorem pderiv_interceptTest (R : MvPolynomial (Fin 4) ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (center : ℝ) :
    pderiv (3 : Fin 4) (interceptTest R P center) = pderiv 3 R :=
  pderiv_baseCalibratedTest R (P + C center)

theorem second_pderiv_interceptTest (R : MvPolynomial (Fin 4) ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (center : ℝ) :
    pderiv (3 : Fin 4) (pderiv 3 (interceptTest R P center)) =
      pderiv 3 (pderiv 3 R) := by
  rw [pderiv_interceptTest]

abbrev Line := ℕ × (Fin 6 → ℝ)
abbrev Event := Line × ℝ

/-- A common intercept interval cuts the actual original assignment. -/
def interceptGroup (A : Set Line) (R : MvPolynomial (Fin 4) ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (start center width : ℝ) : Set Line :=
  {l | l ∈ A ∧
    |Submission.Lib.K4PotentialGroupSources.OwnInterceptMenus.intercept R P start l -
      center| ≤ width}

theorem measurableSet_interceptGroup (A : Set Line) (hA : MeasurableSet A)
    (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (start center width : ℝ) :
    MeasurableSet (interceptGroup A R P start center width) := by
  exact hA.inter (measurableSet_le
    ((Submission.Lib.K4PotentialGroupSources.OwnInterceptMenus.measurable_intercept
      R P start).sub_const center).abs measurable_const)

/-- Subtraction of the base quadratic and a COMMON intercept gives the
whole original block fit. The intercept may have arbitrary absolute size. -/
theorem interceptTest_whole_fit
    (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (A : Set Line) (I : Set ℝ) (start center width error : ℝ)
    (hfit : ∀ l ∈ A, ∀ t ∈ I,
      |(eval (gx l t) R - eval (fun a : Fin 3 => (gx l t) a.castSucc) P) -
        (eval (gx l start) R - eval (fun a : Fin 3 => (gx l start) a.castSucc) P)| ≤ error) :
    ∀ l ∈ interceptGroup A R P start center width, ∀ t ∈ I,
      |eval (gx l t) (interceptTest R P center)| ≤ error + width := by
  intro l hl t ht
  rw [eval_interceptTest]
  have hv := hfit l hl.1 t ht
  have hc : |(eval (gx l start) R -
      eval (fun a : Fin 3 => (gx l start) a.castSucc) P) - center| ≤ width := hl.2
  have hid : eval (gx l t) R - eval (fun a : Fin 3 => (gx l t) a.castSucc) P - center =
      ((eval (gx l t) R - eval (fun a : Fin 3 => (gx l t) a.castSucc) P) -
        (eval (gx l start) R - eval (fun a : Fin 3 => (gx l start) a.castSucc) P)) +
      ((eval (gx l start) R - eval (fun a : Fin 3 => (gx l start) a.castSucc) P) - center) := by ring
  rw [hid]
  exact (abs_add_le _ _).trans (add_le_add hv hc)

/-- Restoring a quadratic common-intercept group needs no new derivative
estimates. Both ceilings are inherited from the full original block. -/
theorem interceptTest_whole_bounds
    (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (A : Set Line) (I : Set ℝ) (start center width error : ℝ)
    {a fine B κ K : ℝ} (ha : 0 < a) (hfine : 0 < fine) (hfa : fine ≤ a)
    (hB : 0 ≤ B) (hκ : 0 ≤ κ) (hκK : κ ≤ K) (herror : error + width ≤ K * fine)
    (hfit : ∀ l ∈ A, ∀ t ∈ I,
      |(eval (gx l t) R - eval (fun a : Fin 3 => (gx l t) a.castSucc) P) -
        (eval (gx l start) R - eval (fun a : Fin 3 => (gx l start) a.castSucc) P)| ≤ error)
    (hderiv : ∀ l ∈ A, ∀ t ∈ I,
      |eval (gx l t) (pderiv 3 R)| ≤ κ * B ∧
      |eval (gx l t) (pderiv 3 (pderiv 3 R))| ≤ κ * B ^ 2 / a) :
    ∀ l ∈ interceptGroup A R P start center width, ∀ t ∈ I,
      |eval (gx l t) (interceptTest R P center)| ≤ K * fine ∧
      |eval (gx l t) (pderiv 3 (interceptTest R P center))| ≤ K * B ∧
      |eval (gx l t) (pderiv 3 (pderiv 3 (interceptTest R P center)))| ≤
        K * B ^ 2 / fine := by
  intro l hl t ht
  refine ⟨(interceptTest_whole_fit R P A I start center width error hfit l hl t ht).trans
    herror, ?_, ?_⟩
  · rw [pderiv_interceptTest]
    exact (hderiv l hl.1 t ht).1.trans (mul_le_mul_of_nonneg_right hκK hB)
  · rw [second_pderiv_interceptTest]
    refine (hderiv l hl.1 t ht).2.trans ?_
    calc
      κ * B ^ 2 / a ≤ κ * B ^ 2 / fine :=
        div_le_div_of_nonneg_left (mul_nonneg hκ (sq_nonneg B)) hfine hfa
      _ ≤ K * B ^ 2 / fine := by gcongr

/-- A heavy group is counted against the ENTIRE unchanged original
assignment. Only the numerator set is refined; no selected group prior
appears in this implication. -/
theorem interceptTest_original_counted_mass
    (ν : Measure Line) (Aold A : Set Line) (H : Set Event) (I : Set ℝ)
    (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (start center width : ℝ) {B κ K : ℝ} (hB : 0 ≤ B)
    (hκ : 0 < κ) (hκK : κ ≤ K) (floor : ENNReal)
    (hmass : floor * ν Aold ≤ (ν.prod volume)
      {p | p ∈ H ∧ p.1 ∈ interceptGroup A R P start center width ∧ p.2 ∈ I ∧
        B / κ ≤ |eval (gx p.1 p.2) (pderiv 3 R)|}) :
    floor * ν Aold ≤ (ν.prod volume)
      {p | p ∈ H ∧ p.1 ∈ interceptGroup A R P start center width ∧ p.2 ∈ I ∧
        B / K ≤ |eval (gx p.1 p.2) (pderiv 3 (interceptTest R P center))|} := by
  apply hmass.trans (measure_mono ?_)
  intro p hp
  refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
  rw [pderiv_interceptTest]
  exact (div_le_div_of_nonneg_left hB hκ hκK).trans hp.2.2.2

/-- The direct alternative appearing literally in the frozen completion
statement. Its reference is the entire original `A b`. -/
def DirectCandidate (Nk L : ℝ) (W : ℕ) (ν : Fin W → Measure Line)
    (B : Fin W → ℝ) (Mc : ℕ) (d₁ ρ gain ε : ℝ)
    (r : ℕ → ℝ) (T : ℕ → ℕ) (C : ℕ) (lev : Fin C → ℕ)
    (γ : Fin C → Fin W) (j : Fin C → ℕ) (A : Fin C → Set Line)
    (H : Fin W → Set Event) : Prop :=
  ∃ (b : Fin C) (ag : ℝ), gain ≤ ag ∧ ag ≤ 1 / 8 ∧ r (lev b) + 2 * ag * L ≤ L ∧
    ∃ (R : MvPolynomial (Fin 4) ℝ) (A' : Set Line),
      R.totalDegree ≤ 2 ∧ (∀ e, |R.coeff e| ≤ Nk ^ Mc) ∧ MeasurableSet A' ∧ A' ⊆ A b ∧
      (∀ l ∈ A', ∀ t ∈ Set.Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
          (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)),
        |eval (gx l t) R| ≤ Nk ^ (ρ * gain * L + ε) * gδ Nk (r (lev b) + ag * L) ∧
        |eval (gx l t) (pderiv 3 R)| ≤ Nk ^ (ρ * gain * L + ε) * B (γ b) ∧
        |eval (gx l t) (pderiv 3 (pderiv 3 R))| ≤
          Nk ^ (ρ * gain * L + ε) * B (γ b) ^ 2 / gδ Nk (r (lev b) + ag * L)) ∧
      ENNReal.ofReal (Nk ^ (-((d₁ * ag + ρ * gain) * L) - ε) /
          (2 : ℝ) ^ T (lev b)) * ν (γ b) (A b) ≤
        ((ν (γ b)).prod volume) {p | p ∈ H (γ b) ∧ p.1 ∈ A' ∧
          p.2 ∈ Set.Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
            (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) ∧
          B (γ b) / Nk ^ (ρ * gain * L + ε) ≤ |eval (gx p.1 p.2) (pderiv 3 R)|}

/-- A genuinely heavy common-intercept group of a quadratic own fit
produces the exact original direct exit. All scalar budgets are explicit;
the only source-mass premise uses the full old assignment. -/
theorem directCandidate_of_heavy_intercept
    {Nk L : ℝ} {W C Mc Mp Dp Mf : ℕ} {ν : Fin W → Measure Line}
    {B : Fin W → ℝ} {d₁ ρ gain ε : ℝ} {r : ℕ → ℝ} {T : ℕ → ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {A : Fin C → Set Line} {H : Fin W → Set Event}
    (b : Fin C) (ag : ℝ) (hgain : gain ≤ ag) (hag : ag ≤ 1 / 8)
    (hdepth : r (lev b) + 2 * ag * L ≤ L)
    (R : MvPolynomial (Fin 4) ℝ) (P : MvPolynomial (Fin 3) ℝ)
    (hP : P.totalDegree ≤ 2) (hPcoeff : ∀ e, |P.coeff e| ≤ Nk ^ Mf)
    (F Ev : Set Event) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hchart : gchart Nk Mp Dp κ (T (lev b)) (j b : ℝ) (r (lev b))
      (B (γ b)) Ev c u Q R (A b) F True)
    (Afit : Set Line) (hAfit : MeasurableSet Afit) (hsub : Afit ⊆ A b)
    (center width error : ℝ)
    (hB : 0 ≤ B (γ b)) (hslack : κ ≤ Nk ^ (ρ * gain * L + ε))
    (hcoarse : gδ Nk (r (lev b) + ag * L) ≤ gδ Nk (r (lev b)))
    (herror : error + width ≤ Nk ^ (ρ * gain * L + ε) * gδ Nk (r (lev b) + ag * L))
    (hcoeff : Nk ^ Mp + Nk ^ Mf + |center| ≤ Nk ^ Mc)
    (hfit : ∀ l ∈ Afit, ∀ t ∈ Set.Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
        (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)),
      |(eval (gx l t) R - eval (fun a : Fin 3 => (gx l t) a.castSucc) P) -
        (eval (gx l ((j b : ℝ) / (2 : ℝ) ^ T (lev b))) R -
          eval (fun a : Fin 3 => (gx l ((j b : ℝ) / (2 : ℝ) ^ T (lev b))) a.castSucc) P)| ≤ error)
    (hmass : ENNReal.ofReal (Nk ^ (-((d₁ * ag + ρ * gain) * L) - ε) /
        (2 : ℝ) ^ T (lev b)) * ν (γ b) (A b) ≤
      ((ν (γ b)).prod volume) {p | p ∈ H (γ b) ∧
        p.1 ∈ interceptGroup Afit R P ((j b : ℝ) / (2 : ℝ) ^ T (lev b)) center width ∧
        p.2 ∈ Set.Icc ((j b : ℝ) / (2 : ℝ) ^ T (lev b))
          (((j b : ℝ) + 1) / (2 : ℝ) ^ T (lev b)) ∧
        B (γ b) / κ ≤ |eval (gx p.1 p.2) (pderiv 3 R)|}) :
    DirectCandidate Nk L W ν B Mc d₁ ρ gain ε r T C lev γ j A H := by
  rcases hchart with ⟨_, _, _, _, hR, hRcoeff, _, _, _, hgeo, _, _⟩
  refine ⟨b, ag, hgain, hag, hdepth, interceptTest R P center,
    interceptGroup Afit R P ((j b : ℝ) / (2 : ℝ) ^ T (lev b)) center width,
    interceptTest_degree center hR hP, ?_,
    measurableSet_interceptGroup Afit hAfit R P _ center width,
    fun _ hl => hsub hl.1, ?_, ?_⟩
  · intro e
    exact (coeff_interceptTest_le R P center
      ((abs_nonneg _).trans (hRcoeff 0)) ((abs_nonneg _).trans (hPcoeff 0))
      hRcoeff hPcoeff e).trans hcoeff
  · apply interceptTest_whole_bounds R P Afit _ _ center width error
      (gδ_pos Nk _) (gδ_pos Nk _) hcoarse hB hκ.le hslack herror hfit
    intro l hl t ht
    exact ((hgeo l (hsub hl)).2.2 t ht).2.2
  · exact interceptTest_original_counted_mass (ν (γ b)) (A b) Afit (H (γ b)) _
      R P _ center width hB hκ hslack _ hmass

end
end Submission.Obl.k4_profile_adapted_quadratic_completion
