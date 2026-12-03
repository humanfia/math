import Submission.Obl.k4_conditional_common_affine_field.ValueMenus
import Submission.Lib.K4ScalarCoreAssembly.MeasurableMenuChoice
import Submission.Lib.K4ScalarCoreAssembly.PaddedBinChoice
import Submission.Lib.K4ScalarCoreTools.Finalization.PolynomialBinSampling

namespace Submission.Obl.k4_conditional_common_affine_field

open Set MeasureTheory
open scoped ENNReal
open Submission.Lib.K4ScalarCoreAssembly
open Submission.Lib.K4ScalarCoreTools.Finalization

/-- Choose one value at each grid cell and one affine/constant pair at each fiber.
The loss depends only on the three local menu bounds, preserving the original law. -/
theorem freeze_grid_predictors {Ω X Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure Ω) (E : Set Ω) (hE : MeasurableSet E)
    (cell : Ω → X × Y) (hcell : Measurable cell)
    (x : X → ℝ) (y : Y → ℝ) (F : Ω → Fin 2 → ℝ) (hF : Measurable F)
    (e R K M H : ℝ) (he : 0 < e) (hR : 0 ≤ R) (hM : 1 ≤ M)
    (hK : K ≤ M) (hKM : K*(4*R+11)^2 ≤ M)
    (hbound : ∀ ω ∈ E, ∀ i, |F ω i| ≤ H)
    (Lr : Y → Finset (Fin 3 → ℝ)) (Lc : X → Finset (Fin 3 → ℝ))
    (hLr : ∀ c, ((Lr c).card : ℝ) ≤ K) (hLc : ∀ c, ((Lc c).card : ℝ) ≤ K)
    (hrow : ∀ ω ∈ E, ∃ a ∈ Lr (cell ω).2,
      |F ω 0-a 0-a 1*(x (cell ω).1+y (cell ω).2)| ≤ R*e ∧
        |F ω 1-a 2| ≤ R*e)
    (hcol : ∀ ω ∈ E, ∃ a ∈ Lc (cell ω).1,
      |F ω 0-a 0-a 1*(x (cell ω).1+y (cell ω).2)| ≤ R*e ∧
        |F ω 1-a 2| ≤ R*e) :
    ∃ (G : X → Y → Fin 2 → ℝ) (ar : Y → Fin 3 → ℝ) (ac : X → Fin 3 → ℝ)
      (T : Set Ω), MeasurableSet T ∧ T ⊆ E ∧
      μ E ≤ (ENNReal.ofReal M)^3*μ T ∧
      (∀ ω ∈ T, ∀ i, |F ω i-G (cell ω).1 (cell ω).2 i| ≤ e) ∧
      ∀ a b, (∃ ω ∈ T, cell ω=(a,b)) →
        (∀ i, |G a b i| ≤ H+e) ∧
        (|G a b 0-ar b 0-ar b 1*(x a+y b)| ≤ (R+1)*e ∧
          |G a b 1-ar b 2| ≤ (R+1)*e) ∧
        (|G a b 0-ac a 0-ac a 1*(x a+y b)| ≤ (R+1)*e ∧
          |G a b 1-ac a 2| ≤ (R+1)*e) := by
  classical
  let time : Ω → ℝ := fun ω => x (cell ω).1+y (cell ω).2
  have htime : Measurable time :=
    ((measurable_of_countable x).comp (measurable_fst.comp hcell)).add
      ((measurable_of_countable y).comp (measurable_snd.comp hcell))
  let fit : (Fin 3 → ℝ) → Ω → Prop := fun a ω =>
    |F ω 0-a 0-a 1*time ω| ≤ R*e ∧ |F ω 1-a 2| ≤ R*e
  have hfit (a : Fin 3 → ℝ) : MeasurableSet {ω | fit a ω} := by
    exact (measurableSet_le
      (((measurable_pi_apply 0).comp hF).sub_const (a 0) |>.sub
        (measurable_const.mul htime) |>.abs) measurable_const).inter
      (measurableSet_le (((measurable_pi_apply 1).comp hF).sub_const (a 2)).abs
        measurable_const)
  have hX (a : X) : MeasurableSet {ω | (cell ω).1=a} :=
    (measurableSet_singleton a).preimage (measurable_fst.comp hcell)
  have hY (b : Y) : MeasurableSet {ω | (cell ω).2=b} :=
    (measurableSet_singleton b).preimage (measurable_snd.comp hcell)
  have hXY (c : X × Y) : MeasurableSet {ω | cell ω=c} :=
    (measurableSet_singleton c).preimage hcell
  obtain ⟨pr, hprm, hpr⟩ := exists_measurable_observed_menu_choice
    (fun ω => (cell ω).2) hY Lr fit hfit E hrow
  obtain ⟨pc, hpcm, hpc⟩ := exists_measurable_observed_menu_choice
    (fun ω => (cell ω).1) hX Lc fit hfit E hcol
  obtain ⟨B, hB, hBknown⟩ := exists_output_bin_lists 2 E cell F
    (fun c : X × Y => Lr c.2)
    (fun c a => ![a 0+a 1*(x c.1+y c.2),a 2]) e R K he hR (fun c => hLr c.2)
    (fun ω hω => by
      obtain ⟨a, ha, h₀, h₁⟩ := hrow ω hω
      refine ⟨a,ha,?_⟩
      intro i
      fin_cases i
      · change |F ω 0-(a 0+a 1*(x (cell ω).1+y (cell ω).2))| ≤ R*e
        simpa only [sub_add_eq_sub_sub] using h₀
      · exact h₁)
  let label : Ω → Fin 2 → ℤ := fun ω i => ⌊F ω i/e⌋
  have hlabel : Measurable label := Measurable.of_eval fun i =>
    (((measurable_pi_apply i).comp hF).div_const e).floor
  have hM' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hM
  obtain ⟨c, ar, ac, T, hTm, hTE, hmass, hcoh⟩ := exists_three_original_bin_choices
    μ E hE cell (fun ω => (cell ω).2) (fun ω => (cell ω).1) hXY hY hX label pr pc
    (fun b => (measurableSet_singleton b).preimage hlabel)
    (fun b => hprm (fun a => a=b)) (fun b => hpcm (fun a => a=b)) B Lr Lc
    hBknown (fun ω hω => (hpr ω hω).1) (fun ω hω => (hpc ω hω).1)
    (ENNReal.ofReal M) hM'
    (fun i => by simpa using ENNReal.ofReal_le_ofReal ((hB i).trans hKM))
    (fun i => by simpa using ENNReal.ofReal_le_ofReal ((hLr i).trans hK))
    (fun i => by simpa using ENNReal.ofReal_le_ofReal ((hLc i).trans hK))
  let G : X → Y → Fin 2 → ℝ := fun a b i => e*(c (a,b) i : ℝ)
  have herror (ω : Ω) (hω : ω ∈ T) (i) :
      |F ω i-G (cell ω).1 (cell ω).2 i| ≤ e := by
    have h := floor_scaled_error he (F ω i)
    have hh : ⌊F ω i/e⌋=c (cell ω) i := congrFun (hcoh ω hω).1 i
    rw [hh] at h
    exact h
  refine ⟨G, ar, ac, T, hTm, hTE, hmass, herror, ?_⟩
  intro a b hab
  obtain ⟨ω, hω, hcellω⟩ := hab
  have herr (i) : |G a b i-F ω i| ≤ e := by
    simpa only [hcellω, abs_sub_comm] using herror ω hω i
  have hfitr := (hpr ω (hTE hω)).2
  have hfitc := (hpc ω (hTE hω)).2
  have hprEq : pr ω=ar b := by simpa only [hcellω] using (hcoh ω hω).2.1
  have hpcEq : pc ω=ac a := by simpa only [hcellω] using (hcoh ω hω).2.2
  change |F ω 0-pr ω 0-pr ω 1*time ω| ≤ R*e ∧ |F ω 1-pr ω 2| ≤ R*e at hfitr
  change |F ω 0-pc ω 0-pc ω 1*time ω| ≤ R*e ∧ |F ω 1-pc ω 2| ≤ R*e at hfitc
  have htimeEq : time ω=x a+y b := by simp only [time,hcellω]
  rw [hprEq, htimeEq] at hfitr
  rw [hpcEq, htimeEq] at hfitc
  have htransfer (u : Fin 3 → ℝ)
      (hu : |F ω 0-u 0-u 1*(x a+y b)| ≤ R*e ∧ |F ω 1-u 2| ≤ R*e) :
      |G a b 0-u 0-u 1*(x a+y b)| ≤ (R+1)*e ∧
        |G a b 1-u 2| ≤ (R+1)*e := by
    constructor
    · have h := (abs_add_le (G a b 0-F ω 0) (F ω 0-u 0-u 1*(x a+y b))).trans
        (add_le_add (herr 0) hu.1)
      convert h using 1 <;> congr 1 <;> ring
    · have h := (abs_sub_le (G a b 1) (F ω 1) (u 2)).trans (add_le_add (herr 1) hu.2)
      convert h using 1 <;> ring
  refine ⟨?_,htransfer (ar b) hfitr,htransfer (ac a) hfitc⟩
  intro i
  have h := (abs_sub_le (G a b i) (F ω i) 0).trans
    (add_le_add (herr i) (by simpa only [sub_zero] using hbound ω (hTE hω) i))
  simpa only [sub_zero,add_comm e H] using h

end Submission.Obl.k4_conditional_common_affine_field
