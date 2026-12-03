import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateSourceMass
import Submission.Lib.K4PotentialStripAtlas.FiniteSlopePalette

/-!
# The narrow half of the large-tail exit: numerics for the width exit

`AtlasData.Valid.wi_of_template_source` turns a narrow template-covered source
(x1055: `NarrowSourceCover`, `sourceMass_le_template_cover`) of original mass
at least `N^-τ` into the frozen width exit. Every budget of
`wi_of_gauge_templates` is derived here from a few explicit numerical relations
between `N`, `α`, `τ`, the template resolution `K`, `gain L` and the formats
`M' ≤ Mi`.

* lists: `template_terminal_list_card_of_nonempty` (x1055) with the atlas lists,
  so `Λl = N^α · 18 q`;
* codes: `codeRange K (2 N^α)`, offsets `≤ 3 + 4 N^α` (`offset_le_of_codeRange`);
* bins: `⌈N^α K⌉₊`;
* velocities: whole-chart normalized bound `2 N^α` (`chart_native_bounds`).
-/

set_option linter.unusedVariables false

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Lib.K4PotentialStripAtlas Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4VelocityStrips Submission.Lib.K4XInterface
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4ChartLifting

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1600000 in
/-- **The narrow width exit with all budgets.** A template-covered source of
original mass at least `N^-τ` gives the frozen width exit, under explicit
numerical relations. The list constant is the one of x1055's relaxed terminal
list bound. -/
theorem AtlasData.Valid.wi_of_template_source (hq : 2 ≤ q) :
    ∃ Cl : ℝ, 0 < Cl ∧ ∀
      (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
      (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i)
      {m' : ℕ} (P : Fin d.C₂ → Fin 2 → MvPolynomial (Fin 3) ℝ)
      (slope : Fin m' → ℝ) (ε : Fin d.C₂ → Fin 2 → ℝ) (K : ℝ)
      (V : Fin d.C₂ → Set Ev) {M' Mi Di : ℕ} {τ : ℝ},
      (∀ b i, (P b i).totalDegree ≤ q) → (∀ i, |slope i| ≤ 1) → (∀ b i, 0 ≤ ε b i) →
      1 ≤ Nk → 0 ≤ L → (∀ w, 0 ≤ B w) → 0 ≤ α → 0 ≤ gain →
      (∀ b, (d.stripParent T γ j R hj b).incidences.Nonempty → ∀ i,
        Cl * K ^ (2 * q * (q + 1)) * (1 + 2 * Nk ^ α) ^ (2 * q * (q + 1)) * ε b i <
          coeffL1 (PlaneTailTransport.higherPart (P b i))) →
      (∀ b, V b ⊆ d.F₂ b) →
      (∀ b p, p ∈ V b → ∃ i : Fin 2, ∃ c ∈ FiniteSlopePalette.codeRange K (2 * Nk ^ α),
        p.1 ∈ CoarsePlaneAssignments.assignment
          (NarrowStateCertificates.gaugeFrame (d.frameOf T j b) i) (P b i) q slope (ε b i) K c) →
      ENNReal.ofReal (Nk ^ (-τ)) ≤ d.sourceMass ω ν E γ V →
      -- numerical relations
      4 * Nk ^ α ≤ K →
      Nk ^ α * (2 * Nk ^ α + 3) * Nk ^ (gain * L) ≤ K →
      18 * (q : ℝ) * Nk ^ α * (4 * Nk ^ α + 5) ≤ Nk ^ τ →
      2 * Nk ^ α * (Nk ^ α + 1) ≤ Nk ^ τ → 4 ≤ Nk ^ τ → α ≤ τ →
      r d.i + 2 * gain * L ≤ L →
      -- formats
      Mf ≤ M' → M' ≤ Mi → max (max Df q) 1 ≤ Di →
      Nk ^ Mf + (2 * (FiniteSlopePalette.codeRange K (2 * Nk ^ α)).card : ℝ) *
        (Nk ^ Mf + (m' : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) ≤ Nk ^ M' →
      4 * (Nk ^ M' + (2 : ℝ) ^ T d.i) ^ 2 * (Nk ^ α + 1 + 1 + 2 * (3 + 4 * Nk ^ α)) ≤
        Nk ^ Mi →
      Nk ^ M' * (2 * (Nk ^ α + K + 2)) ≤ Nk ^ Mi →
      2 * Nk ^ M' + 4 ≤ Nk ^ Mi →
      (d.C₂ : ℝ) * (2 * (FiniteSlopePalette.codeRange K (2 * Nk ^ α)).card) *
        (2 * (Nk ^ α * K + 1) + 1) ≤ Nk ^ Mi →
      wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  obtain ⟨Cl, hCl, hlistcard⟩ := template_terminal_list_card_of_nonempty q hq
  refine ⟨Cl, hCl, ?_⟩
  intro hd hj m' P slope ε K V M' Mi Di τ hP hslope hε hN hL hB hα hgain0 hnonflat hVF hcert hmass
    hK4 hKg hτm hτs h4 hατ hdepth hMf' hM hDi hbudget hcenter hentries hformat hcard
  classical
  have hNpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hN
  have hα1 : 1 ≤ Nk ^ α := Real.one_le_rpow hN hα
  have hα0 : 0 < Nk ^ α := lt_of_lt_of_le zero_lt_one hα1
  have hατ' : Nk ^ α ≤ Nk ^ τ := Real.rpow_le_rpow_of_exponent_le hN hατ
  have hK1 : 1 ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  set codes := FiniteSlopePalette.codeRange K (2 * Nk ^ α) with hcodes
  set bins : ℕ := ⌈Nk ^ α * K⌉₊ with hbins_def
  have hbinsK : Nk ^ α ≤ (bins : ℝ) * K⁻¹ := by
    rw [le_mul_inv_iff₀ hK0]
    exact Nat.le_ceil _
  have hbinsK' : (bins : ℝ) * K⁻¹ ≤ Nk ^ α + 1 := by
    have hb : (bins : ℝ) ≤ Nk ^ α * K + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    calc (bins : ℝ) * K⁻¹ ≤ (Nk ^ α * K + 1) * K⁻¹ :=
          mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hK0.le)
      _ = Nk ^ α + K⁻¹ := by field_simp
      _ ≤ Nk ^ α + 1 := by
          have : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK1
          linarith
  -- the ceiling of the strip budget
  have hDb1 : (⌈1 + 2 * Nk ^ α⌉₊ : ℝ) ≤ 2 * Nk ^ α + 2 := by
    have h := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 + 2 * Nk ^ α by positivity)
    linarith
  have hDb0 : (0 : ℝ) ≤ (⌈1 + 2 * Nk ^ α⌉₊ : ℝ) := by positivity
  have hNg1 : 1 ≤ Nk ^ (gain * L) := Real.one_le_rpow hN (mul_nonneg hgain0 hL)
  have hK3 : 2 * Nk ^ α + 3 ≤ K := by
    have h1 : 2 * Nk ^ α + 3 ≤ Nk ^ α * (2 * Nk ^ α + 3) := le_mul_of_one_le_left (by positivity) hα1
    have h2 : Nk ^ α * (2 * Nk ^ α + 3) ≤ Nk ^ α * (2 * Nk ^ α + 3) * Nk ^ (gain * L) :=
      le_mul_of_one_le_right (by positivity) hNg1
    linarith
  have hDbK : (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ hK0]
    linarith
  -- lists through the relaxed nonflat terminal bound
  have hstrip : ∀ b, (d.stripParent T γ j R hj b).Valid Nk Mf Df (Nk ^ α) (r d.i) B E :=
    hd.stripParent_valid hj
  have hlist : ∀ w o, ((templateTerminalList (d.stripParent T γ j R hj) P q slope ε K codes B
      (gδ Nk L) w o).card : ℝ) ≤ Nk ^ α * (18 * q) := by
    intro w o
    have hc := hlistcard (d.stripParent T γ j R hj) hstrip hα1 P hP slope hslope ε K codes hK1
      hK4 hε hnonflat d.lst₂ (fun b x hx => hd.stripParent_known hj b x hx) w o
    have hlst : ((d.lst₂ w o).card : ℝ) ≤ Nk ^ α := by
      obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hd
      exact h w o
    calc ((templateTerminalList _ P q slope ε K codes B (gδ Nk L) w o).card : ℝ)
        ≤ ((d.lst₂ w o).card : ℝ) * (18 * q) := by exact_mod_cast hc
      _ ≤ Nk ^ α * (18 * q) := mul_le_mul_of_nonneg_right hlst (by positivity)
  -- whole-chart normalized velocities
  have hvel : ∀ b i l, l ∈ (d.stripParent T γ j R hj b).trajectories →
      |((PlaneTemplateRefinement.nativeFrame
        (GaugeTemplateParents.gauge (d.stripParent T γ j R hj b) i)).normTraj l).2 3| ≤
        2 * Nk ^ α := by
    intro b i l hl
    have hv := GaugeTemplateParents.gauge_valid (hstrip b) i
    exact (PlaneTemplateRefinement.chart_native_bounds _ hv hα1 l
      (by unfold GaugeTemplateParents.gauge; split_ifs <;> exact hl)).1
  -- offsets of the code range
  have hoffcode : ∀ c ∈ codes, |CoarsePlaneAssignments.offset K c| ≤ 3 + 2 * (2 * Nk ^ α) :=
    fun c hc => offset_le_of_codeRange hK1 (by positivity) hc
  -- the mass of the covered template union
  have hcover := hd.sourceMass_le_template_cover hN hB hj P hP slope ε K codes V hVF hcert
  have hmass' : ENNReal.ofReal (Nk ^ (-τ)) ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ Prod.fst ⁻¹'
        (⋃ i, GaugeTemplateParents.templateSet (d.stripParent T γ j R hj) P q slope ε K codes
          b i)) := hmass.trans hcover
  have h2T : (1 : ℝ) ≤ (2 : ℝ) ^ T d.i := one_le_pow₀ (by norm_num)
  have hNM' : (1 : ℝ) ≤ Nk ^ M' := one_le_pow₀ hN
  refine hd.wi_of_gauge_templates hj (by omega) P hP slope ε K codes bins
    (H₁ := Nk ^ M' + (2 : ℝ) ^ T d.i) (H₂ := Nk ^ α + 1 + 1 + 2 * (3 + 4 * Nk ^ α))
    (Λl := Nk ^ α * (18 * q)) (Hoff := 3 + 2 * (2 * Nk ^ α))
    hN hL hB hK0 hα1 hατ' h4 hbudget hMf' hlist hvel hbinsK hoffcode
    (by linarith) (by linarith) (by linarith) (by linarith) ?_ hcenter ?_ ?_ ?_ hM hDi ?_ ?_ ?_
    hdepth hmass'
  · -- offset ceiling
    linarith
  · -- entries budget
    have hinv : (Nk ^ α)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα1
    have hDbinv : ((1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹)⁻¹ ≤ K := by
      rw [mul_inv, inv_inv]
      have h1 : (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      nlinarith
    calc Nk ^ M' * (2 * (Nk ^ α + (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹ + (Nk ^ α)⁻¹ + ((1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹)⁻¹))
        ≤ Nk ^ M' * (2 * (Nk ^ α + K + 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ Nk ^ Mi := hentries
  · -- size budget
    calc Nk ^ α * (2 * (Nk ^ α + (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹))
        ≤ 2 * Nk ^ α * (Nk ^ α + 1) := by nlinarith
      _ ≤ Nk ^ τ := hτs
  · -- format budget
    linarith
  · -- card budget
    calc (d.C₂ : ℝ) * (2 * (codes.card : ℝ)) * ((1 : ℝ) * (2 * (bins : ℝ) + 1))
        ≤ (d.C₂ : ℝ) * (2 * (codes.card : ℝ)) * (2 * (Nk ^ α * K + 1) + 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hb : (bins : ℝ) ≤ Nk ^ α * K + 1 := (Nat.ceil_lt_add_one (by positivity)).le
          linarith
      _ ≤ Nk ^ Mi := hcard
  · -- multiplicity budget
    calc Nk ^ α * (18 * q) * ((1 : ℝ) * (2 * (⌈1 + 2 * Nk ^ α⌉₊ : ℝ) + 1))
        ≤ Nk ^ α * (18 * q) * (4 * Nk ^ α + 5) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 18 * (q : ℝ) * Nk ^ α * (4 * Nk ^ α + 5) := by ring
      _ ≤ Nk ^ τ := hτm
  · -- determinant gain
    have hNg : 0 < Nk ^ (gain * L) := Real.rpow_pos_of_pos hNpos _
    rw [Real.rpow_neg hNpos.le, mul_inv_le_iff₀ hK0]
    calc Nk ^ α * (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) ≤ Nk ^ α * (2 * Nk ^ α + 3) := by nlinarith
      _ = (Nk ^ α * (2 * Nk ^ α + 3) * Nk ^ (gain * L)) * (Nk ^ (gain * L))⁻¹ := by
          field_simp
      _ ≤ K * (Nk ^ (gain * L))⁻¹ := mul_le_mul_of_nonneg_right hKg (by positivity)
      _ = (Nk ^ (gain * L))⁻¹ * K := by ring

end
end Submission.Obl.k4_profile_adapted_degree_reduction
