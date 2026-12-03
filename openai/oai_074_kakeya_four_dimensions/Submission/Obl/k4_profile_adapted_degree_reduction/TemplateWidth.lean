import Submission.Obl.k4_profile_adapted_degree_reduction.StripWidth
import Submission.Obl.k4_profile_adapted_degree_reduction.TemplateTerminalLists
import Submission.Lib.K4PotentialStripAtlas.GaugeTemplateParents
import Submission.Lib.K4PotentialStripAtlas.TemplateDataBounds

/-!
# Two-gauge plane templates of a potential atlas give the frozen width exit

The narrow (planar) branch of degree reduction produces two-gauge plane-template
parents `GaugeTemplateParents.parent (d.stripParent …) P q slope ε K codes` of the
potential-atlas charts (x1055: `NarrowSourceCover`, `TemplateTerminalLists`). This file
refines them with the accepted strip engine through `wi_of_strip_parents`:

* `gauge_parent_abs_det`: a gauge parent has the same `|det|` frame as its chart;
* `AtlasData.Valid.wi_of_gauge_templates`: covered template mass `≥ N^-τ`, together with
  the explicit template list bound `Λl` and the numerical budgets, gives `wi`.
-/

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open MeasureTheory Set
open Submission.Lib.K4PotentialStripAtlas Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4VelocityStrips Submission.Lib.K4XInterface
open Submission.Lib.K4PotentialPlaneMenus Submission.Lib.K4ChartLifting

noncomputable section

/-- The coordinate swap of a gauge does not change the frame determinant's size. -/
theorem gauge_parent_abs_det {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (a : α × Fin (2 * codes.card)) :
    |Matrix.det (GaugeTemplateParents.parent p P q slope ε K codes a).frame| =
      |Matrix.det (p a.1).frame| := by
  unfold GaugeTemplateParents.parent GaugeTemplateParents.gauge
  split_ifs
  · rfl
  · change |Matrix.det ((p a.1).frame * CoordinateGauges.swapMatrix)| = _
    rw [Matrix.det_mul, CoordinateGauges.swapMatrix_det, abs_mul]
    norm_num

/-- A gauge parent keeps its chart's original time block. -/
theorem gauge_parent_timeIndex {α : Type} {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ))
    (a : α × Fin (2 * codes.card)) :
    (GaugeTemplateParents.parent p P q slope ε K codes a).timeIndex = (p a.1).timeIndex := by
  unfold GaugeTemplateParents.parent GaugeTemplateParents.gauge
  split_ifs <;> rfl

/-- Every two-gauge template parent's incidence is listed by its terminal list. -/
theorem template_known {α : Type} [Fintype α] {W T m : ℕ} (p : α → StripParent W T)
    (P : α → Fin 2 → MvPolynomial (Fin 3) ℝ) (q : ℕ) (slope : Fin m → ℝ)
    (ε : α → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)) (B : Fin W → ℝ) (aL : ℝ)
    (a : α × Fin (2 * codes.card)) (x : Ev)
    (hx : x ∈ (GaugeTemplateParents.parent p P q slope ε K codes a).incidences) :
    a ∈ templateTerminalList p P q slope ε K codes B aL
      (GaugeTemplateParents.parent p P q slope ε K codes a).world
      (gobs (B (GaugeTemplateParents.parent p P q slope ε K codes a).world) aL x) := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, x, hx, rfl⟩

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- The planar exit from two-gauge plane templates of the potential atlas.
The refinement is the accepted `GaugeTemplateParents.refinement K (2 N^α) codes bins`;
its only velocity input is the whole-chart normalized velocity bound `2 N^α`. -/
theorem AtlasData.Valid.wi_of_gauge_templates
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2 ^ T d.i) (hq1 : 1 ≤ q)
    {m' : ℕ} (P : Fin d.C₂ → Fin 2 → MvPolynomial (Fin 3) ℝ)
    (hP : ∀ b i, (P b i).totalDegree ≤ q) (slope : Fin m' → ℝ)
    (ε : Fin d.C₂ → Fin 2 → ℝ) (K : ℝ) (codes : Finset (ℤ × ℤ)) (bins : ℕ)
    {M' Mi Di : ℕ} {τ H₁ H₂ Λl Hoff : ℝ}
    (hN : 1 ≤ Nk) (hL : 0 ≤ L) (hB : ∀ w, 0 ≤ B w) (hK : 0 < K)
    (hα1 : 1 ≤ Nk ^ α) (hατ : Nk ^ α ≤ Nk ^ τ) (h4 : 4 ≤ Nk ^ τ)
    (hbudget : Nk ^ Mf + (2 * codes.card : ℝ) *
      (Nk ^ Mf + (m' : ℝ) * (2 * ((q : ℝ) + 1) ^ 2 + 2)) ≤ Nk ^ M')
    (hMf' : Mf ≤ M')
    (hlist : ∀ w o, ((templateTerminalList (d.stripParent T γ j R hj) P q slope ε K codes B
      (gδ Nk L) w o).card : ℝ) ≤ Λl)
    (hvel : ∀ b i l, l ∈ (d.stripParent T γ j R hj b).trajectories →
      |((PlaneTemplateRefinement.nativeFrame
        (GaugeTemplateParents.gauge (d.stripParent T γ j R hj b) i)).normTraj l).2 3| ≤
        2 * Nk ^ α)
    (hbins : Nk ^ α ≤ (bins : ℝ) * K⁻¹)
    (hoffcode : ∀ c ∈ codes, |CoarsePlaneAssignments.offset K c| ≤ Hoff)
    (hH₁ : 1 ≤ H₁) (hH₂ : 1 ≤ H₂) (hclock : (2 : ℝ) ^ T d.i ≤ H₁) (hfH : Nk ^ M' ≤ H₁)
    (hoffset : (bins : ℝ) * K⁻¹ + 2 * Hoff ≤ H₂)
    (hcenter : 4 * H₁ ^ 2 * H₂ ≤ Nk ^ Mi)
    (hentries : Nk ^ M' * (2 * (Nk ^ α + (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹ +
      (Nk ^ α)⁻¹ + ((1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹)⁻¹)) ≤ Nk ^ Mi)
    (hsize : Nk ^ α * (2 * (Nk ^ α + (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹)) ≤ Nk ^ τ)
    (hformat : 2 * Nk ^ M' + 2 * (1 : ℝ) + 2 ≤ Nk ^ Mi)
    (hM : M' ≤ Mi) (hDi : max (max Df q) 1 ≤ Di)
    (hcard : ((d.C₂ : ℝ) * (2 * (codes.card : ℝ))) * ((1 : ℝ) * (2 * (bins : ℝ) + 1)) ≤
      Nk ^ Mi)
    (hmult : Λl * ((1 : ℝ) * (2 * (⌈1 + 2 * Nk ^ α⌉₊ : ℝ) + 1)) ≤ Nk ^ τ)
    (hgainDet : Nk ^ α * (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹ ≤ Nk ^ (-(gain * L)))
    (hdepth : r d.i + 2 * gain * L ≤ L)
    (hmass : ENNReal.ofReal (Nk ^ (-τ)) ≤ ∑ b, ENNReal.ofReal (ω (γ (d.Χ b))) *
      ((ν (γ (d.Χ b))).prod volume) (d.F₂ b ∩ Prod.fst ⁻¹'
        (⋃ i, GaugeTemplateParents.templateSet (d.stripParent T γ j R hj) P q slope ε K codes
          b i))) :
    wi Nk L W ω ν E B m r T nw gain Mi Di τ := by
  classical
  set p := d.stripParent T γ j R hj with hp
  set pt := GaugeTemplateParents.parent p P q slope ε K codes with hpt
  set sr := GaugeTemplateParents.refinement (α := Fin d.C₂) K (2 * Nk ^ α) codes bins
    with hsr
  have hNpos : 0 < Nk := lt_of_lt_of_le zero_lt_one hN
  have hα0 : 0 < Nk ^ α := lt_of_lt_of_le zero_lt_one hα1
  have hold0 : ∀ b, (p b).Valid Nk Mf Df (Nk ^ α) (r d.i) B E := hd.stripParent_valid hj
  have hold : ∀ a, (pt a).Valid Nk M' (max Df q) (Nk ^ α) (r d.i) B E :=
    fun a => GaugeTemplateParents.parent_valid p hold0 P q hq1 hP slope ε K codes hN hMf'
      hα0 hB hbudget a
  have hdisj0 : ∀ b b', b ≠ b' → (p b).world = (p b').world →
      (p b).timeIndex = (p b').timeIndex → Disjoint (p b).trajectories (p b').trajectories := by
    intro b b' hbb hw' ht'
    obtain ⟨-, -, -, -, -, -, hdisj, -⟩ := hd
    apply hdisj b b' hbb hw'
    exact congrArg (fun z : Fin (2 ^ T d.i) => (z : ℕ)) ht'
  have hβ : 0 ≤ d.β := hd.2.2.2.1.le
  have hdetOld : ∀ a, |Matrix.det (pt a).frame| * (4 : ℝ) ^ T d.i ≤
      Nk ^ (-(nw d.i + d.β * L)) := by
    intro a
    rw [hpt, gauge_parent_abs_det]
    obtain ⟨-, -, -, -, -, -, -, -, hcharts, -, -⟩ := hd
    exact (hcharts a.1).2.2.2.2.2.1
  have hcovered : ∀ a, sr.coveredIncidences pt a = (pt a).incidences :=
    fun a => GaugeTemplateParents.coveredIncidences_eq p P q slope ε K (2 * Nk ^ α) codes bins
      hK (by positivity) hvel a
  refine wi_of_strip_parents (X := Nk ^ (-(nw d.i + d.β * L))) (Λl := Λl)
    d.i hd.1 hdepth pt hold ?_ (templateTerminalList p P q slope ε K codes B (gδ Nk L))
    (fun a x hx => template_known p P q slope ε K codes B (gδ Nk L) a x hx) hlist hdetOld sr
    hN hB hα1 hατ h4 (inv_pos.mpr hK) ?_ ?_ ?_ hbins hH₁ hH₂ hclock hfH ?_ hcenter
    hentries hsize (by simpa [hsr, GaugeTemplateParents.refinement] using hformat) hM hDi ?_
    (by simpa [hsr, GaugeTemplateParents.refinement] using hmult) ?_ ?_
  · intro a a' hne hw ht
    have hw' : (p a.1).world = (p a'.1).world := by
      simpa only [hpt, GaugeTemplateParents.parent_world] using hw
    have ht' : (p a.1).timeIndex = (p a'.1).timeIndex := by
      simpa only [hpt, gauge_parent_timeIndex] using ht
    exact GaugeTemplateParents.parent_disjoint p P q slope ε K codes hdisj0 hne hw' ht'
  · intro a i
    exact CoarsePlaneAssignments.norm_tangent _ _
  · intro a i
    exact CoarsePlaneAssignments.norm_normal _ _
  · intro a i
    exact CoarsePlaneAssignments.inner_tangent_normal _ _
  · intro a i
    have hc : PlaneTemplateRefinement.decode codes (GaugeTemplateParents.split codes a.2).2 ∈
        codes := (codes.equivFin.symm _).property
    have hoff := hoffcode _ hc
    change (bins : ℝ) * K⁻¹ + 2 * |CoarsePlaneAssignments.offset K
      (PlaneTemplateRefinement.decode codes (GaugeTemplateParents.split codes a.2).2)| ≤ H₂
    linarith
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simpa [hsr, GaugeTemplateParents.refinement] using hcard
  · have hNpos' : 0 < Nk := hNpos
    calc Nk ^ (-(nw d.i + d.β * L)) *
          (Nk ^ α * (1 + (sr.normalBudget : ℝ)) * sr.radius)
        = Nk ^ (-(nw d.i + d.β * L)) *
          (Nk ^ α * (1 + (⌈1 + 2 * Nk ^ α⌉₊ : ℝ)) * K⁻¹) := rfl
      _ ≤ Nk ^ (-(nw d.i + d.β * L)) * Nk ^ (-(gain * L)) :=
          mul_le_mul_of_nonneg_left hgainDet (by positivity)
      _ = Nk ^ (-(nw d.i + gain * L) + -(d.β * L)) := by
          rw [← Real.rpow_add hNpos]
          ring_nf
      _ ≤ Nk ^ (-(nw d.i + gain * L)) := by
          apply Real.rpow_le_rpow_of_exponent_le hN
          nlinarith [mul_nonneg hβ hL]
  · calc ENNReal.ofReal (Nk ^ (-τ)) ≤ _ := hmass
      _ = ∑ a : Fin d.C₂ × Fin (2 * codes.card),
            ENNReal.ofReal (ω (pt a).world) * ((ν (pt a).world).prod volume) (pt a).incidences := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro b _
          have hsum := GaugeTemplateParents.sum_parent_measure p P q hP slope ε K codes
            (fun b => (hold0 b).2.2.2.2.2.2.1) (fun b => (hold0 b).2.2.2.2.2.2.2.1)
            ((ν (γ (d.Χ b))).prod volume) b
          simp only [hpt, GaugeTemplateParents.parent_world]
          rw [← Finset.mul_sum]
          congr 1
          exact hsum.symm
      _ = ∑ a, ENNReal.ofReal (ω (pt a).world) *
            ((ν (pt a).world).prod volume) (sr.coveredIncidences pt a) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hcovered a]

end
end Submission.Obl.k4_profile_adapted_degree_reduction
