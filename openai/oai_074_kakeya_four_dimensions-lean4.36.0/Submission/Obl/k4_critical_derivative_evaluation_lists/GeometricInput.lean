import Submission.Obl.k4_critical_derivative_evaluation_lists.NativeInput
import Submission.Obl.k4_critical_derivative_evaluation_lists.PaletteBudget
import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupBandAdapter

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set
open scoped ENNReal Classical
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section
namespace Data

variable {α : Type} [MeasurableSpace α]

/-- The two geometric estimates, with their unchanged original group
reference weights and a pointwise conull set. -/
structure GroupGeometry (cfg : Data α) (k : ℕ) (s D C : ℝ) where
  good : Set (α × ℝ)
  measurable : MeasurableSet good
  full_current : cfg.ρ k goodᶜ = 0
  window : ∀ p ∈ good, p.2 ∈ Icc (0 : ℝ) 1
  bounded : ∀ p ∈ good, ∀ e, |cfg.b k p.1 e| ≤ 4 * cfg.K k ^ 2
  native : ∀ p ∈ good, |cfg.b k p.1 2| ≤ cfg.K k ∧ |cfg.b k p.1 5| ≤ 2 * cfg.K k
  defect : ∀ p ∈ good, |cfg.b k p.1 4 + cfg.b k p.1 0| ≤ cfg.N k ^ (-s)
  support : (ℤ × (Fin 2 → ℤ)) → Finset (ℤ × ℤ)
  support_card : ∀ g, ((support g).card : ℝ) ≤ C * (cfg.N k ^ (-s)) ^ (-1 - cfg.d)
  support_contains : ∀ p ∈ good,
    (⌊p.2 / cfg.N k ^ (-s)⌋,
      ⌊(cfg.b k p.1 2 + p.2 * cfg.b k p.1 5) / cfg.N k ^ (-s)⌋) ∈
      support (coarseGroup D (cfg.N k ^ (-(200 * s))) (cfg.b k p.1))
  group_mass : ∀ g,
    ((cfg.ρ k).restrict {p | coarseGroup D (cfg.N k ^ (-(200 * s))) (cfg.b k p.1) = g}).real univ ≤
      C * originalGroupWeight (cfg.π k) D (cfg.N k ^ (-(200 * s))) g
  local_band : ∀ g lo hi (b : Coeff) r,
    0 ≤ lo → lo ≤ hi → hi ≤ 1 → cfg.N k ^ (-s) ≤ r → r ≤ 1 →
    |b 1| ≤ 4 * cfg.K k → |b 2| ≤ r →
    (cfg.ρ k).real {p | p ∈ good ∧
      coarseGroup D (cfg.N k ^ (-(200 * s))) (cfg.b k p.1) = g ∧ p.2 ∈ Icc lo hi ∧
      |cfg.b k p.1 2 + p.2 * cfg.b k p.1 5 - quadratic b p.2| ≤ r} ≤
      C * (hi - lo + cfg.N k ^ (-4 * s)) *
        originalGroupWeight (cfg.π k) D (cfg.N k ^ (-(200 * s))) g * r ^ cfg.d

variable {cfg : Data α}

/-- Package the geometry in the scalar interface while keeping the original
trajectory prior and the entire original dense current law. -/
def Valid.native_scalar_input_of_geometry (h : cfg.Valid)
    {k : ℕ} {s D C Q : ℝ} (hs : 0 ≤ s) (geo : GroupGeometry cfg k s D C)
    (hD : 0 < D) (hD1 : D ≤ 1) (hDa : cfg.N k ^ (-s) ≤ cfg.K k ^ 2 * D)
    (hC : 0 ≤ C) (hQC : 26 * C ≤ Q) (hQcoeff : 3 * cfg.K k ≤ Q)
    (hQweight : 100 * (4 * cfg.K k ^ 2) ^ 2 ≤ Q)
    (hsmall : 13 * cfg.N k ^ (-s) ≤ 1) (hQh : Q * cfg.N k ^ (-4 * s) ≤ cfg.N k ^ (-s)) :
    NativeScalarInput cfg k s Q D := by
  letI : IsProbabilityMeasure (cfg.ν k) := (h.basic k).2.1
  letI : IsProbabilityMeasure (cfg.π k) := (h.basic k).2.2.1
  letI : IsFiniteMeasure (cfg.ρ k) := h.residual_finite k
  have hN : 0 < cfg.N k := by linarith [h.scale k]
  have hN1 : 1 ≤ cfg.N k := by linarith [h.scale k]
  have hK : 1 ≤ cfg.K k := h.subpower.1 k
  have hKp : 0 < cfg.K k := by linarith
  have hK0 : 0 ≤ cfg.K k := hKp.le
  have hQp : 0 < Q := by linarith
  have hKQ : cfg.K k ≤ Q := by linarith
  have hCQ : C ≤ Q := by linarith
  have hKobs : 1 ≤ 4 * cfg.K k ^ 2 := by nlinarith
  have hKobsK : cfg.K k ≤ 4 * cfg.K k ^ 2 := by nlinarith
  let a : ℝ := cfg.N k ^ (-s)
  let δ : ℝ := cfg.N k ^ (-(200 * s))
  let ht : ℝ := cfg.N k ^ (-4 * s)
  let coeff : α → Coeff := fun l => boundedScalarCoefficients (3 * cfg.K k) (cfg.b k l)
  let group : α → (ℤ × (Fin 2 → ℤ)) := fun l => coarseGroup D δ (cfg.b k l)
  let W := originalGroupWeight (cfg.π k) D δ
  let V : Set α := {l | |cfg.b k l 0| ≤ 4 * cfg.K k ^ 2 ∧
    |cfg.b k l 1| ≤ 4 * cfg.K k ^ 2 ∧ |cfg.b k l 3| ≤ 4 * cfg.K k ^ 2}
  have hδ : 0 < δ := Real.rpow_pos_of_pos hN _
  have hfinite := coarse_groups_finite (cfg.b k) V D δ (4 * cfg.K k ^ 2)
    hD hδ (by positivity) (fun l hl => hl)
  let G := hfinite.toFinset
  have hG (l : α) (hl : l ∈ V) : group l ∈ G :=
    hfinite.mem_toFinset.mpr ⟨l, hl, rfl⟩
  have hνG : ∀ᵐ l ∂cfg.ν k, group l ∈ G := by
    filter_upwards [(h.basic k).2.2.2.2.2.2.2.2.1] with l hl
    apply hG
    have h0 : |cfg.b k l 0| ≤ cfg.K k := by
      linarith [abs_nonneg (cfg.b k l 1), abs_nonneg (cfg.b k l 3), abs_nonneg (cfg.b k l 4)]
    have h1 : |cfg.b k l 1| ≤ cfg.K k := by
      linarith [abs_nonneg (cfg.b k l 0), abs_nonneg (cfg.b k l 3), abs_nonneg (cfg.b k l 4)]
    have h3 : |cfg.b k l 3| ≤ cfg.K k := by
      linarith [abs_nonneg (cfg.b k l 0), abs_nonneg (cfg.b k l 1), abs_nonneg (cfg.b k l 4)]
    exact ⟨h0.trans hKobsK, h1.trans hKobsK, h3.trans hKobsK⟩
  have hgood : ∀ᵐ p ∂cfg.ρ k, p ∈ geo.good := ae_iff.mpr geo.full_current
  have hρG : ∀ᵐ p ∂cfg.ρ k, group p.1 ∈ G := by
    filter_upwards [hgood] with p hp
    exact hG p.1 ⟨geo.bounded p hp 0, geo.bounded p hp 1, geo.bounded p hp 3⟩
  have hweights : ∑ g ∈ G, W g ≤ Q := by
    apply (original_group_reference_budget (cfg.π k) G (4 * cfg.K k ^ 2) D δ hKobs hD hD1 ?_).trans hQweight
    intro g hg
    obtain ⟨l, hl, rfl⟩ := hfinite.mem_toFinset.mp hg
    refine ⟨![cfg.b k l 0, cfg.b k l 1], ?_, ?_⟩
    · intro e
      fin_cases e
      · exact hl.1
      · exact hl.2.1
    · intro e
      fin_cases e <;> rfl
  have hcoefm : Measurable coeff := measurable_boundedScalarCoefficients _ (h.basic k).1
  have hclip (p : α × ℝ) (hp : p ∈ geo.good) : coeff p.1 = scalarCoefficients (cfg.b k p.1) := by
    exact boundedScalarCoefficients_eq
      (scalarCoefficients_norm_le _ _ (geo.native p hp).1 (geo.native p hp).2)
  have hunit : ∀ᵐ p ∂cfg.ρ k, p.2 ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hgood] with p hp
    exact geo.window p hp
  have hbands := grouped_bands_of_local_bands (cfg.ρ k) Prod.snd
    (fun p : α × ℝ => coeff p.1) (fun p : α × ℝ => group p.1)
    (hcoefm.comp measurable_fst) measurable_snd W a ht (cfg.K k) C Q cfg.d
    (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hN _)
    (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) hK hC
    (originalGroupWeight_nonneg _ _ _) h.dimension_nonneg h.dimension_lt_one.le
    hQC hsmall hQh hunit
    (fun p => boundedScalarCoefficients_norm_le _ (by positivity) _)
    (fun p => boundedScalarCoefficients_affine _ _) geo.group_mass (by
      intro g lo hi b r hlo horder hhi har hr hb1 hb2
      calc
        _ = (cfg.ρ k).real {p | p ∈ geo.good ∧ group p.1 = g ∧ p.2 ∈ Icc lo hi ∧
            |cfg.b k p.1 2 + p.2 * cfg.b k p.1 5 - quadratic b p.2| ≤ r} := by
          apply measureReal_congr
          filter_upwards [hgood] with p hp
          simp only [Set.mem_ofPred_eq, hclip p hp, quadratic_scalarCoefficients, hp, true_and]
        _ ≤ _ := geo.local_band g lo hi b r hlo horder hhi har hr hb1 hb2)
  have hdom : cfg.ρ k ≤ ENNReal.ofReal Q • ((cfg.ν k).prod volume) := by
    refine ((h.basic k).2.2.2.2.1.trans (h.basic k).2.2.2.1).trans (Measure.le_iff.mpr ?_)
    intro E hE
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKQ) (zero_le : (0 : ℝ≥0∞) ≤ _)
  have hmass : Q⁻¹ ≤ (cfg.ρ k).real univ := by
    have hh := ENNReal.toReal_mono (measure_ne_top (cfg.ρ k) univ) (h.basic k).2.2.2.2.2.2.1
    simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hK0), ← measureReal_def] at hh
    have hi : Q⁻¹ ≤ (cfg.K k)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hKp hKQ
    exact hi.trans hh
  let inp : GroupedScalarInput α (ℤ × (Fin 2 → ℤ)) (cfg.N k) Q s cfg.d := {
    prior := cfg.ν k
    current := cfg.ρ k
    prior_finite := inferInstance
    current_finite := inferInstance
    coefficients := coeff
    coefficients_measurable := hcoefm
    coefficients_bound := fun l => (boundedScalarCoefficients_norm_le _ (by positivity) _).trans hQcoeff
    group := group
    group_measurable := measurable_coarseGroup _ _ (h.basic k).1
    groups := G
    prior_groups := hνG
    current_groups := hρG
    weight := W
    weight_nonneg := originalGroupWeight_nonneg _ _ _
    weight_budget := hweights
    prior_mass := by simp
    current_mass := hmass
    dominated := hdom
    good := geo.good
    good_measurable := geo.measurable
    good_window := fun p hp => ⟨Set.mem_univ _, geo.window p hp⟩
    good_full := geo.full_current
    support := geo.support
    support_card := fun g => (geo.support_card g).trans
      (mul_le_mul_of_nonneg_right hCQ (Real.rpow_nonneg (Real.rpow_nonneg hN.le _) _))
    support_contains := by
      intro p hp
      simpa only [hclip p hp, quadratic_scalarCoefficients] using geo.support_contains p hp
    group_mass := fun g => (geo.group_mass g).trans
      (mul_le_mul_of_nonneg_right hCQ (originalGroupWeight_nonneg _ _ _ g))
    band := by
      intro g b r hr hex
      exact hbands.1 g b r hr (by obtain ⟨l, hl⟩ := hex; exact ⟨(l, 0), hl⟩)
    subbin_band := hbands.2 }
  exact ⟨inp, rfl, fun l => rfl, hclip, geo.bounded, geo.defect, hD, hDa⟩

end Data
end
end Submission.Obl.k4_critical_derivative_evaluation_lists
