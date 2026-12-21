/- Adapted from same-tree o118, session x0403, commit e7c10fed5411f37bc0c8883909b31c49461b039e,
   Submission/Obl/k4_extremal_profile_setup/AngularCoarsening.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Mathlib
import Submission.Lib.K4Homogenization

/-!
# Angular caps under coarsening of the pure observation

The measure estimate behind the paper's Lemma 2.9 (`a01:angular-coarsening`), for one
world and one fixed tolerance.  The fine pure observation `oL` is coarsened by a
measurable map `q`, and `a` is the angular label.  Away from the fine exceptional
incidences (joint angular ceiling `A` or pure floor `lo` violated), the fine joint law is
at most `A / lo` times the fine pure law times counting measure; this ceiling survives the
coarsening (`coarsened_joint_density_le` of `Submission.Lib.K4Homogenization`).  The
omitted part is charged twice (`observation_upper_except_omitted`), and the coarse pure
ceiling `hi` is charged once.
-/

namespace Submission.Obl.k4_finite_width_path_realization

open MeasureTheory Set
open scoped ENNReal

section GenericCoarsening

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace I]

/-- A finite measure pushed forward has a density whenever it is absolutely continuous. -/
theorem map_eq_withDensity_rnDeriv {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ρ : Measure Y) [SigmaFinite ρ]
    (o : Ω → Y) (hac : μ.map o ≪ ρ) :
    μ.map o = ρ.withDensity ((μ.map o).rnDeriv ρ) :=
  (Measure.withDensity_rnDeriv_eq _ _ hac).symm

/-- Angular coarsening for one world at one tolerance: the coarse joint density
exceeds `2 (A / lo) hi` only on twice the fine exceptional mass plus the coarse pure
exceptional mass. -/
theorem angular_coarsening_mass
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ρ : Measure X) [SigmaFinite ρ] (κ : Measure I) [SigmaFinite κ]
    (oL : Ω → X) (hoL : Measurable oL) (a : Ω → I) (ha : Measurable a)
    (q : X → X) (hq : Measurable q)
    (gf gc : X → ℝ≥0∞) (Jf Jc : X × I → ℝ≥0∞)
    (hgf : Measurable gf) (hgc : Measurable gc) (hJf : Measurable Jf) (hJc : Measurable Jc)
    (hlawL : μ.map oL = ρ.withDensity gf)
    (hjointL : μ.map (fun p => (oL p, a p)) = (ρ.prod κ).withDensity Jf)
    (hlawr : μ.map (fun p => q (oL p)) = ρ.withDensity gc)
    (hjointr : μ.map (fun p => (q (oL p), a p)) = (ρ.prod κ).withDensity Jc)
    (A lo hi : ℝ≥0∞) (hlo : lo ≠ 0) (hlo' : lo ≠ ∞) :
    μ {p | 2 * (A / lo) * hi < Jc (q (oL p), a p)} ≤
      2 * μ {p | A < Jf (oL p, a p) ∨ gf (oL p) < lo} + μ {p | hi < gc (q (oL p))} := by
  classical
  set c : ℝ≥0∞ := A / lo with hc
  have hjL : Measurable (fun p => (oL p, a p)) := hoL.prodMk ha
  have hjr : Measurable (fun p => (q (oL p), a p)) := (hq.comp hoL).prodMk ha
  -- the fine good observation states
  set Good : Set (X × I) := {z | Jf z ≤ A ∧ lo ≤ gf z.1} with hGood
  have hGoodm : MeasurableSet Good :=
    (measurableSet_le hJf measurable_const).inter
      (measurableSet_le measurable_const (hgf.comp measurable_fst))
  set Gd : Set Ω := (fun p => (oL p, a p)) ⁻¹' Good with hGd
  have hGdm : MeasurableSet Gd := hjL hGoodm
  have hBad : Gdᶜ = {p | A < Jf (oL p, a p) ∨ gf (oL p) < lo} := by
    ext p
    simp only [hGd, hGood, mem_compl_iff, mem_preimage, mem_ofPred_eq, not_and_or, not_le]
  -- the fine joint law of the good part
  set ξ : Measure (X × I) := (μ.restrict Gd).map (fun p => (oL p, a p)) with hξ
  have hξeq : ξ = (ρ.prod κ).withDensity (Good.indicator Jf) := by
    rw [hξ, hGd, ← Measure.restrict_map hjL hGoodm, hjointL,
      restrict_withDensity hGoodm, withDensity_indicator hGoodm]
  have hξle : ξ ≤ c • (μ.map oL).prod κ := by
    rw [hξeq, hlawL, prod_withDensity_left hgf, ← withDensity_smul c
      (f := fun z : X × I => gf z.1) (hgf.comp measurable_fst)]
    apply withDensity_mono
    refine Filter.Eventually.of_forall (fun z => ?_)
    by_cases hz : z ∈ Good
    · rw [indicator_of_mem hz]
      have h1 : Jf z ≤ A := hz.1
      have h2 : lo ≤ gf z.1 := hz.2
      calc Jf z ≤ A := h1
        _ = c * lo := by rw [hc, ENNReal.div_mul_cancel hlo hlo']
        _ ≤ c * gf z.1 := mul_le_mul_right h2 c
        _ = (c • fun z : X × I => gf z.1) z := rfl
    · rw [indicator_of_notMem hz]
      exact zero_le
  -- the coarse joint laws of the good and bad parts
  set lawG : Measure (X × I) := (μ.restrict Gd).map (fun p => (q (oL p), a p)) with hlawG
  set lawB : Measure (X × I) := (μ.restrict Gdᶜ).map (fun p => (q (oL p), a p)) with hlawB
  have hfull : μ.map (fun p => (q (oL p), a p)) = lawG + lawB := by
    rw [hlawG, hlawB, ← Measure.map_add _ _ hjr, Measure.restrict_add_restrict_compl hGdm]
  have hlawGac : lawG ≪ ρ.prod κ := by
    have hle : lawG ≤ μ.map (fun p => (q (oL p), a p)) := by
      rw [hfull]; exact Measure.le_add_right le_rfl
    exact (Measure.absolutelyContinuous_of_le hle).trans
      (by rw [hjointr]; exact withDensity_absolutelyContinuous _ _)
  have hlawBac : lawB ≪ ρ.prod κ := by
    have hle : lawB ≤ μ.map (fun p => (q (oL p), a p)) := by
      rw [hfull]; exact Measure.le_add_left le_rfl
    exact (Measure.absolutelyContinuous_of_le hle).trans
      (by rw [hjointr]; exact withDensity_absolutelyContinuous _ _)
  have : IsFiniteMeasure lawG := by rw [hlawG]; infer_instance
  have : IsFiniteMeasure lawB := by rw [hlawB]; infer_instance
  set Gg := lawG.rnDeriv (ρ.prod κ) with hGg
  set Gb := lawB.rnDeriv (ρ.prod κ) with hGb
  have hGgm : Measurable Gg := Measure.measurable_rnDeriv _ _
  have hGbm : Measurable Gb := Measure.measurable_rnDeriv _ _
  have hlawGd : lawG = (ρ.prod κ).withDensity Gg :=
    (Measure.withDensity_rnDeriv_eq _ _ hlawGac).symm
  have hlawBd : lawB = (ρ.prod κ).withDensity Gb :=
    (Measure.withDensity_rnDeriv_eq _ _ hlawBac).symm
  -- the good coarse density is below `c` times the coarse pure density
  have hgood : Gg ≤ᵐ[ρ.prod κ] fun z => c * gc z.1 := by
    have hpure : (μ.map oL).map q = ρ.withDensity gc := by
      rw [Measure.map_map hq hoL]; exact hlawr
    have hjoint : ξ.map (Prod.map q id) = (ρ.prod κ).withDensity Gg := by
      rw [← hlawGd, hξ, hlawG, Measure.map_map (hq.prodMap measurable_id) hjL]
      rfl
    exact Submission.Lib.K4Homogenization.coarsened_joint_density_le (μ.map oL) κ ξ c hξle
      q hq ρ gc hgc hpure Gg hGgm hjoint
  have hsum : μ.map (fun p => (q (oL p), a p)) = (ρ.prod κ).withDensity (Gg + Gb) := by
    rw [hfull, hlawGd, hlawBd, withDensity_add_left hGgm]
  have homit := Submission.Lib.K4Homogenization.observation_upper_except_omitted μ
    (ρ.prod κ) (fun p => (q (oL p), a p)) hjr (fun z => gc z.1) Gg Gb c
    (hgc.comp measurable_fst) hGgm hGbm hgood hsum
  have hbadmass : (∫⁻ z, Gb z ∂(ρ.prod κ)) = μ Gdᶜ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hlawBd, hlawB,
      Measure.map_apply hjr MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hae : ∀ᵐ p ∂μ, Jc (q (oL p), a p) = (Gg + Gb) (q (oL p), a p) :=
    Submission.Lib.K4Homogenization.observation_density_versions_aeEq μ (ρ.prod κ)
      (fun p => (q (oL p), a p)) hjr hJc (hGgm.add hGbm) hjointr hsum
  have hsub : {p | 2 * c * hi < Jc (q (oL p), a p)} ≤ᵐ[μ]
      ({p | 2 * c * gc (q (oL p)) < Gg (q (oL p), a p) + Gb (q (oL p), a p)} ∪
        {p | hi < gc (q (oL p))} : Set Ω) := by
    filter_upwards [hae] with p hp
    intro hlt
    by_cases hh : hi < gc (q (oL p))
    · exact Or.inr hh
    · left
      have hle : gc (q (oL p)) ≤ hi := le_of_not_gt hh
      have : 2 * c * gc (q (oL p)) ≤ 2 * c * hi := mul_le_mul_right hle _
      calc 2 * c * gc (q (oL p)) ≤ 2 * c * hi := this
        _ < Jc (q (oL p), a p) := hlt
        _ = Gg (q (oL p), a p) + Gb (q (oL p), a p) := hp
  calc μ {p | 2 * (A / lo) * hi < Jc (q (oL p), a p)}
      ≤ μ ({p | 2 * c * gc (q (oL p)) < Gg (q (oL p), a p) + Gb (q (oL p), a p)} ∪
          {p | hi < gc (q (oL p))}) := measure_mono_ae hsub
    _ ≤ μ {p | 2 * c * gc (q (oL p)) < Gg (q (oL p), a p) + Gb (q (oL p), a p)} +
          μ {p | hi < gc (q (oL p))} := measure_union_le _ _
    _ ≤ 2 * μ Gdᶜ + μ {p | hi < gc (q (oL p))} := by
          gcongr
          rw [← hbadmass]
          exact homit
    _ = _ := by rw [hBad]

end GenericCoarsening

end Submission.Obl.k4_finite_width_path_realization
