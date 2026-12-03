import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FlatOriginalSource
import Submission.Obl.k4_initial_horizon_bound.Duration

/-!
# A genuine shading and long retained trajectories from an arbitrary source cut

The source may be a dominated measure. A density threshold produces a measurable
indicator shading with a subpower loss; pruning its short fibers costs the original
trajectory prior's mass, rather than the number of intercept labels.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Obl.k4_initial_horizon_bound
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

noncomputable section

/-- Preserve any measurable pointwise source properties while manufacturing an actual
shading and a duration floor on the unchanged retained trajectory prior. -/
theorem exists_shading_with_duration {X : Type*} [MeasurableSpace X]
    (prior : Measure X) [IsFiniteMeasure prior] (hprior : prior univ ≤ 1)
    (μ : Measure (X × ℝ)) [IsFiniteMeasure μ] (hdom : μ ≤ prior.prod volume)
    (U : Set (X × ℝ)) (hU : MeasurableSet U) (hunit : U ⊆ univ ×ˢ Icc (0 : ℝ) 1)
    (hsupp : ∀ᵐ z ∂μ, z ∈ U) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hmass : ENNReal.ofReal β ≤ μ univ) :
    ∃ S : Set X, MeasurableSet S ∧ ∃ E : Set (X × ℝ), MeasurableSet E ∧
      E ⊆ U ∧ E ⊆ S ×ˢ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal (β / 2) • (prior.prod volume).restrict E ≤ μ ∧
      ENNReal.ofReal (β ^ 2 / 8) ≤
        (ENNReal.ofReal (β / 2) • (prior.prod volume).restrict E) univ ∧
      (∀ x ∈ S, ENNReal.ofReal (β / 4) ≤ incidenceDuration E x) ∧
      ENNReal.ofReal (β ^ 2 / 8) ≤ (prior.restrict S) univ := by
  have hbudget : (prior.prod volume) U ≤ (1 : ENNReal) := by
    calc _ ≤ (prior.prod volume) (univ ×ˢ Icc (0 : ℝ) 1) := measure_mono hunit
         _ = prior univ := by simp [Measure.prod_prod, Real.volume_Icc]
         _ ≤ 1 := hprior
  obtain ⟨E₀, hE₀U, hE₀, hflat, hflatmass⟩ := exists_flat_original_subsource_of_budget
    prior μ hdom U hU hsupp 1 (by simp) hbudget hβ.le (by simpa only [mul_one] using hmass)
  let θ := ENNReal.ofReal (β / 2)
  let a := ENNReal.ofReal (β / 4)
  let mass := ENNReal.ofReal (β ^ 2 / 8)
  let S : Set X := {x | a ≤ incidenceDuration E₀ x}
  let E := E₀ ∩ (S ×ˢ univ)
  have hS : MeasurableSet S := measurableSet_le measurable_const (measurable_incidenceDuration hE₀)
  have hE : MeasurableSet E := hE₀.inter (hS.prod MeasurableSet.univ)
  have hEunit : E ⊆ S ×ˢ Icc (0 : ℝ) 1 := by
    intro z hz
    exact ⟨hz.2.1, (hunit (hE₀U hz.1)).2⟩
  have hθa : θ * a = mass := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ β / 2)]
    congr 1
    ring
  have hdouble : ENNReal.ofReal (β ^ 2 / 4) = mass + mass := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ β ^ 2 / 8) (by positivity)]
    congr 1
    ring
  have hshort : (θ • (prior.prod volume).restrict E₀) (Sᶜ ×ˢ univ) ≤ mass := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hS.compl.prod MeasurableSet.univ)]
    have hlow : (prior.prod volume) (E₀ ∩ (Sᶜ ×ˢ univ)) ≤ a * prior univ := by
      rw [← duration_withDensity_apply prior hE₀ hS.compl]
      have hset : Sᶜ = {x | incidenceDuration E₀ x < a} := by
        ext x
        change (¬ a ≤ incidenceDuration E₀ x) ↔ incidenceDuration E₀ x < a
        exact not_le
      rw [hset]
      exact short_duration_mass_le prior hE₀ a
    rw [inter_comm]
    calc θ * (prior.prod volume) (E₀ ∩ (Sᶜ ×ˢ univ)) ≤ θ * (a * prior univ) :=
           mul_le_mul' le_rfl hlow
         _ ≤ θ * (a * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hprior)
         _ = mass := by rw [mul_one, hθa]
  have hretained : mass ≤ (θ • (prior.prod volume).restrict E) univ := by
    apply ENNReal.le_of_add_le_add_right (b := mass) ENNReal.ofReal_ne_top
    calc mass + mass ≤ (θ • (prior.prod volume).restrict E₀) univ := by
           rw [← hdouble]
           simpa only [mul_one] using hflatmass
         _ ≤ (θ • (prior.prod volume).restrict E) univ + mass := by
           have hh := measure_le_inter_add_sdiff (θ • (prior.prod volume).restrict E₀) univ
             (S ×ˢ univ)
           simp only [univ_inter] at hh
           have heq : (univ : Set (X × ℝ)) \ (S ×ˢ univ) = Sᶜ ×ˢ univ := by ext z; simp
           rw [heq] at hh
           have hgood : (θ • (prior.prod volume).restrict E₀) (S ×ˢ univ) =
               (θ • (prior.prod volume).restrict E) univ := by
             rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
               Measure.restrict_apply (hS.prod MeasurableSet.univ), Measure.restrict_apply_univ]
             congr 1
             congr 1
             exact inter_comm _ _
           rw [hgood] at hh
           exact hh.trans (add_le_add le_rfl hshort)
  have hlong (x : X) (hx : x ∈ S) : a ≤ incidenceDuration E x := by
    have heq : Prod.mk x ⁻¹' E = Prod.mk x ⁻¹' E₀ := by
      ext t
      simp only [E, mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true]
      exact and_iff_left hx
    change a ≤ volume _
    rw [heq]
    exact hx
  have hθ1 : θ ≤ 1 := ENNReal.ofReal_le_one.mpr (by linarith)
  refine ⟨S, hS, E, hE, fun z hz => hE₀U hz.1, hEunit, ?_, hretained, hlong, ?_⟩
  · exact (smul_le_smul_left _ (Measure.restrict_mono inter_subset_left le_rfl)).trans hflat
  · calc mass ≤ (θ • (prior.prod volume).restrict E) univ := hretained
         _ ≤ (prior.prod volume) E := by
           rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
           simpa only [one_mul] using mul_le_mul' hθ1 (le_refl ((prior.prod volume) E))
         _ ≤ (prior.prod volume) (S ×ˢ Icc (0 : ℝ) 1) := measure_mono hEunit
         _ = (prior.restrict S) univ := by simp [Measure.prod_prod, Real.volume_Icc]

/-- The literal atlas supplies the subprobability trajectory reference and exact clock
domination. All measurable geometric properties of the final source can be made pointwise
on the genuine shading, after every preceding source cut. -/
theorem exists_actual_clocked_shading_with_duration
    {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν Ev B f κ₁ m s δ₀ Mp Dp σp)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df q : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid Nk L ω ν Ev B m s Ξ Mf Df q α e H)
    (hν : ∀ w, IsProbabilityMeasure (ν w)) (hω : ∀ w, 0 ≤ ω w)
    (hω1 : ∑ w, ω w = 1) (hH : ∀ w, MeasurableSet (H w))
    (ρ : Measure (Fin a.n × Incidence)) (hρ : ρ ≤ a.originalSourceLaw ω ν H)
    (Good : Set (Fin a.n × Incidence)) (hGood : MeasurableSet Good)
    (hsource : ∀ᵐ z ∂ρ, z ∈ Good) {β : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hmass : ENNReal.ofReal β ≤ ρ univ) :
    let prior := a.trajectoryReference ω ν
    ∃ S : Set (Fin a.n × Trajectory), MeasurableSet S ∧
      ∃ E : Set ((Fin a.n × Trajectory) × ℝ), MeasurableSet E ∧
      E ⊆ a.clockEncoding.symm ⁻¹' Good ∧ E ⊆ S ×ˢ Icc (0 : ℝ) 1 ∧
      ENNReal.ofReal (β / 2) • (prior.prod volume).restrict E ≤ ρ.map a.clockEncoding ∧
      ENNReal.ofReal (β ^ 2 / 8) ≤
        (ENNReal.ofReal (β / 2) • (prior.prod volume).restrict E) univ ∧
      (∀ x ∈ S, ENNReal.ofReal (β / 4) ≤ incidenceDuration E x) ∧
      ENNReal.ofReal (β ^ 2 / 8) ≤ (prior.restrict S) univ := by
  dsimp only
  let prior := a.trajectoryReference ω ν
  let μ := ρ.map a.clockEncoding
  let Unit : Set ((Fin a.n × Trajectory) × ℝ) := univ ×ˢ Icc (0 : ℝ) 1
  have hprior : prior univ ≤ 1 := ha.trajectoryReference_mass hp hν hω hω1
  have : IsFiniteMeasure prior := ⟨hprior.trans_lt (by simp)⟩
  have hmapdom : μ ≤ (a.originalSourceLaw ω ν H).map a.clockEncoding :=
    Measure.map_mono hρ a.clockEncoding.measurable
  have hdom : μ ≤ prior.prod volume := hmapdom.trans (ha.clock_source_domination hν hH)
  have hunit : ∀ᵐ z ∂μ, z ∈ Unit := by
    filter_upwards [ae_mono hmapdom (ha.clock_source_supported hH)] with z hz
    exact ⟨mem_univ _, hz⟩
  have hμmass : μ univ ≤ 1 := by
    calc μ univ = μ Unit := by
           apply measure_congr
           filter_upwards [hunit] with z hz
           exact propext (iff_true_intro hz).symm
         _ ≤ (prior.prod volume) Unit := hdom _
         _ = prior univ := by simp [Unit, Measure.prod_prod, Real.volume_Icc]
         _ ≤ 1 := hprior
  have : IsFiniteMeasure μ := ⟨hμmass.trans_lt (by simp)⟩
  have hgood : ∀ᵐ z ∂μ, z ∈ a.clockEncoding.symm ⁻¹' Good := by
    apply (ae_map_iff a.clockEncoding.measurable.aemeasurable
      (hGood.preimage a.clockEncoding.symm.measurable)).mpr
    filter_upwards [hsource] with z hz
    change a.clockEncoding.symm (a.clockEncoding z) ∈ Good
    simpa only [MeasurableEquiv.symm_apply_apply] using hz
  let U := a.clockEncoding.symm ⁻¹' Good ∩ Unit
  have hU : MeasurableSet U := (hGood.preimage a.clockEncoding.symm.measurable).inter
    (MeasurableSet.univ.prod measurableSet_Icc)
  have hsupp : ∀ᵐ z ∂μ, z ∈ U := by
    filter_upwards [hgood, hunit] with z hz ht
    exact ⟨hz, ht⟩
  have hmassμ : ENNReal.ofReal β ≤ μ univ := by
    simpa only [μ, Measure.map_apply a.clockEncoding.measurable MeasurableSet.univ, preimage_univ]
      using hmass
  obtain ⟨S, hS, E, hE, hEU, hES, hdomE, hmassE, hlong, hmassS⟩ :=
    exists_shading_with_duration prior hprior μ hdom U hU (fun _ hx => hx.2)
      hsupp hβ hβ1 hmassμ
  exact ⟨S, hS, E, hE, fun z hz => (hEU hz).1, hES, hdomE, hmassE, hlong, hmassS⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
