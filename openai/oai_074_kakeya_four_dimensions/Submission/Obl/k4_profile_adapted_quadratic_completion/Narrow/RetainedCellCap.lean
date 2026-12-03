import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CellCapPlanks
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.RetainedLinePlanks

/-! Coarse cell caps for the actual retained trajectory prior supply T1's thick-plank cap. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- Only retained trajectories need the duration and velocity bounds. All cell masses
and returned plank masses refer to the same restriction of the original prior. -/
theorem retained_thick_plank_cap_of_cell_caps {D : ℕ} (hD : 0 < D) {Dp : ℕ}
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (S : Set α) (hS : MeasurableSet S)
    (b u : α → Plane) (hb : Measurable b) (hu : Measurable u)
    (hbu : ∀ x ∈ S, ‖u x‖ ≤ 1)
    (E : Set (α × ℝ)) (hE : MeasurableSet E) (hunit : E ⊆ S ×ˢ Icc (0 : ℝ) 1)
    {θ : ℝ} (hθ : 0 < θ) (hdur : ∀ x ∈ S, ENNReal.ofReal θ ≤ incidenceDuration E x)
    {φc : ℝ} (hφc : 0 ≤ φc)
    (hcap : ∀ k, ((μ.restrict S).prod volume).real (E ∩ actualBaseCell D b u ⁻¹' {k}) ≤
      φc / (D : ℝ) ^ 3) :
    ∀ p : PhysicalPlank Dp, 1 / (D : ℝ) ≤ p.narrow →
      (μ.restrict S).real (p.fitSet b u) ≤ (512 * φc / θ) * p.narrow * p.wide := by
  let ν : Measure S := μ.comap Subtype.val
  let bs : S → Plane := fun x => b x.val
  let us : S → Plane := fun x => u x.val
  let ι : S × ℝ → α × ℝ := Prod.map Subtype.val id
  let Es := ι ⁻¹' E
  have hι : Measurable ι := measurable_subtype_coe.prodMap measurable_id
  have hmap : (ν.prod volume).map ι = (μ.restrict S).prod volume := by
    have hh := Measure.map_prod_map (f := (Subtype.val : S → α)) (g := (id : ℝ → ℝ))
      ν (volume : Measure ℝ) measurable_subtype_coe measurable_id
    rw [Measure.map_id, map_comap_subtype_coe hS] at hh
    exact hh.symm
  have hprod (A : Set (α × ℝ)) (hA : MeasurableSet A) :
      (ν.prod volume) (ι ⁻¹' A) = ((μ.restrict S).prod volume) A := by
    rw [← Measure.map_apply hι hA, hmap]
  have hreal (A : Set α) : ν.real (Subtype.val ⁻¹' A) = (μ.restrict S).real A := by
    apply congrArg ENNReal.toReal
    rw [(MeasurableEmbedding.subtype_coe hS).comap_preimage, Subtype.range_coe,
      Measure.restrict_apply' hS]
  have hbs : Measurable bs := hb.comp measurable_subtype_coe
  have hus : Measurable us := hu.comp measurable_subtype_coe
  have hEs : MeasurableSet Es := hE.preimage hι
  have hEsunit : Es ⊆ univ ×ˢ Icc (0 : ℝ) 1 := fun z hz => ⟨mem_univ _, (hunit hz).2⟩
  have hEsdur (x : S) : ENNReal.ofReal θ ≤ incidenceDuration Es x := hdur x.val x.property
  have hEscap (k) : (ν.prod volume).real (Es ∩ actualBaseCell D bs us ⁻¹' {k}) ≤
      φc / (D : ℝ) ^ 3 := by
    have hcell := hE.inter ((measurable_actualBaseCell D b u hb hu) (measurableSet_singleton k))
    change ((ν.prod volume) (ι ⁻¹' (E ∩ actualBaseCell D b u ⁻¹' {k}))).toReal ≤ _
    rw [hprod _ hcell]
    exact hcap k
  have hthick := thick_plank_cap_of_cell_caps hD (Dp := Dp) ν bs us hbs hus (fun x => hbu x.val x.property)
    Es hEs hEsunit hθ hEsdur hφc hEscap
  intro p hp
  have hfit : ν.real (p.fitSet bs us) = (μ.restrict S).real (p.fitSet b u) := hreal (p.fitSet b u)
  simpa only [hfit] using hthick p hp

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
