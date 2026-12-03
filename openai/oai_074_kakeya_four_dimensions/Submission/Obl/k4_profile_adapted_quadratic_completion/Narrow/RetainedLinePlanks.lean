import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.OldCellPlanks
import Submission.Lib.K4FinitePlankAtlases.AssignmentLift

/-!
# T1 on a retained part of the original trajectory prior

The duration and bounded-coordinate conditions need hold only on the retained lines.
Restriction to that measurable set is implemented internally by the subtype measure.
The conclusion returns actual geometric priority assignments in the original domain.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Obl.k4_initial_horizon_bound

noncomputable section

/-- The old whole-cell certificates remain valid after restricting the current trajectory
prior. Every returned priority plank is expressed on the original line domain. -/
theorem thin_plank_cover_of_retained_old_cells (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ), 1 ≤ D →
    ∀ (α : Type*) [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
      (S : Set α), MeasurableSet S →
    ∀ (b u : α → Plane), Measurable b → Measurable u →
      (∀ x ∈ S, ‖b x‖ ≤ 1 ∧ ‖u x‖ ≤ 1) →
    ∀ E : Set (α × ℝ), MeasurableSet E → E ⊆ S ×ˢ Icc (0 : ℝ) 1 →
      (∀ x ∈ S, ENNReal.ofReal ((D : ℝ) ^ (-η)) ≤ incidenceDuration E x) →
    ∀ (X : Type*) [MeasurableSpace X] (old : Measure X) [IsFiniteMeasure old]
      (oldCode : X → ℕ × (Fin 2 → ℤ)), Measurable oldCode →
    ∀ (F : Finset (ℕ × (Fin 2 → ℤ))) (mass floor : ℝ),
      0 < old.real univ → 0 < mass → 0 < floor → mass ≤ (μ.restrict S).real univ →
      (∀ z ∈ F, floor / (D : ℝ) ^ 3 ≤ old.real (oldCode ⁻¹' {z})) →
      (∀ p ∈ E, actualBaseCell D b u p ∈ F) →
    ∀ s₀ φ : ℝ,
      φ < oldCellDensity mass floor (old.real univ) / (C * (D : ℝ) ^ ε) →
      (∀ p : PhysicalPlank D, s₀ ≤ p.narrow →
        (μ.restrict S).real (p.fitSet b u) ≤ φ * p.narrow * p.wide) →
    ∃ m : ℕ, ∃ p : Fin m → PhysicalPlank D,
      (m : ℝ) ≤ (C * (D : ℝ) ^ (2 + ε) /
        oldCellDensity mass floor (old.real univ)) * (μ.restrict S).real univ ∧
      (∀ j, (p j).narrow < s₀) ∧
      (∀ j, (oldCellDensity mass floor (old.real univ) / (C * (D : ℝ) ^ ε)) *
        (p j).narrow * (p j).wide ≤
        (μ.restrict S).real (firstAssignment (fun j => (p j).fitSet b u) j)) ∧
      mass / 2 ≤ ∑ j, (μ.restrict S).real (firstAssignment (fun j => (p j).fitSet b u) j) := by
  obtain ⟨η, hη, C, hC, hcover⟩ := thin_plank_cover_of_old_cells ε hε
  refine ⟨η, hη, C, hC, ?_⟩
  intro D hD α _ μ _ S hS b u hb hu hbu E hE hunit hlong X _ old _ oldCode hcode F
    mass floor hold hmass hfloor hm hcells hvisited s₀ φ hφ hthick
  let ν : Measure S := μ.comap Subtype.val
  let bs : S → Plane := fun x => b x.val
  let us : S → Plane := fun x => u x.val
  let Es : Set (S × ℝ) := (Prod.map Subtype.val id) ⁻¹' E
  have hmeasure (A : Set α) : ν (Subtype.val ⁻¹' A) = (μ.restrict S) A := by
    rw [(MeasurableEmbedding.subtype_coe hS).comap_preimage, Subtype.range_coe,
      Measure.restrict_apply' hS]
  have hreal (A : Set α) : ν.real (Subtype.val ⁻¹' A) = (μ.restrict S).real A :=
    congrArg ENNReal.toReal (hmeasure A)
  have huniv : ν.real univ = (μ.restrict S).real univ := by
    simpa only [preimage_univ] using hreal univ
  have hEs : MeasurableSet Es := hE.preimage (measurable_subtype_coe.prodMap measurable_id)
  have hEsunit : Es ⊆ univ ×ˢ Icc (0 : ℝ) 1 := fun _ hz => ⟨mem_univ _, (hunit hz).2⟩
  have hEsLong (x : S) : ENNReal.ofReal ((D : ℝ) ^ (-η)) ≤ incidenceDuration Es x :=
    hlong x.val x.property
  have hbs : Measurable bs := hb.comp measurable_subtype_coe
  have hus : Measurable us := hu.comp measurable_subtype_coe
  have hfit (q : PhysicalPlank D) : ν.real (q.fitSet bs us) =
      (μ.restrict S).real (q.fitSet b u) := hreal (q.fitSet b u)
  obtain ⟨n, q, hcount, hthin, harea, htotal⟩ :=
    hcover D hD S ν bs us hbs hus (fun x => hbu x.val x.property) Es hEs hEsunit hEsLong
      X old oldCode hcode F mass floor hold hmass hfloor (by rw [huniv]; exact hm) hcells
      (fun z hz => hvisited (z.1.val, z.2) hz) s₀ φ hφ
      (fun q hq => by rw [hfit]; exact hthick q hq)
  have hpriority (j : Fin n) : ν.real (firstAssignment (fun j => (q j).fitSet bs us) j) =
      (μ.restrict S).real (firstAssignment (fun j => (q j).fitSet b u) j) :=
    hreal (firstAssignment (fun j => (q j).fitSet b u) j)
  refine ⟨n, q, ?_, hthin, ?_, ?_⟩
  · simpa only [huniv] using hcount
  · intro j
    simpa only [hpriority] using harea j
  · simpa only [hpriority] using htotal

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
