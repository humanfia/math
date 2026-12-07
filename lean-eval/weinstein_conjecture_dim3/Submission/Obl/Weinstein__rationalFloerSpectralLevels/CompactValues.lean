import Submission.Lib.FramedFloerTransport
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.ActionTopology
import Submission.Obl.Weinstein__rationalFloerSpectralLevels.GradingLimits

/-! Compactness of the graded action values from the finite tube-cover theorem. -/

noncomputable section
namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.FramedFloerTransport
open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- On a rationally regular fiber, the single-fiber conclusion of o041
gives a finite subcover of each open cover of the actual grade-d actions.
The tube centers themselves can carry arbitrary grades. -/
theorem compact_values_of_tubes (h : OneForm I (M := M)) (r : ℝ) (d : ℤ)
    (regular : ∀ u : Configuration I M, Solves g h r u → u.spinor ≠ 0 → inGap g r u 1 0)
    (tubes : ∀ ρ : {u : Configuration I M // IrreducibleAt g h r u} → ℝ, (∀ u, 0 < ρ u) →
      ∃ F : Finset {u : Configuration I M // IrreducibleAt g h r u}, ∀ w : Configuration I M,
        IrreducibleAt g h r w → HasGrading g r w d → ∃ u ∈ F, ∃ w' : Configuration I M,
          IrreducibleAt g h r w' ∧ HasGrading g r w' d ∧ InTube g.frame u.val w' (ρ u) ∧
          criticalValue g h r w' = criticalValue g h r w) :
    IsCompact (criticalValues g h r d) := by
  classical
  let X := {u : Configuration I M // IrreducibleAt g h r u}
  let fields (u : X) : C(M,(Fin 3 → ℝ) × Spinor) :=
    ⟨fun x => (g.frame.components u.val.potential x,u.val.spinor x),
      (frame_components_continuous g u.val.potential).prodMk u.property.1.1.continuous⟩
  let _ : PseudoMetricSpace X := PseudoMetricSpace.induced fields inferInstance
  have hfield : Continuous fields := (show Isometry fields from fun _ _ => rfl).continuous
  have joint : Continuous (fun z : X × M => fields z.1 z.2) :=
    (hfield.comp continuous_fst).eval continuous_snd
  have hB : Continuous (fun z : X × M => g.frame.components z.1.val.potential z.2) := joint.fst
  have hψ : Continuous (fun z : X × M => z.1.val.spinor z.2) := joint.snd
  have act := continuous_solution_action g h r (fun w : X => w.val) (fun w => w.property.1) hB hψ
  have tube_dist (u w : X) {δ : ℝ} (hδ : 0 < δ) (ht : InTube g.frame u.val w.val δ) :
      w ∈ ball u δ := by
    change dist (fields w) (fields u) < δ
    apply (ContinuousMap.dist_lt_iff hδ).mpr
    intro x
    rw [Prod.dist_eq,max_lt_iff]
    simpa only [fields,ContinuousMap.coe_mk,dist_eq_norm] using ht x
  apply isCompact_iff_finite_subcover.mpr
  intro ι V hV cover
  have local_cover (u : X) : ∃ δ > (0:ℝ), ∃ S : Finset ι,
      ∀ w : X, HasGrading g r w.val d → InTube g.frame u.val w.val δ →
        ∃ i ∈ S, criticalValue g h r w.val ∈ V i := by
    by_cases hj : ∀ j, HasGrading g r u.val j → j = d
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (cover (show criticalValue g h r u.val ∈ criticalValues g h r d
        from ⟨u.val,u.property,hj,rfl⟩))
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (act.continuousAt ((hV i).mem_nhds hi))
      exact ⟨δ,hδ,{i},fun w _ ht => ⟨i,Finset.mem_singleton_self _,hball (tube_dist u w hδ ht)⟩⟩
    · push Not at hj
      obtain ⟨j,hju,hjd⟩ := hj
      have near := grading_nearby g r (fun w : X => w.val) (fun w => w.property.1.1) hB hψ u
      obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp near
      refine ⟨δ,hδ,∅,?_⟩
      intro w hwd ht
      have heq := (hball (tube_dist u w hδ ht) j d hju hwd).2.2
      exact (hjd (heq (regular _ u.property.1 u.property.2))).elim
  choose ρ hρ S hS using local_cover
  obtain ⟨F,hF⟩ := tubes ρ hρ
  refine ⟨F.biUnion S,?_⟩
  rintro _ ⟨w,hw,hgrade,rfl⟩
  obtain ⟨j,hj⟩ := smooth_grading_exists g r w hw.1.1
  obtain ⟨u,hu,w',hw',hj',ht,heq⟩ := hF w hw (hgrade j hj ▸ hj)
  obtain ⟨i,hi,hv⟩ := hS u ⟨w',hw'⟩ hj' ht
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨u,hu,hi⟩,heq ▸ hv⟩⟩

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
