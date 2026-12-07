import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.PerturbedSlice
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianTransport
import Submission.Lib.MonopoleSliceCover

/-! # A countable cover in the global divergence gauge

All the Hessians have the same first-order part. The field and its image under
one reference Hessian therefore give a second-countable topology controlling
the graph norm at every center.
-/

noncomputable section
namespace Submission.Obl.Weinstein__parametricIrreducibleTransversality.GlobalCoulomb

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleProjection Submission.Lib.MonopoleSliceCover
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Set Filter TopologicalSpace MeasureTheory UniformSpace
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} {g : Background a c} {F : CurlFamily g}

def IsCoulomb (z : Point F) : Prop :=
  ∀ x, g.frame.divergence (g.frame.components z.config.potential) x = 0

def graphDifference (o z : Point F) :=
  GraphHilbert.testGraph (operator g o.irreducible.1.1 o.coupling 1)
    (ofSmooth g (displacement_smooth g o.irreducible.1.1 z.irreducible.1.1
      (r := o.coupling) (s := z.coupling)))

def Near (o z : Point F) (ε : ℝ) : Prop :=
  dist (z.parameter - o.parameter, graphDifference o z, z.coupling - o.coupling) 0 < ε

private def state (z : Point F) : Domain g :=
  ofSmooth g (v := fun x => (g.frame.components z.config.potential x,
    Real.sqrt (2*z.coupling) • z.config.spinor x,0))
    ((contMDiff_pi_module_iff.mpr fun j =>
      Submission.Lib.ReebFlow.contMDiff_oneForm_apply z.config.potential (g.frame.vec j)).prodMk_space
      ((((Real.sqrt (2*z.coupling)) • ContinuousLinearMap.id ℝ Spinor).contDiff.contMDiff.comp
        z.irreducible.1.1).prodMk_space contMDiff_const))

omit [T2Space M] in
private theorem graphDifference_eq (o z : Point F) :
    graphDifference o z = GraphHilbert.testGraph (operator g o.irreducible.1.1 o.coupling 1)
      (state z - state o) := by
  apply congrArg (GraphHilbert.testGraph _)
  apply (field_injective g)
  funext x
  change (_,_,(0:ℝ)) = (_,_,(0:ℝ)-0)
  rw [sub_zero]
  rfl

private def referenceOperator (g : Background a c) : Domain g →ₗ[ℝ] Domain g :=
  operator g (u := ⟨a,frameExterior g.frame a,0⟩) contMDiff_const 0 0

omit [CompactSpace M] [BorelSpace M] [T2Space M] in
private theorem base_operator (o : Point F) :
    operator g o.irreducible.1.1 o.coupling 0 = referenceOperator g := by
  apply LinearMap.ext
  intro v
  apply (field_injective g)
  funext x
  simp only [referenceOperator,operator_field,HessianEnergy.hessian_split,zero_mul,zero_smul,add_zero]

omit [T2Space M] in
private theorem graph_bound (o : Point F) :
    ∃ C : ℝ, ∀ z : Point F, ‖graphDifference o z‖ ≤
      C * ‖state z - state o‖ + ‖referenceOperator g (state z) - referenceOperator g (state o)‖ := by
  obtain ⟨L,_,hL⟩ := operator_path_lipschitz g o.irreducible.1.1 o.coupling
  refine ⟨1+L,fun z => ?_⟩
  let v := state z - state o
  let A := operator g o.irreducible.1.1 o.coupling 1
  have he := hL 1 0 v
  rw [base_operator o,sub_zero,abs_one,mul_one] at he
  have bound : ‖A v‖ ≤ L * ‖v‖ + ‖referenceOperator g v‖ :=
    (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl)
  rw [graphDifference_eq,← map_sub]
  change ‖GraphHilbert.testGraph A v‖ ≤ (1+L) * ‖v‖ + ‖referenceOperator g v‖
  have norm_sq := GraphHilbert.completed_norm_sq A (GraphHilbert.testGraph A v)
  simp only [GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,Completion.norm_coe] at norm_sq
  calc
    _ ≤ ‖v‖ + ‖A v‖ := le_of_sq_le_sq (by nlinarith only [norm_sq, mul_nonneg (norm_nonneg v) (norm_nonneg (A v))]) (by positivity)
    _ ≤ _ := by linarith only [bound]

omit [T2Space M] in
/-- Any set of smooth global Coulomb representatives is Lindelöf for its
center-dependent Hessian graph balls. -/
theorem countable_near (F : CurlFamily g) (ρ : {z : Point F // IsCoulomb z} → ℝ)
    (hρ : ∀ o, 0 < ρ o) :
    ∃ S : Set {z : Point F // IsCoulomb z}, S.Countable ∧
      ∀ z : {z : Point F // IsCoulomb z}, ∃ o ∈ S, Near o.val z.val (ρ o) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  let e : Domain g →ₗᵢ[ℝ] SectionL2 g := ⟨smoothAsLp g,norm_smoothAsLp g⟩
  let : SecondCountableTopology (Domain g) := e.isometry.isEmbedding.isInducing.secondCountableTopology
  let Z := {z : Point F // IsCoulomb z}
  let coord (z : Z) := (z.val.parameter,z.val.coupling,state z.val,referenceOperator g (state z.val))
  let : TopologicalSpace Z := induced coord inferInstance
  let : SecondCountableTopology Z := secondCountableTopology_induced _ _ coord
  have hc : Continuous coord := continuous_induced_dom
  let U (o : Z) : Set Z := {z | Near o.val z.val (ρ o)}
  have cover (o : Z) : U o ∈ 𝓝 o := by
    have hp := Metric.tendsto_nhds.mp (hc.fst.continuousAt (x := o)) (ρ o) (hρ o)
    have hr := Metric.tendsto_nhds.mp (hc.snd.fst.continuousAt (x := o)) (ρ o) (hρ o)
    obtain ⟨C,bound⟩ := graph_bound o.val
    have hs := (hc.snd.snd.fst.sub (continuous_const (y := state o.val))).norm
    have ha := (hc.snd.snd.snd.sub (continuous_const (y := referenceOperator g (state o.val)))).norm
    have hsmall := ((hs.const_mul C).add ha).continuousAt (x := o) |>.eventually_lt
      (continuousAt_const (y := ρ o)) (by simp [coord,hρ])
    filter_upwards [hp,hr,hsmall] with z hz hrz hsz
    change Near o.val z.val (ρ o)
    rw [Near,dist_zero_right,Prod.norm_def,max_lt_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
    refine ⟨?_,(bound z.val).trans_lt hsz,?_⟩
    · simpa only [dist_eq_norm] using hz
    · simpa only [Real.dist_eq] using hrz
  obtain ⟨S,hS,h⟩ := TopologicalSpace.countable_cover_nhds cover
  refine ⟨S,hS,?_⟩
  simpa only [eq_univ_iff_forall,mem_iUnion,exists_prop,U,mem_ofPred_eq] using h

end Submission.Obl.Weinstein__parametricIrreducibleTransversality.GlobalCoulomb
