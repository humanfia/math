-- Adapted from this LOT tree, o058/x0147 at 069d9be, GraphCriticalValue, CoulombRows,
-- EndpointAction, SpatialCubic and StationaryRepresentatives. The latter three draw on
-- o028/x0139 at 28a70e1; the reference uses o008/x0087 at 2551309.
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.ConnectionAction
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.GraphLimit

/-! # The unshifted endpoint action in the first graph topology -/

noncomputable section
namespace Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GaugeResidual
open Submission.Lib.MonopoleActionArcs
open Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
open SpectralBands
open Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.MonopoleCurve Submission.Lib.SpinorFrame
open Set MeasureTheory UniformSpace Filter Function HessianGradient
open scoped Manifold ContDiff Topology RealInnerProductSpace
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  (h : OneForm I (M := M))

-- The reference and its equation are adapted from this LOT tree, o008/x0087
-- at 2551309, ReferenceApproximation.lean.
def referenceConfig : Configuration I M := ⟨h, frameExterior g.frame h, fun _ => 0⟩

omit [BorelSpace M] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem reference_solves : Solves g h 0 (referenceConfig g h) := by
  refine ⟨contMDiff_const, frameExterior_derivative _ _,fun x => ?_,fun x j => ?_⟩
  · change g.frame.dirac (g.frame.components h) (0 : M → Spinor) x = 0
    simpa only [zero_smul] using dirac_const_smul (f := g.frame) (g.frame.components h) 0
      (v := fun _ : M => (0 : Spinor)) contMDiff_const x
  · simpa only [referenceConfig,zero_mul,zero_add] using
      frame_magnetic_curl g.frame (frameExterior_derivative g.frame h) x j


local notation "h₀" => And.left (reference_solves g h)
local notation "A" => operator g h₀ 0 1
local notation "G" => GraphHilbert.testGraph A
local notation "J" => graphValue g h₀ 0 1
local notation "T" => graphAction g h₀ 0 1

/-- A fiber endomorphism on the smooth core. -/
def onSmooth (F : Variation →L[ℝ] Variation) : Domain g →ₗ[ℝ] Domain g where
  toFun v := ofSmooth g (F.contDiff.contMDiff.comp (field_smooth g v))
  map_add' v w := field_injective g (funext fun p => F.map_add (field g v p) (field g w p))
  map_smul' k v := field_injective g (funext fun p => F.map_smul k (field g v p))

def onMeasured (F : Variation →L[ℝ] Variation) : SectionL2 g →L[ℝ] SectionL2 g :=
  ((fiberEquiv.toContinuousLinearMap.comp F).comp fiberEquiv.symm.toContinuousLinearMap).compLpL 2 g.vol

theorem onMeasured_smooth (F : Variation →L[ℝ] Variation) (v : Domain g) :
    onMeasured g F (smoothAsLp g v) = smoothAsLp g (onSmooth g F v) := by
  let L := (fiberEquiv.toContinuousLinearMap.comp F).comp fiberEquiv.symm.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (smoothAsLp g v),smoothAsLp_ae g v,smoothAsLp_ae g (onSmooth g F v)] with p hp hv hw
  change (L.compLpL 2 g.vol (smoothAsLp g v)) p = _
  rw [hp,hv,hw]
  exact congrArg (fun t => fiberEquiv (F t)) (fiberEquiv.symm_apply_apply _)

def scalarBlock : Variation →L[ℝ] Variation := (0 : Variation →L[ℝ] (Fin 3 → ℝ)).prod
  ((0 : Variation →L[ℝ] Spinor).prod gaugePart)

def connectionForm (d : Domain g) : OneForm I (M := M) :=
  oneFormOfComponents g.frame (fun p => (field g d p).1)
    (contMDiff_pi_module_iff.mp (formPart.contDiff.contMDiff.comp (field_smooth g d)))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] in
theorem connection_components (d : Domain g) : g.frame.components (connectionForm g d) =
    fun p => (field g d p).1 := components_oneFormOfComponents g.frame _ _

/-- Embed the connection component as a smooth variation. -/
def formTest (d : Domain g) : Domain g := ofSmooth g
  (v := fun p => ((field g d p).1,0,0))
  ((formPart.contDiff.contMDiff.comp (field_smooth g d)).prodMk_space (contMDiff_const.prodMk_space contMDiff_const))

omit [I.Boundaryless] in
theorem smooth_pair (v w : Domain g) :
    ⟪smoothAsLp g v,smoothAsLp g w⟫ = ∫ z, fiberPair (field g v z) (field g w z) ∂g.vol := by
  rw [← physicalEquiv_coe,← physicalEquiv_coe,(physicalEquiv g).inner_map_map,Completion.inner_coe,inner_eq]
  rfl

omit [I.Boundaryless] in
theorem contact_form (d : Domain g) (s : ℝ) :
    ⟪couplingColumn g s,J (G d)⟫ = s * contactLinear g (connectionForm g d) := by
  change ⟪s • smoothAsLp g (couplingTest g),J (G d)⟫ = _
  rw [real_inner_smul_left,graphValue_test,physicalEquiv_coe,smooth_pair]
  apply congrArg (s*·)
  unfold contactLinear
  rw [connection_components]
  apply integral_congr_ae (.of_forall fun p => ?_)
  change fiberPair (g.frame.components a p,0,0) (field g d p) = _
  simp [fiberPair_apply,variationPair,realPair]

omit [I.Boundaryless] in
theorem kinetic_form (d : Domain g) (spatial : ∀ p, (field g d p).2.2 = 0) :
    ⟪T (G d),J (G (formTest g d))⟫ = pairing g (connectionForm g d) (frameExterior g.frame (connectionForm g d)) := by
  rw [graphAction_test,graphValue_test,physicalEquiv_coe,physicalEquiv_coe,smooth_pair]
  unfold pairing
  simp_rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame (connectionForm g d)),connection_components]
  have hz : (fun p => (field g d p).2.2) = (fun _ => (0:ℝ)) := funext spatial
  apply integral_congr_ae (.of_forall fun p => ?_)
  rw [operator_field,fiberPair_apply]
  change variationPair (hessian g 0 (referenceConfig g h) 1 (field g d) p) ((field g d p).1,0,0) = _
  simp only [variationPair,realPair,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,Complex.zero_re]
  apply Finset.sum_congr rfl
  intro j _
  change (_ + realPair _ _ - g.frame.deriv j (fun p => (field g d p).2.2) p) * (field g d p).1 j = _
  rw [hz]
  simp [Frame.deriv,← cliffL_apply,realPair,mul_comm]
  exact Or.inl (sub_zero _)

def formBlock : Variation →L[ℝ] Variation := formPart.prod
  ((0 : Variation →L[ℝ] Spinor).prod (0 : Variation →L[ℝ] ℝ))

/-- The spinor-independent charge and energy, including the reference term. -/
def graphCriticalValue (s : ℝ) (x : GraphHilbert.Space A) : ℝ :=
  (-pairing g h (frameExterior g.frame h) + s * pairing g a (frameExterior g.frame h))/2 +
    ⟪T x,onMeasured g formBlock (J x)⟫/2 + ⟪couplingColumn g s,J x⟫

theorem continuous_graphCriticalValue :
    Continuous (fun p : ℝ × GraphHilbert.Space A => graphCriticalValue g h p.1 p.2) := by
  unfold graphCriticalValue
  fun_prop

/-- On any smooth spatial trial, including nonstationary approximants, the
graph expression gives the original topological charge minus coupling times energy. -/
theorem graphCriticalValue_eq (d : Domain g) (sp : ∀ p, (field g d p).2.2 = 0) (s : ℝ)
    (w : Configuration I M) (pot : w.potential = h+connectionForm g d)
    (curv : IsExteriorDerivative I w.potential w.curvature) :
    graphCriticalValue g h s (G d) = criticalValue g h s w := by
  have hf : onSmooth g formBlock d = formTest g d := field_injective g rfl
  have j : onMeasured g formBlock (J (G d)) = J (G (formTest g d)) := by
    rw [graphValue_test,graphValue_test,physicalEquiv_coe,physicalEquiv_coe,onMeasured_smooth,hf]
  unfold graphCriticalValue criticalValue
  rw [j,kinetic_form g h d sp,contact_form,translated_value g h (connectionForm g d) s w pot curv]

theorem spatial_of_graph_limit (d : ℕ → Domain g) {w : Domain g}
    (sp : ∀ n p, (field g (d n) p).2.2 = 0)
    (lim : Tendsto (fun n => G (d n)) atTop (𝓝 (G w))) : ∀ p, (field g w p).2.2 = 0 := by
  let S := onSmooth g scalarBlock
  have z (n) : S (d n) = 0 := by
    apply field_injective g
    funext p
    change ((0:Fin 3 → ℝ), (0:Spinor), (field g (d n) p).2.2) = (0,0,0)
    rw [sp]
  let Q := (onMeasured g scalarBlock).comp J
  have e (v : Domain g) : Q (G v) = smoothAsLp g (S v) := by
    change onMeasured g scalarBlock (J (G v)) = _
    rw [graphValue_test,physicalEquiv_coe,onMeasured_smooth]
  have cv := (Q.continuous.tendsto _).comp lim
  have zero : smoothAsLp g (S w) = 0 := by
    rw [← e]
    apply tendsto_nhds_unique cv
    simpa only [comp_def,e,z,map_zero] using (tendsto_const_nhds (x := (0 : SectionL2 g)) (f := atTop (α := ℕ)))
  have sw : S w = 0 := norm_eq_zero.mp (by rw [← norm_smoothAsLp g,zero,norm_zero])
  exact fun p => congrArg (fun v => (field g v p).2.2) sw

/-- Convergence of the exact unshifted endpoint values holds even when the
sampled spatial fields have a small nonzero residual. -/
theorem values_of_graph_limit (d : ℕ → Domain g) {w : Domain g} (sp : ∀ n p, (field g (d n) p).2.2 = 0)
    (lim : Tendsto (fun n => G (d n)) atTop (𝓝 (G w))) {s : ℕ → ℝ} {q : ℝ} (hs : Tendsto s atTop (𝓝 q)) :
    let rep := fun (t : ℝ) (v : Domain g) => sliceConfiguration g 0 (referenceConfig g h) t (field_smooth g v)
    Tendsto (fun n => criticalValue g h (s n) (rep (s n) (d n))) atTop (𝓝 (criticalValue g h q (rep q w))) := by
  dsimp only
  have val (t : ℝ) (v : Domain g) (hv : ∀ p, (field g v p).2.2 = 0) := graphCriticalValue_eq g h v hv t
    (sliceConfiguration g 0 (referenceConfig g h) t (field_smooth g v)) rfl (frameExterior_derivative _ _)
  have cv := ((continuous_graphCriticalValue g h).tendsto (q,G w)).comp (hs.prodMk_nhds lim)
  simpa only [comp_def,fun n => val _ (d n) (sp n),val q w (spatial_of_graph_limit g h d sp lim)] using cv

end Submission.Obl.Weinstein__stationaryWindowActionConcentration.CoulombAction
