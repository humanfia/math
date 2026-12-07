-- Adapted from this LOT tree, o008/x0017 at ea8ec44, HigherGraph.lean.
import Submission.Obl.Weinstein__irreducibleSliceProjectionChart.ParameterColumn
import Submission.Obl.Weinstein__boundedCoulombGauge.SmoothFredholm
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.Embeddings
import Submission.Obl.Weinstein__coulombMonopoleChartBounds.CoulombSystem

/-! # Higher regularity for the bordered monopole Hessian -/

noncomputable section
namespace Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Submission.Obl.Weinstein__coulombMonopoleChartBounds
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedHessianL2
open Submission.Lib.FramedWeitzenbock
open MeasureTheory Set Filter UniformSpace SpectralBands HessianGradient
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] [CompactSpace M] [BorelSpace M] [T2Space M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {u : Configuration I M} (hu : ContMDiff I 𝓘(ℝ,Spinor) ∞ u.spinor) (r t : ℝ)


private def constantTest : Variation →ₗ[ℝ] Domain g where
  toFun z := ofSmooth g (v := fun _ => z) contMDiff_const
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The order-zero matrix of the actual Hessian is its action on constant sections. -/
def hessianCoefficient (x : M) : Variation →L[ℝ] Variation :=
  LinearMap.toContinuousLinearMap <|
    (LinearMap.proj x).comp ((field g).comp ((operator g hu r t).comp (constantTest g)))

omit [CompactSpace M] [BorelSpace M] [T2Space M] in
theorem hessianCoefficient_smooth :
    ContMDiff I 𝓘(ℝ,Variation →L[ℝ] Variation) ∞ (hessianCoefficient g hu r t) := by
  -- Express a linear map by its columns, as in o051 CoulombSystem.frameCorrection_smooth.
  let V := Variation
  let d := Module.finrank ℝ V
  let e₁ := ContinuousLinearEquiv.ofFinrankEq (E := V) (F := Fin d → ℝ) (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : V ≃L[ℝ] V)).trans (ContinuousLinearEquiv.piRing (Fin d))
  let K := hessianCoefficient g hu r t
  have hcol (v : V) : ContMDiff I 𝓘(ℝ,V) ∞ (fun x => K x v) :=
    field_smooth g (operator g hu r t (constantTest g v))
  have he : ContMDiff I 𝓘(ℝ,Fin d → V) ∞ (fun x => e₂ (K x)) :=
    contMDiff_pi_module_iff.mpr fun i => hcol _
  change ContMDiff I 𝓘(ℝ,V →L[ℝ] V) ∞ K
  have eqn : (⇑e₂.symm ∘ fun x => e₂ (K x)) = K := funext fun x => e₂.symm_apply_apply _
  rw [← eqn]
  exact e₂.symm.contDiff.contMDiff.comp he

omit [CompactSpace M] [BorelSpace M] [T2Space M] in
theorem hessian_eq_principal_add {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (x : M) :
    hessian g r u t v x = framePrincipal g.frame v x + hessianCoefficient g hu r t x (v x) := by
  change _ = _ + hessian g r u t (fun _ => v x) x
  rw [Weinstein__hessianSpectralWindows.hessian_affine_path,
    Weinstein__hessianSpectralWindows.hessian_reference_expansion g r u hv,
    Weinstein__hessianSpectralWindows.hessian_affine_path g r u t (fun _ => v x),
    Weinstein__hessianSpectralWindows.hessian_reference_expansion g r u contMDiff_const]
  have hz (j : Fin 3) : g.frame.deriv j (fun _ : M => v x) x = 0 := by
    rw [Frame.deriv,mfderiv_const]; rfl
  simp only [hz,map_zero,Finset.sum_const_zero,zero_add,framePrincipal,add_assoc]

variable [I.Boundaryless]

/-- Smooth sequences gain a whole uniform Sobolev order from their Hessian equation. -/
theorem hessian_uniform_gain (m : ℕ) (v : ℕ → Domain g)
    (hv : UniformOrder g.frame g.vol m (fun n => field g (v n)))
    (hT : UniformOrder g.frame g.vol m (fun n => field g (operator g hu r t (v n)))) :
    UniformOrder g.frame g.vol (m+1) (fun n => field g (v n)) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let K := hessianCoefficient g hu r t
  have hK := (hessianCoefficient_smooth g hu r t).neg
  have eqn : (fun n => framePrincipal g.frame (field g (v n))) =
      fun n x => field g (operator g hu r t (v n)) x + (-K x) (field g (v n) x) := by
    funext n x
    change _ = hessian g r u t (field g (v n)) x + -K x (field g (v n) x)
    rw [hessian_eq_principal_add g hu r t (field_smooth g (v n))]
    abel
  apply framePrincipal_gain g m (fun n => field_smooth g (v n)) hv
  rw [eqn]
  exact uniformOrder_add _ _ _ (fun n => field_smooth g _) (fun n => hK.clm_apply (field_smooth g (v n))) hT
    (uniformOrder_coefficient _ _ _ hK (fun n => field_smooth g (v n)) hv)


omit [I.Boundaryless] [T2Space M] in
/-- The Hessian maps a uniformly bounded family of order m+1 to one of order m. -/
theorem hessian_uniform_apply (m : ℕ) (v : ℕ → Domain g)
    (hv : UniformOrder g.frame g.vol (m+1) (fun n => field g (v n))) :
    UniformOrder g.frame g.vol m (fun n => field g (operator g hu r t (v n))) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  let D (j : Fin 3) (n : ℕ) := g.frame.deriv j (field g (v n))
  have hd j n : ContMDiff I 𝓘(ℝ,Variation) ∞ (D j n) := frame_deriv_smooth _ (field_smooth g _) j
  have hs j n := (Weinstein__hessianSpectralWindows.hessianSymbolRow j).contDiff.contMDiff.comp (hd j n)
  have hp : UniformOrder g.frame g.vol m (fun n => framePrincipal g.frame (field g (v n))) :=
    uniformOrder_sum_three _ _ _ hs (fun j => uniformOrder_coefficient _ _ _
      (contMDiff_const (c := Weinstein__hessianSpectralWindows.hessianSymbolRow j)) (hd j) (hv.2 j))
  have hK := hessianCoefficient_smooth g hu r t
  have eqn : (fun n => field g (operator g hu r t (v n))) =
      fun n x => framePrincipal g.frame (field g (v n)) x + hessianCoefficient g hu r t x (field g (v n) x) :=
    funext fun n => funext (hessian_eq_principal_add g hu r t (field_smooth g (v n)))
  rw [eqn]
  exact uniformOrder_add _ _ _ (fun n => framePrincipal_smooth _ (field_smooth g _))
    (fun n => hK.clm_apply (field_smooth g (v n))) hp
    (uniformOrder_coefficient _ _ _ hK (fun n => field_smooth g _) hv.1)

omit [I.Boundaryless] [T2Space M] in
theorem uniformOrder_zero_iff (v : ℕ → Domain g) :
    UniformOrder g.frame g.vol 0 (fun n => field g (v n)) ↔ ∃ C : ℝ, ∀ n, ‖v n‖^2 ≤ C := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have hp (w : Domain g) : Integrable (fun x => fiberPair (field g w x) (field g w x)) g.vol :=
    (BandSampling.mass_continuous (field_smooth g w).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hn (w : Domain g) : Integrable (fun x => ‖field g w x‖^2) g.vol :=
    ((field_smooth g w).continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor <;> rintro ⟨C,hC⟩
  · refine ⟨‖fiberPair‖*C,fun n => ?_⟩
    rw [norm_sq_eq]
    apply le_trans _ (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg fiberPair))
    rw [← integral_const_mul]
    apply integral_mono (hp _) ((hn _).const_mul _)
    intro x
    exact (le_abs_self _).trans ((fiberPair.le_opNorm₂ _ _).trans_eq (by ring))
  · refine ⟨C,fun n => le_trans ?_ (hC n)⟩
    rw [norm_sq_eq]
    exact integral_mono (hn _) (hp _) (fun _ => norm_sq_le_metric _)

omit [I.Boundaryless] [T2Space M] in
theorem smooth_graph_norm_sq (v : Domain g) :
    ‖GraphHilbert.testGraph (operator g hu r t) v‖^2 = ‖v‖^2 + ‖operator g hu r t v‖^2 := by
  rw [GraphHilbert.completed_norm_sq,GraphHilbert.inclusion_testGraph,GraphHilbert.action_testGraph,
    Completion.norm_coe,Completion.norm_coe]

/-- Boundedness in the first Sobolev norm is equivalent to boundedness in the Hessian graph norm. -/
theorem uniformOrder_one_iff (v : ℕ → Domain g) :
    UniformOrder g.frame g.vol 1 (fun n => field g (v n)) ↔
      ∃ C : ℝ, ∀ n, ‖GraphHilbert.testGraph (operator g hu r t) (v n)‖^2 ≤ C := by
  simp_rw [smooth_graph_norm_sq]
  constructor
  · intro hv
    obtain ⟨C,hC⟩ := (uniformOrder_zero_iff g v).mp hv.1
    obtain ⟨D,hD⟩ := (uniformOrder_zero_iff g _).mp (hessian_uniform_apply g hu r t 0 v hv)
    exact ⟨C+D,fun n => add_le_add (hC n) (hD n)⟩
  · rintro ⟨C,hC⟩
    apply hessian_uniform_gain g hu r t 0 v
    · exact (uniformOrder_zero_iff g v).mpr ⟨C,fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans (hC n)⟩
    · exact (uniformOrder_zero_iff g _).mpr ⟨C,fun n => (le_add_of_nonneg_left (sq_nonneg _)).trans (hC n)⟩

/-- The smooth contact section in the coupling derivative. -/
def couplingTest : Domain g :=
  ofSmooth g (v := fun x => (g.frame.components a x,0,0))
    ((contMDiff_pi_module_iff.mpr (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j))).prodMk_space
      (contMDiff_const.prodMk_space contMDiff_const))

omit [I.Boundaryless] in
/-- Solutions of the bordered linear equation with smooth right-hand side are smooth. -/
theorem smooth_parameter_preimage (p : GraphHilbert.Space (operator g hu r 1) × ℝ) (y : Domain g)
    (h : parameterOperator g hu r p = smoothAsLp g y) :
    ∃ v : Domain g, GraphHilbert.testGraph (operator g hu r 1) v = p.1 ∧
      operator g hu r 1 v = y-p.2 • couplingTest g := by
  change graphAction g hu r 1 p.1 + p.2 • smoothAsLp g (couplingTest g) = smoothAsLp g y at h
  apply Submission.Obl.Weinstein__boundedCoulombGauge.SmoothFredholm.smooth_solution_of_graph
  apply (physicalEquiv g).injective
  rw [physicalEquiv_coe,map_sub,map_smul]
  exact eq_sub_of_add_eq h

/-- A bounded family of smooth bordered preimages gains one order from its sources. -/
theorem parameter_uniform_regularity (v y : ℕ → Domain g) (τ : ℕ → ℝ)
    (hτ : ∃ C : ℝ, ∀ n, |τ n| ≤ C)
    (eqn : ∀ n, operator g hu r 1 (v n) = y n - τ n • couplingTest g)
    (h₀ : UniformOrder g.frame g.vol 0 (fun n => field g (v n))) (m : ℕ)
    (hy : UniformOrder g.frame g.vol m (fun n => field g (y n))) :
    UniformOrder g.frame g.vol (m+1) (fun n => field g (v n)) := by
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g
  have he : (fun n => field g (operator g hu r 1 (v n))) =
      fun n x => field g (y n) x + (-τ n) • field g (couplingTest g) x := by
    funext n x
    rw [eqn,map_sub,map_smul]
    simp only [Pi.sub_apply,Pi.smul_apply,neg_smul,sub_eq_add_neg]
  have hneg : ∃ C : ℝ, ∀ n, |-τ n| ≤ C := by simpa only [abs_neg] using hτ
  have hT (k : ℕ) (h : UniformOrder g.frame g.vol k (fun n => field g (y n))) :
      UniformOrder g.frame g.vol k (fun n => field g (operator g hu r 1 (v n))) := by
    rw [he]
    have hfixed := field_smooth g (couplingTest g)
    exact uniformOrder_add _ _ _ (fun n => field_smooth g (y n))
      (fun n => ((-τ n) • ContinuousLinearMap.id ℝ Variation).contDiff.contMDiff.comp hfixed) h
      (uniformOrder_param_smul _ _ hneg k (fun _ => hfixed) (uniformOrder_fixed _ _ _ _))
  induction m with
  | zero => exact hessian_uniform_gain g hu r 1 0 v h₀ (hT 0 hy)
  | succ m ih => exact hessian_uniform_gain g hu r 1 (m+1) v (ih hy.1) (hT (m+1) hy)

end Submission.Obl.Weinstein__irreducibleActionHalfArcs.GraphRegularity
