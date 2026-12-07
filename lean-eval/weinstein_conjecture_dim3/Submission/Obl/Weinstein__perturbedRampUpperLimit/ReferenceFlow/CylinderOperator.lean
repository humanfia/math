-- Adapted from this LOT tree, o058/x0145 at b6e84b7, CylinderOperator.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.TimeDifferences

/-! # The full cylinder equation and its linearized bounds -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate

open Submission.Obl.Weinstein__hessianSpectralWindows
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open Set Filter Real UniformSpace
open scoped Topology NNReal

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]

def Solves (J T : X →L[ℝ] Y) (x : ℝ → X) (f : ℝ → Y) : Prop :=
  ∀ t, HasDerivAt (fun s => J (x s)) (-(T (x t)+f t)) t

/-- Hilbert graph input for an entire unprojected flow. -/
structure CylinderOperator (J T : X →L[ℝ] Y) : Prop where
  injective : Function.Injective J
  contraction : ∀ z, ‖T z‖ ≤ ‖z‖
  estimate : ∀ ε > (0:ℝ), ∃ D ≥ (1:ℝ), ∀ (x : ℝ → X) (f : ℝ → Y),
    Solves J T x f → GraphEstimate J D ε x f

theorem spectral_operator {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {A : V →ₗ[ℝ] V}
    (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Z) (hA : A.IsSymmetric) :
    CylinderOperator (F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.inclusion A))
      (F.toContinuousLinearEquiv.toContinuousLinearMap.comp (GraphHilbert.action A)) := by
  refine ⟨F.injective.comp (GraphHilbert.inclusion_injective A hA),fun z => ?_,?_⟩
  · change ‖F (GraphHilbert.action A z)‖ ≤ ‖z‖
    rw [F.norm_map]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    nlinarith only [GraphHilbert.completed_norm_sq A z,sq_nonneg ‖GraphHilbert.inclusion A z‖]
  intro ε hε
  obtain ⟨D,hD,est⟩ := full_estimate b F hA hε
  exact ⟨D,hD,fun x f flow _ _ _ xu hf fm hH mod => est x f xu hf fm hH mod flow⟩

variable {J T : X →L[ℝ] Y}

theorem CylinderOperator.control (op : CylinderOperator J T) {x : ℝ → X} {f : ℝ → Y} (hx : Solves J T x f) :
    CylinderControl J x f := by
  refine ⟨fun t => ⟨(hx t).differentiableAt,?_⟩⟩
  rw [(hx t).deriv,norm_neg]
  exact (norm_add_le _ _).trans (add_le_add (op.contraction _) le_rfl)

theorem CylinderControl.lipschitz {x : ℝ → X} {f : ℝ → Y} (h : CylinderControl J x f) {R M : ℝ}
    (xr : ∀ t, ‖x t‖ ≤ R) (fm : ∀ t, ‖f t‖ ≤ M) :
    LipschitzWith (R+M).toNNReal (fun t => J (x t)) := by
  apply lipschitzWith_of_nnNorm_deriv_le (fun t => (h.speed t).1)
  intro t
  change ‖deriv (fun t => J (x t)) t‖ ≤ _
  exact (h.speed t).2.trans ((add_le_add (xr t) (fm t)).trans (Real.le_coe_toNNReal _))

theorem quarter_on_graph (J : X →L[ℝ] Y) (L : X →L[ℝ] W) {C R M : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) :
    ∃ a : ℝ, ∀ (x : ℝ → X) (f : ℝ → Y), Continuous x → (∀ t, ‖x t‖ ≤ R) →
      (∀ t, ‖f t‖ ≤ M) → CylinderControl J x f → QuarterBound (fun t => L (x t)) a := by
  let k := (R+M).toNNReal
  let q := (C*k*(2*R)^3)^(1/4:ℝ)
  refine ⟨max (‖L‖*R) q,?_⟩
  intro x f hx xr fm hc
  refine ⟨L.continuous.comp hx,fun t => ?_,fun s t _ => ?_⟩
  · exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (xr t) (norm_nonneg _))).trans (le_max_left ..)
  · exact (FlowHolder.time_quarter J L hC hR interp x xr (hc.lipschitz xr fm) s t).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ q) (by positivity))

theorem CylinderOperator.linear (op : CylinderOperator J T) (L : X →L[ℝ] W) {C k : ℝ}
    (hC : 0 ≤ C) (hk : 0 ≤ k) (interp : ∀ z, ‖L z‖^4 ≤ C*‖J z‖*‖z‖^3) :
    ∃ E ≥ (1:ℝ), ∀ (x : ℝ → X) (K : ℝ → W →L[ℝ] Y) (g : ℝ → Y) {U G : ℝ},
      Continuous x → (∃ R, ∀ t, ‖x t‖ ≤ R) → (∀ t, ‖J (x t)‖ ≤ U) →
      QuarterBound K k → QuarterBound g G → Solves J T x (fun t => K t (L (x t))+g t) →
      ∀ t, ‖x t‖ ≤ E*(U+G) := by
  obtain ⟨ε,hε,get⟩ := linear_bound J L hC hk interp
  obtain ⟨D,hD,est⟩ := op.estimate ε hε
  obtain ⟨E,hE,he⟩ := get D hD
  exact ⟨E,hE,fun x K g _ _ hx hb xu hK hg flow => he x K g hx hb xu hK hg (op.control flow) (est _ _ flow)⟩

theorem Solves.sub {x y : ℝ → X} {f g : ℝ → Y} (hx : Solves J T x f) (hy : Solves J T y g) :
    Solves J T (fun t => x t-y t) (fun t => f t-g t) := by
  intro t
  simp only [map_sub]
  convert (hx t).sub (hy t) using 1
  abel

theorem Solves.diff {x : ℝ → X} {f : ℝ → Y} (hx : Solves J T x f) (h : ℝ) :
    Solves J T (difference h x) (difference h f) := by
  intro t
  simpa only [map_difference,difference_neg,difference_add] using difference_deriv hx h t

theorem difference_bound_of_lip {x : ℝ → X} {k : ℝ≥0} (hx : LipschitzWith k x) {h : ℝ}
    (hh : h ≠ 0) (t : ℝ) : ‖difference h x t‖ ≤ k := by
  have hl := hx.dist_le_mul (t+h) t
  rw [dist_eq_norm,Real.dist_eq,add_sub_cancel_left] at hl
  rw [difference,norm_smul,Real.norm_eq_abs,abs_inv]
  exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by
    field_simp [abs_ne_zero.mpr hh])

theorem lipschitz_of_difference_bound {x : ℝ → X} {E : ℝ} (hE : 0 ≤ E)
    (hb : ∀ h : ℝ, h ≠ 0 → ∀ t, ‖difference h x t‖ ≤ E) :
    LipschitzWith ⟨E,hE⟩ x := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro s t
  by_cases h : s = t
  · simp [h]
  have hd := hb (s-t) (sub_ne_zero.mpr h) t
  rw [difference,add_sub_cancel,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))] at hd
  change dist (x s) (x t) ≤ E*dist s t
  rwa [dist_eq_norm,Real.dist_eq,mul_comm E]

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CylinderEstimate
