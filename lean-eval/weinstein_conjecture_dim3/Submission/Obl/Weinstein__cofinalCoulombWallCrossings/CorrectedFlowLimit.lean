-- Adapted from this LOT tree, o070/x0182 at febcd2a, CorrectedFlowLimit.lean.
-- Adapted from this LOT tree, o060/x0157 at d649add, CorrectedFlowLimit.lean.
-- Adapted from this LOT tree, o058/x0146 at 5432f18, CorrectedFlowLimit.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.CoulombForcing
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.NonlinearWindows
import Submission.Obl.Weinstein__cofinalCoulombWallCrossings.PerturbedProfile

/-! # Entire limits of the corrected finite Coulomb flows -/

noncomputable section
open Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedFlowLimit

open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open scoped Submission.Obl.Weinstein__hessianSpectralWindows.GraphHilbert
open scoped Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.Galerkin
open Set Filter UniformSpace Metric
open scoped Topology NNReal RealInnerProductSpace

variable {Y W Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [PseudoMetricSpace Z]

/-- The horizontal tangent to the corrected finite gradient. The scalar is
expressed in exact-connection coordinates. -/
def tangent (C E σ : Y →L[ℝ] Y) (u : Y) : Y := C u - C (σ (-(E (σ.adjoint (C u)))))

/-- The continuous lower-order term for a spatial phase and a source depending
on both the field and the time-profile parameter. -/
def field (C E : Y →L[ℝ] Y) (σ : W →L[ℝ] Y →L[ℝ] Y) (h : C(W × Z,Y)) : C(W × Z,Y) :=
  ⟨fun z => CoulombForcing.lower C E (σ z.1) (h z),by
    have cs : Continuous (fun z : W × Z => σ z.1) := σ.continuous.comp continuous_fst
    have ca : Continuous (fun z : W × Z => (σ z.1).adjoint) := ContinuousLinearMap.adjoint.continuous.comp cs
    exact C.continuous.comp (h.continuous.sub (cs.clm_apply (E.continuous.comp (h.continuous.add
      (ca.clm_apply (h.continuous.sub (C.continuous.comp h.continuous)))))))⟩

/-- All finite correction fields have a common Lipschitz bound on a compact
observation set. The two cutoffs can be chosen independently. -/
theorem field_bounds (C E : ℕ → Y →L[ℝ] Y) (bc : ∀ n, ‖C n‖ ≤ 1) (be : ∀ n, ‖E n‖ ≤ 1)
    (σ : W →L[ℝ] Y →L[ℝ] Y) (h : C(W × Z,Y)) {U : Set W} {S : Set Z}
    (hU : IsCompact U) (hS : IsCompact S) {D : ℝ≥0} (lip : LipschitzOnWith D h (U ×ˢ S)) :
    FamilyBounds.Bounds (U ×ˢ S) (fun n => ⇑(field (C n) (E n) σ h)) := by
  have cs : Continuous (fun z : W × Z => σ z.1) := σ.continuous.comp continuous_fst
  obtain ⟨M,hm⟩ := (hU.prod hS).exists_bound_of_continuousOn cs.continuousOn
  obtain ⟨B,hb⟩ := (hU.prod hS).exists_bound_of_continuousOn h.continuous.continuousOn
  have bs : FamilyBounds.Bounds (U ×ˢ S) (fun _ (z : W × Z) => σ z.1) :=
    FamilyBounds.const_family (B := M.toNNReal) (fun z hz => (hm z hz).trans (Real.le_coe_toNNReal _))
      (σ.lipschitzWith.comp LipschitzWith.prod_fst).lipschitzOnWith
  have bh : FamilyBounds.Bounds (U ×ˢ S) (fun _ => ⇑h) :=
    FamilyBounds.const_family (B := B.toNNReal) (fun z hz => (hb z hz).trans (Real.le_coe_toNNReal _)) lip
  exact CoulombForcing.uniform_bounds C E bc be _ _ bs bh

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : V →ₗ[ℝ] V}
  (b : DiscreteSpectral.Resolution A) (F : Completion V ≃ₗᵢ[ℝ] Y)

/-- A sequence of entire corrected finite Coulomb trajectories in a fixed
graph ball has a subsequence converging locally uniformly in graph norm.
A measured Morse error may vary with the cutoff and need not annihilate the
gauge directions. Its limit vanishes in the exact strong equation. -/
theorem compact_with_error (hA : A.IsSymmetric) (hJ : IsCompactOperator (GraphHilbert.inclusion A))
    (L : GraphHilbert.Space A →L[ℝ] W) (hL : IsCompactOperator L)
    {B : ℝ} (hB : 0 ≤ B) (interp : ∀ x, ‖L x‖^4 ≤ B*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop)
    (C E : ℕ → Y →L[ℝ] Y) (C₀ E₀ : Y →L[ℝ] Y) (bc : ∀ n, ‖C n‖ ≤ 1) (be : ∀ n, ‖E n‖ ≤ 1)
    (cC : ∀ y, Tendsto (fun n => C n y) atTop (𝓝 (C₀ y))) (cE : ∀ y, Tendsto (fun n => E n y) atTop (𝓝 (E₀ y)))
    (trial : ∀ n y, C n y ∈ Galerkin.target b F (cut n))
    (p : ℕ → C(ℝ,Z)) (p₀ : C(ℝ,Z)) (hp : Tendsto p atTop (𝓝 p₀)) {D : ℝ≥0}
    (lp : ∀ n, LipschitzWith D (p n)) {S : Set Z} (hS : IsCompact S) (inS : ∀ n t, p n t ∈ S)
    (σ : W →L[ℝ] Y →L[ℝ] Y) (h : C(W × Z,Y))
    (lip : ∀ U : Set W, IsCompact U → ∃ K : ℝ≥0, LipschitzOnWith K h (U ×ˢ S))
    (x : ℕ → ℝ → GraphHilbert.Space A) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R)
    (modes : ∀ n t, x n t ∈ Galerkin.modes b (cut n))
    (ca : ∀ n t, C n (F (GraphHilbert.action A (x n t))) = F (GraphHilbert.action A (x n t)))
    (ea : ∀ n t, E n (F (GraphHilbert.action A (x n t))) = 0)
    (self : ∀ n, (E n).adjoint = E n)
    (horizontal : ∀ n t y, ⟪F (GraphHilbert.action A (x n t)) + h (L (x n t),p n t),
      E n y + σ (L (x n t)) (E n y)⟫ = 0)
    (e : ℕ → C(ℝ,Y)) (vanish : TendstoUniformly (fun n => ⇑(e n)) (fun _ => 0) atTop)
    {D₁ : ℝ≥0} (le : ∀ n, LipschitzWith D₁ (e n)) {V₁ : Set Y} (hV : IsCompact V₁)
    (inV : ∀ n t, e n t ∈ V₁) (inMode : ∀ n t, e n t ∈ Galerkin.target b F (cut n))
    (vel : ∀ n t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(tangent (C n) (E n) (σ (L (x n t))) (F (GraphHilbert.action A (x n t)) + h (L (x n t),p n t)) + e n t)) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,GraphHilbert.Space A)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (x ∘ φ) v atTop K) ∧
      ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (v s)))
        (-(F (GraphHilbert.action A (v t)) + field C₀ E₀ σ h (L (v t),p₀ t))) t := by
  obtain ⟨hp',lp'⟩ := perturbed_profiles p p₀ hp e vanish lp le
  let f (n : ℕ) := field (C n) (E n) σ h
  let f₀ := field C₀ E₀ σ h
  obtain ⟨φ,v,mono,bv,cv,der⟩ := NonlinearWindows.compact b F hA hJ L hL hB interp cut hcut
    (fun n => (p n).prodMk (e n)) (p₀.prodMk (0 : C(ℝ,Y))) hp' lp'
    (hS.prod hV) (fun n t => ⟨inS n t,inV n t⟩)
    (fun n => sourceWithError (f n)) (sourceWithError f₀) (x := x) (R := R)
    (fun U hU => by
      obtain ⟨K,hK⟩ := lip U hU
      obtain ⟨J,hJ⟩ := (field_bounds C E bc be σ h hU hS hK).modulus
      exact ⟨J+1,fun n => sourceWithError_lipschitz (f n) V₁ (hJ n)⟩)
    (fun w z hz => by
      have contraction (P : ℕ → Y →L[ℝ] Y) (hb : ∀ n, ‖P n‖ ≤ 1) (n : ℕ) (y : Y) : ‖P n y‖ ≤ ‖y‖ :=
        ((P n).le_opNorm y).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hb n) (norm_nonneg y))
      exact ((CoulombForcing.limit C E C₀ E₀ (contraction C bc) (contraction E be) cC cE tendsto_id
        (σ₀ := σ w) tendsto_const_nhds (h₀ := h (w,z.1)) tendsto_const_nhds)).add_const z.2)
    hR bound modes (fun n t => by
    have identity := CoulombForcing.gauge (E n) _ (self n) _ (horizontal n t)
    have eqn := CoulombForcing.tangent_eq (C n) (E n) _ _ _ (ca n t) (ea n t) identity
    have mem := (Galerkin.target b F (cut n)).add_mem (Galerkin.action_mem_target b F (cut n) (modes n t))
      (trial n (h (L (x n t),p n t) - σ (L (x n t)) (CoulombForcing.scalar (C n) (E n)
        (σ (L (x n t))) (h (L (x n t),p n t)))))
    have mem' : F (GraphHilbert.action A (x n t)) + field (C n) (E n) σ h (L (x n t),p n t)
        ∈ Galerkin.target b F (cut n) := mem
    have allMem := (Galerkin.target b F (cut n)).add_mem mem' (inMode n t)
    change HasDerivAt _ (-(Galerkin.projection b F (cut n)
      (F (GraphHilbert.action A (x n t))+(f n (L (x n t),p n t)+e n t)))) t
    rw [←add_assoc,Galerkin.projection,Submodule.starProjection_eq_self_iff.mpr allMem]
    change HasDerivAt _ (-((F (GraphHilbert.action A (x n t)) +
      CoulombForcing.lower (C n) (E n) (σ (L (x n t))) (h (L (x n t),p n t)))+e n t)) t
    rw [←eqn]
    exact vel n t)
  refine ⟨φ,v,mono,bv,cv,fun t => (der t).congr_deriv ?_⟩
  change -(F (GraphHilbert.action A (v t))+(f₀ (L (v t),p₀ t)+0)) = _
  rw [add_zero]

/-- A sequence of entire corrected finite Coulomb trajectories in a fixed
graph ball has a subsequence converging locally uniformly in graph norm.
The limit satisfies the exact strong Coulomb equation with the limiting profile. -/
theorem compact (hA : A.IsSymmetric) (hJ : IsCompactOperator (GraphHilbert.inclusion A))
    (L : GraphHilbert.Space A →L[ℝ] W) (hL : IsCompactOperator L)
    {B : ℝ} (hB : 0 ≤ B) (interp : ∀ x, ‖L x‖^4 ≤ B*‖F (GraphHilbert.inclusion A x)‖*‖x‖^3)
    (cut : ℕ → ℕ) (hcut : Tendsto cut atTop atTop)
    (C E : ℕ → Y →L[ℝ] Y) (C₀ E₀ : Y →L[ℝ] Y) (bc : ∀ n, ‖C n‖ ≤ 1) (be : ∀ n, ‖E n‖ ≤ 1)
    (cC : ∀ y, Tendsto (fun n => C n y) atTop (𝓝 (C₀ y))) (cE : ∀ y, Tendsto (fun n => E n y) atTop (𝓝 (E₀ y)))
    (trial : ∀ n y, C n y ∈ Galerkin.target b F (cut n))
    (p : ℕ → C(ℝ,Z)) (p₀ : C(ℝ,Z)) (hp : Tendsto p atTop (𝓝 p₀)) {D : ℝ≥0}
    (lp : ∀ n, LipschitzWith D (p n)) {S : Set Z} (hS : IsCompact S) (inS : ∀ n t, p n t ∈ S)
    (σ : W →L[ℝ] Y →L[ℝ] Y) (h : C(W × Z,Y))
    (lip : ∀ U : Set W, IsCompact U → ∃ K : ℝ≥0, LipschitzOnWith K h (U ×ˢ S))
    (x : ℕ → ℝ → GraphHilbert.Space A) {R : ℝ} (hR : 0 ≤ R) (bound : ∀ n t, ‖x n t‖ ≤ R)
    (modes : ∀ n t, x n t ∈ Galerkin.modes b (cut n))
    (ca : ∀ n t, C n (F (GraphHilbert.action A (x n t))) = F (GraphHilbert.action A (x n t)))
    (ea : ∀ n t, E n (F (GraphHilbert.action A (x n t))) = 0)
    (self : ∀ n, (E n).adjoint = E n)
    (horizontal : ∀ n t y, ⟪F (GraphHilbert.action A (x n t)) + h (L (x n t),p n t),
      E n y + σ (L (x n t)) (E n y)⟫ = 0)
    (vel : ∀ n t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (x n s)))
      (-(tangent (C n) (E n) (σ (L (x n t))) (F (GraphHilbert.action A (x n t)) + h (L (x n t),p n t)))) t) :
    ∃ (φ : ℕ → ℕ) (v : C(ℝ,GraphHilbert.Space A)), StrictMono φ ∧ (∀ t, ‖v t‖ ≤ R) ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (x ∘ φ) v atTop K) ∧
      ∀ t, HasDerivAt (fun s => F (GraphHilbert.inclusion A (v s)))
        (-(F (GraphHilbert.action A (v t)) + field C₀ E₀ σ h (L (v t),p₀ t))) t := by
  apply compact_with_error b F hA hJ L hL hB interp cut hcut C E C₀ E₀ bc be cC cE trial
    p p₀ hp lp hS inS σ h lip x hR bound modes ca ea self horizontal
    (fun _ => (0 : C(ℝ,Y))) (Metric.tendstoUniformly_iff.mpr (fun ε he => Eventually.of_forall (fun _ _ => by simpa only [ContinuousMap.zero_apply,dist_self] using he))) (D₁ := 0) (fun _ => LipschitzWith.const' (0:Y))
    (isCompact_singleton (x := (0:Y))) (fun _ _ => Set.mem_singleton _) (fun n _ => (Galerkin.target b F (cut n)).zero_mem)
  intro n t
  simpa only [ContinuousMap.zero_apply,add_zero] using vel n t

end Submission.Obl.Weinstein__cofinalCoulombWallCrossings.CorrectedFlowLimit
