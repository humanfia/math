import Mathlib
import Submission.Vendor.LeanPool.NavierStokesAndEuler.Euler.SmoothFlowJacobian
import Submission.Vendor.LeanPool.NavierStokesAndEuler.Euler.SmoothFlowJets

/-!
Euclidean ODE input for the DeTurck gauge: a smooth family with a common
compact spatial support supplies the bounded-field interface in LeanPool.
Its flow maps are genuine diffeomorphisms with the stated time derivative.
-/

open scoped Manifold ContDiff BoundedContinuousFunction Topology

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
namespace EuclideanGauge

section CompactSupport

variable {K E V : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
  [NormedAddCommGroup V]

/-- A continuous family with common compact support is continuous in the
uniform norm, not merely pointwise continuous. -/
noncomputable def compactSupportFamily
    (f : K → E → V) (hf : Continuous (Function.uncurry f))
    (S : Set E) (hS : IsCompact S) (hsupp : ∀ t, Function.support (f t) ⊆ S) :
    C(K, E →ᵇ V) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let r : C(K, C(S, V)) :=
    (⟨fun p : K × S => f p.1 p.2,
      hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩ :
      C(K × S, V)).curry
  let B : K → E →ᵇ V := fun t =>
    BoundedContinuousFunction.ofNormedAddCommGroup (f t)
      (hf.comp (continuous_const.prodMk continuous_id)) ‖r t‖ (fun x => by
        by_cases hx : x ∈ S
        · exact (r t).norm_coe_le_norm ⟨x, hx⟩
        · have ht : f t x = 0 := Function.notMem_support.mp (fun h => hx (hsupp t h))
          rw [ht, norm_zero]
          exact norm_nonneg _)
  have hdist (t s : K) : dist (B t) (B s) ≤ dist (r t) (r s) := by
    apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
    intro x
    by_cases hx : x ∈ S
    · exact ContinuousMap.dist_apply_le_dist (f := r t) (g := r s) ⟨x, hx⟩
    · have ht : f t x = 0 := Function.notMem_support.mp (fun h => hx (hsupp t h))
      have hs : f s x = 0 := Function.notMem_support.mp (fun h => hx (hsupp s h))
      change dist (f t x) (f s x) ≤ _
      rw [ht, hs, dist_self]
      exact dist_nonneg
  refine ⟨B, continuous_iff_continuousAt.mpr fun t => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact (Metric.tendsto_nhds.mp (r.continuous.continuousAt) ε hε).mono
    (fun s hs => (hdist s t).trans_lt hs)

@[simp] lemma compactSupportFamily_apply
    (f : K → E → V) (hf : Continuous (Function.uncurry f))
    (S : Set E) (hS : IsCompact S) (hsupp : ∀ t, Function.support (f t) ⊆ S)
    (t : K) (x : E) : compactSupportFamily f hf S hS hsupp t x = f t x := rfl

end CompactSupport

section SmoothField

universe u

variable {K E V : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Common compact support and joint continuity of all spatial derivatives
turn an ordinary smooth family into the bounded time-field interface. -/
noncomputable def compactSmoothField
    (f : K → E → V) (hf : Continuous (Function.uncurry f))
    (hsmooth : ∀ t, ContDiff ℝ ∞ (f t))
    (hjet : ∀ n : ℕ, Continuous (fun p : K × E => iteratedFDeriv ℝ n (f p.1) p.2))
    (S : Set E) (hS : IsCompact S) (hsupp : ∀ t, Function.support (f t) ⊆ S) :
    SmoothTimeField K E V where
  field := compactSupportFamily f hf S hS hsupp
  smooth := hsmooth
  jet n := compactSupportFamily (fun t => iteratedFDeriv ℝ n (f t)) (hjet n) S hS
    (fun t => (support_iteratedFDeriv_subset n).trans (closure_minimal (hsupp t) hS.isClosed))
  jet_eq _ _ _ := rfl

@[simp] lemma compactSmoothField_field
    (f : K → E → V) (hf : Continuous (Function.uncurry f))
    (hsmooth : ∀ t, ContDiff ℝ ∞ (f t))
    (hjet : ∀ n : ℕ, Continuous (fun p : K × E => iteratedFDeriv ℝ n (f p.1) p.2))
    (S : Set E) (hS : IsCompact S) (hsupp : ∀ t, Function.support (f t) ⊆ S)
    (t : K) (x : E) :
    (compactSmoothField f hf hsmooth hjet S hS hsupp).field t x = f t x := rfl

end SmoothField

section Flow

open EulerSmoothBanachFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Set.Icc (0 : ℝ) T) E E)

/-- Each fixed-time map of the actual ODE flow is a smooth diffeomorphism. -/
noncomputable def flowDiffeomorph (t : Set.Icc (0 : ℝ) T) : E ≃ₘ[ℝ] E where
  toFun := (flowData T hT A).forward t
  invFun := (flowData T hT A).backward t
  left_inv := (flowData T hT A).backward_forward t
  right_inv := (flowData T hT A).forward_backward t
  contMDiff_toFun := (forward_contDiff T hT A t).contMDiff
  contMDiff_invFun := (backward_contDiff T hT A t).contMDiff

@[simp] lemma flowDiffeomorph_apply (t : Set.Icc (0 : ℝ) T) (x : E) :
    flowDiffeomorph T hT A t x = (flowData T hT A).forward t x := rfl

@[simp] lemma flowDiffeomorph_symm_apply (t : Set.Icc (0 : ℝ) T) (x : E) :
    (flowDiffeomorph T hT A t).symm x = (flowData T hT A).backward t x := rfl

@[simp] lemma flowDiffeomorph_zero :
    flowDiffeomorph T hT A ⟨0, le_rfl, hT⟩ = Diffeomorph.refl (modelWithCornersSelf ℝ E) E ∞ := by
  ext x
  exact (flowData T hT A).forward_zero x

/-- The flow derivative on the full closed interval, including time zero. -/
lemma flow_hasDerivWithinAt (x : E) (t : Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s => (flowData T hT A).forward s x)
      (A.field t (flowDiffeomorph T hT A t x)) (Set.Icc (0 : ℝ) T) t :=
  pathFamily_hasDerivWithinAt T hT A x t

/-- Its spatial derivative is an actual continuous linear equivalence. -/
lemma flow_hasFDerivAt (x : E) (t : Set.Icc (0 : ℝ) T) :
    HasFDerivAt (flowDiffeomorph T hT A t)
      (jacobianEquiv T hT A t x : E →L[ℝ] E) x :=
  forward_hasFDerivAt_label T hT A t x

/-- A common zero of the velocity is fixed by every time map. -/
lemma flow_fixed_of_zero (x : E) (hx : ∀ t, A.field t x = 0) (s : ℝ) :
    (flowData T hT A).forward s x = x := by
  have hz (t : ℝ) : (flowData T hT A).velocity t x = 0 :=
    hx (Set.projIcc 0 T hT t)
  have h := (flowData T hT A).flow_unique 0 x (fun _ => x) (fun t => by
    rw [hz]
    exact hasDerivAt_const t x) rfl
  exact (congrFun h s).symm

/-- Localization: the time map fixes every point outside a common spatial support. -/
lemma flow_fixed_outside (U : Set E)
    (hsupp : ∀ t, Function.support (A.field t) ⊆ U) {x : E} (hx : x ∉ U) (s : ℝ) :
    (flowData T hT A).forward s x = x :=
  flow_fixed_of_zero T hT A x
    (fun t => Function.notMem_support.mp (fun h => hx (hsupp t h))) s

lemma inverse_flow_fixed_outside (U : Set E)
    (hsupp : ∀ t, Function.support (A.field t) ⊆ U) {x : E} (hx : x ∉ U)
    (t : Set.Icc (0 : ℝ) T) : (flowDiffeomorph T hT A t).symm x = x := by
  have h := congrArg (flowDiffeomorph T hT A t).symm (flow_fixed_outside T hT A U hsupp hx t)
  exact h.symm.trans ((flowDiffeomorph T hT A t).symm_apply_apply x)

/-- Both directions of the diffeomorphism preserve every set containing the
support of the velocity. This allows restriction to a coordinate domain. -/
lemma flow_mapsTo (U : Set E) (hsupp : ∀ t, Function.support (A.field t) ⊆ U)
    (t : Set.Icc (0 : ℝ) T) : Set.MapsTo (flowDiffeomorph T hT A t) U U := by
  intro x hx
  by_contra hnot
  have hfix := flow_fixed_outside T hT A U hsupp hnot t
  have heq : flowDiffeomorph T hT A t x = x :=
    (flowDiffeomorph T hT A t).injective hfix
  exact hnot (heq.symm ▸ hx)

lemma inverse_flow_mapsTo (U : Set E) (hsupp : ∀ t, Function.support (A.field t) ⊆ U)
    (t : Set.Icc (0 : ℝ) T) : Set.MapsTo (flowDiffeomorph T hT A t).symm U U := by
  intro x hx
  by_contra hnot
  have hfix := inverse_flow_fixed_outside T hT A U hsupp hnot t
  have heq : (flowDiffeomorph T hT A t).symm x = x :=
    (flowDiffeomorph T hT A t).symm.injective hfix
  exact hnot (heq.symm ▸ hx)

lemma flow_bijOn (U : Set E) (hsupp : ∀ t, Function.support (A.field t) ⊆ U)
    (t : Set.Icc (0 : ℝ) T) : Set.BijOn (flowDiffeomorph T hT A t) U U := by
  refine ⟨flow_mapsTo T hT A U hsupp t, (flowDiffeomorph T hT A t).injective.injOn, ?_⟩
  intro x hx
  exact ⟨(flowDiffeomorph T hT A t).symm x,
    inverse_flow_mapsTo T hT A U hsupp t hx, (flowDiffeomorph T hT A t).apply_symm_apply x⟩

include hT in
/-- Unbundled common-compact-support data supplies both the ODE solution and
its smooth inverse maps. No ODE solution is a premise. -/
theorem exists_compactlySupported_flow
    (f : Set.Icc (0 : ℝ) T → E → E) (hf : Continuous (Function.uncurry f))
    (hsmooth : ∀ t, ContDiff ℝ ∞ (f t))
    (hjet : ∀ n : ℕ, Continuous
      (fun p : Set.Icc (0 : ℝ) T × E => iteratedFDeriv ℝ n (f p.1) p.2))
    (S : Set E) (hS : IsCompact S) (hsupp : ∀ t, Function.support (f t) ⊆ S) :
    ∃ (F : ℝ → E → E) (Φ : Set.Icc (0 : ℝ) T → E ≃ₘ[ℝ] E),
      Continuous (Function.uncurry F) ∧ (∀ x, F 0 x = x) ∧
      (∀ (t : Set.Icc (0 : ℝ) T) x, F t x = Φ t x) ∧
      (∀ (t : Set.Icc (0 : ℝ) T) x, HasDerivWithinAt (fun s => F s x) (f t (F t x)) (Set.Icc (0 : ℝ) T) t) := by
  let A := compactSmoothField f hf hsmooth hjet S hS hsupp
  refine ⟨(flowData T hT A).forward, flowDiffeomorph T hT A,
    (flowData T hT A).forward_joint_continuous, (flowData T hT A).forward_zero,
    fun _ _ => rfl, ?_⟩
  intro t x
  exact flow_hasDerivWithinAt T hT A x t

end Flow

end EuclideanGauge
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow
