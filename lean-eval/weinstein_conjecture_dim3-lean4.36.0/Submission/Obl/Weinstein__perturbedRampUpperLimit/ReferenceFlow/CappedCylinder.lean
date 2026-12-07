-- Adapted from this LOT tree, o058/x0146 at fb4a70a, CappedCylinder.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CappedSource
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.ResidualLimit

/-! # Weak cylinder limits for monopole fields with bounded spinors -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CappedCylinder

open Submission.Lib.FramedHessianL2
open Submission.Obl.Weinstein__irreducibleSliceProjectionChart.VariationHilbert
open Filter Set MeasureTheory Metric CappedSource
open scoped Topology Interval NNReal

variable {M : Type*} [MeasurableSpace M] (μ : Measure M) (S : ℝ≥0)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Y" => Lp Fiber 2 μ

/-- Integrating the spinor-cap bound reduces compactness of the spatial and temporal
elliptic parts to physical mass and squared defect. -/
private theorem residual_bound (J T : X →L[ℝ] Y) (x : ℕ → C(ℝ,X)) (v e : ℕ → C(ℝ,Y))
    (p : C(ℝ,Y)) (spin : ∀ n t, J (x n t) ∈ cap μ S)
    (eqn : ∀ n t, v n t = -(T (x n t) + (pair μ S ⟨J (x n t),spin n t⟩ (J (x n t)) + p t))+e n t)
    (mass : ∀ a b : ℝ, a ≤ b → ∃ C, ∀ n, (∫ t in a..b, ‖J (x n t)‖^2) ≤ C)
    (small : ∀ a b : ℝ, a ≤ b → Tendsto (fun n => ∫ t in a..b, ‖e n t‖^2) atTop (𝓝 0)) (s : ℝ) :
    ∃ D, ∀ n, (∫ t in s-1..s+2, ‖J (x n t)‖^2+‖v n t+T (x n t)‖^2) ≤ D := by
  let a := s-1
  let b := s+2
  have hab : a ≤ b := by dsimp [a,b]; linarith
  let c := ‖quadraticFiber‖ * (S:ℝ)
  have hc : 0 ≤ c := mul_nonneg (norm_nonneg quadraticFiber) S.property
  obtain ⟨C,hC⟩ := mass a b hab
  obtain ⟨D,hD⟩ := (small a b hab).bddAbove_range
  let P := ∫ t in a..b, ‖p t‖^2
  refine ⟨(1+4*c^2)*C+4*P+4*D,fun n => ?_⟩
  let j (t : ℝ) := ‖J (x n t)‖
  have cj : Continuous j := (J.continuous.comp (x n).continuous).norm
  have cv : Continuous (fun t => v n t+T (x n t)) := (v n).continuous.add (T.continuous.comp (x n).continuous)
  have cp := p.continuous.norm.pow 2
  have ce := (e n).continuous.norm.pow 2
  have cm := cj.pow 2
  have cst : 0 ≤ 1+4*c^2 := by positivity
  have bound (t : ℝ) : j t ^2 + ‖v n t+T (x n t)‖^2 ≤ (1+4*c^2)*j t^2+4*‖p t‖^2+4*‖e n t‖^2 := by
    let Q := pair μ S ⟨J (x n t),spin n t⟩ (J (x n t))
    have hq : ‖Q‖ ≤ c*j t := norm_pair μ S _ _
    have he : v n t+T (x n t) = e n t-(Q+p t) := by rw [eqn]; dsimp only [Q]; abel
    have h : ‖v n t+T (x n t)‖ ≤ c*j t + ‖p t‖ + ‖e n t‖ := by
      rw [he]
      linarith only [norm_sub_le (e n t) (Q+p t),norm_add_le Q (p t),hq]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (c*j t-‖p t‖),
      sq_nonneg (c*j t+‖p t‖-‖e n t‖),sq_nonneg ‖e n t‖]
  change (∫ t in a..b, j t^2+‖v n t+T (x n t)‖^2) ≤ _
  apply (intervalIntegral.integral_mono_on hab ((cm.add (cv.norm.pow 2)).intervalIntegrable ..)
    ((((continuous_const.mul cm).add (continuous_const.mul cp)).add (continuous_const.mul ce)).intervalIntegrable ..)
    (fun t _ => bound t)).trans
  change (∫ t in a..b, (1+4*c^2)*j t^2+4*‖p t‖^2+4*‖e n t‖^2) ≤ _
  rw [intervalIntegral.integral_add (f := fun t => (1+4*c^2)*j t^2+4*‖p t‖^2) (g := fun t => 4*‖e n t‖^2)
    (((continuous_const.mul cm).add (continuous_const.mul cp)).intervalIntegrable ..)
    ((continuous_const.mul ce).intervalIntegrable ..),intervalIntegral.integral_add
    (f := fun t => (1+4*c^2)*j t^2) (g := fun t => 4*‖p t‖^2)
    ((continuous_const.mul cm).intervalIntegrable ..) ((continuous_const.mul cp).intervalIntegrable ..)]
  simp only [intervalIntegral.integral_const_mul]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hC n) cst) le_rfl) <|
    mul_le_mul_of_nonneg_left (hD (mem_range_self n)) (by norm_num)

/-- Strong convergence locally in time on the spinor cap, with simultaneous passage
to the actual quadratic monopole equation against all graph tests. -/
theorem compact_weak (J T : X →L[ℝ] Y) (green : ∀ w x, inner ℝ (J w) (T x) = inner ℝ (T w) (J x))
    (cJ : IsCompactOperator J) (graph : ∀ w, ‖w‖^2 = ‖J w‖^2+‖T w‖^2)
    (x : ℕ → C(ℝ,X)) (v e : ℕ → C(ℝ,Y)) (p : C(ℝ,Y)) (spin : ∀ n t, J (x n t) ∈ cap μ S)
    (dx : ∀ n t, HasDerivAt (fun s => J (x n s)) (v n t) t)
    (eqn : ∀ n t, v n t = -(T (x n t) + (pair μ S ⟨J (x n t),spin n t⟩ (J (x n t)) + p t))+e n t)
    (mass : ∀ a b : ℝ, a ≤ b → ∃ C, ∀ n, (∫ t in a..b, ‖J (x n t)‖^2) ≤ C)
    (small : ∀ a b : ℝ, a ≤ b → Tendsto (fun n => ∫ t in a..b, ‖e n t‖^2) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (u : C(ℝ,cap μ S)), StrictMono φ ∧
      (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn (fun n s => J (x (φ n) s)) (fun s => (u s).val) atTop K) ∧
      ∀ w t, HasDerivAt (fun s => inner ℝ (J w) (u s).val)
        (-(inner ℝ (T w) (u t).val + inner ℝ (J w) (pair μ S (u t) (u t).val + p t))) t := by
  obtain ⟨_,φ,y,hφ,hy⟩ := LocalFlowEnergy.compact J T green cJ graph x v dx
    (residual_bound μ S J T x v e p spin eqn mass small)
  have mem (s : ℝ) : y s ∈ cap μ S := (closed_cap μ S).mem_of_tendsto
    ((hy {s} isCompact_singleton).tendsto_at (mem_singleton s)) (.of_forall fun n => spin (φ n) s)
  let u : C(ℝ,cap μ S) := ⟨fun s => ⟨y s,mem s⟩,y.continuous.subtype_mk _⟩
  let z (n : ℕ) : C(ℝ,cap μ S) := ⟨fun s => ⟨J (x (φ n) s),spin (φ n) s⟩,
    (J.continuous.comp (x (φ n)).continuous).subtype_mk _⟩
  have zu : Tendsto z atTop (𝓝 u) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro K hK
    have hdist := Metric.tendstoUniformlyOn_iff.mp (hy K hK)
    exact Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => hdist ε hε)
  let Q : C(cap μ S,Y) := ⟨fun a => pair μ S a a.val,continuous_quadratic μ S⟩
  have lim := ((Q.continuous_postcomp.tendsto u).comp zu).add_const p
  refine ⟨φ,u,hφ,hy,fun w t => ?_⟩
  exact ResidualLimit.weak J T green (x ∘ φ) (fun n => Q.comp (z n)+p) (e ∘ φ) y (Q.comp u+p)
    (fun n s => (dx (φ n) s).congr_deriv (eqn (φ n) s)) hy
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp lim)
    (fun a b hab => (small a b hab).comp hφ.tendsto_atTop) w t

end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.CappedCylinder
