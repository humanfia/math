-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Inverse/UniformCurveInjectivity.lean, DifferentialGeometry/Topology/Circle/Logarithm.lean, DifferentialGeometry/Topology/FixedPoint/PlanarDisk.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/InvariantDiskFlow.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Submission.DG.Topology.Compactness.UniformBounds
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Dynamics.Flow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Inverse/UniformCurveInjectivity.lean ======
section


noncomputable section
open Set Filter Topology

namespace DifferentialGeometry.Analysis

theorem exists_uniform_injOn_of_continuous_deriv
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set P} (hK : IsCompact K) {γ dγ : P → ℝ → E}
    (hdγ : Continuous (fun q : P × ℝ ↦ dγ q.1 q.2))
    (hderiv : ∀ p ∈ K, ∀ t, HasDerivAt (γ p) (dγ p t) t)
    (hzero : ∀ p ∈ K, dγ p 0 ≠ 0) :
    ∃ ε > 0, ∀ p ∈ K, InjOn (γ p) (Icc (-ε) ε) := by
  let D : P × ℝ → ℝ := fun q ↦ inner ℝ (dγ q.1 0) (dγ q.1 q.2)
  have hD : Continuous D :=
    (hdγ.comp (continuous_fst.prodMk continuous_const)).inner hdγ
  have hpos (p : P) (hp : p ∈ K) : 0 < D (p, 0) :=
    real_inner_self_pos.mpr (hzero p hp)
  obtain ⟨m, hm, V, hV, hbound⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_pos_uniform_lower_bound hK
      (fun _ _ ↦ hD.continuousAt) hpos
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨r / 2, half_pos hr, fun p hp ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ inner ℝ (dγ p 0) (γ p t)
  have hf (t : ℝ) : HasDerivAt f (D (p, t)) t := by
    simpa only [D, inner_zero_left, add_zero] using
      (hasDerivAt_const t (dγ p 0)).inner ℝ (hderiv p hp t)
  have hmono : StrictMonoOn f (Icc (-(r / 2)) (r / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt)
    intro t ht
    rw [(hf t).deriv]
    apply hm.trans_le (hbound p hp t (hrV ?_))
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    have ht' : t ∈ Icc (-(r / 2)) (r / 2) := interior_subset ht
    exact (abs_le.mpr ht').trans_lt (half_lt_self hr)
  intro s hs t ht he
  exact hmono.injOn hs ht (congrArg (fun z ↦ inner ℝ (dγ p 0) z) he)

theorem exists_uniform_injOn_of_continuous_deriv_on_Icc
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set P} (hK : IsCompact K) {γ dγ : P → ℝ → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hdγ : ContinuousOn (fun q : P × ℝ ↦ dγ q.1 q.2) (K ×ˢ Icc 0 ρ))
    (hderiv : ∀ p ∈ K, ∀ t ∈ Icc 0 ρ, HasDerivWithinAt (γ p) (dγ p t) (Icc 0 ρ) t)
    (hzero : ∀ p ∈ K, dγ p 0 ≠ 0) :
    ∃ ε > 0, ε ≤ ρ ∧ ∀ p ∈ K, InjOn (γ p) (Icc 0 ε) := by
  let D : P × ℝ → ℝ := fun q ↦ inner ℝ (dγ q.1 0) (dγ q.1 q.2)
  have hd₀ : ContinuousOn (fun q : P × ℝ ↦ dγ q.1 0) (K ×ˢ Icc 0 ρ) :=
    hdγ.comp (continuous_fst.prodMk continuous_const).continuousOn
      (fun _ hq ↦ ⟨hq.1, le_rfl, hρ.le⟩)
  have hD : ContinuousOn D (K ×ˢ Icc 0 ρ) := hd₀.inner hdγ
  obtain ⟨ε, hε, hερ, m, hm, hbound⟩ :=
    DifferentialGeometry.Topology.Compactness.exists_pos_uniform_lower_bound_on_Icc hK hρ hD
      (fun p hp ↦ real_inner_self_pos.mpr (hzero p hp))
  refine ⟨ε, hε, hερ, fun p hp ↦ ?_⟩
  let f : ℝ → ℝ := fun t ↦ inner ℝ (dγ p 0) (γ p t)
  have hsub : Icc (0 : ℝ) ε ⊆ Icc 0 ρ := Icc_subset_Icc_right hερ
  have hf (t : ℝ) (ht : t ∈ Icc 0 ε) : HasDerivWithinAt f (D (p, t)) (Icc 0 ε) t := by
    have he := (hasDerivAt_const t (dγ p 0)).hasDerivWithinAt.inner ℝ
      (hderiv p hp t (hsub ht))
    simpa only [D, inner_zero_left, add_zero] using he.mono hsub
  have hmono : StrictMonoOn f (Icc 0 ε) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (fun t ht ↦ (hf t ht).continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset)
      (fun t ht ↦ hm.trans_le (hbound p hp t (interior_subset ht)))
  intro s hs t ht he
  exact hmono.injOn hs ht (congrArg (fun z ↦ inner ℝ (dγ p 0) z) he)

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Inverse/UniformCurveInjectivity.lean ======

-- ====== begin DifferentialGeometry/Topology/Circle/Logarithm.lean ======
section


namespace DifferentialGeometry.Topology.Circle

theorem not_exists_continuous_logarithm :
    ¬ ∃ g : C(_root_.Circle, ℂ), ∀ z, Complex.exp (g z) = (z : ℂ) := by
  rintro ⟨g, hg⟩
  let a : ℝ → ℂ := fun t ↦ g (_root_.Circle.exp t) - g 1
  let b : ℝ → ℂ := fun t ↦ (t : ℂ) * Complex.I
  have ha : Continuous a := by dsimp [a]; fun_prop
  have hb : Continuous b := by dsimp [b]; fun_prop
  have he : (fun z ↦ (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘ a =
      (fun z ↦ (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0})) ∘ b := by
    funext t
    apply Subtype.ext
    change Complex.exp (a t) = Complex.exp (b t)
    dsimp only [a, b]
    rw [Complex.exp_sub, hg, hg]
    simp only [_root_.Circle.coe_one, div_one, _root_.Circle.coe_exp]
  have heq := Complex.isCoveringMap_exp.eq_of_comp_eq ha hb he 0 (by simp [a, b])
  have hperiod := congrFun heq (2 * Real.pi)
  have hzero : (0 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    simpa only [a, b, _root_.Circle.exp_two_pi, sub_self] using hperiod
  have him := congrArg Complex.im hzero
  simp only [Complex.zero_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero] at him
  linarith [Real.pi_pos]

end DifferentialGeometry.Topology.Circle
end
-- ====== end DifferentialGeometry/Topology/Circle/Logarithm.lean ======

-- ====== begin DifferentialGeometry/Topology/FixedPoint/PlanarDisk.lean ======
section


noncomputable section
open Set Metric

namespace DifferentialGeometry.Topology.FixedPoint

theorem exists_zero_of_pos_radial_boundary
    (f : C(closedBall (0 : ℂ) 1, ℂ))
    (hboundary : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      0 < (star (z : ℂ) * f z).re) : ∃ z, f z = 0 := by
  by_contra h
  push Not at h
  let D := closedBall (0 : ℂ) 1
  let : ContractibleSpace D := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    ⟨0, by simp⟩
  let : LocallyPathConnectedSpace D := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let z₀ : D := ⟨0, by simp [D]⟩
  let F : C(D, {z : ℂ // z ≠ 0}) := ⟨fun z ↦ ⟨f z, h z⟩, f.continuous.subtype_mk _⟩
  obtain ⟨g, ⟨_, hg⟩, _⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    F z₀ (Complex.log (f z₀)) (Subtype.ext (Complex.exp_log (h z₀)))
  have hexp (z : D) : Complex.exp (g z) = f z :=
    congrArg Subtype.val (congrFun hg z)
  have hι (z : _root_.Circle) : (z : ℂ) ∈ D := by
    simpa only [D, mem_closedBall, dist_zero_right] using z.norm_coe.le
  let ι : C(_root_.Circle, D) :=
    ⟨fun z ↦ ⟨z, hι z⟩, continuous_subtype_val.subtype_mk hι⟩
  let q : _root_.Circle → ℂ := fun z ↦ star (z : ℂ) * f (ι z)
  have hq : Continuous q := continuous_subtype_val.star.mul (f.continuous.comp ι.continuous)
  have hqpos (z : _root_.Circle) : 0 < (q z).re := hboundary (ι z) z.norm_coe
  have hqslit (z : _root_.Circle) : q z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (hqpos z))
  apply DifferentialGeometry.Topology.Circle.not_exists_continuous_logarithm
  refine ⟨⟨fun z ↦ g (ι z) - Complex.log (q z),
    (g.continuous.comp ι.continuous).sub (hq.clog hqslit)⟩, fun z ↦ ?_⟩
  change Complex.exp (g (ι z) - Complex.log (q z)) = (z : ℂ)
  rw [Complex.exp_sub, hexp, Complex.exp_log (Complex.slitPlane_ne_zero (hqslit z))]
  apply (div_eq_iff (Complex.slitPlane_ne_zero (hqslit z))).mpr
  have hunit : (z : ℂ) * star (z : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, _root_.Circle.normSq_coe, Complex.ofReal_one]
  dsimp only [q]
  rw [← mul_assoc, hunit, one_mul]

private theorem exists_fixedPoint_closed_unitDisk_aux
    (f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : ∃ z, f z = z := by
  by_contra h
  push Not at h
  let g : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ (z : ℂ) - (f z : ℂ),
      continuous_subtype_val.sub (continuous_subtype_val.comp f.continuous)⟩
  have hboundary (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
      0 < (star (z : ℂ) * g z).re := by
    have hznorm : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz, one_pow]
    have hwle : ‖(f z : ℂ)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using (f z).property
    have hwnorm : Complex.normSq (f z : ℂ) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg (f z : ℂ)]
    have hdiff : 0 < Complex.normSq ((z : ℂ) - (f z : ℂ)) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr (fun he ↦ h z (Subtype.ext he.symm)))
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hznorm hwnorm hdiff
    change 0 < (star (z : ℂ) * ((z : ℂ) - (f z : ℂ))).re
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    nlinarith
  obtain ⟨z, hz⟩ := exists_zero_of_pos_radial_boundary g hboundary
  exact h z (Subtype.ext (sub_eq_zero.mp hz).symm)

theorem exists_fixedPoint_closedBall (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (f : C(closedBall c r, closedBall c r)) : ∃ z, f z = z := by
  rcases hr.eq_or_lt with hzero | hr
  · subst r
    let z : closedBall c 0 := ⟨c, by simp⟩
    refine ⟨z, Subtype.ext ?_⟩
    change (f z : ℂ) = c
    simpa only [mem_closedBall, dist_le_zero] using (f z).property
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have ha (z : closedBall (0 : ℂ) 1) : c + (r : ℂ) * (z : ℂ) ∈ closedBall c r := by
    have hz : ‖(z : ℂ)‖ ≤ 1 := by
      simpa only [mem_closedBall, dist_zero_right] using z.property
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hr.le
  let a : C(closedBall (0 : ℂ) 1, closedBall c r) :=
    ⟨fun z ↦ ⟨c + (r : ℂ) * (z : ℂ), ha z⟩, by fun_prop⟩
  have hb (y : closedBall c r) : ((y : ℂ) - c) / (r : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    have hy : ‖(y : ℂ) - c‖ ≤ r := by
      simpa only [mem_closedBall, dist_eq_norm] using y.property
    rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact (div_le_one hr).mpr hy
  let b : C(closedBall c r, closedBall (0 : ℂ) 1) :=
    ⟨fun y ↦ ⟨((y : ℂ) - c) / (r : ℂ), hb y⟩, by fun_prop⟩
  have hab (y : closedBall c r) : a (b y) = y := by
    apply Subtype.ext
    change c + (r : ℂ) * (((y : ℂ) - c) / (r : ℂ)) = (y : ℂ)
    field_simp
    ring
  obtain ⟨z, hz⟩ := exists_fixedPoint_closed_unitDisk_aux (b.comp (f.comp a))
  exact ⟨a z, (hab (f (a z))).symm.trans (congrArg a hz)⟩

theorem exists_fixedPoint_closed_unitDisk
    (f : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)) : ∃ z, f z = z :=
  exists_fixedPoint_closedBall 0 zero_le_one f

end DifferentialGeometry.Topology.FixedPoint
end
end
-- ====== end DifferentialGeometry/Topology/FixedPoint/PlanarDisk.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/InvariantDiskFlow.lean ======
section


noncomputable section
open Set Metric

namespace DifferentialGeometry.Analysis

theorem exists_zero_of_forward_invariant_disk
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (e : closedBall (0 : ℂ) 1 ≃ₜ K) (φ : _root_.Flow ℝ E)
    {v : E → E} (hv : ContinuousOn v K) (hK : IsForwardInvariant φ K)
    (hderiv : ∀ x ∈ K, ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ φ s x) (v (φ t x)) (Ici 0) t) :
    ∃ x ∈ K, v x = 0 := by
  by_contra h
  push Not at h
  let : CompactSpace K := e.compactSpace
  have hd : ContinuousOn (fun q : K × ℝ ↦ v (φ q.2 q.1)) (univ ×ˢ Icc 0 1) :=
    hv.comp (φ.continuous continuous_snd
      (continuous_subtype_val.comp continuous_fst)).continuousOn
      (fun q hq ↦ hK hq.2.1 q.1.property)
  obtain ⟨ε, hε, _, hinj⟩ := exists_uniform_injOn_of_continuous_deriv_on_Icc
    (K := (univ : Set K)) isCompact_univ
    (γ := fun x t ↦ φ t x) (dγ := fun x t ↦ v (φ t x)) zero_lt_one hd
    (fun x _ t ht ↦ (hderiv x x.property t ht.1).mono Icc_subset_Ici_self)
    (fun x _ ↦ by simpa only [φ.map_zero_apply] using h x x.property)
  let t := ε / 2
  have ht : 0 ≤ t := (half_pos hε).le
  let f : C(K, K) :=
    ⟨fun x ↦ ⟨φ t x, hK ht x.property⟩,
      (φ.continuous continuous_const continuous_subtype_val).subtype_mk _⟩
  let a : C(closedBall (0 : ℂ) 1, K) := ⟨e, e.continuous⟩
  let b : C(K, closedBall (0 : ℂ) 1) := ⟨e.symm, e.symm.continuous⟩
  obtain ⟨z, hz⟩ := DifferentialGeometry.Topology.FixedPoint.exists_fixedPoint_closed_unitDisk
    (b.comp (f.comp a))
  have hfix : f (e z) = e z := by
    have he := congrArg e hz
    simpa only [a, b, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      e.apply_symm_apply] using he
  have heq : φ t (e z) = φ 0 (e z) := by
    rw [φ.map_zero_apply]
    exact congrArg Subtype.val hfix
  have htzero : t = 0 := hinj (e z) (mem_univ _)
    (by constructor <;> dsimp [t] <;> linarith)
    (by constructor <;> linarith) heq
  exact (half_pos hε).ne' htzero

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/InvariantDiskFlow.lean ======
