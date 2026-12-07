-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantHalfSpaceExit.lean, DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareExitTime.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.ODE.Flow.Planar.SquareFlowExit
import Submission.DG.Analysis.ODE.Flow.Planar.TransverseHittingTime

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantHalfSpaceExit.lean ======
section


noncomputable section
open Set Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_exitTime_of_constant_halfSpace
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {v : P × E → E} {γ : P × ℝ → E} {S : Set P}
    (hv : ContDiff ℝ ∞ v) (hγ : ContDiff ℝ ∞ γ)
    (ℓ : E →L[ℝ] ℝ) (c : E) {b : ℝ} (hc : 0 < ℓ c)
    (hfixed : ∀ p ∈ S, ∀ x, b ≤ ℓ x → v (p, x) = c)
    (hderiv : ∀ p ∈ S, ∀ t, HasDerivAt (fun t ↦ γ (p, t)) (v (p, γ (p, t))) t)
    (hzero : ∀ p ∈ S, ℓ (γ (p, 0)) < b)
    (hcross : ∀ p ∈ S, ∃ t : ℝ, ℓ (γ (p, t)) = b) :
    ∃ τ : P → ℝ, ContDiffOn ℝ ∞ τ S ∧
      (∀ p ∈ S, 0 < τ p) ∧
      (∀ p ∈ S, ℓ (γ (p, τ p)) = b) ∧
      (∀ p ∈ S, ∀ t, ℓ (γ (p, t)) = b → t = τ p) ∧
      ∀ p ∈ S, ∀ s : ℝ, 0 ≤ s → γ (p, τ p + s) = γ (p, τ p) + s • c := by
  have hvs (p : P) : ContDiff ℝ ∞ (fun x ↦ v (p, x)) :=
    hv.comp (contDiff_const.prodMk contDiff_id)
  let H : P × ℝ → ℝ := fun q ↦ ℓ (γ q)
  have hH : ContDiff ℝ ∞ H := ℓ.contDiff.comp hγ
  have hunique (p : P) (hp : p ∈ S) : ∃! t : ℝ, H (p, t) = b := by
    obtain ⟨t, ht⟩ := hcross p hp
    exact ⟨t, ht, fun s hs ↦ eq_of_integralCurve_constant_halfSpace_crossings
      (hvs p) ℓ c hc (hfixed p hp) (hderiv p hp) hs ht⟩
  have htrans (p : P) (hp : p ∈ S) (t : ℝ) (ht : H (p, t) = b) :
      fderiv ℝ H (p, t) (0, 1) ≠ 0 := by
    have hd : HasDerivAt (fun t ↦ H (p, t)) (ℓ c) t := by
      have hd' := ℓ.hasFDerivAt.comp_hasDerivAt t (hderiv p hp t)
      simpa only [hfixed p hp _ ht.ge, Function.comp_def, H] using hd'
    have hdf : HasDerivAt (fun t ↦ H (p, t)) (fderiv ℝ H (p, t) (0, 1)) t :=
      (hH.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t p).prodMk (hasDerivAt_id t))
    exact (hdf.unique hd).trans_ne hc.ne'
  obtain ⟨τ, hτ, hroot, huniq⟩ := exists_contDiffOn_transverse_hittingTime
    (V := univ) isOpen_univ (subset_univ S) hH.contDiffOn contDiffOn_const hunique htrans
  refine ⟨τ, hτ, ?_, hroot, huniq, ?_⟩
  · intro p hp
    exact pos_of_integralCurve_constant_halfSpace_crossing (hvs p) ℓ c hc.le (hfixed p hp)
      (hderiv p hp) (hzero p hp) (hroot p hp)
  · intro p hp s hs
    exact integralCurve_eq_translation_in_constant_halfSpace (hvs p) ℓ c hc.le (hfixed p hp)
      (hderiv p hp) (hroot p hp).ge hs

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/ConstantHalfSpaceExit.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareExitTime.lean ======
section


open Set
open scoped ContDiff

namespace DifferentialGeometry.Analysis

theorem exists_smooth_square_exitTime
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {v : P × ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (φ : P → _root_.Flow ℝ ℂ)
    (hφ : ContDiff ℝ ∞ (fun q : P × ℝ × ℂ ↦ φ q.1 q.2.1 q.2.2))
    {ζ : P → ℂ} (hζ : ContDiff ℝ ∞ ζ) {S : Set P}
    (hnz : ∀ p ∈ S, ∀ z, v (p, z) ≠ 0)
    (hderiv : ∀ p ∈ S, ∀ z t, HasDerivAt (fun s ↦ φ p s z) (v (p, φ p t z)) t)
    (hfixed : ∀ p ∈ S, ∀ z : ℂ,
      z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v (p, z) = 1)
    (hinit : ∀ p ∈ S, (ζ p).re ∈ Ico 0 1 ∧ (ζ p).im ∈ Icc 0 1) :
    ∃ τ : P → ℝ, ContDiffOn ℝ ∞ τ S ∧
      (∀ p ∈ S, 0 < τ p) ∧
      (∀ p ∈ S, (φ p (τ p) (ζ p)).re = 1) ∧
      (∀ p ∈ S, ∀ t, (φ p t (ζ p)).re = 1 → t = τ p) ∧
      ∀ p ∈ S, ∀ s : ℝ, 0 ≤ s →
        φ p (τ p + s) (ζ p) = φ p (τ p) (ζ p) + s • (1 : ℂ) := by
  have hγ : ContDiff ℝ ∞ (fun q : P × ℝ ↦ φ q.1 q.2 (ζ q.1)) :=
    hφ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk (hζ.comp contDiff_fst)))
  apply exists_smooth_exitTime_of_constant_halfSpace hv hγ Complex.reCLM (1 : ℂ)
    (b := 1) (by simp)
    (fun p hp z hz ↦ hfixed p hp z (Or.inr (Or.inl hz)))
    (fun p hp t ↦ hderiv p hp (ζ p) t)
    (fun p hp ↦ by simpa only [(φ p).map_zero_apply, Complex.reCLM_apply]
      using (hinit p hp).1.2)
  intro p hp
  obtain ⟨t, _, ht⟩ := exists_pos_rightEdge_crossing (φ p)
    (hv.comp (contDiff_const.prodMk contDiff_id)) (hnz p hp) (hderiv p hp)
    (hfixed p hp) (hinit p hp).1 (hinit p hp).2
  exact ⟨t, ht⟩

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Analysis/ODE/Flow/Planar/SquareExitTime.lean ======
