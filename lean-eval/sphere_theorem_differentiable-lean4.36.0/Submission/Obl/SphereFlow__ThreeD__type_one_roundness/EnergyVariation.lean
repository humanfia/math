import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ChartSecondVariation

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The position, velocity and two parameter jets of a variation in one chart.
Keeping a closed parameter rectangle makes differentiation under the integral
and uniform chart containment immediate. -/
structure EnergyVariation (U : Set F) (a b δ : ℝ) where
  p : ℝ → ℝ → F
  q : ℝ → ℝ → F
  v : ℝ → ℝ → F
  w : ℝ → ℝ → F
  A : ℝ → ℝ → F
  B : ℝ → ℝ → F
  mem : ∀ r ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, p r t ∈ U
  p_cont : ContinuousOn (Function.uncurry p) (Icc (-δ) δ ×ˢ Icc a b)
  q_cont : ContinuousOn (Function.uncurry q) (Icc (-δ) δ ×ˢ Icc a b)
  v_cont : ContinuousOn (Function.uncurry v) (Icc (-δ) δ ×ˢ Icc a b)
  w_cont : ContinuousOn (Function.uncurry w) (Icc (-δ) δ ×ˢ Icc a b)
  A_cont : ContinuousOn (Function.uncurry A) (Icc (-δ) δ ×ˢ Icc a b)
  B_cont : ContinuousOn (Function.uncurry B) (Icc (-δ) δ ×ˢ Icc a b)
  p_param : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, HasDerivAt (fun s => p s t) (v r t) r
  q_param : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, HasDerivAt (fun s => q s t) (w r t) r
  v_param : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, HasDerivAt (fun s => v s t) (A r t) r
  w_param : ∀ r ∈ Ioo (-δ) δ, ∀ t ∈ Icc a b, HasDerivAt (fun s => w s t) (B r t) r
  p_smooth : ∀ r ∈ Icc (-δ) δ, ContDiffOn ℝ 1 (p r) (Icc a b)
  p_time : ∀ r ∈ Icc (-δ) δ, ∀ t ∈ Icc a b, HasDerivWithinAt (p r) (q r t) (Icc a b) t
  v_time_zero : ∀ t ∈ Icc a b, HasDerivWithinAt (v 0) (w 0 t) (Icc a b) t
  A_time_zero : ∀ t ∈ Icc a b, HasDerivWithinAt (A 0) (B 0 t) (Icc a b) t

namespace EnergyVariation
variable {U : Set F} {a b δ : ℝ} (V : EnergyVariation U a b δ)

noncomputable def energy (G : F → F →L[ℝ] F →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  ∫ t in a..b, G (V.p r t) (V.q r t) (V.q r t)

noncomputable def firstEnergy (G : F → F →L[ℝ] F →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  ∫ t in a..b, firstDensity G (V.p r t) (V.q r t) (V.v r t) (V.w r t)

noncomputable def secondEnergy (G : F → F →L[ℝ] F →L[ℝ] ℝ) (r : ℝ) : ℝ :=
  ∫ t in a..b, secondDensity G (V.p r t) (V.q r t) (V.v r t) (V.w r t) (V.A r t) (V.B r t)

theorem hasDerivAt_energy_pair {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hab : a ≤ b) {r : ℝ}
    (hr : r ∈ Ioo (-δ) δ) :
    HasDerivAt (V.energy G) (V.firstEnergy G r) r ∧
    HasDerivAt (deriv (V.energy G)) (V.secondEnergy G r) r :=
  CoordinateVariation.hasDerivAt_energy_pair hU hG hab hr V.mem
    V.p_cont V.q_cont V.v_cont V.w_cont V.A_cont V.B_cont
    V.p_param V.q_param V.v_param V.w_param

/-- Continuity of a time slice of a variation jet. -/
theorem continuousOn_slice {f : ℝ → ℝ → F}
    (hf : ContinuousOn (Function.uncurry f) (Icc (-δ) δ ×ˢ Icc a b))
    {r : ℝ} (hr : r ∈ Icc (-δ) δ) : ContinuousOn (f r) (Icc a b) :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hr, ht⟩)

/-- The second energy derivative of a variation of a geodesic is twice its index
form, plus the two endpoint terms. -/
theorem second_variation {G : F → F →L[ℝ] F →L[ℝ] ℝ}
    {Γ : F → F →L[ℝ] F →L[ℝ] F}
    (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hgs : ∀ x ∈ U, ∀ v w, G x v w = G x w v)
    (hΓs : ∀ x ∈ U, ∀ v w, Γ x v w = Γ x w v)
    (hmetric : ∀ x ∈ U, ∀ u v w,
      fderiv ℝ G x u v w = G x (Γ x u v) w + G x v (Γ x u w))
    (hab : a ≤ b) (hδ : 0 < δ)
    (hgeo : ∀ t ∈ Icc a b, HasDerivWithinAt (V.q 0)
      (-Γ (V.p 0 t) (V.q 0 t) (V.q 0 t)) (Icc a b) t) :
    deriv (deriv (V.energy G)) 0 =
      2 * (∫ t in a..b, indexDensity G Γ (V.p 0) (V.q 0) (V.v 0) (V.w 0) t) +
      2 * (boundaryValue G Γ (V.p 0) (V.q 0) (V.v 0) (V.A 0) b -
        boundaryValue G Γ (V.p 0) (V.q 0) (V.v 0) (V.A 0) a) := by
  have hzero : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  rw [(V.hasDerivAt_energy_pair hU hG hab ⟨by linarith, hδ⟩).2.deriv]
  apply integral_secondDensity_eq_index hU hG hΓ hgs hΓs hmetric hab
    (fun t ht => V.mem 0 hzero t ht)
    (continuousOn_slice V.p_cont hzero) (continuousOn_slice V.q_cont hzero)
    (continuousOn_slice V.v_cont hzero) (continuousOn_slice V.w_cont hzero)
    (continuousOn_slice V.A_cont hzero) (continuousOn_slice V.B_cont hzero)
  · intro t ht
    exact (V.p_time 0 hzero t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht
    exact (hgeo t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht
    exact (V.v_time_zero t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · intro t ht
    exact (V.A_time_zero t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end EnergyVariation
end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
