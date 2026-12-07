-- Adapted from this LOT tree, o008/x0023 at cdadef8, HessianFamilies.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianTransport

/-! # Spectral transport for parameter squares of smooth Hessian coefficients -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set Filter Metric
open scoped Manifold ContDiff Topology

private lemma pure_connection_smul (b : Fin 3 → ℝ) (v : Variation) (t : ℝ) :
    hessianPotential (t • b) 0 v = t • hessianPotential b 0 v := by
  have hz (j : Fin 3) : cliff j 0 = 0 :=
    (Submission.Lib.SpinorFrame.cliffL_apply j 0).symm.trans ((Submission.Lib.SpinorFrame.cliffL j).map_zero)
  simp [hessianPotential,hz,realPair,Finset.smul_sum,smul_smul]
  funext j; simp

private lemma pure_connection_sub (b b' : Fin 3 → ℝ) (v : Variation) :
    hessianPotential (b-b') 0 v = hessianPotential b 0 v - hessianPotential b' 0 v := by
  have hz (j : Fin 3) : cliff j 0 = 0 :=
    (Submission.Lib.SpinorFrame.cliffL_apply j 0).symm.trans ((Submission.Lib.SpinorFrame.cliffL j).map_zero)
  simp [hessianPotential,hz,realPair,Finset.sum_sub_distrib,sub_smul]
  rfl

private lemma coefficient_split (b : Fin 3 → ℝ) (s : Spinor) (v : Variation) :
    hessianPotential b s v = hessianPotential b 0 v + hessianPotential 0 s v := by
  simpa only [one_smul,one_mul] using HessianEnergy.potential_rescale_add b s v 1 1

private lemma coefficient_sub (b b' : Fin 3 → ℝ) (s s' : Spinor) (v : Variation) :
    hessianPotential b s v - hessianPotential b' s' v = hessianPotential (b-b') (s-s') v := by
  rw [coefficient_split b s,coefficient_split b' s',coefficient_split (b-b') (s-s'),pure_connection_sub]
  simp only [← spinorMassForm_apply,map_sub,sub_apply]
  abel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)
  {X : Type*} [TopologicalSpace X]

/-- The two scaled fields that determine the zeroth-order Hessian term. -/
def coefficients (r : ℝ) (u : Configuration I M) (t : ℝ) (x : M) : (Fin 3 → ℝ) × Spinor :=
  (t • g.frame.components u.potential x, (t*Real.sqrt (2*r)) • u.spinor x)

omit [FiniteDimensional ℝ E] in
theorem hessian_of_coefficients (r : ℝ) (u : Configuration I M) (t : ℝ)
    (v : M → Variation) (x : M) :
    hessian g r u t v x = HessianEnergy.diagonal g.frame (fun _ _ => 0) v x +
      hessianPotential (coefficients g r u t x).1 (coefficients g r u t x).2 (v x) := by
  rw [HessianEnergy.hessian_split,coefficients,coefficient_split (t • _)]
  simp only [pure_connection_smul,← spinorMassForm_apply,map_smul,smul_apply,add_assoc]

variable [CompactSpace M] [BorelSpace M]

/-- Joint continuity in the parameters and point of the compact manifold
controls the L² operator norm of each difference, without differentiating the parameter. -/
theorem continuous_difference_of_coefficients (r t : X → ℝ) (u : X → Configuration I M)
    (hu : ∀ p, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u p).spinor)
    (hz : Continuous (fun p : X × M => coefficients g (r p.1) (u p.1) (t p.1) p.2)) :
    DiscreteSpectral.ContinuousDifference (fun p => operator g (hu p) (r p) (t p)) := by
  let Z : C(X,C(M,(Fin 3 → ℝ) × Spinor)) := (⟨_,hz⟩ : C(X × M,(Fin 3 → ℝ) × Spinor)).curry
  obtain ⟨K,hK,est⟩ := hessianPotential_bound
  let P := Real.sqrt ‖HessianEnergy.pair‖
  let L := max 1 (P*K)
  have L₀ : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  intro p ε he
  have near : ∀ᶠ q in 𝓝 p, Z q ∈ ball (Z p) (ε/L) :=
    Z.continuous.continuousAt (ball_mem_nhds _ (div_pos he L₀))
  filter_upwards [near] with q hq
  have hdist : ‖Z q-Z p‖ ≤ ε/L := by simpa only [dist_eq_norm] using (mem_ball.mp hq).le
  have hz' (x : M) : ‖Z q x-Z p x‖ ≤ ε/L := ((Z q-Z p).norm_coe_le_norm x).trans hdist
  intro v
  have bd (x : M) : ‖field g (operator g (hu q) (r q) (t q) v - operator g (hu p) (r p) (t p) v) x‖ ≤
      (K*(ε/L))*‖field g v x‖ := by
    rw [map_sub,Pi.sub_apply,operator_field,operator_field,hessian_of_coefficients,hessian_of_coefficients,
      add_sub_add_left_eq_sub,coefficient_sub]
    let d := Z q x-Z p x
    change ‖hessianPotential d.1 d.2 (field g v x)‖ ≤ _
    exact (est ..).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hz' x) hK.le) (norm_nonneg _))
  have norm_est := norm_le_of_field_bound g (mul_nonneg hK.le (div_pos he L₀).le) bd
  apply norm_est.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  have bound := mul_le_mul_of_nonneg_right (le_max_right 1 (P*K)) (div_pos he L₀).le
  change P*(K*(ε/L)) ≤ ε
  nlinarith only [bound, mul_div_cancel₀ ε L₀.ne']

variable [T2Space M]

/-- The two assertions of the smooth Hessian spectral-window obligation follow
from the spectral resolution of each fixed Hessian. The cutoff transport
holds along arbitrary continuous paths in the parameter plane. -/
theorem hessian_spectral_windows_of_resolution (r : ℝ)
    (u : ℝ × ℝ → Configuration I M) (k : ℝ × ℝ → ℝ)
    (hu : ∀ z, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u z).spinor)
    (hB : Continuous (fun z : (ℝ × ℝ) × M => g.frame.components (u z.1).potential z.2))
    (hΦ : Continuous (fun z : (ℝ × ℝ) × M => (u z.1).spinor z.2)) (hk : Continuous k)
    (res : ∀ z, Nonempty (DiscreteSpectral.Resolution (operator g (hu z) r (k z)))) :
    (∀ z : ℝ × ℝ, ∃ w : ℝ, 0 < w ∧ ∀ᶠ y in 𝓝 z,
      inGap g r (u y) (k y) w ∧ inGap g r (u y) (k y) (-w)) ∧
    ∀ (γ : ℝ → ℝ × ℝ) (s t l h : ℝ), Continuous γ → s ≤ t → 0 < l → 0 < h →
      (∀ x ∈ Icc s t, inGap g r (u (γ x)) (k (γ x)) l ∧ inGap g r (u (γ x)) (k (γ x)) h) →
      (windowRank g r (u (γ s)) (k (γ s)) h : ℤ) - windowRank g r (u (γ s)) (k (γ s)) l =
      (windowRank g r (u (γ t)) (k (γ t)) h : ℤ) - windowRank g r (u (γ t)) (k (γ t)) l := by
  have hd := continuous_difference_of_coefficients g (fun _ => r) k u hu
    (((hk.comp continuous_fst).smul hB).prodMk (((hk.comp continuous_fst).mul continuous_const).smul hΦ))
  constructor
  · intro z
    obtain ⟨w,hw,near⟩ := DiscreteSpectral.local_window
      (fun p => operator_symmetric g (hu p) r (k p)) hd z (res z).some
    refine ⟨w,hw,?_⟩
    filter_upwards [near] with y hy
    exact ⟨(gap_iff g (hu y) _ _ _).mp hy.1,(gap_iff g (hu y) _ _ _).mp hy.2⟩
  · intro γ s t l h hγ hst hl hh hg
    have e := positive_rank_transport g (fun _ => r) (k ∘ γ) (u ∘ γ) (fun x => hu (γ x))
      (fun x => res (γ x)) (hd.comp hγ) hst hl hh hg
    change (windowRank g r (u (γ t)) (k (γ t)) l : ℤ) - windowRank g r (u (γ s)) (k (γ s)) l =
      (windowRank g r (u (γ t)) (k (γ t)) h : ℤ) - windowRank g r (u (γ s)) (k (γ s)) h at e
    omega

/-- For a continuous two-parameter family of physical coefficients, smooth discrete
spectral resolutions imply the precise local-window and boundary transport conditions. -/
theorem regular_square_of_resolution (r t : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Configuration I M)
    (hu : ∀ p, ContMDiff I 𝓘(ℝ,Spinor) ∞ (u p).spinor)
    (hz : Continuous (fun p : (ℝ × ℝ) × M => coefficients g (r p.1) (u p.1) (t p.1) p.2))
    (res : ∀ p, Nonempty (DiscreteSpectral.Resolution (operator g (hu p) (r p) (t p)))) :
    WindowData.RegularSquare (fun x y => hessianWindow g (r (x,y)) (u (x,y)) (t (x,y))) := by
  let A (p : ℝ × ℝ) := operator g (hu p) (r p) (t p)
  have hs (p : ℝ × ℝ) : (A p).IsSymmetric := operator_symmetric g (hu p) (r p) (t p)
  have hp := continuous_difference_of_coefficients g r t u hu hz
  constructor
  · let f (z : unitInterval × unitInterval) : ℝ × ℝ := (z.1,z.2)
    have hf : Continuous f := continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd'
    intro x
    obtain ⟨w,hw,near⟩ := DiscreteSpectral.local_window (fun p => hs (f p)) (hp.comp hf) x (res _).some
    refine ⟨w,?_⟩
    filter_upwards [near] with y hy
    exact ⟨hw,(gap_iff g (hu (f y)) _ _ _).mp hy.1,(gap_iff g (hu (f y)) _ _ _).mp hy.2⟩
  · intro y _
    exact compatible_of_resolution g _ _ _ (fun x => hu (x,y)) (fun x => res (x,y))
      (hp.comp (continuous_id.prodMk (continuous_const (y := y))))
  · intro x _
    exact compatible_of_resolution g _ _ _ (fun y => hu (x,y)) (fun y => res (x,y))
      (hp.comp ((continuous_const (y := x)).prodMk continuous_id))

end Submission.Obl.Weinstein__hessianSpectralWindows.VariationHilbert
