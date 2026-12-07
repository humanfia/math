import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.EnergyVariation
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.PiecewiseEnergy

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness
namespace CoordinateVariation
open Set Filter MeasureTheory
open scoped Topology ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The index conclusion for a finite chain of coordinate variations. All the
geometric information is in the geodesic equation, the total length bound, and
the equality of the endpoint terms at adjacent nodes. -/
theorem scalar_index_nonneg_of_variations
    {N : ℕ} {t : ℕ → ℝ} {δ : Fin N → ℝ} {U : Fin N → Set F}
    {G : Fin N → F → F →L[ℝ] F →L[ℝ] ℝ}
    {Γ : Fin N → F → F →L[ℝ] F →L[ℝ] F}
    (V : (i : Fin N) → EnergyVariation (U i) (t i) (t (i + 1 : ℕ)) (δ i))
    (hδ : ∀ i, 0 < δ i) (hmono : ∀ i < N, t i ≤ t (i + 1))
    (hU : ∀ i, IsOpen (U i)) (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (U i))
    (hΓ : ∀ i, ContDiffOn ℝ ∞ (Γ i) (U i))
    (hgs : ∀ i x, x ∈ U i → ∀ v w, G i x v w = G i x w v)
    (hΓs : ∀ i x, x ∈ U i → ∀ v w, Γ i x v w = Γ i x w v)
    (hmetric : ∀ i x, x ∈ U i → ∀ u v w,
      fderiv ℝ (G i) x u v w = G i x (Γ i x u v) w + G i x v (Γ i x u w))
    (hnonneg : ∀ i x, x ∈ U i → ∀ v, 0 ≤ G i x v v)
    (hgeo : ∀ (i : Fin N) s, s ∈ Icc (t i) (t (i + 1 : ℕ)) → HasDerivWithinAt ((V i).q 0)
      (-Γ i ((V i).p 0 s) ((V i).q 0 s) ((V i).q 0 s)) (Icc (t i) (t (i + 1 : ℕ))) s)
    (hspeed : ∀ (i : Fin N) s, s ∈ Icc (t i) (t (i + 1 : ℕ)) →
      G i ((V i).p 0 s) ((V i).q 0 s) ((V i).q 0 s) = 1)
    {B : ℕ → ℝ} (hB0 : B 0 = 0) (hBN : B N = 0)
    (hleft : ∀ i, boundaryValue (G i) (Γ i) ((V i).p 0) ((V i).q 0)
      ((V i).v 0) ((V i).A 0) (t i) = B i)
    (hright : ∀ i, boundaryValue (G i) (Γ i) ((V i).p 0) ((V i).q 0)
      ((V i).v 0) ((V i).A 0) (t (i + 1 : ℕ)) = B (i + 1 : ℕ))
    (hlength : ∀ᶠ r in 𝓝 (0 : ℝ), t N - t 0 ≤
      ∑ i : Fin N, ∫ s in t i..t (i + 1 : ℕ),
        Real.sqrt (G i ((V i).p r s) ((V i).q r s) ((V i).q r s)))
    {f : ℝ → ℝ} (hf : Continuous f)
    (hcompare : ∀ (i : Fin N) s, s ∈ Icc (t i) (t (i + 1 : ℕ)) →
      indexDensity (G i) (Γ i) ((V i).p 0) ((V i).q 0) ((V i).v 0) ((V i).w 0) s ≤ f s) :
    0 ≤ ∫ s in t 0..t N, f s := by
  let Ei : Fin N → ℝ → ℝ := fun i => (V i).energy (G i)
  let E : ℝ → ℝ := fun r => ∑ i : Fin N, Ei i r
  let J : Fin N → ℝ := fun i => ∫ s in t i..t (i + 1 : ℕ),
    indexDensity (G i) (Γ i) ((V i).p 0) ((V i).q 0) ((V i).v 0) ((V i).w 0) s
  have hzero (i : Fin N) : (0 : ℝ) ∈ Ioo (-(δ i)) (δ i) := ⟨by linarith [hδ i], hδ i⟩
  have hpairs (i : Fin N) {r : ℝ} (hr : r ∈ Ioo (-(δ i)) (δ i)) :=
    (V i).hasDerivAt_energy_pair (hU i) (hG i) (hmono i i.isLt) hr
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i : Fin N, r ∈ Ioo (-(δ i)) (δ i) :=
    Filter.eventually_all.mpr (fun i => Ioo_mem_nhds (hzero i).1 (hzero i).2)
  have hE0 : E 0 = t N - t 0 := by
    have hei : ∀ i : Fin N, Ei i 0 = t (i + 1 : ℕ) - t i := by
      intro i
      dsimp [Ei, EnergyVariation.energy]
      calc
        _ = ∫ s in t i..t (i + 1 : ℕ), (1 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro s hs
          have hs' : s ∈ Icc (t i) (t (i + 1 : ℕ)) := by
            simpa only [uIcc_of_le (hmono i i.isLt)] using hs
          exact hspeed i s hs'
        _ = _ := by simp
    dsimp only [E]
    simp_rw [hei]
    rw [Fin.sum_univ_eq_sum_range (fun i => t (i + 1) - t i) N, Finset.sum_range_sub]
  have hmin : IsLocalMin E 0 := by
    filter_upwards [hnear, hlength] with r hr hlen
    rw [hE0]
    have hpiece (i : Fin N) :
        2 * (∫ s in t i..t (i + 1 : ℕ),
          Real.sqrt (G i ((V i).p r s) ((V i).q r s) ((V i).q r s))) -
          (t (i + 1 : ℕ) - t i) ≤ Ei i r := by
      have hp := EnergyVariation.continuousOn_slice (V i).p_cont (Ioo_subset_Icc_self (hr i))
      have hq := EnergyVariation.continuousOn_slice (V i).q_cont (Ioo_subset_Icc_self (hr i))
      have hc := (((hG i).continuousOn.comp hp
        (fun s hs => (V i).mem r (Ioo_subset_Icc_self (hr i)) s hs)).clm_apply hq).clm_apply hq
      have heq : (∫ s in t i..t (i + 1 : ℕ),
          (Real.sqrt (G i ((V i).p r s) ((V i).q r s) ((V i).q r s))) ^ 2) = Ei i r := by
        apply intervalIntegral.integral_congr
        intro s hs
        have hs' : s ∈ Icc (t i) (t (i + 1 : ℕ)) := by
          simpa only [uIcc_of_le (hmono i i.isLt)] using hs
        exact Real.sq_sqrt (hnonneg i _ ((V i).mem r (Ioo_subset_Icc_self (hr i)) s hs') _)
      rw [← heq]
      exact interval_energy_ge_twice_length_sub_duration (hmono i i.isLt)
        (hc.sqrt.intervalIntegrable_of_Icc (hmono i i.isLt))
        ((hc.sqrt.pow 2).intervalIntegrable_of_Icc (hmono i i.isLt))
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpiece i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => t (i + 1) - t i) N,
      Finset.sum_range_sub] at hh
    dsimp only [E]
    linarith
  have hfirst : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (Ei i) (deriv (Ei i) r) r := by
    filter_upwards [hnear] with r hr i _
    exact (hpairs i (hr i)).1.differentiableAt.hasDerivAt
  have hsecond : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (deriv (Ei i)) (deriv (deriv (Ei i)) 0) 0 := by
    intro i _
    exact (hpairs i (hzero i)).2.differentiableAt.hasDerivAt
  have hEsecond : deriv (deriv E) 0 = 2 * ∑ i : Fin N, J i := by
    calc
      _ = ∑ i : Fin N, deriv (deriv (Ei i)) 0 :=
        (hasDerivAt_deriv_finsetSum hfirst hsecond).deriv
      _ = ∑ i : Fin N, (2 * J i + 2 * (B (i + 1 : ℕ) - B i)) := by
        apply Finset.sum_congr rfl
        intro i _
        have h := (V i).second_variation (hU i) (hG i) (hΓ i)
          (hgs i) (hΓs i) (hmetric i) (hmono i i.isLt) (hδ i) (hgeo i)
        rw [hleft i, hright i] at h
        exact h
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Fin.sum_univ_eq_sum_range (fun i => B (i + 1) - B i) N, Finset.sum_range_sub, hB0, hBN]
        ring
  have hcE : ContinuousAt E 0 := by
    exact (HasDerivAt.fun_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
      (hpairs i (hzero i)).1)).continuousAt
  have hindex : 0 ≤ ∑ i : Fin N, J i := by
    have h := second_deriv_nonneg_at_local_min hmin hcE
    rw [hEsecond] at h
    linarith
  have hcomp (i : Fin N) : J i ≤ ∫ s in t i..t (i + 1 : ℕ), f s := by
    have hi := indexDensity_continuousOn (hU i) (hG i) (hΓ i)
      (fun s hs => (V i).mem 0 (Ioo_subset_Icc_self (hzero i)) s hs)
      (EnergyVariation.continuousOn_slice (V i).p_cont (Ioo_subset_Icc_self (hzero i)))
      (EnergyVariation.continuousOn_slice (V i).q_cont (Ioo_subset_Icc_self (hzero i)))
      (EnergyVariation.continuousOn_slice (V i).v_cont (Ioo_subset_Icc_self (hzero i)))
      (EnergyVariation.continuousOn_slice (V i).w_cont (Ioo_subset_Icc_self (hzero i)))
    exact intervalIntegral.integral_mono_on (hmono i i.isLt)
      (hi.intervalIntegrable_of_Icc (hmono i i.isLt)) (hf.intervalIntegrable _ _) (hcompare i)
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcomp i)
  rw [Fin.sum_univ_eq_sum_range (fun i => ∫ s in t i..t (i + 1), f s) N,
    intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hf.intervalIntegrable (t i) (t (i + 1)))] at hh
  exact hindex.trans hh

end CoordinateVariation
end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
