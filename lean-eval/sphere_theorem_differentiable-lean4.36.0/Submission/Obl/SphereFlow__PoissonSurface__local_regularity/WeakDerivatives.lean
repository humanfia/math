import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.TestLimits

open Set MeasureTheory Filter
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

theorem integrable_of_memLp_compact
    {V : Type*} [NormedAddCommGroup V] {f : R2 → V}
    (hf : MemLp f 2 volume) (hfc : HasCompactSupport f) : Integrable f := by
  haveI : IsFiniteMeasure (volume.restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr hfc.measure_lt_top.ne
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    ((hf.restrict (tsupport f)).integrable (by norm_num))

/-- A weak coordinate derivative, with globally supported test functions. -/
def HasWeakPartial (f g : R2 → ℝ) (i : Fin 2) : Prop :=
  ∀ ψ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∫ x, f x * pderiv i ψ x = -∫ x, g x * ψ x

set_option maxHeartbeats 20000000 in
/-- A uniform L2 derivative bound for the mollifications yields an actual
weak L2 derivative. -/
theorem exists_weak_partial_of_mollified_bound
    {f : R2 → ℝ} (hf : MemLp f 2 volume) (hfc : HasCompactSupport f)
    (i : Fin 2) {B : ℝ}
    (hB : ∀ ε : ℝ, 0 < ε → ∫ x, pderiv i (mollify volume (mollA ε) f) x ^ 2 ≤ B) :
    ∃ g : R2 → ℝ, MemLp g 2 volume ∧ (∫ x, g x ^ 2) ≤ B ∧ HasWeakPartial f g i := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v := fun n => mollify volume (mollA (ε n)) f
  have hv (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v n) :=
    contDiff_mollify (mollA_smooth _) (mollA_hcs (hε n)) (hf.locallyIntegrable (by norm_num))
  have hvc (n : ℕ) : HasCompactSupport (v n) := by
    have h := hfc.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (mollA_hcs (hε n))
    exact h
  have hD (n : ℕ) : MemLp (pderiv i (v n)) 2 volume :=
    (pderiv_smooth (hv n) i).continuous.memLp_of_hasCompactSupport (pderiv_support (hvc n) i)
  let Test := {ψ : R2 → ℝ // ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ}
  have htest (ψ : Test) : MemLp ψ.1 2 volume :=
    ψ.2.1.continuous.memLp_of_hasCompactSupport ψ.2.2
  have hlimit (ψ : Test) :
      Tendsto (fun n => ∫ x, pderiv i (v n) x * ψ.1 x) atTop
        (𝓝 (-∫ x, f x * pderiv i ψ.1 x)) := by
    have hh := (mollify_pairing_tendsto (integrable_of_memLp_compact hf hfc)
      (pderiv_smooth ψ.2.1 i) (pderiv_support ψ.2.2 i) hεlim hε).neg
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    have hb := pderiv_ibp (hv n) ψ.2.1 (hvc n) i
    change -(∫ x, v n x * pderiv i ψ.1 x) = ∫ x, pderiv i (v n) x * ψ.1 x
    linarith only [hb]
  obtain ⟨g, hg, hgB, hgt⟩ := exists_memLp_of_bounded_test_limits hD (fun n => hB _ (hε n))
    (fun ψ : Test => ψ.1) htest (fun ψ => -∫ x, f x * pderiv i ψ.1 x) hlimit
  refine ⟨g, hg, hgB, ?_⟩
  intro ψ hψ hψc
  have hh := hgt ⟨ψ, hψ, hψc⟩
  dsimp only at hh
  linarith only [hh]

theorem partial_sq_le_hessianEnergy (f : R2 → ℝ) (k j : Fin 2) :
    ∫ x, pderiv k (pderiv j f) x ^ 2 ≤ hessianEnergy f := by
  apply (Finset.single_le_sum (s := Finset.univ)
    (fun i _ => integral_nonneg fun x => sq_nonneg (pderiv k (pderiv i f) x))
    (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (s := Finset.univ)
    (f := fun l : Fin 2 => ∑ i : Fin 2, ∫ x, pderiv l (pderiv i f) x ^ 2)
    (fun l _ => Finset.sum_nonneg fun i _ => integral_nonneg fun x =>
      sq_nonneg (pderiv l (pderiv i f) x)) (Finset.mem_univ k)

/-- The global weak H1-to-H2 gain, now with L2 representatives of every
second coordinate derivative. -/
theorem exists_weak_second_partials
    {a : Fin 2 → Fin 2 → R2 → ℝ} {u F : R2 → ℝ} {G : R2 → R2 →L[ℝ] ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hu : MemLp u 2 volume) (huc : HasCompactSupport u)
    (hG : MemLp G 2 volume) (hGc : HasCompactSupport G)
    (hF : MemLp F 2 volume) (hgrad : HasWeakGradientOn volume univ u G)
    (hdiv : HasWeakCoordinateDivergence (fun i y => ∑ j, a i j y * G y (eb j)) F)
    {c L : ℝ} (hc : 0 < c)
    (hell : ∀ x (v : Fin 2 → ℝ),
      c * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a i j x * v j * v i)
    (hDa : ∀ i j x, ‖fderiv ℝ (a i j) x‖ ≤ L) :
    ∃ H : Fin 2 → Fin 2 → R2 → ℝ, ∀ k j,
      MemLp (H k j) 2 volume ∧ HasWeakPartial (fun y => G y (eb j)) (H k j) k := by
  obtain ⟨B, hB⟩ := uniform_hessianEnergy_mollify ha hu huc hG hF hgrad hdiv hc hell hDa
  have hex (k j : Fin 2) : ∃ h : R2 → ℝ,
      MemLp h 2 volume ∧ HasWeakPartial (fun y => G y (eb j)) h k := by
    have hGj : MemLp (fun y => G y (eb j)) 2 volume :=
      (ContinuousLinearMap.apply ℝ ℝ (eb j)).comp_memLp' hG
    have hGjc : HasCompactSupport (fun y => G y (eb j)) :=
      hGc.comp_left (g := fun ℓ : R2 →L[ℝ] ℝ => ℓ (eb j)) (by simp)
    have hb (ε : ℝ) (hε : 0 < ε) :
        ∫ x, pderiv k (mollify volume (mollA ε) (fun y => G y (eb j))) x ^ 2 ≤ B := by
      have hd : mollify volume (mollA ε) (fun y => G y (eb j)) =
          pderiv j (mollify volume (mollA ε) u) := by
        funext x
        exact (fderiv_mollify_of_weakGradient (mollA_smooth ε) (mollA_hcs hε)
          (hu.locallyIntegrable (by norm_num)) hgrad x (eb j)).symm
      rw [hd]
      exact (partial_sq_le_hessianEnergy _ k j).trans (hB ε hε)
    obtain ⟨h, hh, hhB, hweak⟩ := exists_weak_partial_of_mollified_bound hGj hGjc k hb
    exact ⟨h, hh, hweak⟩
  choose H hH using hex
  exact ⟨H, hH⟩

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
