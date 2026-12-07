import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreAE4
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Gen

open Set Filter MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.CA

/-- Uniform bounds on all Sobolev norms upgrade L2 Cauchy convergence to
uniform Cauchy convergence of every derivative. -/
theorem uniformCauchy_derivatives_of_sobolev_bounds
    {K : Set R2} (hK : IsCompact K) {f : ℕ → R2 → ℝ}
    (hf : ∀ n, SC (f n)) (hsupp : ∀ n, tsupport (f n) ⊆ K)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ n, Nm k (f n) ≤ C)
    (hcau : Tendsto (fun p : ℕ × ℕ => Nm 0 (fun x => f p.1 x - f p.2 x))
      atTop (𝓝 0)) (j : ℕ) :
    UniformCauchySeqOn (fun n x => iteratedFDeriv ℝ j (f n) x) atTop univ := by
  obtain ⟨Cs, hCs⟩ := sobolev_local j hK
  obtain ⟨Ci, hCi⟩ := interp_euclid (j + 2)
  obtain ⟨M, hM⟩ := hbound (2 * (j + 2))
  let B : ℝ := |Cs| * Real.sqrt (|Ci| * Real.sqrt (4 * |M|))
  have hder (n m : ℕ) (x : R2) :
      ‖iteratedFDeriv ℝ j (f n) x - iteratedFDeriv ℝ j (f m) x‖ ≤
        B * Real.sqrt (Real.sqrt (Nm 0 (fun x => f n x - f m x))) := by
    let d : R2 → ℝ := fun x => f n x - f m x
    have hd : SC d := (hf n).sub (hf m)
    have hdK : tsupport d ⊆ K :=
      (tsupport_sub (f n) (f m)).trans (union_subset (hsupp n) (hsupp m))
    have hdM : Nm (2 * (j + 2)) d ≤ 4 * |M| := by
      have hsub := Nm_sub_le (2 * (j + 2)) (hf n) (hf m)
      have hn := hM n
      have hm := hM m
      dsimp only [d]
      nlinarith [le_abs_self M]
    have hlow : Nm (j + 2) d ≤
        (|Ci| * Real.sqrt (4 * |M|)) * Real.sqrt (Nm 0 d) := by
      calc
        Nm (j + 2) d ≤ Ci * Real.sqrt (Nm 0 d) *
            Real.sqrt (Nm (2 * (j + 2)) d) := hCi d hd
        _ ≤ |Ci| * Real.sqrt (Nm 0 d) * Real.sqrt (4 * |M|) := by
          gcongr
          exact le_abs_self Ci
        _ = _ := by ring
    have hiter : iteratedFDeriv ℝ j d x =
        iteratedFDeriv ℝ j (f n) x - iteratedFDeriv ℝ j (f m) x := by
      exact congrFun (iteratedFDeriv_sub (i := j)
        ((hf n).1.of_le (by exact_mod_cast le_top))
        ((hf m).1.of_le (by exact_mod_cast le_top))) x
    rw [← hiter]
    calc
      ‖iteratedFDeriv ℝ j d x‖ ≤ Cs * Real.sqrt (Nm (j + 2) d) := hCs d hd hdK x
      _ ≤ |Cs| * Real.sqrt ((|Ci| * Real.sqrt (4 * |M|)) * Real.sqrt (Nm 0 d)) := by
        gcongr
        exact le_abs_self Cs
      _ = B * Real.sqrt (Real.sqrt (Nm 0 d)) := by
        rw [Real.sqrt_mul (mul_nonneg (abs_nonneg Ci) (Real.sqrt_nonneg _))]
        dsimp [B]
        ring
  have hzero : Tendsto
      (fun p : ℕ × ℕ => B * Real.sqrt (Real.sqrt (Nm 0 (fun x => f p.1 x - f p.2 x))))
      atTop (𝓝 0) := by
    simpa using hcau.sqrt.sqrt.const_mul B
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (hzero.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max N.1 N.2, ?_⟩
  intro n hn m hm x hx
  rw [dist_eq_norm]
  exact (hder n m x).trans_lt (hN (n, m)
    ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩)

/-- The terminal step of elliptic bootstrapping: a common compact support,
uniform bounds of every Sobolev order, and an L2 Cauchy sequence yield a smooth
representative of any almost-everywhere pointwise limit. -/
theorem smooth_limit_of_sobolev_approximation
    {K : Set R2} (hK : IsCompact K) {f : ℕ → R2 → ℝ}
    (hf : ∀ n, SC (f n)) (hsupp : ∀ n, tsupport (f n) ⊆ K)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ n, Nm k (f n) ≤ C)
    (hcau : Tendsto (fun p : ℕ × ℕ => Nm 0 (fun x => f p.1 x - f p.2 x))
      atTop (𝓝 0)) :
    ∃ w : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧
      ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (w x)) := by
  let G : R2 → FormalMultilinearSeries ℝ R2 ℝ :=
    fun x j => limUnder atTop (fun n => iteratedFDeriv ℝ j (f n) x)
  have hGpt (j : ℕ) (x : R2) :
      Tendsto (fun n => iteratedFDeriv ℝ j (f n) x) atTop (𝓝 (G x j)) := by
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
      ((uniformCauchy_derivatives_of_sobolev_bounds hK hf hsupp hbound hcau j).cauchySeq
        (mem_univ x)))
  have hGU (j : ℕ) : TendstoUniformlyOn
      (fun n x => iteratedFDeriv ℝ j (f n) x) (fun x => G x j) atTop univ :=
    (uniformCauchy_derivatives_of_sobolev_bounds hK hf hsupp hbound hcau j).tendstoUniformlyOn_of_tendsto
      (fun x _ => hGpt j x)
  let w : R2 → ℝ := fun x => G x 0 0
  have hwpt (x : R2) : Tendsto (fun n => f n x) atTop (𝓝 (w x)) := by
    have hcont := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R2) ℝ 0).continuous
    have hh := (hcont.tendsto (G x 0)).comp (hGpt 0 x)
    change Tendsto (fun n => iteratedFDeriv ℝ 0 (f n) x 0) atTop (𝓝 (w x)) at hh
    simpa using hh
  have hw := CoreB2.smooth_limit isOpen_univ (fun n => (hf n).1.contDiffOn)
    G hGU (fun x _ => hwpt x)
  exact ⟨w, contDiffOn_univ.mp hw.1, hwpt⟩

/-- Identify the smooth Sobolev limit with an almost-everywhere pointwise limit. -/
theorem smooth_representative_of_sobolev_approximation
    {K : Set R2} (hK : IsCompact K) {f : ℕ → R2 → ℝ} {u : R2 → ℝ}
    (hf : ∀ n, SC (f n)) (hsupp : ∀ n, tsupport (f n) ⊆ K)
    (hbound : ∀ k : ℕ, ∃ C : ℝ, ∀ n, Nm k (f n) ≤ C)
    (hcau : Tendsto (fun p : ℕ × ℕ => Nm 0 (fun x => f p.1 x - f p.2 x))
      atTop (𝓝 0))
    (hae : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (u x))) :
    ∃ w : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) w ∧ u =ᵐ[volume] w := by
  obtain ⟨w, hw, hwpt⟩ := smooth_limit_of_sobolev_approximation hK hf hsupp hbound hcau
  refine ⟨w, hw, ?_⟩
  filter_upwards [hae] with x hx
  exact tendsto_nhds_unique hx (hwpt x)

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
