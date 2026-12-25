import Submission.Obl.iharm_fit_compactness.Basic

namespace Submission.Obl.iharm_fit_compactness

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Closed sheared-box fits pass to a locally uniform limit when their parameters converge. -/
theorem fit_of_tendsto_parameters {C : ℝ} {v : ℕ → E × ℝ → ℝ} {f : E × ℝ → ℝ}
    {x : E} {t r : ℝ} {p : ℕ → E} {a : ℕ → ℝ} {p0 : E} {a0 : ℝ}
    (hv : ∀ n, Fit C (v n) x t r (p n) (a n))
    (hlim : TendstoLocallyUniformly v f atTop) (hf : Continuous f)
    (hp : Tendsto p atTop (𝓝 p0)) (ha : Tendsto a atTop (𝓝 a0)) :
    Fit C f x t r p0 a0 := by
  intro h l hl hh
  let u : ℕ → E := fun n => l • p n + (h - l • p0)
  have hu : Tendsto u atTop (𝓝 h) := by
    have haux : Tendsto (fun n => l • p n + (h - l • p0)) atTop
        (𝓝 (l • p0 + (h - l • p0))) :=
      (tendsto_const_nhds.smul hp).add tendsto_const_nhds
    convert haux using 1
    congr 1
    module
  have hz : Tendsto (fun n => (x + u n, t + l)) atTop (𝓝 (x + h, t + l)) :=
    (tendsto_const_nhds.add hu).prodMk_nhds tendsto_const_nhds
  have hval := hlim.tendsto_comp hf.continuousAt hz
  have hbase := hlim.tendsto_comp (hf.continuousAt (x := (x, t)))
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (x, t)) atTop (𝓝 (x, t)))
  have hinner : Tendsto (fun n => inner ℝ (p n) (u n)) atTop (𝓝 (inner ℝ p0 h)) :=
    hp.inner hu
  have hcoeff := (ha.sub ((hp.norm.pow 2).div_const 2)).mul
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => l) atTop (𝓝 l))
  have herr := (((hval.sub hbase).sub hinner).sub hcoeff).abs
  apply le_of_tendsto herr
  apply Eventually.of_forall
  intro n
  apply hv n (u n) l hl
  have he : u n - l • p n = h - l • p0 := by dsimp [u]; module
  simpa only [he] using hh

/-- Existence of limiting fits only needs a uniform bound at the fixed center and radius. -/
theorem exists_fit_of_bounded_parameters [FiniteDimensional ℝ E]
    {C M : ℝ} {v : ℕ → E × ℝ → ℝ} {f : E × ℝ → ℝ} {x : E} {t r : ℝ}
    (hv : ∀ n, ∃ (p : E) (a : ℝ), Fit C (v n) x t r p a ∧ ‖p‖ + |a| ≤ M)
    (hlim : TendstoLocallyUniformly v f atTop) (hf : Continuous f) :
    ∃ (p : E) (a : ℝ), Fit C f x t r p a := by
  classical
  choose p a hfit hbound using hv
  have hmem : ∀ n, (p n, a n) ∈ Metric.closedBall (0 : E × ℝ) M := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    constructor <;> linarith only [hbound n, norm_nonneg (p n), abs_nonneg (a n)]
  obtain ⟨q, hq, s, hs, hconv⟩ :=
    (isCompact_closedBall (0 : E × ℝ) M).tendsto_subseq hmem
  have hp : Tendsto (fun n => p (s n)) atTop (𝓝 q.1) :=
    (continuous_fst.tendsto q).comp hconv
  have ha : Tendsto (fun n => a (s n)) atTop (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hconv
  have hsub : TendstoLocallyUniformly (fun n => v (s n)) f atTop := by
    intro U hU z
    obtain ⟨T, hT, hevent⟩ := hlim U hU z
    exact ⟨T, hT, hs.tendsto_atTop.eventually hevent⟩
  exact ⟨q.1, q.2, fit_of_tendsto_parameters (fun n => hfit (s n)) hsub hf hp ha⟩

omit [InnerProductSpace ℝ E] in
/-- The prescribed value and radius-one bound are closed under locally uniform convergence. -/
theorem centered_of_tendsto {C : ℝ} {v : ℕ → E × ℝ → ℝ} {f : E × ℝ → ℝ}
    (hv : ∀ n, Centered C (v n)) (hlim : TendstoLocallyUniformly v f atTop) :
    Centered C f := by
  have hpt (z : E × ℝ) : Tendsto (fun n => v n z) atTop (𝓝 (f z)) :=
    hlim.tendstoLocallyUniformlyOn.tendsto_at (mem_univ z)
  constructor
  · apply tendsto_nhds_unique (hpt (0, 1))
    have he : (fun n => v n (0, 1)) = (fun _ : ℕ => (0 : ℝ)) := funext (fun n => (hv n).1)
    rw [he]
    exact tendsto_const_nhds
  · intro h l hl hh
    exact le_of_tendsto (hpt (h, 1 + l)).abs (Eventually.of_forall (fun n => (hv n).2 h l hl hh))

end Submission.Obl.iharm_fit_compactness
