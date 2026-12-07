import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives.Parameters
import Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives.Endpoint

open Function Set Filter
open LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

/-- The product and chain rules give a uniform first derivative estimate for one chart. -/
private theorem chart_estimate {w u : R3 → ℝ}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hcw : HasCompactSupport w)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hcu : HasCompactSupport u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ → R3) (ε : ℝ), 0 ≤ ε → Differentiable ℝ d →
      (∀ t, ‖d t‖ ≤ ε) → (∀ t, ‖deriv d t‖ ≤ ε) →
      ∀ x, ‖fderiv ℝ (fun y => w y • d (u y)) x‖ ≤ C * ε := by
  obtain ⟨A, hA⟩ := hcw.exists_bound_of_continuous hw.continuous
  obtain ⟨B, hB⟩ := (hcw.fderiv ℝ).exists_bound_of_continuous (hw.continuous_fderiv (by simp))
  obtain ⟨D, hD⟩ := (hcu.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  have hA0 := (norm_nonneg _).trans (hA 0)
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hD0 := (norm_nonneg _).trans (hD 0)
  refine ⟨A * D + B, by positivity, ?_⟩
  intro d ε hε hd hv hv' x
  have hud := hu.differentiable (by simp) x
  change ‖fderiv ℝ (fun y => w y • (d ∘ u) y) x‖ ≤ _
  rw [fderiv_fun_smul (hw.differentiable (by simp) x) ((hd _).comp x hud)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply,
    fderiv_comp x (hd _) hud]
  calc
    _ ≤ A * (ε * D) + B * ε := by
      gcongr
      · exact hA x
      · exact ((fderiv ℝ d (u x)).opNorm_comp_le _).trans <| by
          rw [← norm_deriv_eq_norm_fderiv]
          gcongr
          · exact hv' _
          · exact hD _
      · exact hB x
      · exact hv _
    _ = _ := by ring

/-- Every sufficiently small smooth periodic displacement of a smooth knot extends exactly to
the time-one map of a smooth ambient isotopy. Size is measured using the values and first
derivatives on the parameter circle. -/
theorem ambient_of_C1_close (J : Knot) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ → R3, Periodic d (2 * Real.pi) →
      ContDiff ℝ (⊤ : ℕ∞) d → (∀ t, ‖d t‖ ≤ ε) → (∀ t, ‖deriv d t‖ ≤ ε) →
      ∃ Φ : AmbientIsotopy, ∀ t, Φ.H 1 (J.curve t) = J.curve t + d t := by
  classical
  obtain ⟨S, w, u, hsm, hsum, hparam⟩ := finite_parameters J
  choose C hC hbound using fun i : S =>
    chart_estimate (hsm i).1 (hsm i).2.1 (hsm i).2.2.1 (hsm i).2.2.2
  let M : ℝ := ∑ i, C i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hC i
  let ε := 1 / (2 * (M + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, ?_⟩
  intro d hp hd hv hv'
  let term (i : S) (x : R3) := w i x • d (u i x)
  have ht (i) : ContDiff ℝ (⊤ : ℕ∞) (term i) := (hsm i).1.smul (hd.comp (hsm i).2.2.1)
  let v : R3 → R3 := ∑ i, term i
  have hs : ContDiff ℝ (⊤ : ℕ∞) v := by
    have he : v = fun x => ∑ i, term i x := funext fun x => Finset.sum_apply ..
    rw [he]
    exact ContDiff.sum fun i _ => ht i
  have hc : HasCompactSupport v := HasCompactSupport.finset_sum fun i _ => (hsm i).2.1.smul_right
  have hb (x) : ‖fderiv ℝ v x‖ ≤ 1 / 2 := by
    dsimp only [v]
    rw [fderiv_sum fun i _ => (ht i).differentiable (by simp) x]
    calc
      _ ≤ ∑ i, ‖fderiv ℝ (term i) x‖ := norm_sum_le _ _
      _ ≤ ∑ i, C i * ε := Finset.sum_le_sum fun i _ =>
        hbound i d ε hε.le (hd.differentiable (by simp)) hv hv' x
      _ = M * ε := (Finset.sum_mul ..).symm
      _ ≤ 1 / 2 := by dsimp [ε]; rw [mul_one_div, div_le_div_iff₀] <;> linarith
  obtain ⟨Φ, hΦ⟩ := ambient_of_displacement hs hc hb
  refine ⟨Φ, fun t => ?_⟩
  suffices hvd : v (J.curve t) = d t by simp [hΦ, hvd]
  calc
    v (J.curve t) = ∑ i, w i (J.curve t) • d t := by
      rw [show v (J.curve t) = ∑ i, term i (J.curve t) from Finset.sum_apply ..]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : w i (J.curve t) = 0
      · simp [term, hi]
      · exact congrArg (w i (J.curve t) • ·) (congrArg hp.lift (hparam i t hi))
    _ = d t := by rw [← Finset.sum_smul, hsum, one_smul]

/-- Spatial composition at each time composes the endpoint motions. -/
def composeAmbient (F G : AmbientIsotopy) : AmbientIsotopy where
  H t x := G.H t (F.H t x)
  Hinv t x := F.Hinv t (G.Hinv t x)
  smooth := G.smooth.comp (contDiff_fst.prodMk F.smooth)
  smooth_inv := F.smooth_inv.comp (contDiff_fst.prodMk G.smooth_inv)
  inv_left t x := by rw [G.inv_left, F.inv_left]
  inv_right t x := by rw [F.inv_right, G.inv_right]
  start := by funext; simp [F.start, G.start]

def invertAmbient (F : AmbientIsotopy) : AmbientIsotopy where
  H := F.Hinv
  Hinv := F.H
  smooth := F.smooth_inv
  smooth_inv := F.smooth
  inv_left := F.inv_right
  inv_right := F.inv_left
  start := by funext x; simpa [F.start] using F.inv_left 0 x

private theorem locally_uniform_on_period {T : Type*} [TopologicalSpace T] (f : T → ℝ → R3)
    (hf : Continuous (uncurry f)) (hp : ∀ z, Periodic (f z) (2 * Real.pi)) (a : T)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in 𝓝 a, ∀ t, ‖f b t - f a t‖ ≤ ε := by
  have hcont : Continuous (fun q : T × ℝ => ‖f q.1 q.2 - f a q.2‖) :=
    (hf.sub (hf.comp (continuous_const.prodMk continuous_snd))).norm
  have hlocal : ∀ᶠ b in 𝓝 a, ∀ t ∈ Icc 0 (2 * Real.pi), ‖f b t - f a t‖ < ε :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      hcont.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [hlocal] with b hb
  intro t
  obtain ⟨s, hs, he⟩ := ((hp b).sub (hp a)).exists_mem_Ico₀ (by positivity) t
  rw [show f b t - f a t = f b s - f a s from he]
  exact (hb s (Ico_subset_Icc_self hs)).le

/-- A continuous family of smooth knots with jointly continuous parameter derivatives has
smoothly ambient-isotopic fibers. The parameter space can in particular be the closed interval. -/
theorem ambient_of_knot_path {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (A : T → Knot) (hA : Continuous (fun p : T × ℝ => (A p.1).curve p.2))
    (hD : Continuous (fun p : T × ℝ => deriv (A p.1).curve p.2)) (a b : T) :
    ∃ Φ : AmbientIsotopy, ∀ t, Φ.H 1 ((A a).curve t) = (A b).curve t := by
  let R (x y : T) := ∃ Φ : AmbientIsotopy, ∀ t, Φ.H 1 ((A x).curve t) = (A y).curve t
  apply PreconnectedSpace.induction₂' R _ _ a b
  · intro x
    obtain ⟨ε, hε, extend⟩ := ambient_of_C1_close (A x)
    have hper (y : T) : Periodic (deriv (A y).curve) (2 * Real.pi) := by
      intro s
      rw [← deriv_comp_add_const, show (fun q => (A y).curve (q + 2 * Real.pi)) = (A y).curve
        from funext (A y).periodic]
    filter_upwards [locally_uniform_on_period (fun y => (A y).curve) hA (fun y => (A y).periodic) x hε,
      locally_uniform_on_period (fun y => deriv (A y).curve) hD hper x hε] with y hv hd
    let d := (A y).curve - (A x).curve
    have hp : Periodic d (2 * Real.pi) := (show Periodic _ _ from (A y).periodic).sub (A x).periodic
    obtain ⟨Φ, hΦ⟩ := extend d hp ((A y).smooth.sub (A x).smooth) hv (fun t => by
      simpa [d, deriv_sub ((A y).smooth.differentiable (by simp) t)
        ((A x).smooth.differentiable (by simp) t)] using hd t)
    have he (t : ℝ) : Φ.H 1 ((A x).curve t) = (A y).curve t := by rw [hΦ]; simp [d]
    exact ⟨⟨Φ, he⟩, ⟨invertAmbient Φ, fun t => by
      change Φ.Hinv 1 ((A y).curve t) = _
      rw [← he, Φ.inv_left]⟩⟩
  · refine ⟨?_⟩
    rintro x y z ⟨F, hF⟩ ⟨G, hG⟩
    exact ⟨composeAmbient F G, fun t => by change G.H 1 (F.H 1 _) = _; rw [hF, hG]⟩

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
