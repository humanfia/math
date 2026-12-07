import Mathlib
import ChallengeDeps

open Function Filter Set
open LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives

/-- Conjugate a map by dilations about a fixed center, putting the identity at time zero. -/
private noncomputable def rescale (f : R3 → R3) (a : R3) (t : ℝ) (x : R3) : R3 :=
  if t = 0 then x else a + t⁻¹ • (f (a + t • (x - a)) - a)

private theorem rescale_smooth {f : R3 → R3} {a : R3} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfix : f =ᶠ[𝓝 a] id) :
    ContDiff ℝ (⊤ : ℕ∞) (uncurry (rescale f a)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let z (q : ℝ × R3) := a + q.1 • (q.2 - a)
  have hz : ContDiff ℝ (⊤ : ℕ∞) z := by dsimp [z]; fun_prop
  by_cases h : p.1 = 0
  · have ht : Tendsto z (𝓝 p) (𝓝 a) := by simpa [z, h] using (hz.continuous.tendsto p)
    apply (contDiffAt_snd (𝕜 := ℝ) (p := p)).congr_of_eventuallyEq
    filter_upwards [ht.eventually hfix] with q hq
    change (if q.1 = 0 then q.2 else a + q.1⁻¹ • (f (z q) - a)) = q.2
    rw [hq]
    by_cases hq0 : q.1 = 0
    · simp [hq0]
    · simp [hq0, z, smul_smul]
  · have hn : ∀ᶠ q : ℝ × R3 in 𝓝 p, q.1 ≠ 0 :=
      continuous_fst.continuousAt.eventually_ne h
    have hs : ContDiffAt ℝ (⊤ : ℕ∞)
        (fun q : ℝ × R3 => a + q.1⁻¹ • (f (z q) - a)) p :=
      contDiffAt_const.add ((contDiffAt_fst.inv h).smul ((hf.comp hz).contDiffAt.sub contDiffAt_const))
    apply hs.congr_of_eventuallyEq
    filter_upwards [hn] with q hq
    simp [uncurry, rescale, hq, z]

private theorem rescale_inverse {f g : R3 → R3} (h : LeftInverse g f) (a : R3)
    (t : ℝ) : LeftInverse (rescale g a t) (rescale f a t) := by
  intro x
  by_cases ht : t = 0
  · simp [rescale, ht]
  · simp [rescale, ht, smul_smul, h _]

/-- A smooth ambient equivalence which is the identity near any point is the time-one map
of a smooth ambient isotopy on the full real time axis. -/
theorem exists_ambient_of_fixed_germ {f g : R3 → R3} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hl : LeftInverse g f) (hr : RightInverse g f)
    {a : R3} (ha : f =ᶠ[𝓝 a] id) :
    ∃ Φ : AmbientIsotopy, Φ.H 1 = f := by
  have hga : g =ᶠ[𝓝 a] id := by
    filter_upwards [ha] with x hx
    simpa [hx] using hl x
  refine ⟨{
    H := rescale f a
    Hinv := rescale g a
    smooth := rescale_smooth hf ha
    smooth_inv := rescale_smooth hg hga
    inv_left := rescale_inverse hl a
    inv_right := rescale_inverse hr a
    start := by funext; simp [rescale]
  }, ?_⟩
  funext x
  simp [rescale]

/-- Adding a compactly supported smooth displacement with small derivative gives a time-one map. -/
theorem ambient_of_displacement {v : R3 → R3} (hs : ContDiff ℝ (⊤ : ℕ∞) v)
    (hc : HasCompactSupport v) (hb : ∀ x, ‖fderiv ℝ v x‖ ≤ 1 / 2) :
    ∃ Φ : AmbientIsotopy, Φ.H 1 = fun x => x + v x := by
  let I := ContinuousLinearEquiv.refl ℝ R3
  have hl : LipschitzWith (1 / 2) v :=
    lipschitzWith_of_nnNorm_fderiv_le (hs.differentiable (by simp)) (fun x => by
      exact_mod_cast hb x)
  let f (x : R3) := x + v x
  have ha : ApproximatesLinearOn f (I : R3 →L[ℝ] R3) univ (1 / 2) := by
    apply LipschitzOnWith.approximatesLinearOn
    simpa [f, I, Pi.sub_def] using hl.lipschitzOnWith (s := univ)
  let e := ha.toHomeomorph f (Or.inr (by norm_num [I]))
  have he : (e : R3 → R3) = f := rfl
  have hse : ContDiff ℝ (⊤ : ℕ∞) (e : R3 → R3) := by rw [he]; exact contDiff_id.add hs
  let : CompleteSpace (R3 →L[ℝ] R3) := FiniteDimensional.completeSpace ℝ _
  let : HasSummableGeomSeries (R3 →L[ℝ] R3) := instHasSummableGeomSeriesOfCompleteSpace
  let U (x : R3) : (R3 →L[ℝ] R3)ˣ := (1 : (R3 →L[ℝ] R3)ˣ).add (fderiv ℝ v x)
    (by simpa using (hb x).trans_lt (by norm_num : (1 : ℝ) / 2 < 1))
  have hde (x : R3) : HasFDerivAt e
      (ContinuousLinearEquiv.unitsEquiv ℝ R3 (U x) : R3 →L[ℝ] R3) x :=
    (hasFDerivAt_id x).add ((hs.differentiable (by simp) x).hasFDerivAt)
  have hex : ∃ a : R3, a ∉ tsupport v := by
    by_contra! h
    exact (show IsCompact (tsupport v) from hc).ne_univ (eq_univ_of_forall h)
  obtain ⟨a, ha⟩ := hex
  apply exists_ambient_of_fixed_germ hse (e.contDiff_symm hde hse) e.left_inv e.right_inv (a := a)
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ha] with x hx
  simp [he, f, hx]

end Submission.Obl.Piccirillo__smoothAmbientOfRepresentatives
