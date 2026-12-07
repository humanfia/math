import Submission.Lib.PolygonRounding.RoundFamily
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient

open LeanEval.KnotTheory Function Set Filter Metric
open scoped ContDiff NNReal Topology unitInterval

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Piccirillo__inscribedPolygonRoundings (period period_pos chord_bound ambient_displacement)

noncomputable section

/-- A small derivative bound on a period-one displacement controls its secants
relative to a fixed embedded loop. -/
theorem unit_chord_bound (f : ℝ → R3) (hf : ContDiff ℝ ∞ f) (hp : Periodic f 1)
    (hi : InjOn f (Ico 0 1)) (hr : ∀ s, deriv f s ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ (e : ℝ → R3) (k : ℝ≥0), Periodic e 1 → LipschitzWith k e →
      ∀ s t, dist (e s) (e t) ≤ ((k : ℝ) / b) * dist (f s) (f t) := by
  have hperiod : 1 ≤ period := by
    dsimp [Piccirillo__inscribedPolygonRoundings.period]
    linarith [Real.pi_gt_three]
  have shift (r : ℝ) : (r + period) / period = r / period + 1 := by
    rw [add_div, div_self period_pos.ne']
  let J : Knot := {
    curve := fun r => f (r / period)
    smooth := hf.comp (contDiff_id.div_const _)
    periodic := fun r => by rw [shift, hp]
    injOn := by
      intro r h₁ t h₂ he
      have toI (x : ℝ) (hx : x ∈ Ico 0 period) : x / period ∈ Ico 0 1 :=
        ⟨div_nonneg hx.1 period_pos.le, (div_lt_one period_pos).mpr hx.2⟩
      exact (div_left_inj₀ period_pos.ne').mp (hi (toI r h₁) (toI t h₂) he)
    immersion := by
      intro r
      have hd := ((hf.differentiable (by simp) (r / period)).hasDerivAt).scomp r
        ((hasDerivAt_id r).div_const period)
      exact hd.deriv.trans_ne (smul_ne_zero (one_div_ne_zero period_pos.ne') (hr _)) }
  obtain ⟨b, hb, _, bound⟩ := chord_bound J
  refine ⟨b,hb,fun e k hper hl s t => ?_⟩
  have lip : LipschitzWith k (fun r => e (r / period)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (hl.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ k.2
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos period_pos]
    exact div_le_self (abs_nonneg _) hperiod
  have hh := bound (fun r => e (r / period)) k (fun r => by dsimp only; rw [shift, hper]) lip
    (s * period) (t * period)
  simpa [J,period_pos.ne'] using hh

/-- Displacements satisfying a secant estimate on an indexed subset extend to
an ambient isotopy realizing their entire linear interpolation. -/
theorem motion_of_displacement_bound {A : Type*} (f e : A → R3) (c : ℝ≥0)
    (hsmall : lipschitzExtensionConstant R3 * c ≤ 1/2)
    (h : ∀ a b, dist (e a) (e b) ≤ (c : ℝ) * dist (f a) (f b)) :
    ∃ Φ : TopAmbientIsotopy, ∀ t : unitInterval, ∀ a, Φ.H t (f a) = f a + (t : ℝ) • e a := by
  classical
  cases isEmpty_or_nonempty A with
  | inl hA => exact ⟨Submission.Lib.PolygonRounding.identityIsotopy, fun _ a => isEmptyElim a⟩
  | inr hA =>
    let u (x : R3) := e (invFun f x)
    have hu (a : A) : u (f a) = e a := by
      have he := h (invFun f (f a)) a
      have hx := invFun_eq (mem_range_self a : f a ∈ range f)
      exact dist_le_zero.mp (he.trans_eq (by rw [hx, dist_self, mul_zero]))
    have hlip : LipschitzOnWith c u (range f) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
      simpa only [hu] using h a b
    obtain ⟨v,hv,huv⟩ := hlip.extend_finite_dimension
    obtain ⟨Φ,hΦ⟩ := ambient_displacement v (hv.weaken hsmall)
    refine ⟨Φ,fun t a => ?_⟩
    rw [hΦ, ← huv (mem_range_self a), hu]

/-- The endpoint respects the indexing even if a parametrization repeats points. -/
theorem ambient_of_displacement_bound {A : Type*} (f g : A → R3) (c : ℝ≥0)
    (hsmall : lipschitzExtensionConstant R3 * c ≤ 1/2)
    (h : ∀ a b, dist (g a - f a) (g b - f b) ≤ (c : ℝ) * dist (f a) (f b)) :
    ∃ Φ : TopAmbientIsotopy, ∀ a, Φ.H 1 (f a) = g a := by
  obtain ⟨Φ,hΦ⟩ := motion_of_displacement_bound f (fun a => g a - f a) c hsmall h
  exact ⟨Φ,fun a => by simpa using hΦ 1 a⟩

/-- Compactness of one period upgrades pointwise continuity in time to a
uniform estimate on the entire parameter line. -/
theorem eventually_uniform_periodic {T : Type*} [TopologicalSpace T]
    (F : T → ℝ → R3) (hF : Continuous (fun p : T × ℝ => F p.1 p.2))
    (hp : ∀ t, Periodic (F t) 1) (s : T) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ∀ r, dist (F t r) (F s r) < ε := by
  let U := {p : T × ℝ | dist (F p.1 p.2) (F s p.2) < ε}
  have hc : Continuous (fun p : T × ℝ => (s,p.2)) := continuous_const.prodMk continuous_snd
  have ho : IsOpen U := isOpen_lt (hF.dist (hF.comp hc)) continuous_const
  have hs : ({s} : Set T) ×ˢ Icc (0:ℝ) 1 ⊆ U := by
    rintro ⟨t,r⟩ ⟨ht, _⟩
    obtain rfl : t = s := ht
    simpa [U] using hε
  obtain ⟨u,v,hu,_,hsu,hv,huv⟩ := generalized_tube_lemma (s := {s})
    (t := Icc (0:ℝ) 1) isCompact_singleton isCompact_Icc ho hs
  filter_upwards [hu.mem_nhds (hsu (mem_singleton s))] with t ht r
  have he : Periodic (fun x => dist (F t x) (F s x)) 1 := fun x => by dsimp only; rw [hp t x, hp s x]
  obtain ⟨a,ha,eq⟩ := he.exists_mem_Ico₀ zero_lt_one r
  change dist (F t r) (F s r) = dist (F t a) (F s a) at eq
  rw [eq]
  exact huv (a := (t,a)) ⟨ht,hv (Ico_subset_Icc_self ha)⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid
