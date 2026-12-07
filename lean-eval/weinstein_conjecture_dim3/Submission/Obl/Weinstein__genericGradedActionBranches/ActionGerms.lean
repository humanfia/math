import Submission.Lib.MonopoleCurve

/-! # Separation of a finite family of one-sided action germs -/

namespace Submission.Obl.Weinstein__genericGradedActionBranches

open Submission.Lib.MonopoleCurve
open Filter Set
open scoped Topology

/-- Restricting to either open half-line leaves an ordinary neighborhood
at every interior point sufficiently close to the center. -/
theorem side_localizes {r σ : ℝ} {P : ℝ → Prop} (hp : ∀ᶠ x in side r σ, P x) :
    ∀ᶠ x in side r σ, ∀ᶠ y in 𝓝 x, P y := by
  let U := {s : ℝ | 0 < σ * (s-r)}
  have hopen : IsOpen U := isOpen_lt continuous_const (continuous_const.mul (continuous_id.sub continuous_const))
  change ∀ᶠ x in 𝓝[U] r, _
  filter_upwards [eventually_eventually_nhdsWithin.mpr hp, self_mem_nhdsWithin] with x hpx hx
  rwa [hopen.nhdsWithin_eq hx] at hpx

private theorem analytic_pow_pullback {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    {m : ℕ} (hm : 0 < m) : AnalyticAt ℝ (fun t : ℝ => f (t ^ m)) 0 := by
  have h : AnalyticAt ℝ f ((0 : ℝ) ^ m) := by simpa [zero_pow hm.ne'] using hf
  exact h.comp (f := fun t : ℝ => t ^ m) (analyticAt_id.pow m)

/-- Pass to a common positive root of the displacement and apply the
isolated-zeros theorem there. This includes identical and tangent branches. -/
theorem root_germs_eq_or_ne {r σ : ℝ} {v w : C(ℝ, ℝ)}
    (hv : RootGerm r σ v) (hw : RootGerm r σ w) :
    (∀ᶠ s in side r σ, v s = w s) ∨ ∀ᶠ s in side r σ, v s ≠ w s := by
  obtain ⟨n, hn, f, hf, hfv⟩ := hv
  obtain ⟨m, hm, g, hg, hgw⟩ := hw
  let b : ℝ := 1 / ((n : ℝ) * m)
  let z (s : ℝ) := (σ * (s-r)) ^ b
  have hb : 0 < b := by dsimp [b]; positivity
  have hside : ∀ᶠ s in side r σ, 0 < σ * (s-r) := self_mem_nhdsWithin
  have hc : Continuous z := (Real.continuous_rpow_const hb.le).comp
    (continuous_const.mul (continuous_id.sub continuous_const))
  have hz : Tendsto z (side r σ) (𝓝 0) := by
    have hzero : z r = 0 := by simp [z, Real.zero_rpow hb.ne']
    rw [← hzero]
    exact (hc.tendsto r).mono_left nhdsWithin_le_nhds
  have hpunct : Tendsto z (side r σ) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hz, hside.mono fun _ hs => (Real.rpow_pos_of_pos hs b).ne'⟩
  have hform : ∀ᶠ s in side r σ, v s = f (z s ^ m) ∧ w s = g (z s ^ n) := by
    filter_upwards [hside, hfv, hgw] with s hs hv' hw'
    have hm' : b * m = 1 / (n : ℝ) := by dsimp [b]; field_simp
    have hn' : b * n = 1 / (m : ℝ) := by dsimp [b]; field_simp
    simpa only [z, ← Real.rpow_mul_natCast hs.le, hm', hn'] using And.intro hv' hw'
  rcases (analytic_pow_pullback hf hm).eventually_eq_or_eventually_ne
      (analytic_pow_pullback hg hn) with h | h
  · exact Or.inl ((hz.eventually h).and hform |>.mono fun _ ⟨he, hv', hw'⟩ =>
      hv'.trans (he.trans hw'.symm))
  · exact Or.inr ((hpunct.eventually h).and hform |>.mono fun _ ⟨he, hv', hw'⟩ hsame =>
      he (hv'.symm.trans (hsame.trans hw')))

/-- The equality relation on any finite list of such germs eventually
agrees with the equality relation throughout a neighborhood of each point. -/
theorem stable_coincidences {r σ : ℝ} (A : Finset C(ℝ, ℝ))
    (ha : ∀ v ∈ A, RootGerm r σ v) :
    ∀ᶠ s in side r σ, ∀ᶠ t in 𝓝 s, ∀ v ∈ A, ∀ w ∈ A, v s = w s → v t = w t := by
  have hpartition : ∀ᶠ s in side r σ, ∀ v ∈ A, ∀ w ∈ A,
      v s = w s ↔ ⇑v =ᶠ[side r σ] ⇑w := by
    apply A.eventually_all.mpr
    intro v hv
    apply A.eventually_all.mpr
    intro w hw
    by_cases heq : ⇑v =ᶠ[side r σ] ⇑w
    · exact heq.mono fun _ h => iff_of_true h heq
    · have hne := (root_germs_eq_or_ne (ha v hv) (ha w hw)).resolve_left heq
      exact hne.mono fun _ h => iff_of_false h heq
  filter_upwards [hpartition, side_localizes hpartition] with s hs hnear
  exact hnear.mono fun t ht v hv w hw heq =>
    (ht v hv w hw).mpr ((hs v hv w hw).mp heq)

/-- Two punctured half-neighborhoods cover the deleted neighborhood. -/
theorem eventually_punctured_of_sides {r : ℝ} {P : ℝ → Prop}
    (hpos : ∀ᶠ s in side r 1, P s) (hneg : ∀ᶠ s in side r (-1), P s) :
    ∀ᶠ s in 𝓝[≠] r, P s := by
  rw [← nhdsLT_sup_nhdsGT, eventually_sup]
  constructor
  · simpa [side, neg_sub, Set.Iio] using hneg
  · simpa [side, Set.Ioi] using hpos

/-- Move the threshold into the open tail so exceptions cannot accumulate at its boundary. -/
theorem locally_finite_exceptions {P : ℝ → Prop} {B : ℝ}
    (hp : ∀ r, B < r → ∀ᶠ s in 𝓝[≠] r, P s) :
    ∃ (S : Set ℝ) (T : ℝ), (∀ x y, (S ∩ Icc x y).Finite) ∧ ∀ r, T < r → r ∉ S → P r := by
  classical
  let S := {s : ℝ | B+1 ≤ s ∧ ¬ P s}
  have hdiscrete (r : ℝ) : ∀ᶠ s in 𝓝[≠] r, s ∉ S := by
    by_cases hr : B < r
    · exact (hp r hr).mono fun _ hs hS => hS.2 hs
    · have hr' : r < B+1 := by linarith
      exact ((gt_mem_nhds hr').filter_mono nhdsWithin_le_nhds).mono fun _ hs hS => hs.not_ge hS.1
  refine ⟨S, B+1, fun x y => ?_, fun r hr hs => by_contra fun h => hs ⟨hr.le, h⟩⟩
  by_contra h
  obtain ⟨r, _, hr⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h isCompact_Icc inter_subset_right
  exact (accPt_iff_frequently_nhdsNE.mp hr) ((hdiscrete r).mono fun _ hS hs => hS hs.1)

end Submission.Obl.Weinstein__genericGradedActionBranches
