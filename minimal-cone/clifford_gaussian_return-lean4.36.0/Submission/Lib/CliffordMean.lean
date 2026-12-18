import Submission.Lib.CliffordMean.Truncate

/-!
# Convergence of full link means from local convergence and the moment bound

First cap the Gram density at a constant large enough to include all chart
radii up to a given threshold, for every sufficiently large dimension. The
capped integrals converge to the *full* Gaussian mean if the cap is also
larger than the limiting density everywhere. The deficit is bounded by a
small fraction of the unknown full link mean. We absorb this fraction using
finiteness in each dimension, with no uniform bound required at the rim.
-/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology ENNReal

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordMean
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open MeasureTheory Submission.Lib.CliffordChart

theorem absorb {m c b : ℝ≥0∞} {t : ℝ} (hm : m ≠ ⊤) (hc : c ≤ m) (hb : b ≠ ⊤)
    (ht : 0 ≤ t) (ht' : t < 1)
    (he : m ≤ c + ENNReal.ofReal t * m)
    (hcb : c.toReal + t * b.toReal < b.toReal) : m < b := by
  have hcf := ne_top_of_le_ne_top hm hc
  have htf := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := t)) hm
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hcf,htf⟩) he
  rw [ENNReal.toReal_add hcf htf, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at h
  rw [← ENNReal.toReal_lt_toReal hm hb]
  by_contra! h'
  nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr h')]

theorem choose_radius {d b : ℝ} (h : d < b) :
    ∃ r : ℝ, 0 < r ∧ 10 / r < 1 ∧ d + 10 / r * b < b := by
  have ht : Tendsto (fun r : ℝ => 10 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have ht' : Tendsto (fun r : ℝ => d + 10 / r * b) atTop (𝓝 d) := by
    simpa using (ht.mul_const b).const_add d
  exact ((eventually_gt_atTop 0).and ((ht.eventually (gt_mem_nhds one_pos)).and
    (ht'.eventually (gt_mem_nhds h)))).exists

/-- Moment control and local derivative convergence suffice for the area limit. -/
theorem mean_limit (H : Profile) (P : ℕ → Profile) (J : Param) (A : ℕ → Param) (N : ℕ)
    (hN : 2 ≤ N) (hj : Parametrizes H J) (hA : ∀ k ≥ N, Parametrizes (P k) (A k))
    (hc : ParamConvergence A J) (hm : ∀ k ≥ N, MomentBound k (A k)) :
    diskMean J < ⊤ ∧ Tendsto (fun k => linkMean k (A k)) atTop (𝓝 (diskMean J)) := by
  have hfin := disk_finite hj
  have hP : ∀ᶠ k in atTop, ∃ Q, Parametrizes Q (A k) :=
    (eventually_ge_atTop N).mono fun k hk => ⟨P k,hA k hk⟩
  obtain ⟨B,hB,hg⟩ := jac_global_bound hj 0
  refine ⟨hfin, tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b hb
    have ht := cap_limit hj hc hP hB (fun v => hg v 1 one_pos)
    exact (ht.eventually (lt_mem_nhds hb)).mono fun k hk => lt_of_lt_of_le hk (cap_le k _ _)
  · intro b hb
    by_cases ht : b = ⊤
    · subst b
      exact (eventually_ge_atTop N).mono fun k hk => link_finite (hN.trans hk) (hA k hk)
    obtain ⟨r,hr,ht',he⟩ := choose_radius ((ENNReal.toReal_lt_toReal hfin.ne ht).mpr hb)
    obtain ⟨C,hC,hlocal⟩ := local_bound hj hc r
    have hmax : max B C ≠ ⊤ := (max_lt (lt_top_iff_ne_top.mpr hB)
      (lt_top_iff_ne_top.mpr hC)).ne
    have hlim := cap_limit hj hc hP hmax
      (fun v => (hg v 1 one_pos).trans (le_max_left B C))
    have hu := ((ENNReal.tendsto_toReal hfin.ne).comp hlim).add_const (10 / r * b.toReal)
    filter_upwards [eventually_ge_atTop N, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop r), hlocal, hu.eventually (gt_mem_nhds he)] with k hk hkr hl hu'
    have hk' := hN.trans hk
    apply absorb (link_finite hk' (hA k hk)).ne (cap_le k (A k) (max B C)) ht
      (by positivity) ht' _ hu'
    exact cap_error hr hk' hkr (fun v s hs hv =>
      (hl ⟨P k,hA k hk⟩ v s hs hv).trans (le_max_right _ _)) (hm k hk)

end Submission.Lib.CliffordMean
