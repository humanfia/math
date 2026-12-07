import Submission.Port.RealIrreducible
import Mathlib
import Submission.LeanPool.Rado.Surface.Perron
import Submission.LeanPool.Rado.Complex.SubMean

/-!
# Basic lemmas for the Green function construction

* connectedness of planar annuli;
* connectedness of a connected open set minus a compact piece of a chart disk;
* the maximum principle near a logarithmic pole (the `δ`-trick).
-/

open Set Filter Topology Metric Rado

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- Planar annuli (possibly punctured disks) are connected. -/
theorem isConnected_annulus (c : ℂ) {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h : r₁ < r₂) :
    IsConnected {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂} := by
  have heq : {z : ℂ | r₁ < ‖z - c‖ ∧ ‖z - c‖ < r₂} =
      (fun p : ℝ × ℝ ↦ c + (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo r₁ r₂ ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨hz.1, hz.2⟩, trivial⟩, ?_⟩
      simp only
      rw [Complex.norm_mul_exp_arg_mul_I (z - c)]
      ring
    · rintro ⟨⟨s, θ⟩, ⟨⟨h1, h2⟩, -⟩, rfl⟩
      have hs : 0 < s := h0.trans_lt h1
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_exp_ofReal_mul_I, mul_one, abs_of_pos hs, mem_ofPred_eq]
      exact ⟨h1, h2⟩
  rw [heq]
  exact ((isConnected_Ioo h).prod isConnected_univ).image _ (by fun_prop)

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A connected open set stays connected after removing a closed piece `K` of an open
`D ⊆ Ω` such that `D \ K` is connected. -/
theorem isConnected_sdiff_of_connected_collar {Ω K D : Set X} (hΩo : IsOpen Ω)
    (hΩc : IsConnected Ω) (hK : IsClosed K) (hDo : IsOpen D) (hKD : K ⊆ D) (hDΩ : D ⊆ Ω)
    (hDK : IsConnected (D \ K)) : IsConnected (Ω \ K) := by
  have : LocallyConnectedSpace X := Rado.locallyConnectedSpace
  have hAo : IsOpen (Ω \ K) := hΩo.sdiff hK
  obtain ⟨x₀, hx₀⟩ := hDK.nonempty
  set C₀ := connectedComponentIn (Ω \ K) x₀
  have hx₀A : x₀ ∈ Ω \ K := ⟨hDΩ hx₀.1, hx₀.2⟩
  have hDKC : D \ K ⊆ C₀ :=
    hDK.isPreconnected.subset_connectedComponentIn hx₀ fun z hz ↦ ⟨hDΩ hz.1, hz.2⟩
  suffices hsub : Ω \ K ⊆ C₀ by
    have hC : C₀ = Ω \ K := Subset.antisymm (connectedComponentIn_subset _ _) hsub
    rw [← hC]
    exact isConnected_connectedComponentIn_iff.mpr hx₀A
  intro y hy
  set C' := connectedComponentIn (Ω \ K) y
  have hyC' : y ∈ C' := mem_connectedComponentIn hy
  by_cases hmeet : (C' ∩ (D \ K)).Nonempty
  · obtain ⟨z, hzC', hzDK⟩ := hmeet
    have h1 : C' = connectedComponentIn (Ω \ K) z := connectedComponentIn_eq hzC'
    have h2 : C₀ = connectedComponentIn (Ω \ K) z := connectedComponentIn_eq (hDKC hzDK)
    rw [← h2] at h1
    exact h1 ▸ hyC'
  · exfalso
    rw [not_nonempty_iff_eq_empty] at hmeet
    have hC'D : C' ∩ D = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hzC' hzD
      have hzA : z ∈ Ω \ K := connectedComponentIn_subset _ _ hzC'
      have : z ∈ C' ∩ (D \ K) := ⟨hzC', hzD, hzA.2⟩
      rw [hmeet] at this
      exact this
    have hC'o : IsOpen C' := hAo.connectedComponentIn
    -- `C'` is relatively closed in `Ω`
    have hclosed : closure C' ∩ Ω ⊆ C' := by
      rintro z ⟨hzcl, hzΩ⟩
      have hzD : z ∉ D := by
        intro hzD
        obtain ⟨w, hwD, hwC'⟩ := mem_closure_iff.mp hzcl D hDo hzD
        have : w ∈ C' ∩ D := ⟨hwC', hwD⟩
        rw [hC'D] at this
        exact this
      have hzA : z ∈ Ω \ K := ⟨hzΩ, fun hzK ↦ hzD (hKD hzK)⟩
      obtain ⟨w, hwz, hwC'⟩ :=
        mem_closure_iff.mp hzcl _ hAo.connectedComponentIn (mem_connectedComponentIn hzA)
      have heq := (connectedComponentIn_eq hwz).trans (connectedComponentIn_eq hwC').symm
      have hzz : z ∈ connectedComponentIn (Ω \ K) z := mem_connectedComponentIn hzA
      rwa [heq] at hzz
    -- so it is all of `Ω`, contradicting `C' ∩ D = ∅`
    have hΩsub : Ω ⊆ C' := by
      have hpre := hΩc.isPreconnected
      refine hpre.subset_of_closure_inter_subset hC'o ⟨y, hy.1, hyC'⟩ hclosed
    obtain ⟨d, hd⟩ := hDK.nonempty
    have : d ∈ C' ∩ D := ⟨hΩsub (hDΩ hd.1), hd.1⟩
    rw [hC'D] at this
    exact this

end Surface

/-- The logarithm of the distance to a point is harmonic away from that point. -/
theorem harmonicOnNhd_log_norm_sub (c : ℂ) :
    InnerProductSpace.HarmonicOnNhd (fun z : ℂ ↦ Real.log ‖z - c‖) {c}ᶜ := by
  intro z hz
  exact (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm (sub_ne_zero.mpr hz)

/-- **Maximum principle near a logarithmic pole.** A sub-mean-value function on a punctured disk
bounded above by `C - log ‖z - c‖` near the centre is bounded by `log (R / ‖z - c‖)` plus its
maximum on the boundary circle. -/
theorem le_log_add_of_subMeanOn {f : ℂ → ℝ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : SubMeanOn f (ball c R \ {c})) (hfc : ContinuousOn f (closedBall c R \ {c}))
    {C : ℝ} (hsing : ∀ z ∈ ball c R, z ≠ c → f z ≤ C - Real.log ‖z - c‖)
    {M : ℝ} (hM : ∀ z ∈ sphere c R, f z ≤ M) :
    ∀ z ∈ ball c R, z ≠ c → f z ≤ Real.log (R / ‖z - c‖) + M := by
  intro z₀ hz₀ hz₀c
  have hd₀ : 0 < ‖z₀ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₀c)
  have hd₀R : ‖z₀ - c‖ < R := by rwa [mem_ball, dist_eq_norm] at hz₀
  -- it suffices to prove the bound with an extra `δ log` for every `δ > 0`
  suffices key : ∀ δ > 0, f z₀ ≤ (1 + δ) * Real.log (R / ‖z₀ - c‖) + M by
    have hlog : 0 ≤ Real.log (R / ‖z₀ - c‖) :=
      Real.log_nonneg ((one_le_div hd₀).mpr hd₀R.le)
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set δ := ε / (Real.log (R / ‖z₀ - c‖) + 1)
    have hδ : 0 < δ := div_pos hε (by linarith)
    have h1 := key δ hδ
    have h2 : δ * Real.log (R / ‖z₀ - c‖) < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  intro δ hδ
  -- the comparison function on an annulus `ε < ‖z - c‖ < R`
  set F : ℂ → ℝ := fun z ↦ f z - (1 + δ) * (Real.log R - Real.log ‖z - c‖) with hF
  -- choose the inner radius so that `F ≤ M` on the inner circle
  obtain ⟨ε, hε0, hεz, hεM⟩ : ∃ ε, 0 < ε ∧ ε < ‖z₀ - c‖ ∧
      C - (1 + δ) * Real.log R + δ * Real.log ε ≤ M := by
    have htend : Tendsto (fun ε : ℝ ↦ C - (1 + δ) * Real.log R + δ * Real.log ε)
        (𝓝[>] 0) atBot := by
      have := (Real.tendsto_log_nhdsGT_zero).const_mul_atBot hδ
      exact tendsto_atBot_add_const_left _ _ this
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < ‖z₀ - c‖ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hd₀) fun ε hε ↦ hε.2
    have h3 := htend.eventually_le_atBot M
    exact (h1.and (h2.and h3)).exists
  set U : Set ℂ := {z | ε < ‖z - c‖ ∧ ‖z - c‖ < R} with hU
  have hnc : Continuous fun z : ℂ ↦ ‖z - c‖ := continuous_norm.comp (continuous_id.sub continuous_const)
  have hUo : IsOpen U := (isOpen_lt continuous_const hnc).inter (isOpen_lt hnc continuous_const)
  have hUb : Bornology.IsBounded U := isBounded_ball.subset fun z hz ↦ by
    rw [mem_ball, dist_eq_norm]; exact hz.2
  have hclU : closure U ⊆ {z | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} :=
    closure_minimal (fun z hz ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_const hnc).inter (isClosed_le hnc continuous_const))
  have hclsub : {z : ℂ | ε ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} ⊆ closedBall c R \ {c} := by
    intro z hz
    refine ⟨by rw [mem_closedBall, dist_eq_norm]; exact hz.2, fun hzc ↦ ?_⟩
    have hzz : z = c := hzc
    subst hzz
    simp only [mem_ofPred_eq, sub_self, norm_zero] at hz
    linarith [hz.1]
  -- `F` is a sub-mean-value function on `U`, continuous up to the boundary
  have hlogh : MeanEqOn (fun z ↦ (1 + δ) * (Real.log ‖z - c‖ - Real.log R)) U := by
    have hh : InnerProductSpace.HarmonicOnNhd
        (fun z ↦ (1 + δ) * (Real.log ‖z - c‖ - Real.log R)) U := by
      intro z hz
      have hzc : z ∈ ({c}ᶜ : Set ℂ) := fun h ↦ by
        have hzz : z = c := h
        subst hzz
        simp only [hU, mem_ofPred_eq, sub_self, norm_zero] at hz
        linarith [hz.1]
      have h1 := (harmonicOnNhd_log_norm_sub c z hzc).sub (InnerProductSpace.harmonicAt_const (Real.log R))
      have h2 := h1.const_smul (c := 1 + δ)
      convert h2 using 1
    exact HarmonicOnNhd.meanEqOn hh
  have hFsub : SubMeanOn F U := by
    have h1 : SubMeanOn f U := hf.mono fun z hz ↦ ⟨by
      rw [mem_ball, dist_eq_norm]; exact hz.2, fun hzc ↦ by
        have hzz : z = c := hzc
        subst hzz
        simp only [hU, mem_ofPred_eq, sub_self, norm_zero] at hz
        linarith [hz.1]⟩
    have := h1.add_meanEq hlogh
    convert this using 1
    ext z
    simp only [hF, Pi.add_apply]
    ring
  have hFc : ContinuousOn F (closure U) := by
    refine (hfc.mono (hclU.trans hclsub)).sub (ContinuousOn.mul continuousOn_const ?_)
    refine continuousOn_const.sub (ContinuousOn.log (by fun_prop) fun z hz ↦ ?_)
    have := (hclU.trans hclsub) hz
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr this.2)
  have hbd : ∀ z ∈ frontier U, F z ≤ M := by
    intro z hz
    have hzcl := hclU hz.1
    have hznot : z ∉ U := by
      have := hz.2
      rwa [hUo.interior_eq] at this
    by_cases hzR : ‖z - c‖ = R
    · have hzs : z ∈ sphere c R := by rw [mem_sphere, dist_eq_norm]; exact hzR
      simp only [hF, hzR, sub_self, mul_zero, sub_zero]
      exact hM z hzs
    · have hzε : ‖z - c‖ = ε := by
        by_contra hne
        exact hznot ⟨lt_of_le_of_ne hzcl.1 (Ne.symm hne), lt_of_le_of_ne hzcl.2 hzR⟩
      have hzb : z ∈ ball c R := by rw [mem_ball, dist_eq_norm, hzε]; linarith
      have hzc : z ≠ c := fun h ↦ by rw [h, sub_self, norm_zero] at hzε; linarith
      have := hsing z hzb hzc
      simp only [hF, hzε]
      rw [hzε] at this
      nlinarith
  have hz₀U : z₀ ∈ U := ⟨hεz, hd₀R⟩
  have := hFsub.le_of_frontier_le hUo hUb hFc hbd z₀ (subset_closure hz₀U)
  simp only [hF] at this
  rw [Real.log_div hR.ne' hd₀.ne']
  linarith

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
