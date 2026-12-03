import Mathlib

namespace Submission.Obl.iharm_visc_stability

open Filter Topology Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Stability at a strict upper contact. Compact maxima supply the nearby tests. -/
lemma stability_at_strict_test
    (U : Set V) (g : ℕ → V → ℝ) (g₀ : V → ℝ)
    (ξ : ℕ → (V →L[ℝ] ℝ) → V) (ξ₀ : (V →L[ℝ] ℝ) → V)
    (hU : IsOpen U) (hg : ∀ k, ContinuousOn (g k) U)
    (hgg : TendstoLocallyUniformlyOn g g₀ atTop U)
    (hξ₀ : Continuous ξ₀) (hξ : TendstoLocallyUniformly ξ ξ₀ atTop)
    (hsub : ∀ᶠ k in atTop, ∀ z ∈ U, ∀ φ : V → ℝ,
      ContDiffAt ℝ 2 φ z → φ z = g k z →
      (∀ᶠ y in 𝓝 z, g k y ≤ φ y) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ k (fderiv ℝ φ z)) (ξ k (fderiv ℝ φ z)))
    (z : V) (hz : z ∈ U) (φ : V → ℝ) (hφ : ContDiffAt ℝ 2 φ z)
    (htouch : φ z = g₀ z)
    (hstrict : ∀ᶠ y in 𝓝 z, y ≠ z → g₀ y < φ y) :
    0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z)) := by
  classical
  have hlocal : ∀ᶠ y in 𝓝 z,
      y ∈ U ∧ ContDiffAt ℝ 2 φ y ∧ (y ≠ z → g₀ y < φ y) := by
    filter_upwards [hU.mem_nhds hz, hφ.eventually (by norm_num), hstrict] with y hy hdy hsy
    exact ⟨hy, hdy, hsy⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlocal
  let K := Metric.closedBall z r
  have hzK : z ∈ K := Metric.mem_closedBall_self hr.le
  have hKU : K ⊆ U := fun y hy => (hball hy).1
  have hφK : ContinuousOn φ K := fun y hy => (hball hy).2.1.continuousAt.continuousWithinAt
  have hK : IsCompact K := isCompact_closedBall z r
  have hmax : ∀ k, ∃ x ∈ K, IsMaxOn (fun y => g k y - φ y) K x := by
    intro k
    exact hK.exists_isMaxOn ⟨z, hzK⟩ ((hg k).mono hKU |>.sub hφK)
  choose x hxK hxmax using hmax
  obtain ⟨w, hwK, n, hn, hxw⟩ := hK.tendsto_subseq hxK
  have hg₀ : ContinuousOn g₀ U :=
    hgg.continuousOn (Filter.Eventually.of_forall hg).frequently
  have hggn : TendstoLocallyUniformlyOn (fun k => g (n k)) g₀ atTop U := by
    intro s hs y hy
    obtain ⟨t, ht, h⟩ := hgg s hs y hy
    exact ⟨t, ht, hn.tendsto_atTop.eventually h⟩
  have hxwU : Tendsto (x ∘ n) atTop (𝓝[U] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxw, .of_forall fun k => hKU (hxK (n k))⟩
  have hlimx : Tendsto (fun k => g (n k) (x (n k))) atTop (𝓝 (g₀ w)) :=
    hggn.tendsto_comp (hg₀ w (hKU hwK)) (hKU hwK) hxwU
  have hlimz : Tendsto (fun k => g (n k) z) atTop (𝓝 (g₀ z)) :=
    (hgg.tendsto_at hz).comp hn.tendsto_atTop
  have hlimφ : Tendsto (fun k => φ (x (n k))) atTop (𝓝 (φ w)) :=
    (hφK w hwK).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hxw, .of_forall fun k => hxK (n k)⟩)
  have hle : g₀ z - φ z ≤ g₀ w - φ w :=
    le_of_tendsto_of_tendsto (hlimz.sub_const _) (hlimx.sub hlimφ)
      (.of_forall fun k => hxmax (n k) hzK)
  have hwz : w = z := by
    by_contra hne
    have hlt := (hball hwK).2.2 hne
    linarith
  subst w
  have hxz : Tendsto (fun k => x (n k)) atTop (𝓝 z) := hxw
  have hξn : TendstoLocallyUniformly (fun k => ξ (n k)) ξ₀ atTop := by
    intro s hs L
    obtain ⟨t, ht, h⟩ := hξ s hs L
    exact ⟨t, ht, hn.tendsto_atTop.eventually h⟩
  have hD : Tendsto (fun k => fderiv ℝ φ (x (n k))) atTop (𝓝 (fderiv ℝ φ z)) :=
    (hφ.continuousAt_fderiv (by norm_num)).tendsto.comp hxz
  have hdir : Tendsto (fun k => ξ (n k) (fderiv ℝ φ (x (n k)))) atTop
      (𝓝 (ξ₀ (fderiv ℝ φ z))) := hξn.tendsto_comp hξ₀.continuousAt hD
  have hDD : Tendsto (fun k => fderiv ℝ (fderiv ℝ φ) (x (n k))) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) z)) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).tendsto.comp hxz
  have hEval : Continuous
      (fun p : (V →L[ℝ] V →L[ℝ] ℝ) × V × V => p.1 p.2.1 p.2.2) := by
    fun_prop
  have hlim : Tendsto
      (fun k => fderiv ℝ (fderiv ℝ φ) (x (n k))
        (ξ (n k) (fderiv ℝ φ (x (n k)))) (ξ (n k) (fderiv ℝ φ (x (n k)))))
      atTop (𝓝 (fderiv ℝ (fderiv ℝ φ) z
        (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z)))) :=
    (hEval.tendsto _).comp (hDD.prodMk_nhds (hdir.prodMk_nhds hdir))
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
  filter_upwards [hn.tendsto_atTop.eventually hsub,
    hxz (Metric.ball_mem_nhds z hr)] with k hk hki
  let c := g (n k) (x (n k)) - φ (x (n k))
  let ψ : V → ℝ := fun y => φ y + c
  have hdψ : fderiv ℝ ψ = fderiv ℝ φ := funext fun y => fderiv_add_const c
  have hψ : ContDiffAt ℝ 2 ψ (x (n k)) := (hball (hxK (n k))).2.1.add contDiffAt_const
  have hψeq : ψ (x (n k)) = g (n k) (x (n k)) := by dsimp [ψ, c]; ring
  have hψabove : ∀ᶠ y in 𝓝 (x (n k)), g (n k) y ≤ ψ y := by
    have hKnhds : K ∈ 𝓝 (x (n k)) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hki) Metric.ball_subset_closedBall
    filter_upwards [hKnhds] with y hy
    have hm := hxmax (n k) hy
    change g (n k) y - φ y ≤ g (n k) (x (n k)) - φ (x (n k)) at hm
    dsimp [ψ, c]
    linarith
  have hi := hk (x (n k)) (hKU (hxK (n k))) ψ hψ hψeq hψabove
  simpa only [hdψ] using hi

end Submission.Obl.iharm_visc_stability
