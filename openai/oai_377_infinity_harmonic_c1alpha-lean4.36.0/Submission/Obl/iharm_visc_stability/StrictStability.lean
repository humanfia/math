import Mathlib

namespace Submission.Obl.iharm_visc_stability

open Filter Topology Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

set_option maxHeartbeats 800000 in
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
    0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z)) := (by
  classical
  have hlocal : ∀ᶠ y in 𝓝 z,
      y ∈ U ∧ ContDiffAt ℝ 2 φ y ∧ (y ≠ z → g₀ y < φ y) := by
    filter_upwards [hU.mem_nhds hz, hφ.eventually (f := (φ)) (by norm_num), hstrict] with y hy hdy hsy
    exact ⟨hy, hdy, hsy⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hlocal
  let K := Metric.closedBall z r
  have hzK : z ∈ K := Metric.mem_closedBall_self hr.le
  have hKU : K ⊆ U := fun y hy => (hball hy).1
  have hφK : ContinuousOn φ K := fun y hy => ((hball hy).2.1.continuousAt.continuousWithinAt (f := (φ)))
  have hK : IsCompact K := isCompact_closedBall z r
  have hmax : ∀ k, ∃ x ∈ K, IsMaxOn (fun y => g k y - φ y) K x := by
    intro k
    exact hK.exists_isMaxOn (f := (fun (y : V) => g k y - φ y)) ⟨z, hzK⟩ (((hg k).mono (f := (g k)) hKU).sub (f := (g k)) (g := (φ)) hφK)
  choose x hxK hxmax using hmax
  obtain ⟨w, hwK, n, hn, hxw⟩ := hK.tendsto_subseq (x := (x)) hxK
  have hg₀ : ContinuousOn g₀ U :=
    hgg.continuousOn (F := (g)) (f := (g₀)) ((Filter.Eventually.of_forall (p := (fun (x : ℕ) => ContinuousOn (g x) U)) hg).frequently (p := (fun (x : ℕ) => ContinuousOn (g x) U)))
  have hggn : TendstoLocallyUniformlyOn (fun k => g (n k)) g₀ atTop U := by
    intro s hs y hy
    obtain ⟨t, ht, h⟩ := hgg s hs y hy
    exact ⟨t, ht, hn.tendsto_atTop.eventually (f := (n)) (p := (fun (y : ℕ) => ∀ y_1 ∈ t, (g₀ y_1, g y y_1) ∈ s)) h⟩
  have hxwU : Tendsto (x ∘ n) atTop (𝓝[U] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxw, .of_forall fun k => hKU (hxK (n k))⟩
  have hxwK : Tendsto (x ∘ n) atTop (𝓝[K] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hxw, .of_forall fun k => hxK (n k)⟩
  have hlimx : Tendsto (fun k => g (n k) (x (n k))) atTop (𝓝 (g₀ w)) :=
    hggn.tendsto_comp (F := (fun (k : ℕ) => g (n k))) (f := (g₀)) (g := (fun (k : ℕ) => x (n k))) (hg₀ w (hKU hwK)) (hKU hwK) hxwU
  have hlimz : Tendsto (fun k => g (n k) z) atTop (𝓝 (g₀ z)) :=
    (hgg.tendsto_at (F := (g)) (f := (g₀)) hz).comp (f := (n)) (g := (fun (i : ℕ) => g i z)) (hn.tendsto_atTop (φ := (n)))
  have hlimφ : Tendsto (fun k => φ (x (n k))) atTop (𝓝 (φ w)) :=
    (hφK w hwK).tendsto.comp (f := (fun (k : ℕ) => x (n k))) (g := (φ)) hxwK
  have hle : g₀ z - φ z ≤ g₀ w - φ w :=
    le_of_tendsto_of_tendsto (f := (fun (x : ℕ) => g (n x) z - φ z)) (g := (fun (x_1 : ℕ) => g (n x_1) (x (n x_1)) - φ (x (n x_1)))) (hlimz.sub_const (f := (fun (k : ℕ) => g (n k) z)) (φ z)) (hlimx.sub (f := (fun (k : ℕ) => g (n k) (x (n k)))) (g := (fun (k : ℕ) => φ (x (n k)))) hlimφ)
      (.of_forall fun k => hxmax (n k) hzK)
  have hwz : w = z := by
    by_contra hne
    rw [htouch, sub_self] at hle
    exact (not_lt_of_ge (sub_nonneg.mp hle)) ((hball hwK).2.2 hne)
  have hxz : Tendsto (fun k => x (n k)) atTop (𝓝 z) := hwz ▸ hxw
  have hξn : TendstoLocallyUniformly (fun k => ξ (n k)) ξ₀ atTop := by
    intro s hs L
    obtain ⟨t, ht, h⟩ := hξ s hs L
    exact ⟨t, ht, hn.tendsto_atTop.eventually (f := (n)) (p := (fun (y : ℕ) => ∀ y_1 ∈ t, (ξ₀ y_1, ξ y y_1) ∈ s)) h⟩
  have hD : Tendsto (fun k => fderiv ℝ φ (x (n k))) atTop (𝓝 (fderiv ℝ φ z)) :=
    (hφ.continuousAt_fderiv (f := (φ)) (by norm_num)).tendsto.comp (f := (fun (k : ℕ) => x (n k))) (g := (fderiv ℝ φ)) hxz
  have hdir : Tendsto (fun k => ξ (n k) (fderiv ℝ φ (x (n k)))) atTop
      (𝓝 (ξ₀ (fderiv ℝ φ z))) := hξn.tendsto_comp (F := (fun (k : ℕ) => ξ (n k))) (f := (ξ₀)) (g := (fun (k : ℕ) => fderiv ℝ φ (x (n k)))) (hξ₀.continuousAt (f := (ξ₀))) hD
  have hDD : Tendsto (fun k => fderiv ℝ (fderiv ℝ φ) (x (n k))) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) z)) :=
    ((hφ.fderiv_right (f := (φ)) (m := 1) (by norm_num)).continuousAt_fderiv (f := (fderiv ℝ φ))
      (by norm_num)).tendsto.comp (f := (fun (k : ℕ) => x (n k))) (g := (fderiv ℝ (fderiv ℝ φ))) hxz
  have heval : Continuous (fun p : (V →L[ℝ] V →L[ℝ] ℝ) × V => p.1 p.2 p.2) := by
    fun_prop
  have hlim : Tendsto (fun k => fderiv ℝ (fderiv ℝ φ) (x (n k))
      (ξ (n k) (fderiv ℝ φ (x (n k)))) (ξ (n k) (fderiv ℝ φ (x (n k))))) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ φ) z (ξ₀ (fderiv ℝ φ z)) (ξ₀ (fderiv ℝ φ z)))) :=
    (heval.tendsto (f := (fun (p : (V →L[ℝ] V →L[ℝ] ℝ) × V) => (p.1 p.2) p.2)) ((fderiv ℝ (fderiv ℝ φ) z, ξ₀ (fderiv ℝ φ z)))).comp (g := (fun (p : (V →L[ℝ] V →L[ℝ] ℝ) × V) => (p.1 p.2) p.2)) (hDD.prodMk_nhds (mx := (fun (k : ℕ) => fderiv ℝ (fderiv ℝ φ) (x (n k)))) (my := (fun (k : ℕ) => ξ (n k) (fderiv ℝ φ (x (n k))))) hdir)
  refine ge_of_tendsto hlim ?_
  filter_upwards [hn.tendsto_atTop.eventually (f := (n)) hsub,
    hxz (Metric.ball_mem_nhds z hr)] with k hk hki
  let a := x (n k)
  let c := g (n k) a - φ a
  let ψ : V → ℝ := fun y => φ y + c
  have hdψ : fderiv ℝ ψ = fderiv ℝ φ := by
    funext y
    simp [ψ, fderiv_add_const]
  have hψ : ContDiffAt ℝ 2 ψ a := (hball (hxK (n k))).2.1.add (f := (φ)) (g := (fun (y : V) => c)) contDiffAt_const
  have hψeq : ψ a = g (n k) a := by
    dsimp [ψ, c]
    ring
  have hKnhds : K ∈ 𝓝 a :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hki) Metric.ball_subset_closedBall
  have hψabove : ∀ᶠ y in 𝓝 a, g (n k) y ≤ ψ y := by
    filter_upwards [hKnhds] with y hy
    have hm : g (n k) y - φ y ≤ c := hxmax (n k) hy
    exact sub_le_iff_le_add'.mp hm
  have hi := hk a (hKU (hxK (n k))) ψ hψ hψeq hψabove
  rw [hdψ] at hi
  exact hi
  )

end Submission.Obl.iharm_visc_stability
