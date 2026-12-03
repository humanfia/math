import Submission.Obl.iharm_sum_regularization.SupConvolution
import Submission.Seed.IHarm.Vocabulary

namespace Submission.Obl.iharm_sum_regularization

open Filter Topology Set
open Submission.Seed.IHarm

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma exists_common_closedBall {N : ℕ} {U : Fin N → Set V} {z : Fin N → V}
    (hU : ∀ j, IsOpen (U j)) (hz : ∀ j, z j ∈ U j) :
    ∃ R : ℝ, 0 < R ∧ ∀ j, Metric.closedBall (z j) R ⊆ U j := by
  have hopen : IsOpen (Set.pi univ U) := isOpen_set_pi (finite_univ) (fun j _ => hU j)
  have hz' : z ∈ Set.pi univ U := fun j _ => hz j
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hz')
  refine ⟨R, hR, ?_⟩
  intro j y hy
  have hupdate : Function.update z j y ∈ Metric.closedBall z R := by
    rw [closedBall_pi z hR.le]
    intro i hi
    by_cases hij : i = j
    · subst i
      simpa using hy
    · simpa [Function.update_of_ne hij] using Metric.mem_closedBall_self hR.le (x := z i)
  simpa using hball hupdate j (mem_univ j)

/-- Compact sup-convolution optimizers approach their base points uniformly. -/
lemma supConv_optimizers_close {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hg : ContinuousOn g K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ∀ y ∈ K,
      supConv K g ((n : ℝ) + 1) x = g y - ((n : ℝ) + 1) * penalty (x - y) →
      dist x y < δ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  let C : ℝ := ‖(toEuclidean (E := V)).symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hδsq : 0 < δ ^ 2 := sq_pos_of_pos hδ
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
    (2 * M * C ^ 2 / δ ^ 2)] with n hn
  intro x hx y hy heq
  have hxg := supConv_ge hK hg ((n : ℝ) + 1) hx
  have hMx := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hM x hx)).1
  have hMy := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hM y hy)).2
  have hpen : ((n : ℝ) + 1) * penalty (x - y) ≤ 2 * M := by
    rw [heq] at hxg
    linarith
  have hnorm := penalty_norm_bound (x - y)
  have ha : 0 < (n : ℝ) + 1 := by positivity
  have hb : ((n : ℝ) + 1) * ‖x - y‖ ^ 2 ≤ C ^ 2 * (2 * M) := by
    calc
      _ ≤ ((n : ℝ) + 1) * (C ^ 2 * penalty (x - y)) :=
        mul_le_mul_of_nonneg_left hnorm ha.le
      _ = C ^ 2 * (((n : ℝ) + 1) * penalty (x - y)) := by ring
      _ ≤ C ^ 2 * (2 * M) := mul_le_mul_of_nonneg_left hpen (sq_nonneg C)
  have hn' := (div_lt_iff₀ hδsq).mp hn
  rw [dist_eq_norm]
  by_contra h
  have hd : δ ^ 2 ≤ ‖x - y‖ ^ 2 :=
    pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2
  have := mul_le_mul_of_nonneg_left hd ha.le
  nlinarith

/-- Uniform approximation, including the boundary of the compact restriction. -/
lemma supConv_tendstoUniformlyOn {K : Set V} {g : V → ℝ} (hK : IsCompact K)
    (hKne : K.Nonempty) (hg : ContinuousOn g K) :
    TendstoUniformlyOn (fun n : ℕ => supConv K g ((n : ℝ) + 1)) g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hg) ε hε
  filter_upwards [supConv_optimizers_close hK hg hδ] with n hn
  intro x hx
  obtain ⟨y, hy, heq⟩ := supConv_attains hK hKne hg ((n : ℝ) + 1) x
  have hxy := huc x hx y hy (hn x hx y hy heq)
  have hlo := supConv_ge hK hg ((n : ℝ) + 1) hx
  have hhi : supConv K g ((n : ℝ) + 1) x ≤ g y := by
    rw [heq]
    exact sub_le_self _ (mul_nonneg (by positivity) (penalty_nonneg _))
  rw [Real.dist_eq] at hxy ⊢
  rw [abs_lt] at hxy ⊢
  constructor <;> linarith

/-- An upper test at an interior optimizer transfers by translation without changing its jet. -/
lemma supConv_subsolution_at {K U : Set V} {g : V → ℝ}
    {ξ : (V →L[ℝ] ℝ) → V} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hsub : IsDirSubsolution ξ U g) (a : ℝ) {x y : V}
    (_hy : y ∈ K) (hyU : y ∈ U) (hKy : K ∈ 𝓝 y)
    (heq : supConv K g a x = g y - a * penalty (x - y)) :
    ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ x → φ x = supConv K g a x →
      (∀ᶠ w in 𝓝 x, supConv K g a w ≤ φ w) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) x (ξ (fderiv ℝ φ x)) (ξ (fderiv ℝ φ x)) := by
  intro φ hφ htouch habove
  let ψ : V → ℝ := fun u => φ (u + (x - y)) + a * penalty (x - y)
  have hshift : y + (x - y) = x := by abel
  have hψ : ContDiffAt ℝ 2 ψ y := by
    apply ContDiffAt.add _ contDiffAt_const
    apply ContDiffAt.comp y
      (show ContDiffAt ℝ 2 φ (y + (x - y)) by simpa only [hshift] using hφ)
    exact contDiffAt_id.add contDiffAt_const
  have hψeq : ψ y = g y := by
    dsimp [ψ]
    rw [hshift, htouch, heq]
    ring
  have ht : Tendsto (fun u : V => u + (x - y)) (𝓝 y) (𝓝 x) := by
    simpa only [hshift] using
      (show Continuous (fun u : V => u + (x - y)) by fun_prop).continuousAt
        (x := y) |>.tendsto
  have hψabove : ∀ᶠ u in 𝓝 y, g u ≤ ψ u := by
    filter_upwards [hKy, ht.eventually habove] with u hu hφu
    have hu' := le_supConv hK hg a (u + (x - y)) hu
    have hid : u + (x - y) - u = x - y := by abel
    rw [hid] at hu'
    dsimp [ψ]
    linarith
  have hdψ : fderiv ℝ ψ = fun u => fderiv ℝ φ (u + (x - y)) := by
    funext u
    simp only [ψ, fderiv_add_const, fderiv_comp_add_right]
  have hD : fderiv ℝ ψ y = fderiv ℝ φ x := by simp only [hdψ, hshift]
  have hDD : fderiv ℝ (fderiv ℝ ψ) y = fderiv ℝ (fderiv ℝ φ) x := by
    rw [hdψ, fderiv_comp_add_right, hshift]
  simpa only [hD, hDD] using hsub y hyU ψ hψ hψeq hψabove

/-- A fixed interior ball admits continuous semiconvex subsolution approximants. -/
lemma local_sup_regularization (U : Set V) (g : V → ℝ)
    (ξ : (V →L[ℝ] ℝ) → V) (x₀ : V) (R : ℝ)
    (hR : 0 < R) (hKU : Metric.closedBall x₀ R ⊆ U)
    (hg : ContinuousOn g U) (hsub : IsDirSubsolution ξ U g) :
    ∃ F : ℕ → V → ℝ,
      (∀ k, Continuous (F k)) ∧
      (∀ k, ∃ Q : V →L[ℝ] V →L[ℝ] ℝ,
        ConvexOn ℝ univ (fun y => F k y + Q y y)) ∧
      (∀ k, IsDirSubsolution ξ (Metric.ball x₀ (R / 2)) (F k)) ∧
      TendstoUniformlyOn F g atTop (Metric.closedBall x₀ (R / 2)) := by
  let K := Metric.closedBall x₀ R
  have hK : IsCompact K := isCompact_closedBall x₀ R
  have hKne : K.Nonempty := ⟨x₀, Metric.mem_closedBall_self hR.le⟩
  have hgK : ContinuousOn g K := hg.mono hKU
  have hclose := supConv_optimizers_close hK hgK (half_pos hR)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hclose
  let F : ℕ → V → ℝ := fun k => supConv K g (((k + n₀ : ℕ) : ℝ) + 1)
  refine ⟨F, (fun k => supConv_continuous hK hKne hgK _), ?_, ?_, ?_⟩
  · intro k
    exact ⟨_ • penaltyBilin, supConv_semiconvex hK hKne hgK _⟩
  · intro k x hx
    have hxK : x ∈ K := Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp hx).le.trans (by linarith))
    obtain ⟨y, hy, heq⟩ := supConv_attains hK hKne hgK
      (((k + n₀ : ℕ) : ℝ) + 1) x
    have hxy : dist x y < R / 2 := hn₀ (k + n₀) (Nat.le_add_left _ _) x hxK y hy heq
    have hyball : y ∈ Metric.ball x₀ R := by
      apply Metric.mem_ball.mpr
      calc
        dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle _ _ _
        _ < R / 2 + R / 2 := add_lt_add (by simpa [dist_comm] using hxy)
          (Metric.mem_ball.mp hx)
        _ = R := add_halves R
    have hKy : K ∈ 𝓝 y :=
      mem_of_superset (Metric.isOpen_ball.mem_nhds hyball) Metric.ball_subset_closedBall
    exact supConv_subsolution_at hK hgK hsub _ hy (hKU hy) hKy heq
  · have hlim := (supConv_tendstoUniformlyOn hK hKne hgK).mono
      (Metric.closedBall_subset_closedBall (show R / 2 ≤ R by linarith))
    intro u hu
    exact (tendsto_add_atTop_nat n₀).eventually (hlim u hu)

end

end Submission.Obl.iharm_sum_regularization
