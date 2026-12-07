import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.StripLeftEnd
import Submission.Obl.attachment_periodic_access_height.ParabolicCritical
import Submission.Obl.attachment_periodic_access_height.Vitali
import Submission.Obl.parabolic_basin_jordan_boundary.UniformShrinking

/-!
# The end of the middle strip is repelling unless it lies on the marked cycle

* `repelling_of_frontier_not_cycle`: at a simple parabolic parameter, a fixed point `P` of
  `F_c = f_c^10` on the frontier of the filled Julia set and off the marked cycle is repelling.
  Deep inverse branches of `F_c^m` fixing `P` shrink a fixed disc (accepted o037,
  `inverse_branches_shrink_off_cycle`); the Cauchy estimate gives `|(F^m)'(P)| ≥ 4`.
  (This is the argument of x0288's `repelling_of_not_mem_markedCycle`, 12:44Z, formalized here.)
* `stripEnd_mem_frontier`: the left end of the middle strip lies on the frontier of the filled
  Julia set. Otherwise the Fatou component of `P` meets the parabolic basin, so (Vitali) `F^n → z`
  on it and `P = z`, which is not interior to its basin (`not_mem_interior_basinOf`).
-/

open Complex Filter Topology Set Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar
open Submission.Obl.parabolic_basin_jordan_boundary (markedCycle filledJulia
  inverse_branches_shrink_off_cycle norm_le_of_mem_filledJulia iterate_mem_filledJulia
  isClosed_filledJulia)

namespace Submission.Obl.attachment_periodic_access_height

theorem repelling_of_frontier_not_cycle {c z P : ℂ} (hD : Data c z)
    (hP : (Tantibar c)^[10] P = P) (hPJ : P ∈ frontier (filledJulia c))
    (hPc : P ∉ markedCycle c z) : 1 < ‖deriv ((Tantibar c)^[10]) P‖ := by
  obtain ⟨-, hinj, hz5, -, hd1, hd2, hcz⟩ := hD
  obtain ⟨r, hr, hshr⟩ := inverse_branches_shrink_off_cycle hinj hz5 hd1 hd2 hcz hPJ hPc
  obtain ⟨N, hN⟩ := hshr (r / 8) (by positivity)
  set m : ℕ := N + 1 with hm
  have hPm : (Tantibar c)^[2 * (5 * m)] P = P := by
    rw [show 2 * (5 * m) = 10 * m by ring, Function.iterate_mul]
    exact Function.iterate_fixed hP m
  obtain ⟨g, hgd, hgP, hginv, -, hgmaps⟩ := hN (5 * m) (by omega) P hPm
  -- Cauchy estimate for the inverse branch
  have hr2 : 0 < r / 2 := by positivity
  have hcl : DiffContOnCl ℂ (fun v => g v - P) (ball P (r / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball P hr2.ne']
    exact (hgd.sub_const P).mono (closedBall_subset_ball (by linarith))
  have hC : ∀ v ∈ sphere P (r / 2), ‖g v - P‖ ≤ r / 8 := by
    intro v hv
    have := hgmaps (sphere_subset_closedBall hv)
    rw [mem_ball, dist_eq_norm] at this
    exact this.le
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2 hcl hC
  have hgdiffAt : DifferentiableAt ℂ g P := hgd.differentiableAt (ball_mem_nhds P hr)
  have hgsub : deriv (fun v => g v - P) P = deriv g P := by
    exact (hgdiffAt.hasDerivAt.sub_const P).deriv
  rw [hgsub] at hcauchy
  have hgle : ‖deriv g P‖ ≤ 1 / 4 := by
    calc ‖deriv g P‖ ≤ r / 8 / (r / 2) := hcauchy
      _ = 1 / 4 := by field_simp; ring
  -- the chain rule at `P`
  have hFm : Differentiable ℂ ((Tantibar c)^[2 * (5 * m)]) := differentiable_iterate_two_mul c (5 * m)
  have hcomp : HasDerivAt (fun v => (Tantibar c)^[2 * (5 * m)] (g v))
      (deriv ((Tantibar c)^[2 * (5 * m)]) (g P) * deriv g P) P :=
    (hFm (g P)).hasDerivAt.comp P hgdiffAt.hasDerivAt
  have hid : (fun v => (Tantibar c)^[2 * (5 * m)] (g v)) =ᶠ[𝓝 P] id := by
    filter_upwards [ball_mem_nhds P hr] with v hv
    exact hginv v hv
  have hone : deriv ((Tantibar c)^[2 * (5 * m)]) (g P) * deriv g P = 1 := by
    have h1 := (hasDerivAt_id P).congr_of_eventuallyEq hid
    exact hcomp.unique h1
  rw [hgP] at hone
  have hpow : deriv ((Tantibar c)^[2 * (5 * m)]) P = (deriv ((Tantibar c)^[10]) P) ^ m := by
    rw [show 2 * (5 * m) = 10 * m by ring, Function.iterate_mul]
    exact (HasDerivAt.iterate P ((differentiable_iterate_ten c P).hasDerivAt) hP m).deriv
  rw [hpow] at hone
  by_contra hle
  push Not at hle
  have h1 : ‖(deriv ((Tantibar c)^[10]) P) ^ m‖ ≤ 1 := by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hle
  have h2 : ‖(deriv ((Tantibar c)^[10]) P) ^ m * deriv g P‖ ≤ 1 * (1 / 4) := by
    rw [norm_mul]
    exact mul_le_mul h1 hgle (norm_nonneg _) zero_le_one
  rw [hone, norm_one] at h2
  linarith

/-- A point whose even return orbit converges lies in the filled Julia set. -/
lemma mem_filledJulia_of_tendsto {c w z : ℂ}
    (hw : Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z)) : w ∈ filledJulia c := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hw) 1 one_pos)
  have hcont : ∀ j : ℕ, Continuous ((Tantibar c)^[j]) := fun j =>
    (Submission.Seed.Mandelbar.continuous_iterate_tantibar j).comp
      (continuous_const.prodMk continuous_id)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, ∀ j < 10, ∀ v ∈ closedBall z 1, ‖(Tantibar c)^[j] v‖ ≤ C₁ := by
    have hK : IsCompact (⋃ j ∈ Finset.range 10, (Tantibar c)^[j] '' closedBall z 1) :=
      (Finset.range 10).isCompact_biUnion fun j _ =>
        (isCompact_closedBall z 1).image (hcont j)
    obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
    exact ⟨C, fun j hj v hv => hC _ (Set.mem_biUnion (Finset.mem_range.mpr hj) ⟨v, hv, rfl⟩)⟩
  refine ⟨max C₁ (∑ i ∈ Finset.range (10 * N + 10), ‖(Tantibar c)^[i] w‖), fun n => ?_⟩
  by_cases hn : n < 10 * N + 10
  · exact (Finset.single_le_sum (f := fun i => ‖(Tantibar c)^[i] w‖)
      (fun i _ => norm_nonneg _) (Finset.mem_range.mpr hn)).trans (le_max_right _ _)
  · push Not at hn
    have hdec : n = n % 10 + 10 * (n / 10) := by omega
    have hq : N ≤ n / 10 := by omega
    have h1 := hN (n / 10) hq
    rw [hdec, Function.iterate_add_apply]
    exact (hC₁ (n % 10) (Nat.mod_lt _ (by norm_num)) _
      (mem_closedBall.mpr h1.le)).trans (le_max_left _ _)

theorem stripEnd_mem_frontier {c z : ℂ} {Φ : ℂ → ℂ} {U : Set ℂ} (hD : Data c z)
    (hA : Att c z Φ U) {h : ℝ} (hh : 0 < h) {P : ℂ} (hend : IsStripEnd c Φ U h P)
    (hP : (Tantibar c)^[10] P = P) : P ∈ frontier (filledJulia c) := by
  obtain ⟨χ, S, hSo, hχd, hχi, hχF, hS, hlim, R₁, hR₁⟩ := hend
  obtain ⟨-, -, hz5, -, hd1, -, -⟩ := hD
  obtain ⟨-, -, -, hUz, -, -, -, -, -⟩ := hA
  -- the strip image lies in the basin of `z`
  have hstrip : ∀ ζ : ℂ, |ζ.im| < h → Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] (χ ζ)) atTop
      (𝓝 z) := by
    intro ζ hζ
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (R₁ - ζ.re)
    have hre : R₁ < (ζ + n₀).re := by rw [Complex.add_re, Complex.natCast_re]; linarith
    have hiter : ∀ n : ℕ, (Tantibar c)^[10 * n] (χ ζ) = χ (ζ + n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 10 * (n + 1) = 10 + 10 * n by ring, Function.iterate_add_apply, ih,
          hχF _ (hS _ (by simpa using hζ)) (hS _ (by simpa using hζ))]
        push_cast
        ring_nf
    have hU : χ (ζ + n₀) ∈ U := (hR₁ _ hre (by simpa using hζ)).1
    have h1 := hUz _ hU
    have hshift : Tendsto (fun n : ℕ => (Tantibar c)^[10 * (n + n₀)] (χ ζ)) atTop (𝓝 z) := by
      refine h1.congr (fun n => ?_)
      rw [← hiter n₀, ← Function.iterate_add_apply,
        show 10 * n + 10 * n₀ = 10 * (n + n₀) by ring]
    exact (tendsto_add_atTop_iff_nat n₀).mp hshift
  -- `χ (-k) → P`
  have hconv : Tendsto (fun k : ℕ => χ (-(k : ℂ))) atTop (𝓝 P) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨x₀, hx₀⟩ := hlim (h / 2) (by linarith) ε hε
    obtain ⟨K, hK⟩ := exists_nat_ge (-x₀)
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [dist_eq_norm]
    have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
    exact hx₀ _ (by simp; linarith) (by simp; linarith)
  have hmemK : ∀ k : ℕ, χ (-(k : ℂ)) ∈ filledJulia c := fun k =>
    mem_filledJulia_of_tendsto (hstrip _ (by simpa using hh))
  have hPK : P ∈ filledJulia c :=
    (isClosed_filledJulia c).mem_of_tendsto hconv (Eventually.of_forall hmemK)
  refine ⟨subset_closure hPK, fun hPint => ?_⟩
  -- the Fatou component of `P`
  set W : Set ℂ := connectedComponentIn (interior (filledJulia c)) P with hW
  have hWo : IsOpen W := isOpen_interior.connectedComponentIn
  have hWc : IsPreconnected W := isPreconnected_connectedComponentIn
  have hPW : P ∈ W := mem_connectedComponentIn hPint
  -- a point of the strip image in `W`
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hWo P hPW
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hconv) ρ hρ)
  set x₀ := χ (-(k₀ : ℂ)) with hx₀
  have hx₀W : x₀ ∈ W := hρW (hk₀ k₀ le_rfl)
  -- `χ` of the strip is an open set of basin points
  set T : Set ℂ := {ζ : ℂ | |ζ.im| < h} with hT
  have hTo : IsOpen T := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hTS : T ⊆ S := fun ζ hζ => hS ζ hζ
  obtain ⟨Θ, hχTo, -, -, -, -⟩ := exists_holomorphic_inverse hTo (hχd.mono hTS) (hχi.mono hTS)
  have hk₀T : -(k₀ : ℂ) ∈ T := by show |(-(k₀ : ℂ)).im| < h; simpa using hh
  have hnear : ∀ᶠ u in 𝓝 x₀, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] u) atTop (𝓝 z) := by
    filter_upwards [hχTo.mem_nhds ⟨_, hk₀T, rfl⟩] with u hu
    obtain ⟨ζ, hζ, rfl⟩ := hu
    exact hstrip ζ hζ
  -- Vitali on `W`
  set B₀ : ℝ := ‖c‖ + 3 with hB₀
  have hB₀pos : 0 < B₀ := by positivity
  set Gn : ℕ → ℂ → ℂ := fun n w => (Tantibar c)^[10 * n] w / B₀ with hGn
  have hWK : W ⊆ filledJulia c := fun w hw =>
    interior_subset (connectedComponentIn_subset _ _ hw)
  have hGd : ∀ n : ℕ, DifferentiableOn ℂ (Gn n) W := by
    intro n
    have : Differentiable ℂ ((Tantibar c)^[10 * n]) := by
      rw [show 10 * n = 2 * (5 * n) by ring]
      exact differentiable_iterate_two_mul c (5 * n)
    exact (this.div_const _).differentiableOn
  have hGmaps : ∀ n : ℕ, MapsTo (Gn n) W (closedBall 0 1) := by
    intro n w hw
    rw [mem_closedBall, dist_zero_right, hGn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hB₀pos, div_le_one hB₀pos]
    have := norm_le_of_mem_filledJulia (iterate_mem_filledJulia (hWK hw) (10 * n))
    linarith
  have hvit := tendstoLocallyUniformlyOn_of_bounded hWo hWc hx₀W
    (f := fun _ => z / B₀) (differentiableOn_const _)
    (Eventually.of_forall fun n => ⟨hGd n, hGmaps n⟩)
    (hnear.mono fun u hu => hu.div_const _)
  have hWbasin : ∀ w ∈ W, Tendsto (fun n : ℕ => (Tantibar c)^[10 * n] w) atTop (𝓝 z) := by
    intro w hw
    have h1 := (hvit.tendsto_at hw).const_mul (B₀ : ℂ)
    have hB₀ne : (B₀ : ℂ) ≠ 0 := by exact_mod_cast hB₀pos.ne'
    simp only [hGn] at h1
    rw [mul_div_cancel₀ _ hB₀ne] at h1
    refine h1.congr (fun n => ?_)
    field_simp
  -- `P = z`
  have hPz : P = z := by
    have h1 := hWbasin P hPW
    have h2 : (fun n : ℕ => (Tantibar c)^[10 * n] P) = fun _ => P := by
      funext n
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hP n
    rw [h2] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  -- but `z` is not interior to its basin
  set F : ℂ → ℂ := (Tantibar c)^[10] with hFdef
  have hFd : Differentiable ℂ F := differentiable_iterate_ten c
  have hFiter : ∀ n : ℕ, F^[n] = (Tantibar c)^[10 * n] := fun n => by
    rw [hFdef, ← Function.iterate_mul]
  have hFz : F z = z := by
    rw [hFdef, show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply, hz5, hz5]
  have hbound : ∀ w ∈ basinOf F z, ‖w‖ ≤ ‖c‖ + 2 := by
    intro w hw
    apply norm_le_of_mem_filledJulia
    apply mem_filledJulia_of_tendsto (z := z)
    have := hw
    simp only [basinOf, mem_ofPred_eq] at this
    refine this.congr (fun n => ?_)
    rw [hFiter]
  apply not_mem_interior_basinOf hFd hFz hd1 hbound
  rw [mem_interior]
  refine ⟨W, fun w hw => ?_, hWo, hPz ▸ hPW⟩
  show Tendsto (fun n : ℕ => F^[n] w) atTop (𝓝 z)
  refine (hWbasin w hw).congr (fun n => ?_)
  rw [hFiter]

end Submission.Obl.attachment_periodic_access_height
