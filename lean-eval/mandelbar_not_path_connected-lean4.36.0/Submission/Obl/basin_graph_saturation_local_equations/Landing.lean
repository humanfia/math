import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Green
import Submission.Obl.parabolic_basin_jordan_boundary.RayLanding
import Submission.Obl.parabolic_basin_jordan_boundary.PullbackShrinking

/-!
# Continuous boundary values of the inverse Böttcher coordinate

The inverse of o067's Böttcher coordinate is a chart of the escaping set satisfying the
hypotheses of o039's `uniform_ray_landing`: pullback shrinking near and away from the parabolic
cycle is o039's `parabolic_pullbacks_shrink` / `offcycle_pullbacks_shrink`. Hence the rays land
uniformly, and the inverse coordinate extends continuously to the unit circle: if the ray of
direction `ξ₀` lands at `p`, then `b.symm ζ → p` as `ζ → ξ₀` from outside the unit disc.
-/

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate
open Submission.Obl.root_parabolic_basin_boettcher (Escapes escapes_apply_iff)
open Submission.Obl.parabolic_basin_jordan_boundary (filledJulia)

lemma mem_filledJulia_iff {c w : ℂ} : w ∈ filledJulia c ↔ ¬ Escapes c w := by
  unfold Escapes filledJulia
  simp

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

lemma IsBoettcher.symm_mem_source (hb : IsBoettcher c b) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    b.symm ζ ∈ b.source :=
  b.map_target (by rw [hb.target_eq]; exact hζ)

lemma IsBoettcher.symm_escapes (hb : IsBoettcher c b) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    Escapes c (b.symm ζ) := by
  have h := hb.symm_mem_source hζ
  rw [hb.source_eq] at h
  exact h

lemma IsBoettcher.apply_symm (hb : IsBoettcher c b) {ζ : ℂ} (hζ : 1 < ‖ζ‖) : b (b.symm ζ) = ζ :=
  b.right_inv (by rw [hb.target_eq]; exact hζ)

lemma IsBoettcher.symm_mapsTo (hb : IsBoettcher c b) :
    MapsTo b.symm {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ := fun ζ hζ =>
  fun h => (mem_filledJulia_iff.mp h) (hb.symm_escapes hζ)

lemma IsBoettcher.symm_continuousOn (hb : IsBoettcher c b) :
    ContinuousOn b.symm {ζ : ℂ | 1 < ‖ζ‖} := by
  rw [← hb.target_eq]; exact b.continuousOn_symm

lemma IsBoettcher.tantibar_symm (hb : IsBoettcher c b) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    Tantibar c (b.symm ζ) = b.symm ((conj ζ) ^ 2) := by
  have hw := hb.symm_escapes hζ
  have hfw : Escapes c (Tantibar c (b.symm ζ)) := (escapes_apply_iff c _).mpr hw
  have hsrc : Tantibar c (b.symm ζ) ∈ b.source := hb.mem_source hfw
  have hval : b (Tantibar c (b.symm ζ)) = (conj ζ) ^ 2 := by
    rw [hb.conj_sq _ (hb.symm_mem_source hζ), hb.apply_symm hζ]
  rw [← hval, b.left_inv hsrc]

lemma IsBoettcher.green_symm (hb : IsBoettcher c b) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    green c b (b.symm ζ) = Real.log ‖ζ‖ := by
  rw [green_of_escapes (hb.symm_escapes hζ), hb.apply_symm hζ]

/-- Points of small Green potential are close to the filled Julia set. -/
lemma IsBoettcher.infDist_small_of_green_small (hb : IsBoettcher c b) :
    ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ w : ℂ, green c b w < η →
      Metric.infDist w (filledJulia c) < ε := by
  intro ε hε
  by_contra hne
  push Not at hne
  -- a sequence with potentials tending to zero but staying away from `K`
  have hseq : ∀ n : ℕ, ∃ w : ℂ, green c b w < 1 / (n + 1) ∧
      ε ≤ Metric.infDist w (filledJulia c) := fun n => hne _ (by positivity)
  choose w hw using hseq
  have hbdd : Bornology.IsBounded (range w) :=
    (hb.isBounded_sublevel 1).subset (by
      rintro _ ⟨n, rfl⟩
      have h := (hw n).1
      have : (1 : ℝ) / (n + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      exact (le_of_lt h).trans this)
  obtain ⟨p, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (x := w) hbdd
    (fun n => mem_range_self (f := w) n)
  have hg : green c b p = 0 := by
    have hc := (hb.continuous_green.tendsto p).comp hlim
    have hle : ∀ n, green c b (w (φ n)) ≤ 1 / ((φ n : ℝ) + 1) := fun n => (hw (φ n)).1.le
    have hlim0 : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      simpa [Function.comp_def] using this
    have h1 : green c b p ≤ 0 := le_of_tendsto_of_tendsto' hc hlim0 hle
    exact le_antisymm h1 (hb.green_nonneg p)
  have hpK : p ∈ filledJulia c :=
    mem_filledJulia_iff.mpr fun h => (hb.green_pos h).ne' hg
  have hdist : Tendsto (fun n => Metric.infDist (w (φ n)) (filledJulia c)) atTop (𝓝 0) := by
    have := ((Metric.continuous_infDist_pt (filledJulia c)).tendsto p).comp hlim
    rwa [Metric.infDist_zero_of_mem hpK] at this
  have hge : ∀ n, ε ≤ Metric.infDist (w (φ n)) (filledJulia c) := fun n => (hw (φ n)).2
  have := ge_of_tendsto' hdist hge
  linarith

lemma IsBoettcher.symm_near (hb : IsBoettcher c b) :
    ∀ ε > (0 : ℝ), ∃ τ > (0 : ℝ), ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ →
      Metric.infDist (b.symm ζ) (filledJulia c) < ε := by
  intro ε hε
  obtain ⟨η, hη, hηw⟩ := hb.infDist_small_of_green_small ε hε
  refine ⟨Real.exp η - 1, by linarith [Real.add_one_lt_exp hη.ne'], fun ζ hζ hζτ => ?_⟩
  apply hηw
  rw [hb.green_symm hζ]
  have hpos : 0 < ‖ζ‖ := by linarith
  rw [Real.log_lt_iff_lt_exp hpos]
  linarith

/-- **Uniform landing** of the rays of the inverse Böttcher coordinate (o039). -/
theorem IsBoettcher.uniform_landing (hb : IsBoettcher c b) {z : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)) :
    ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ s ∈ Set.Ioo (1:ℝ) (1 + τ),
      ∀ s' ∈ Set.Ioo (1:ℝ) (1 + τ), dist (b.symm ((s:ℂ) * ξ)) (b.symm ((s':ℂ) * ξ)) < ε :=
  Submission.Obl.parabolic_basin_jordan_boundary.uniform_ray_landing (z := z)
    hb.symm_continuousOn hb.symm_mapsTo (fun _ hζ => hb.tantibar_symm hζ) hb.symm_near
    (Submission.Obl.parabolic_basin_jordan_boundary.parabolic_pullbacks_shrink
      hinj hfix hper hd hd2 ht)
    (Submission.Obl.parabolic_basin_jordan_boundary.offcycle_pullbacks_shrink
      hinj hfix hper hd hd2 ht)

section Boundary

variable {z : ℂ}
  (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
  (hfix : (Tantibar c)^[5] z = z)
  (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z)
  (hd : deriv ((Tantibar c)^[10]) z = 1)
  (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
  (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
include hinj hfix hper hd hd2 ht

/-- Every ray of the inverse Böttcher coordinate lands. -/
theorem IsBoettcher.exists_landing (hb : IsBoettcher c b) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    ∃ p : ℂ, Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ)) (𝓝[>] 1) (𝓝 p) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [Metric.cauchy_iff]
  refine ⟨map_neBot, fun ε hε => ?_⟩
  obtain ⟨τ, hτ, hland⟩ := hb.uniform_landing hinj hfix hper hd hd2 ht ε hε
  refine ⟨(fun s : ℝ => b.symm ((s : ℂ) * ξ)) '' Ioo 1 (1 + τ), ?_, ?_⟩
  · exact Filter.image_mem_map (Ioo_mem_nhdsGT (by linarith))
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
    exact hland ξ hξ s hs s' hs'

/-- The inverse Böttcher coordinate is continuous up to the unit circle: if the ray of
direction `ξ₀` lands at `p`, then `b.symm ζ → p` as `ζ → ξ₀` with `1 < ‖ζ‖`. -/
theorem IsBoettcher.symm_near_landing (hb : IsBoettcher c b) {ξ₀ p : ℂ} (hξ₀ : ‖ξ₀‖ = 1)
    (hp : Tendsto (fun s : ℝ => b.symm ((s : ℂ) * ξ₀)) (𝓝[>] 1) (𝓝 p)) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ - ξ₀‖ < δ → dist (b.symm ζ) p < ε := by
  intro ε hε
  obtain ⟨τ, hτ, hland⟩ := hb.uniform_landing hinj hfix hper hd hd2 ht (ε / 3) (by positivity)
  set s₀ : ℝ := 1 + τ / 2 with hs₀
  have hs₀m : s₀ ∈ Ioo (1 : ℝ) (1 + τ) := ⟨by linarith, by linarith⟩
  have hs₀pos : 0 < s₀ := by linarith
  have hnorm₀ : 1 < ‖(s₀ : ℂ) * ξ₀‖ := by
    rw [norm_mul, hξ₀, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀pos]; linarith
  -- continuity of the inverse coordinate at `s₀ ξ₀`
  have hcont : ContinuousAt b.symm ((s₀ : ℂ) * ξ₀) :=
    hb.symm_continuousOn.continuousAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hnorm₀)
  obtain ⟨δ₁, hδ₁, hδ₁c⟩ := Metric.continuousAt_iff.mp hcont (ε / 3) (by positivity)
  -- the landing point is within `ε / 3` of the ray point at level `s₀`
  have hp₀ : dist p (b.symm ((s₀ : ℂ) * ξ₀)) ≤ ε / 3 := by
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
        dist (b.symm ((s : ℂ) * ξ₀)) (b.symm ((s₀ : ℂ) * ξ₀)) ≤ ε / 3 := by
      filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < 1 + τ by linarith)] with s hs
      exact (hland ξ₀ hξ₀ s hs s₀ hs₀m).le
    have hlim : Tendsto (fun s : ℝ => dist (b.symm ((s : ℂ) * ξ₀)) (b.symm ((s₀ : ℂ) * ξ₀)))
        (𝓝[>] (1 : ℝ)) (𝓝 (dist p (b.symm ((s₀ : ℂ) * ξ₀)))) := hp.dist tendsto_const_nhds
    exact le_of_tendsto hlim hev
  refine ⟨min τ (δ₁ / (2 * s₀)), by positivity, fun ζ hζ hζd => ?_⟩
  have hζd1 : ‖ζ - ξ₀‖ < τ := lt_of_lt_of_le hζd (min_le_left _ _)
  have hζd2 : ‖ζ - ξ₀‖ < δ₁ / (2 * s₀) := lt_of_lt_of_le hζd (min_le_right _ _)
  have hζpos : 0 < ‖ζ‖ := by linarith
  have hζup : ‖ζ‖ < 1 + τ := by
    have := norm_le_norm_add_norm_sub' ζ ξ₀
    rw [hξ₀] at this; linarith
  -- the direction of `ζ`
  set u : ℂ := ζ / (‖ζ‖ : ℂ) with hu
  have hζne : (‖ζ‖ : ℂ) ≠ 0 := by exact_mod_cast hζpos.ne'
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hζpos, div_self hζpos.ne']
  have hζu : ζ = (‖ζ‖ : ℂ) * u := by rw [hu, mul_div_cancel₀ _ hζne]
  have hud : ‖u - ξ₀‖ ≤ 2 * ‖ζ - ξ₀‖ := by
    have h1 : ‖u - ζ‖ = ‖ζ‖ - 1 := by
      have heq : u - ζ = ((1 - ‖ζ‖ : ℝ) : ℂ) * u := by
        conv_lhs => rw [hζu]
        push_cast; ring
      rw [heq, norm_mul, hun, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (by linarith : (1 : ℝ) - ‖ζ‖ ≤ 0), neg_sub]
    have h2 : ‖ζ‖ - 1 ≤ ‖ζ - ξ₀‖ := by
      have := norm_sub_norm_le ζ ξ₀; rw [hξ₀] at this; exact this
    calc ‖u - ξ₀‖ ≤ ‖u - ζ‖ + ‖ζ - ξ₀‖ := norm_sub_le_norm_sub_add_norm_sub u ζ ξ₀
      _ ≤ 2 * ‖ζ - ξ₀‖ := by rw [h1]; linarith
  have hclose : dist ((s₀ : ℂ) * u) ((s₀ : ℂ) * ξ₀) < δ₁ := by
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs₀pos]
    have hlt : ‖u - ξ₀‖ < δ₁ / s₀ := by
      calc ‖u - ξ₀‖ ≤ 2 * ‖ζ - ξ₀‖ := hud
        _ < 2 * (δ₁ / (2 * s₀)) := by linarith
        _ = δ₁ / s₀ := by field_simp
    have := (lt_div_iff₀ hs₀pos).mp hlt
    linarith
  have h1 : dist (b.symm ζ) (b.symm ((s₀ : ℂ) * u)) < ε / 3 := by
    have := hland u hun ‖ζ‖ ⟨hζ, hζup⟩ s₀ hs₀m
    rwa [← hζu] at this
  have h2 : dist (b.symm ((s₀ : ℂ) * u)) (b.symm ((s₀ : ℂ) * ξ₀)) < ε / 3 := hδ₁c hclose
  calc dist (b.symm ζ) p ≤ dist (b.symm ζ) (b.symm ((s₀ : ℂ) * u)) +
        dist (b.symm ((s₀ : ℂ) * u)) (b.symm ((s₀ : ℂ) * ξ₀)) +
        dist (b.symm ((s₀ : ℂ) * ξ₀)) p := dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        have := dist_comm p (b.symm ((s₀ : ℂ) * ξ₀))
        linarith
    _ = ε := by ring

end Boundary

end Submission.Obl.basin_graph_saturation_local_equations
