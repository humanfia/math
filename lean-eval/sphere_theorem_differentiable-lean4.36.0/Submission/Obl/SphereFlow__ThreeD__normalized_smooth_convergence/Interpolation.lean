import Mathlib

/-!
# Interpolation between a uniform bound and bounds on higher derivatives

If a family of smooth functions tends to zero uniformly on a ball and each of its derivatives
stays uniformly bounded there, then every derivative tends to zero uniformly on the ball of half
the radius. The engine is the first-order Landau inequality `‖w' z‖ ≤ 2 A / ρ + B ρ` for a
function bounded by `A` on `closedBall z ρ` whose derivative moves by at most `B ρ` there.

Consequently, a family `f t` of smooth functions that is uniformly Cauchy as `t → T⁻` on a ball,
with uniformly bounded derivatives of every order, has uniformly convergent derivatives of every
order on the ball of half the radius.
-/

open Set Filter Metric
open scoped Topology ContDiff

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

section Landau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- First-order Landau inequality on a ball. -/
lemma norm_deriv_le_of_bound_of_lip {w : E → G} {w' : E → E →L[ℝ] G} {z : E} {ρ A B : ℝ}
    (hρ : 0 < ρ)
    (hd : ∀ y ∈ closedBall z ρ, HasFDerivWithinAt w (w' y) (closedBall z ρ) y)
    (hlip : ∀ y ∈ closedBall z ρ, ‖w' y - w' z‖ ≤ B * ρ)
    (hA : ∀ y ∈ closedBall z ρ, ‖w y‖ ≤ A) :
    ‖w' z‖ ≤ 2 * A / ρ + B * ρ := by
  have hz : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA z hz)
  have hB0 : 0 ≤ B := by
    have h := hlip z hz
    rw [sub_self, norm_zero] at h
    exact nonneg_of_mul_nonneg_left h hρ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u : E := (ρ / ‖v‖) • v with hu
  have hun : ‖u‖ = ρ := by
    rw [hu, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hvn), div_mul_cancel₀ _ hvn.ne']
  have hzu : z + u ∈ closedBall z ρ := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hun]
  have hφ : ∀ y ∈ closedBall z ρ, HasFDerivWithinAt (fun y => w y - w' z (y - z))
      (w' y - w' z) (closedBall z ρ) y := by
    intro y hy
    have h2 : HasFDerivWithinAt (fun y => w' z (y - z)) (w' z) (closedBall z ρ) y := by
      have h := ((w' z).hasFDerivAt (x := y)).sub_const (w' z z)
      have heq : (fun y => w' z (y - z)) = (fun y => w' z y - w' z z) := by
        funext y; exact map_sub _ _ _
      rw [heq]
      exact h.hasFDerivWithinAt
    exact (hd y hy).sub h2
  have hmv := (convex_closedBall z ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hlip hz hzu
  simp only [add_sub_cancel_left, sub_self, map_zero, sub_zero, hun] at hmv
  have hwu : ‖w' z u‖ ≤ 2 * A + B * ρ * ρ := by
    have h1 : w' z u = w (z + u) - w z - (w (z + u) - w' z u - w z) := by abel
    rw [h1]
    calc ‖w (z + u) - w z - (w (z + u) - w' z u - w z)‖
        ≤ ‖w (z + u) - w z‖ + ‖w (z + u) - w' z u - w z‖ := norm_sub_le _ _
      _ ≤ (‖w (z + u)‖ + ‖w z‖) + B * ρ * ρ := by
          gcongr
          · exact norm_sub_le _ _
      _ ≤ (A + A) + B * ρ * ρ := by
          gcongr
          · exact hA _ hzu
          · exact hA _ hz
      _ = 2 * A + B * ρ * ρ := by ring
  have hwv : w' z u = (ρ / ‖v‖) • w' z v := by rw [hu, map_smul]
  rw [hwv, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hρ hvn)] at hwu
  have key : ‖w' z v‖ = ‖v‖ / ρ * ((ρ / ‖v‖) * ‖w' z v‖) := by
    field_simp
  rw [key]
  calc ‖v‖ / ρ * ((ρ / ‖v‖) * ‖w' z v‖) ≤ ‖v‖ / ρ * (2 * A + B * ρ * ρ) := by gcongr
    _ = (2 * A / ρ + B * ρ) * ‖v‖ := by field_simp

end Landau

section Iterated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The Landau inequality for the iterated derivatives of a smooth function. -/
lemma norm_iteratedFDeriv_succ_le {u : E → F} {V : Set E} (hV : IsOpen V)
    (hu : ContDiffOn ℝ ∞ u V) {k : ℕ} {z : E} {ρ A B : ℝ} (hρ : 0 < ρ)
    (hball : closedBall z ρ ⊆ V)
    (hA : ∀ y ∈ closedBall z ρ, ‖iteratedFDeriv ℝ k u y‖ ≤ A)
    (hB : ∀ y ∈ closedBall z ρ, ‖iteratedFDeriv ℝ (k + 2) u y‖ ≤ B) :
    ‖iteratedFDeriv ℝ (k + 1) u z‖ ≤ 2 * A / ρ + B * ρ := by
  have hz : z ∈ closedBall z ρ := mem_closedBall_self hρ.le
  have hat : ∀ y ∈ V, ContDiffAt ℝ ∞ u y := fun y hy => hu.contDiffAt (hV.mem_nhds hy)
  have hdiff : ∀ m : ℕ, ∀ y ∈ V, DifferentiableAt ℝ (iteratedFDeriv ℝ m u) y := fun m y hy =>
    (hat y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
  rw [← norm_fderiv_iteratedFDeriv]
  refine norm_deriv_le_of_bound_of_lip hρ (fun y hy => ?_) (fun y hy => ?_) hA
  · exact (hdiff k y (hball hy)).hasFDerivAt.hasFDerivWithinAt
  · -- the derivative of the `k`-th derivative is the `(k+1)`-th derivative, up to an isometry
    have he : ∀ x, fderiv ℝ (iteratedFDeriv ℝ k u) x =
        continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) F
          (iteratedFDeriv ℝ (k + 1) u x) := fun x => by
      rw [fderiv_iteratedFDeriv]; rfl
    rw [he, he, ← dist_eq_norm, LinearIsometryEquiv.dist_map, dist_eq_norm]
    have hmv := (convex_closedBall z ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := iteratedFDeriv ℝ (k + 1) u) (f' := fderiv ℝ (iteratedFDeriv ℝ (k + 1) u))
      (fun x hx => (hdiff (k + 1) x (hball hx)).hasFDerivAt.hasFDerivWithinAt)
      (fun x hx => by rw [norm_fderiv_iteratedFDeriv]; exact hB x hx) hz hy
    calc ‖iteratedFDeriv ℝ (k + 1) u y - iteratedFDeriv ℝ (k + 1) u z‖ ≤ B * ‖y - z‖ := hmv
      _ ≤ B * ρ := by
        have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z hz)
        gcongr
        rw [← dist_eq_norm]
        exact hy

/-- Radii `r + r / 2 ^ k`, decreasing from `2 r` to `r`. -/
private lemma radius_step {r : ℝ} (hr : 0 < r) (k : ℕ) :
    r + r / 2 ^ (k + 1) + r / 2 ^ (k + 1) = r + r / 2 ^ k := by
  rw [pow_succ]
  field_simp
  ring

/-- If a family of smooth functions tends to zero uniformly on `closedBall c (2 r)` and each of
its derivatives is eventually uniformly bounded there, then each derivative tends to zero
uniformly on `closedBall c r`. -/
lemma eventually_norm_iteratedFDeriv_le {ι : Type*} {l : Filter ι} {u : ι → E → F} {V : Set E}
    (hV : IsOpen V) (hu : ∀ᶠ i in l, ContDiffOn ℝ ∞ (u i) V) {c : E} {r : ℝ} (hr : 0 < r)
    (hball : closedBall c (2 * r) ⊆ V)
    (h0 : ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ closedBall c (2 * r), ‖u i y‖ ≤ ε)
    (hB : ∀ m : ℕ, ∃ B, ∀ᶠ i in l, ∀ y ∈ closedBall c (2 * r),
      ‖iteratedFDeriv ℝ m (u i) y‖ ≤ B) :
    ∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ closedBall c r, ‖iteratedFDeriv ℝ k (u i) y‖ ≤ ε := by
  -- the statement on the shrinking radii `r + r / 2 ^ k`
  have key : ∀ k : ℕ, ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ closedBall c (r + r / 2 ^ k),
      ‖iteratedFDeriv ℝ k (u i) y‖ ≤ ε := by
    intro k
    induction k with
    | zero =>
      intro ε hε
      filter_upwards [h0 ε hε] with i hi y hy
      rw [norm_iteratedFDeriv_zero]
      exact hi y (by simpa [two_mul] using hy)
    | succ k ih =>
      intro ε hε
      obtain ⟨B, hBk⟩ := hB (k + 2)
      set δ : ℝ := r / 2 ^ (k + 1) with hδ
      have hδ0 : 0 < δ := by positivity
      set ρ : ℝ := min δ (ε / (2 * (|B| + 1))) with hρdef
      have hρ0 : 0 < ρ := lt_min hδ0 (by positivity)
      have hρδ : ρ ≤ δ := min_le_left _ _
      have hρε : ρ ≤ ε / (2 * (|B| + 1)) := min_le_right _ _
      filter_upwards [ih (ε * ρ / 4) (by positivity), hBk, hu] with i hi hBi hui y hy
      -- the ball around `y` stays in the previous ball
      have hsub : closedBall y ρ ⊆ closedBall c (r + r / 2 ^ k) := by
        intro x hx
        rw [mem_closedBall] at hx hy ⊢
        calc dist x c ≤ dist x y + dist y c := dist_triangle _ _ _
          _ ≤ ρ + (r + r / 2 ^ (k + 1)) := add_le_add hx hy
          _ ≤ δ + (r + r / 2 ^ (k + 1)) := by gcongr
          _ = r + r / 2 ^ k := by rw [hδ, ← radius_step hr k]; ring
      have hsub2 : closedBall c (r + r / 2 ^ k) ⊆ closedBall c (2 * r) := by
        apply closedBall_subset_closedBall
        have : r / 2 ^ k ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
        linarith
      have h := norm_iteratedFDeriv_succ_le hV hui hρ0 ((hsub.trans hsub2).trans hball)
        (A := ε * ρ / 4) (B := |B|) (fun x hx => hi x (hsub hx))
        (fun x hx => (hBi x (hsub2 (hsub hx))).trans (le_abs_self B))
      calc ‖iteratedFDeriv ℝ (k + 1) (u i) y‖ ≤ 2 * (ε * ρ / 4) / ρ + |B| * ρ := h
        _ = ε / 2 + |B| * ρ := by field_simp; ring
        _ ≤ ε / 2 + |B| * (ε / (2 * (|B| + 1))) := by gcongr
        _ ≤ ε / 2 + ε / 2 := by
          gcongr
          rw [mul_div_assoc']
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg B]
        _ = ε := by ring
  intro k ε hε
  filter_upwards [key k ε hε] with i hi y hy
  refine hi y (closedBall_subset_closedBall ?_ hy)
  have : 0 ≤ r / 2 ^ k := by positivity
  linarith

end Iterated

section Endpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A family of smooth functions, uniformly Cauchy as `t → T⁻` on `closedBall c (2 r)`, with
every derivative eventually uniformly bounded there, has uniformly convergent derivatives of every
order on `closedBall c r`. -/
lemma exists_tendstoUniformlyOn_iteratedFDeriv {f : ℝ → E → F} {T : ℝ} {V : Set E}
    (hV : IsOpen V) (hf : ∀ᶠ t in 𝓝[<] T, ContDiffOn ℝ ∞ (f t) V) {c : E} {r : ℝ} (hr : 0 < r)
    (hball : closedBall c (2 * r) ⊆ V)
    (h0 : ∀ ε > 0, ∀ᶠ p in 𝓝[<] T ×ˢ 𝓝[<] T, ∀ y ∈ closedBall c (2 * r),
      ‖f p.1 y - f p.2 y‖ ≤ ε)
    (hB : ∀ m : ℕ, ∃ B, ∀ᶠ t in 𝓝[<] T, ∀ y ∈ closedBall c (2 * r),
      ‖iteratedFDeriv ℝ m (f t) y‖ ≤ B) (k : ℕ) :
    ∃ Φ : E → ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F,
      TendstoUniformlyOn (fun t z => iteratedFDeriv ℝ k (f t) z) Φ (𝓝[<] T)
        (closedBall c r) := by
  classical
  set l : Filter (ℝ × ℝ) := 𝓝[<] T ×ˢ 𝓝[<] T with hl
  have hfl : ∀ᶠ p in l, ContDiffOn ℝ ∞ (f p.1) V ∧ ContDiffOn ℝ ∞ (f p.2) V :=
    (hf.prod_mk hf).mono fun p hp => hp
  have hu : ∀ᶠ p in l, ContDiffOn ℝ ∞ (f p.1 - f p.2) V :=
    hfl.mono fun p hp => hp.1.sub hp.2
  -- iterated derivatives of the differences
  have hsub : ∀ m : ℕ, ∀ᶠ p in l, ∀ y ∈ V,
      iteratedFDeriv ℝ m (f p.1 - f p.2) y =
        iteratedFDeriv ℝ m (f p.1) y - iteratedFDeriv ℝ m (f p.2) y := by
    intro m
    filter_upwards [hfl] with p hp y hy
    exact iteratedFDeriv_sub_apply ((hp.1.contDiffAt (hV.mem_nhds hy)).of_le (mod_cast le_top))
      ((hp.2.contDiffAt (hV.mem_nhds hy)).of_le (mod_cast le_top))
  have hB' : ∀ m : ℕ, ∃ B, ∀ᶠ p in l, ∀ y ∈ closedBall c (2 * r),
      ‖iteratedFDeriv ℝ m (f p.1 - f p.2) y‖ ≤ B := by
    intro m
    obtain ⟨B, hBm⟩ := hB m
    refine ⟨B + B, ?_⟩
    filter_upwards [hBm.prod_mk hBm, hsub m] with p hp hps y hy
    rw [hps y (hball hy)]
    exact (norm_sub_le _ _).trans (add_le_add (hp.1 y hy) (hp.2 y hy))
  have h0' : ∀ ε > 0, ∀ᶠ p in l, ∀ y ∈ closedBall c (2 * r), ‖(f p.1 - f p.2) y‖ ≤ ε := by
    intro ε hε
    filter_upwards [h0 ε hε] with p hp y hy
    exact hp y hy
  have hlim := eventually_norm_iteratedFDeriv_le hV hu hr hball h0' hB' k
  have hc : UniformCauchySeqOn (fun t z => iteratedFDeriv ℝ k (f t) z) (𝓝[<] T)
      (closedBall c r) := by
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.mp hU
    have h2 := hlim (ε / 2) (half_pos hε)
    filter_upwards [h2, hsub k] with p hp hps y hy
    apply hεU
    have hyV : y ∈ V := hball (closedBall_subset_closedBall (by linarith) hy)
    rw [dist_eq_norm, ← hps y hyV]
    exact (hp y hy).trans_lt (half_lt_self hε)
  refine ⟨fun z => (𝓝[<] T).limUnder (fun t => iteratedFDeriv ℝ k (f t) z),
    hc.tendstoUniformlyOn_of_tendsto ?_⟩
  intro z hz
  obtain ⟨b, hb⟩ := cauchy_map_iff_exists_tendsto.mp (hc.cauchy_map hz)
  simpa only [hb.limUnder_eq] using hb

end Endpoint

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
