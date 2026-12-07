import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.FilledJulia

/-!
# Uniform landing of chart rays

From an abstract chart `Ψ` of the complement of the filled Julia set (continuous on
`{1 < ‖ζ‖}`, conjugating `Tantibar c` to `ζ ↦ conj ζ ^ 2`, approaching `K` near the unit
circle) together with shrinking of preconnected pullbacks near the marked cycle (`hpar`)
and away from it (`hoff`), the truncated rays `s ↦ Ψ (s ξ)`, `1 < s < 1 + τ`, have
uniformly small diameter.

The proof works in the logarithmic coordinate `u = log s`. With `F = f^[10]`, `F^m` maps
the ray piece over `[a, b]` in direction `ξ` onto the piece over `[1024^m a, 1024^m b]` in
direction `ξ ^ 1024^m`. Pieces between consecutive levels `u₀ / 1024^k` are small for
large `k` (pullbacks of small "cores"), and a bootstrap on the number of levels shows that
whole tails stay small.
-/

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- The filled Julia set is nonempty: it contains the points of period two. -/
lemma landing_filledJulia_nonempty (c : ℂ) : (filledJulia c).Nonempty := by
  obtain ⟨w, hw⟩ := Complex.exists_root
    (f := Submission.Seed.Mandelbar.secondIterate c - Polynomial.X) (by
    have h4 : (Submission.Seed.Mandelbar.secondIterate c - Polynomial.X).natDegree = 4 := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;>
        simp [Submission.Seed.Mandelbar.natDegree_secondIterate]
    rw [← Polynomial.natDegree_pos_iff_degree_pos, h4]; norm_num)
  have hfix : (Tantibar c)^[2] w = w := by
    have := hw
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_X, sub_eq_zero] at this
    rw [Submission.Seed.Mandelbar.iterate_two_eq]; exact this
  refine ⟨w, ‖w‖ + ‖Tantibar c w‖, fun n => ?_⟩
  have hp : Function.IsPeriodicPt (Tantibar c) 2 w := hfix
  rw [← hp.iterate_mod_apply n]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp [norm_nonneg]

lemma landing_chart_iterate_two {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    {ζ : ℂ} (hζ : 1 < ‖ζ‖) : (Tantibar c)^[2] (Ψ ζ) = Ψ (ζ ^ 4) := by
  have h1 : 1 < ‖(starRingEnd ℂ ζ) ^ 2‖ := by
    rw [norm_pow, Complex.norm_conj]; nlinarith
  rw [Function.iterate_succ_apply', Function.iterate_one, hΨf ζ hζ, hΨf _ h1]
  congr 1
  rw [map_pow, Complex.conj_conj, ← pow_mul]

lemma landing_chart_iterate_two_mul {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    (k : ℕ) {ζ : ℂ} (hζ : 1 < ‖ζ‖) : (Tantibar c)^[2 * k] (Ψ ζ) = Ψ (ζ ^ (4 ^ k)) := by
  induction k generalizing ζ with
  | zero => simp
  | succ k ih =>
    have h4 : 1 < ‖ζ ^ 4‖ := by rw [norm_pow]; exact one_lt_pow₀ hζ (by norm_num)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply,
      landing_chart_iterate_two hΨf hζ, ih h4, ← pow_mul, pow_succ']

lemma landing_chart_iterate_ten_mul {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    (m : ℕ) {ζ : ℂ} (hζ : 1 < ‖ζ‖) : (Tantibar c)^[10 * m] (Ψ ζ) = Ψ (ζ ^ (1024 ^ m)) := by
  rw [show 10 * m = 2 * (5 * m) by ring, landing_chart_iterate_two_mul hΨf (5 * m) hζ, pow_mul]
  norm_num

lemma landing_norm_exp_mul_unit {ξ : ℂ} (hξ : ‖ξ‖ = 1) (u : ℝ) :
    ‖(Real.exp u : ℂ) * ξ‖ = Real.exp u := by
  rw [norm_mul, hξ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]

lemma landing_one_lt_norm_exp_mul_unit {ξ : ℂ} (hξ : ‖ξ‖ = 1) {u : ℝ} (hu : 0 < u) :
    1 < ‖(Real.exp u : ℂ) * ξ‖ := by
  rw [landing_norm_exp_mul_unit hξ]; exact Real.one_lt_exp_iff.mpr hu

/-- In logarithmic coordinates, `f^[10 m]` multiplies the potential by `1024^m`. -/
lemma landing_ray_iterate {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    (m : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ = 1) {u : ℝ} (hu : 0 < u) :
    (Tantibar c)^[10 * m] (Ψ ((Real.exp u : ℂ) * ξ)) =
      Ψ ((Real.exp ((1024:ℝ) ^ m * u) : ℂ) * ξ ^ (1024 ^ m)) := by
  rw [landing_chart_iterate_ten_mul hΨf m (landing_one_lt_norm_exp_mul_unit hξ hu), mul_pow]
  congr 2
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
  push_cast
  ring_nf

lemma landing_ray_near {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨnear : ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ →
        Metric.infDist (Ψ ζ) (filledJulia c) < ε) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ u₀ > (0:ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
      Metric.infDist (Ψ ((Real.exp u : ℂ) * ξ)) (filledJulia c) < ρ := by
  obtain ⟨τ, hτ, h⟩ := hΨnear ρ hρ
  have hlog := Real.log_pos (by linarith : (1:ℝ) < 1 + τ)
  refine ⟨Real.log (1 + τ) / 2, by positivity, fun ξ hξ u hu hu₀ => ?_⟩
  apply h _ (landing_one_lt_norm_exp_mul_unit hξ hu)
  rw [landing_norm_exp_mul_unit hξ]
  calc Real.exp u < Real.exp (Real.log (1 + τ)) := Real.exp_lt_exp.mpr (by linarith)
    _ = 1 + τ := Real.exp_log (by linarith)

lemma landing_ray_uniformly_continuous {Ψ : ℂ → ℂ} (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖})
    {a b : ℝ} (ha : 0 < a) {e : ℝ} (he : 0 < e) :
    ∃ κ > (0:ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |u - v| ≤ κ →
      dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ e := by
  let G : ℝ × ℂ → ℂ := fun p => Ψ ((Real.exp p.1 : ℂ) * p.2)
  have hS : IsCompact (Icc a b ×ˢ sphere (0:ℂ) 1) := isCompact_Icc.prod (isCompact_sphere 0 1)
  have hG : ContinuousOn G (Icc a b ×ˢ sphere (0:ℂ) 1) := by
    apply hΨc.comp (Continuous.continuousOn (by fun_prop))
    intro p hp
    simp only [mem_prod, mem_Icc, mem_sphere_zero_iff_norm] at hp
    exact landing_one_lt_norm_exp_mul_unit hp.2 (by linarith [hp.1.1])
  obtain ⟨κ, hκ, hκG⟩ :=
    Metric.uniformContinuousOn_iff_le.mp (hS.uniformContinuousOn_of_continuous hG) e he
  refine ⟨κ, hκ, fun ξ hξ u hu v hv huv => ?_⟩
  have hξs : ξ ∈ sphere (0:ℂ) 1 := by simpa using hξ
  exact hκG (u, ξ) ⟨hu, hξs⟩ (v, ξ) ⟨hv, hξs⟩
    (by simpa [Prod.dist_eq, Real.dist_eq] using huv)

/-- Gluing two consecutive parameter intervals. -/
lemma landing_dist_le_add_of_Icc_split {φ : ℝ → ℂ} {a p b e₁ e₂ : ℝ} (hap : a ≤ p)
    (hpb : p ≤ b)
    (h₁ : ∀ u ∈ Icc a p, ∀ v ∈ Icc a p, dist (φ u) (φ v) ≤ e₁)
    (h₂ : ∀ u ∈ Icc p b, ∀ v ∈ Icc p b, dist (φ u) (φ v) ≤ e₂) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (φ u) (φ v) ≤ e₁ + e₂ := by
  have hp₁ : p ∈ Icc a p := ⟨hap, le_rfl⟩
  have hp₂ : p ∈ Icc p b := ⟨le_rfl, hpb⟩
  have he₁ : 0 ≤ e₁ := dist_nonneg.trans (h₁ p hp₁ p hp₁)
  have he₂ : 0 ≤ e₂ := dist_nonneg.trans (h₂ p hp₂ p hp₂)
  intro u hu v hv
  rcases le_total u p with hup | hpu <;> rcases le_total v p with hvp | hpv
  · linarith [h₁ u ⟨hu.1, hup⟩ v ⟨hv.1, hvp⟩]
  · calc dist (φ u) (φ v) ≤ dist (φ u) (φ p) + dist (φ p) (φ v) := dist_triangle _ _ _
      _ ≤ e₁ + e₂ := add_le_add (h₁ u ⟨hu.1, hup⟩ p hp₁) (h₂ p hp₂ v ⟨hpv, hv.2⟩)
  · calc dist (φ u) (φ v) ≤ dist (φ u) (φ p) + dist (φ p) (φ v) := dist_triangle _ _ _
      _ ≤ e₂ + e₁ := add_le_add (h₂ u ⟨hpu, hu.2⟩ p hp₂) (h₁ p hp₁ v ⟨hv.1, hvp⟩)
      _ = e₁ + e₂ := add_comm _ _
  · linarith [h₂ u ⟨hpu, hu.2⟩ v ⟨hpv, hv.2⟩]

/-- Chaining short parameter steps. -/
lemma landing_dist_le_of_step_bound {φ : ℝ → ℂ} {A B h e : ℝ} (hh : 0 ≤ h)
    (hstep : ∀ a b, A ≤ a → a ≤ b → b ≤ B → b - a ≤ h →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (φ u) (φ v) ≤ e) (he : 0 ≤ e) :
    ∀ n : ℕ, ∀ a b, A ≤ a → a ≤ b → b ≤ B → b - a ≤ n * h →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (φ u) (φ v) ≤ n * e := by
  intro n
  induction n with
  | zero =>
    intro a b hA hab hB hlen u hu v hv
    have huv : u = v := by
      simp only [Nat.cast_zero, zero_mul] at hlen
      linarith [hu.1, hu.2, hv.1, hv.2]
    simp [huv]
  | succ n ih =>
    intro a b hA hab hB hlen u hu v hv
    by_cases hsmall : b - a ≤ h
    · calc dist (φ u) (φ v) ≤ e := hstep a b hA hab hB hsmall u hu v hv
        _ ≤ ((n + 1 : ℕ) : ℝ) * e := by
          push_cast
          nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    · replace hsmall := not_le.mp hsmall
      have hn := landing_dist_le_add_of_Icc_split (φ := φ) (a := a) (p := a + h) (b := b)
        (by linarith) (by linarith)
        (hstep a (a + h) hA (by linarith) (by linarith) (by linarith))
        (ih (a + h) b (by linarith) (by linarith) hB (by push_cast at hlen; linarith))
        u hu v hv
      push_cast
      linarith

/-- Chaining consecutive levels. -/
lemma landing_dist_le_of_levels {φ : ℝ → ℂ} {ℓ : ℕ → ℝ} (hℓ : Antitone ℓ) {k₁ : ℕ} {e : ℝ}
    (hlev : ∀ i ≥ k₁, ∀ u ∈ Icc (ℓ (i + 1)) (ℓ i), ∀ v ∈ Icc (ℓ (i + 1)) (ℓ i),
      dist (φ u) (φ v) ≤ e) :
    ∀ n k : ℕ, k₁ ≤ k → ∀ u ∈ Icc (ℓ (k + n)) (ℓ k), ∀ v ∈ Icc (ℓ (k + n)) (ℓ k),
      dist (φ u) (φ v) ≤ n * e := by
  intro n
  induction n with
  | zero =>
    intro k hk u hu v hv
    have huv : u = v := by
      simp only [add_zero] at hu hv
      linarith [hu.1, hu.2, hv.1, hv.2]
    simp [huv]
  | succ n ih =>
    intro k hk
    have h := landing_dist_le_add_of_Icc_split (φ := φ) (hℓ (Nat.le_succ (k + n)))
      (hℓ (Nat.le_add_right k n))
      (hlev (k + n) (le_trans hk (Nat.le_add_right k n))) (ih k hk)
    intro u hu v hv
    have := h u hu v hv
    push_cast
    linarith

lemma landing_continuousOn_ray {Ψ : ℂ → ℂ} (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖}) {ξ : ℂ}
    (hξ : ‖ξ‖ = 1) : ContinuousOn (fun u : ℝ => Ψ ((Real.exp u : ℂ) * ξ)) (Ioi 0) :=
  hΨc.comp (Continuous.continuousOn (by fun_prop))
    (fun _ hu => landing_one_lt_norm_exp_mul_unit hξ hu)

/-- Steps 1 and 2: preconnected sets mapped by a high iterate of `f^[10]` into a small
set near `K` (a "core") are small. -/
lemma landing_core_pullback {c z : ℂ}
    (hpar : ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ j < 5, ∀ C : Set ℂ, IsPreconnected C →
        Set.MapsTo ((Tantibar c)^[10 * m]) C (Metric.ball ((Tantibar c)^[j] z) r \ filledJulia c) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y < ε)
    (hoff : ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M,
        ∀ w ∈ frontier (filledJulia c), (∀ j < 5, η ≤ dist w ((Tantibar c)^[j] z)) →
        ∀ C : Set ℂ, IsPreconnected C →
          Set.MapsTo ((Tantibar c)^[2 * m]) C (Metric.closedBall w δ) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) :
    ∃ ρ > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ x₀ : ℂ, x₀ ∉ filledJulia c →
      Metric.infDist x₀ (filledJulia c) < ρ → ∀ C : Set ℂ, IsPreconnected C →
      (∀ x ∈ C, (Tantibar c)^[10 * m] x ∉ filledJulia c ∧
        dist ((Tantibar c)^[10 * m] x) x₀ ≤ ρ) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε := by
  obtain ⟨r, hr, hparM⟩ := hpar
  obtain ⟨δ, hδ, hoffM⟩ := hoff (r / 2) (by positivity)
  refine ⟨min δ r / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hparM ε hε
  obtain ⟨M₂, hM₂⟩ := hoffM ε hε
  refine ⟨max M₁ M₂, fun m hm x₀ hx₀ hinf C hC hmaps => ?_⟩
  have hρr : min δ r / 4 ≤ r / 4 := by have := min_le_right δ r; linarith
  have hρδ : min δ r / 4 ≤ δ / 4 := by have := min_le_left δ r; linarith
  have hρpos : 0 < min δ r / 4 := by positivity
  obtain ⟨w', hw'K, hw'd⟩ :=
    (Metric.infDist_lt_iff (landing_filledJulia_nonempty c)).mp hinf
  have hfr : ∃ w ∈ frontier (filledJulia c), dist x₀ w < min δ r / 4 := by
    by_contra hno
    simp only [not_exists, not_and, not_lt] at hno
    have hsub : ball x₀ (min δ r / 4) ⊆ interior (filledJulia c) := by
      refine (convex_ball x₀ (min δ r / 4)).isPreconnected.subset_left_of_subset_union
        isOpen_interior (isClosed_closure (s := filledJulia c)).isOpen_compl ?_ ?_ ?_
      · exact disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
      · intro y hy
        by_cases hyc : y ∈ closure (filledJulia c)
        · left
          by_contra hyi
          exact (not_le.mpr (mem_ball'.mp hy)) (hno y ⟨hyc, hyi⟩)
        · right; exact hyc
      · refine ⟨w', mem_ball'.mpr hw'd, ?_⟩
        by_contra hw'i
        exact (not_le.mpr hw'd) (hno w' ⟨subset_closure hw'K, hw'i⟩)
    exact hx₀ (interior_subset (hsub (mem_ball_self hρpos)))
  obtain ⟨w, hwJ, hwd⟩ := hfr
  by_cases hnear : ∃ j < 5, dist w ((Tantibar c)^[j] z) < r / 2
  · obtain ⟨j, hj, hwj⟩ := hnear
    apply hM₁ m (le_trans (le_max_left _ _) hm) j hj C hC
    intro x hx
    obtain ⟨hxK, hxd⟩ := hmaps x hx
    refine ⟨?_, hxK⟩
    rw [mem_ball]
    calc dist ((Tantibar c)^[10 * m] x) ((Tantibar c)^[j] z)
        ≤ dist ((Tantibar c)^[10 * m] x) x₀ + dist x₀ w + dist w ((Tantibar c)^[j] z) :=
          dist_triangle4 _ _ _ _
      _ < r := by linarith
  · simp only [not_exists, not_and, not_lt] at hnear
    have hm5 : M₂ ≤ 5 * m := by have := le_trans (le_max_right M₁ M₂) hm; omega
    have h := hM₂ (5 * m) hm5 w hwJ hnear C hC
    rw [show 2 * (5 * m) = 10 * m by ring] at h
    apply h
    intro x hx
    obtain ⟨hxK, hxd⟩ := hmaps x hx
    rw [mem_closedBall]
    calc dist ((Tantibar c)^[10 * m] x) w
        ≤ dist ((Tantibar c)^[10 * m] x) x₀ + dist x₀ w := dist_triangle _ _ _
      _ ≤ δ := by linarith

/-- A ray piece whose `F^m`-image is a core is small. -/
lemma landing_ray_pullback_small {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖})
    (hΨK : Set.MapsTo Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    {ρ ε u₀ : ℝ} {m : ℕ}
    (hm : ∀ x₀ : ℂ, x₀ ∉ filledJulia c → Metric.infDist x₀ (filledJulia c) < ρ →
      ∀ C : Set ℂ, IsPreconnected C →
      (∀ x ∈ C, (Tantibar c)^[10 * m] x ∉ filledJulia c ∧
        dist ((Tantibar c)^[10 * m] x) x₀ ≤ ρ) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε)
    (hnear : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
      Metric.infDist (Ψ ((Real.exp u : ℂ) * ξ)) (filledJulia c) < ρ)
    {ξ : ℂ} (hξ : ‖ξ‖ = 1) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : (1024:ℝ) ^ m * b ≤ u₀)
    (hsmall : ∀ u ∈ Icc ((1024:ℝ) ^ m * a) ((1024:ℝ) ^ m * b),
      ∀ v ∈ Icc ((1024:ℝ) ^ m * a) ((1024:ℝ) ^ m * b),
      dist (Ψ ((Real.exp u : ℂ) * ξ ^ (1024 ^ m))) (Ψ ((Real.exp v : ℂ) * ξ ^ (1024 ^ m))) ≤ ρ) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) < ε := by
  have hN : (0:ℝ) < (1024:ℝ) ^ m := by positivity
  have hξN : ‖ξ ^ (1024 ^ m)‖ = 1 := by rw [norm_pow, hξ, one_pow]
  have hb0 : 0 < (1024:ℝ) ^ m * b := mul_pos hN (by linarith)
  have hCpre : IsPreconnected ((fun u : ℝ => Ψ ((Real.exp u : ℂ) * ξ)) '' Icc a b) :=
    isPreconnected_Icc.image _
      ((landing_continuousOn_ray hΨc hξ).mono (fun u hu => lt_of_lt_of_le ha hu.1))
  have hx₀K : Ψ ((Real.exp ((1024:ℝ) ^ m * b) : ℂ) * ξ ^ (1024 ^ m)) ∉ filledJulia c :=
    hΨK (landing_one_lt_norm_exp_mul_unit hξN hb0)
  have key := hm _ hx₀K (hnear _ hξN _ hb0 hb) _ hCpre (by
    rintro x ⟨t, ht, rfl⟩
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    rw [landing_ray_iterate hΨf m hξ ht0]
    refine ⟨hΨK (landing_one_lt_norm_exp_mul_unit hξN (mul_pos hN ht0)), ?_⟩
    apply hsmall
    · exact ⟨mul_le_mul_of_nonneg_left ht.1 hN.le, mul_le_mul_of_nonneg_left ht.2 hN.le⟩
    · exact ⟨mul_le_mul_of_nonneg_left hab hN.le, le_rfl⟩)
  intro u hu v hv
  exact key _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩

lemma landing_pow_mul_div_pow_add (u₀ : ℝ) (i m : ℕ) :
    (1024:ℝ) ^ m * (u₀ / 1024 ^ (i + m)) = u₀ / 1024 ^ i := by
  rw [pow_add]; field_simp

/-- Step 4: the pieces between consecutive levels become uniformly small. -/
lemma landing_level_pieces_small {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖})
    (hΨK : Set.MapsTo Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    {ρ u₀ κ : ℝ} (hu₀ : 0 < u₀) (hκ : 0 < κ)
    (hcore : ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ x₀ : ℂ, x₀ ∉ filledJulia c →
      Metric.infDist x₀ (filledJulia c) < ρ → ∀ C : Set ℂ, IsPreconnected C →
      (∀ x ∈ C, (Tantibar c)^[10 * m] x ∉ filledJulia c ∧
        dist ((Tantibar c)^[10 * m] x) x₀ ≤ ρ) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε)
    (hnear : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
      Metric.infDist (Ψ ((Real.exp u : ℂ) * ξ)) (filledJulia c) < ρ)
    (hκcont : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ u ∈ Icc (u₀ / 1024) u₀, ∀ v ∈ Icc (u₀ / 1024) u₀,
      |u - v| ≤ κ → dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ ρ) :
    ∀ e > (0:ℝ), ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∀ u ∈ Icc (u₀ / 1024 ^ (k + 1)) (u₀ / 1024 ^ k),
      ∀ v ∈ Icc (u₀ / 1024 ^ (k + 1)) (u₀ / 1024 ^ k),
        dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ e := by
  intro e he
  obtain ⟨L, hL⟩ := exists_nat_ge (u₀ / κ)
  have hLpos : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hLκ : u₀ ≤ L * κ := by rwa [div_le_iff₀ hκ] at hL
  obtain ⟨M, hM⟩ := hcore (e / L) (by positivity)
  refine ⟨M, fun k hk ξ hξ => ?_⟩
  have hNk : (0:ℝ) < 1024 ^ k := by positivity
  have hA : (1024:ℝ) ^ k * (u₀ / 1024 ^ (k + 1)) = u₀ / 1024 := by
    rw [add_comm k 1, landing_pow_mul_div_pow_add u₀ 1 k, pow_one]
  have hB : (1024:ℝ) ^ k * (u₀ / 1024 ^ k) = u₀ := by field_simp
  have hξN : ‖ξ ^ (1024 ^ k)‖ = 1 := by rw [norm_pow, hξ, one_pow]
  have hstep : ∀ a b, u₀ / 1024 ^ (k + 1) ≤ a → a ≤ b → b ≤ u₀ / 1024 ^ k →
      b - a ≤ κ / 1024 ^ k → ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ e / L := by
    intro a b hAa hab hbB hlen
    have ha : 0 < a := lt_of_lt_of_le (by positivity) hAa
    have hNa : u₀ / 1024 ≤ (1024:ℝ) ^ k * a := by
      rw [← hA]; exact mul_le_mul_of_nonneg_left hAa hNk.le
    have hNb : (1024:ℝ) ^ k * b ≤ u₀ := by
      rw [← hB]; exact mul_le_mul_of_nonneg_left hbB hNk.le
    have hNlen : (1024:ℝ) ^ k * b - (1024:ℝ) ^ k * a ≤ κ := by
      have := mul_le_mul_of_nonneg_left hlen hNk.le
      rw [mul_sub, mul_div_cancel₀ _ hNk.ne'] at this
      exact this
    intro u hu v hv
    refine (landing_ray_pullback_small hΨc hΨK hΨf (hM k hk) hnear hξ ha hab hNb ?_
      u hu v hv).le
    intro u' hu' v' hv'
    apply hκcont _ hξN u' ⟨le_trans hNa hu'.1, le_trans hu'.2 hNb⟩ v'
      ⟨le_trans hNa hv'.1, le_trans hv'.2 hNb⟩
    rw [abs_le]
    constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]
  have hlevel : u₀ / 1024 ^ (k + 1) ≤ u₀ / 1024 ^ k :=
    div_le_div_of_nonneg_left hu₀.le hNk (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
  have hchain := landing_dist_le_of_step_bound (by positivity) hstep (by positivity) L
    (u₀ / 1024 ^ (k + 1)) (u₀ / 1024 ^ k) le_rfl hlevel le_rfl (by
      have h2 : 0 ≤ u₀ / 1024 ^ (k + 1) := by positivity
      calc u₀ / 1024 ^ k - u₀ / 1024 ^ (k + 1) ≤ u₀ / 1024 ^ k := by linarith
        _ ≤ L * κ / 1024 ^ k := div_le_div_of_nonneg_right hLκ hNk.le
        _ = L * (κ / 1024 ^ k) := by ring)
  intro u hu v hv
  calc _ ≤ (L:ℝ) * (e / L) := hchain u hu v hv
    _ = e := by field_simp

/-- Step 5: the bootstrap on truncated ray tails. -/
lemma landing_ray_bootstrap {c : ℂ} {Ψ : ℂ → ℂ}
    (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖})
    (hΨK : Set.MapsTo Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    {ρ u₀ ε₁ : ℝ} (hu₀ : 0 < u₀) (hε₁ : 0 < ε₁) (hε₁ρ : 2 * ε₁ ≤ ρ) {M₁ k₁ : ℕ}
    (hM₁ : 1 ≤ M₁)
    (hcoreM : ∀ x₀ : ℂ, x₀ ∉ filledJulia c → Metric.infDist x₀ (filledJulia c) < ρ →
      ∀ C : Set ℂ, IsPreconnected C →
      (∀ x ∈ C, (Tantibar c)^[10 * M₁] x ∉ filledJulia c ∧
        dist ((Tantibar c)^[10 * M₁] x) x₀ ≤ ρ) →
      ∀ x ∈ C, ∀ y ∈ C, dist x y < ε₁)
    (hnear : ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ u : ℝ, 0 < u → u ≤ u₀ →
      Metric.infDist (Ψ ((Real.exp u : ℂ) * ξ)) (filledJulia c) < ρ)
    (hlev : ∀ k ≥ k₁, ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∀ u ∈ Icc (u₀ / 1024 ^ (k + 1)) (u₀ / 1024 ^ k),
      ∀ v ∈ Icc (u₀ / 1024 ^ (k + 1)) (u₀ / 1024 ^ k),
        dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ ε₁ / M₁) :
    ∀ n k : ℕ, k₁ ≤ k → ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∀ u ∈ Icc (u₀ / 1024 ^ (k + n)) (u₀ / 1024 ^ k),
      ∀ v ∈ Icc (u₀ / 1024 ^ (k + n)) (u₀ / 1024 ^ k),
        dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ 2 * ε₁ := by
  have hanti : Antitone (fun i : ℕ => u₀ / 1024 ^ i) := fun i j hij =>
    div_le_div_of_nonneg_left hu₀.le (by positivity) (pow_le_pow_right₀ (by norm_num) hij)
  have hM₁pos : (0:ℝ) < M₁ := by exact_mod_cast hM₁
  have hbase : ∀ n ≤ M₁, ∀ k : ℕ, k₁ ≤ k → ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ∀ u ∈ Icc (u₀ / 1024 ^ (k + n)) (u₀ / 1024 ^ k),
      ∀ v ∈ Icc (u₀ / 1024 ^ (k + n)) (u₀ / 1024 ^ k),
        dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ ε₁ := by
    intro n hn k hk ξ hξ u hu v hv
    have h := landing_dist_le_of_levels (φ := fun u : ℝ => Ψ ((Real.exp u : ℂ) * ξ)) hanti
      (fun i hi => hlev i hi ξ hξ) n k hk u hu v hv
    have hnM : (n:ℝ) ≤ M₁ := by exact_mod_cast hn
    calc _ ≤ n * (ε₁ / M₁) := h
      _ ≤ M₁ * (ε₁ / M₁) := by gcongr
      _ = ε₁ := by field_simp
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k hk ξ hξ
  by_cases hn : n ≤ M₁
  · intro u hu v hv
    have := hbase n hn k hk ξ hξ u hu v hv
    linarith
  · replace hn := not_le.mp hn
    have hξN : ‖ξ ^ (1024 ^ M₁)‖ = 1 := by rw [norm_pow, hξ, one_pow]
    have hupper := hbase M₁ le_rfl k hk ξ hξ
    have hlower : ∀ u ∈ Icc (u₀ / 1024 ^ (k + n)) (u₀ / 1024 ^ (k + M₁)),
        ∀ v ∈ Icc (u₀ / 1024 ^ (k + n)) (u₀ / 1024 ^ (k + M₁)),
        dist (Ψ ((Real.exp u : ℂ) * ξ)) (Ψ ((Real.exp v : ℂ) * ξ)) ≤ ε₁ := by
      have hNa : (1024:ℝ) ^ M₁ * (u₀ / 1024 ^ (k + n)) = u₀ / 1024 ^ (k + (n - M₁)) := by
        rw [show k + n = (k + (n - M₁)) + M₁ by omega]
        exact landing_pow_mul_div_pow_add u₀ _ _
      have hNb : (1024:ℝ) ^ M₁ * (u₀ / 1024 ^ (k + M₁)) = u₀ / 1024 ^ k :=
        landing_pow_mul_div_pow_add u₀ _ _
      intro u hu v hv
      refine (landing_ray_pullback_small hΨc hΨK hΨf hcoreM hnear hξ (by positivity)
        (hanti (by omega : k + M₁ ≤ k + n)) ?_ ?_ u hu v hv).le
      · rw [hNb]
        exact div_le_self hu₀.le (one_le_pow₀ (by norm_num))
      · rw [hNa, hNb]
        intro u' hu' v' hv'
        have := ih (n - M₁) (by omega) k hk _ hξN u' hu' v' hv'
        linarith
    have h := landing_dist_le_add_of_Icc_split (φ := fun u : ℝ => Ψ ((Real.exp u : ℂ) * ξ))
      (hanti (by omega : k + M₁ ≤ k + n)) (hanti (by omega : k ≤ k + M₁)) hlower hupper
    intro u hu v hv
    have := h u hu v hv
    linarith

/-- **Uniform landing of chart rays.** The truncated rays `s ↦ Ψ (s ξ)`, `1 < s < 1 + τ`,
are uniformly small in the direction `ξ`. -/
theorem uniform_ray_landing {c z : ℂ} {Ψ : ℂ → ℂ}
    (hΨc : ContinuousOn Ψ {ζ : ℂ | 1 < ‖ζ‖})
    (hΨK : Set.MapsTo Ψ {ζ : ℂ | 1 < ‖ζ‖} (filledJulia c)ᶜ)
    (hΨf : ∀ ζ : ℂ, 1 < ‖ζ‖ → Tantibar c (Ψ ζ) = Ψ ((starRingEnd ℂ ζ) ^ 2))
    (hΨnear : ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ζ : ℂ, 1 < ‖ζ‖ → ‖ζ‖ < 1 + τ →
        Metric.infDist (Ψ ζ) (filledJulia c) < ε)
    (hpar : ∃ r > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ j < 5, ∀ C : Set ℂ, IsPreconnected C →
        Set.MapsTo ((Tantibar c)^[10 * m]) C (Metric.ball ((Tantibar c)^[j] z) r \ filledJulia c) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y < ε)
    (hoff : ∀ η > (0:ℝ), ∃ δ > (0:ℝ), ∀ ε > (0:ℝ), ∃ M : ℕ, ∀ m ≥ M,
        ∀ w ∈ frontier (filledJulia c), (∀ j < 5, η ≤ dist w ((Tantibar c)^[j] z)) →
        ∀ C : Set ℂ, IsPreconnected C → Set.MapsTo ((Tantibar c)^[2 * m]) C (Metric.closedBall w δ) →
        ∀ x ∈ C, ∀ y ∈ C, dist x y < ε) :
    ∀ ε > (0:ℝ), ∃ τ > (0:ℝ), ∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ s ∈ Set.Ioo (1:ℝ) (1 + τ),
      ∀ s' ∈ Set.Ioo (1:ℝ) (1 + τ), dist (Ψ ((s:ℂ) * ξ)) (Ψ ((s':ℂ) * ξ)) < ε := by
  intro ε hε
  obtain ⟨ρ, hρ, hcore⟩ := landing_core_pullback hpar hoff
  obtain ⟨u₀, hu₀, hnear⟩ := landing_ray_near hΨnear hρ
  obtain ⟨κ, hκ, hκcont⟩ := landing_ray_uniformly_continuous hΨc (a := u₀ / 1024) (b := u₀)
    (by positivity) hρ
  have hlevA := landing_level_pieces_small hΨc hΨK hΨf hu₀ hκ hcore hnear hκcont
  have hε₁ : 0 < min (ε / 4) (ρ / 2) := lt_min (by positivity) (by positivity)
  have hε₁ρ : 2 * min (ε / 4) (ρ / 2) ≤ ρ := by
    have := min_le_right (ε / 4) (ρ / 2); linarith
  have hε₁ε : 2 * min (ε / 4) (ρ / 2) < ε := by
    have := min_le_left (ε / 4) (ρ / 2); linarith
  obtain ⟨M₀, hM₀⟩ := hcore _ hε₁
  have hM₁ : 1 ≤ max M₀ 1 := le_max_right _ _
  have hM₁pos : (0:ℝ) < (max M₀ 1 : ℕ) := by exact_mod_cast hM₁
  obtain ⟨k₁, hk₁⟩ := hlevA (min (ε / 4) (ρ / 2) / (max M₀ 1 : ℕ)) (by positivity)
  have hboot := landing_ray_bootstrap hΨc hΨK hΨf hu₀ hε₁ hε₁ρ hM₁
    (hM₀ _ (le_max_left _ _)) hnear hk₁
  have hℓ : 0 < u₀ / 1024 ^ k₁ := by positivity
  refine ⟨Real.exp (u₀ / 1024 ^ k₁) - 1, by linarith [Real.one_lt_exp_iff.mpr hℓ], ?_⟩
  intro ξ hξ s hs s' hs'
  have hs0 : 0 < s := by linarith [hs.1]
  have hs0' : 0 < s' := by linarith [hs'.1]
  have hu : 0 < Real.log s := Real.log_pos hs.1
  have hu' : 0 < Real.log s' := Real.log_pos hs'.1
  have hlogb : ∀ t ∈ Set.Ioo (1:ℝ) (1 + (Real.exp (u₀ / 1024 ^ k₁) - 1)),
      Real.log t ≤ u₀ / 1024 ^ k₁ := by
    intro t ht
    have := Real.log_lt_log (by linarith [ht.1]) ht.2
    rw [show 1 + (Real.exp (u₀ / 1024 ^ k₁) - 1) = Real.exp (u₀ / 1024 ^ k₁) by ring,
      Real.log_exp] at this
    exact this.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, u₀ / 1024 ^ (k₁ + n) ≤ min (Real.log s) (Real.log s') := by
    have hm : 0 < min (Real.log s) (Real.log s') := lt_min hu hu'
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hm hu₀)
      (show (1 / 1024 : ℝ) < 1 by norm_num)
    refine ⟨n, ?_⟩
    calc u₀ / 1024 ^ (k₁ + n) ≤ u₀ / 1024 ^ n :=
          div_le_div_of_nonneg_left hu₀.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left n k₁))
      _ = u₀ * (1 / 1024) ^ n := by rw [one_div_pow]; ring
      _ ≤ u₀ * (min (Real.log s) (Real.log s') / u₀) := by gcongr
      _ = min (Real.log s) (Real.log s') := by field_simp
  have key := hboot n k₁ le_rfl ξ hξ (Real.log s) ⟨le_trans hn (min_le_left _ _), hlogb s hs⟩
    (Real.log s') ⟨le_trans hn (min_le_right _ _), hlogb s' hs'⟩
  rw [Real.exp_log hs0, Real.exp_log hs0'] at key
  linarith

end Submission.Obl.parabolic_basin_jordan_boundary
