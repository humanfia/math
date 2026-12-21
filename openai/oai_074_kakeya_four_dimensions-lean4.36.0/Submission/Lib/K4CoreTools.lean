import Mathlib
import Submission.Lib.K4QuadraticSublevel
import Submission.Lib.K4HiddenQuadratic
import LeanPool.Shannon1948Formalization.Entropy.Properties
import Submission.Lib.K4MeshListRecovery.CoarseLists
import Submission.Lib.K4MeshListRecovery.MassDiagonal

/-!
# Original-prior entropy, scalar jets and native density tools

Adapted from: here:o006

Quadratic interpolation and slicing, finite preparations, profile compactness
and endpoint optimization for the exact-problem framework. The native measure
kernels give affine coefficient and product-prior transport, counted observation
densities, finite-overlap mesh comparisons and typical-exponent stability.
Finite weighted families retain their original weights and total mass budgets.
Finite and continuous probability spaces support common-information and entropy
bounds under dense changes of law, using the pinned Shannon entropy API.
Original world priors lift to a common product prior without world-mass floors.
Exact scalar jet differences and the final polynomial expansion retain their
explicit highest-degree product term.

The coefficient convention follows LOT o018/x0079 e3a28eb,
Submission/Obl/k4_framework_from_matching_clustering_conic/TerminalInterface.lean.
Adapted own-tree helper proofs identify their original sessions and files below.
-/

namespace Submission.Lib.K4CoreTools

open Submission.Lib.K4QuadraticSublevel

/-- Three-point Lagrange interpolation for a real quadratic. -/
theorem quadratic_lagrange (p : Polynomial ℝ) (hp : p.natDegree ≤ 2) (t : ℝ) :
    p.eval t = (2 * t ^ 2 - 3 * t + 1) * p.eval 0 +
      (4 * t - 4 * t ^ 2) * p.eval (1 / 2) + (2 * t ^ 2 - t) * p.eval 1 := by
  obtain ⟨a, b, c, rfl⟩ := quadratic_eq_coefficients p hp
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- Bounding a quadratic at three fixed times bounds it throughout the unit interval. -/
theorem quadratic_eval_le_of_three_bounds (p : Polynomial ℝ) (hp : p.natDegree ≤ 2)
    {M t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (h₀ : |p.eval 0| ≤ M)
    (hhalf : |p.eval (1 / 2)| ≤ M) (h₁ : |p.eval 1| ≤ M) :
    |p.eval t| ≤ 3 * M := by
  have hsq : t ^ 2 ≤ t := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hc₀ : |2 * t ^ 2 - 3 * t + 1| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (t - 1)], by nlinarith [ht.1]⟩
  have hchalf : |4 * t - 4 * t ^ 2| ≤ 1 := abs_le.mpr
    ⟨by nlinarith, by nlinarith [sq_nonneg (2 * t - 1)]⟩
  have hc₁ : |2 * t ^ 2 - t| ≤ 1 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg t, ht.2], by nlinarith [ht.2]⟩
  rw [quadratic_lagrange p hp t]
  calc
    _ ≤ |(2 * t ^ 2 - 3 * t + 1) * p.eval 0 +
        (4 * t - 4 * t ^ 2) * p.eval (1 / 2)| + |(2 * t ^ 2 - t) * p.eval 1| :=
      abs_add_le _ _
    _ ≤ (|(2 * t ^ 2 - 3 * t + 1) * p.eval 0| +
        |(4 * t - 4 * t ^ 2) * p.eval (1 / 2)|) + |(2 * t ^ 2 - t) * p.eval 1| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = (|2 * t ^ 2 - 3 * t + 1| * |p.eval 0| +
        |4 * t - 4 * t ^ 2| * |p.eval (1 / 2)|) + |2 * t ^ 2 - t| * |p.eval 1| := by
      simp only [abs_mul]
    _ ≤ (1 * M + 1 * M) + 1 * M :=
      add_le_add (add_le_add
        (mul_le_mul hc₀ h₀ (abs_nonneg _) (by norm_num))
        (mul_le_mul hchalf hhalf (abs_nonneg _) (by norm_num)))
        (mul_le_mul hc₁ h₁ (abs_nonneg _) (by norm_num))
    _ = 3 * M := by ring

/-- The linear coefficient is determined by three fixed evaluations. -/
theorem quadratic_coeff_one (p : Polynomial ℝ) (hp : p.natDegree ≤ 2) :
    p.coeff 1 = -3 * p.eval 0 + 4 * p.eval (1 / 2) - p.eval 1 := by
  obtain ⟨a, b, c, rfl⟩ := quadratic_eq_coefficients p hp
  simp
  ring

/-- The quadratic coefficient is determined by three fixed evaluations. -/
theorem quadratic_coeff_two (p : Polynomial ℝ) (hp : p.natDegree ≤ 2) :
    p.coeff 2 = 2 * p.eval 0 - 4 * p.eval (1 / 2) + 2 * p.eval 1 := by
  obtain ⟨a, b, c, rfl⟩ := quadratic_eq_coefficients p hp
  simp
  ring

/-- Three fixed value bounds control every coefficient, including the zero coefficients. -/
theorem quadratic_coeff_le_of_three_bounds (p : Polynomial ℝ) (hp : p.natDegree ≤ 2)
    {M : ℝ} (h₀ : |p.eval 0| ≤ M) (hhalf : |p.eval (1 / 2)| ≤ M)
    (h₁ : |p.eval 1| ≤ M) (i : ℕ) : |p.coeff i| ≤ 8 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans h₀
  have h₀' := abs_le.mp h₀
  have hhalf' := abs_le.mp hhalf
  have h₁' := abs_le.mp h₁
  rcases i with _ | i
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    linarith
  rcases i with _ | i
  · rw [quadratic_coeff_one p hp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases i with _ | i
  · rw [quadratic_coeff_two p hp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), abs_zero]
    positivity

/-- Translation and rescaling of the three-point bound to an arbitrary time block. -/
theorem quadratic_eval_le_on_interval (p : Polynomial ℝ) (hp : p.natDegree ≤ 2)
    {s q M t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Icc s (s + q))
    (h₀ : |p.eval s| ≤ M) (hhalf : |p.eval (s + q / 2)| ≤ M)
    (h₁ : |p.eval (s + q)| ≤ M) : |p.eval t| ≤ 3 * M := by
  let l : Polynomial ℝ := Polynomial.C q * Polynomial.X + Polynomial.C s
  let Q : Polynomial ℝ := p.comp l
  have hl : l.natDegree ≤ 1 := Polynomial.natDegree_linear_le
  have hQ : Q.natDegree ≤ 2 := by
    calc
      Q.natDegree ≤ p.natDegree * l.natDegree := Polynomial.natDegree_comp_le
      _ ≤ 2 * 1 := Nat.mul_le_mul hp hl
      _ = 2 := by norm_num
  have heval (r : ℝ) : Q.eval r = p.eval (s + q * r) := by
    simp [Q, l, Polynomial.eval_comp, add_comm]
  have hu : (t - s) / q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) hq.le,
      (div_le_iff₀ hq).2 (by linarith [ht.2])⟩
  have hharg : s + q * (1 / 2) = s + q / 2 := by ring
  have htarg : s + q * ((t - s) / q) = t := by
    field_simp
    ring
  have h := quadratic_eval_le_of_three_bounds Q hQ hu
    (by simpa only [heval, mul_zero, add_zero] using h₀)
    (by simpa only [heval, hharg] using hhalf)
    (by simpa only [heval, mul_one] using h₁)
  simpa only [heval, htarg] using h

end Submission.Lib.K4CoreTools

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory

/-- The measure of a measurable family of regular quadratic sublevel sets is at most
its base measure times the uniform one-dimensional length bound. -/
theorem measure_quadratic_slices {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (S : Set α) (Q : α → Polynomial ℝ)
    {ε b : ℝ} (hε : 0 ≤ ε) (hb : 0 < b)
    (hS : MeasurableSet S) (hQ : ∀ x ∈ S, (Q x).natDegree ≤ 2)
    (hE : MeasurableSet {p : α × ℝ | p.1 ∈ S ∧ |(Q p.1).eval p.2| ≤ ε ∧
      b ≤ |(Q p.1).derivative.eval p.2|}) :
    (μ.prod volume) {p : α × ℝ | p.1 ∈ S ∧ |(Q p.1).eval p.2| ≤ ε ∧
      b ≤ |(Q p.1).derivative.eval p.2|} ≤ μ S * ENNReal.ofReal (4 * ε / b) := by
  classical
  let E : Set (α × ℝ) := {p : α × ℝ | p.1 ∈ S ∧ |(Q p.1).eval p.2| ≤ ε ∧
    b ≤ |(Q p.1).derivative.eval p.2|}
  have hslice (x : α) : volume (Prod.mk x ⁻¹' E) ≤
      S.indicator (fun _ => ENNReal.ofReal (4 * ε / b)) x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' E =
          {w : ℝ | |(Q x).eval w| ≤ ε ∧ b ≤ |(Q x).derivative.eval w|} := by
        ext w
        simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hx, true_and]
      rw [hset]
      exact Submission.Lib.K4QuadraticSublevel.volume_quadratic_sublevel (Q x) (hQ x hx) hε hb
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' E = ∅ := by
        ext w
        simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hx, false_and, Set.mem_empty_iff_false]
      simp only [hset, measure_empty, le_refl]
  calc
    (μ.prod volume) E = ∫⁻ x, volume (Prod.mk x ⁻¹' E) ∂μ := Measure.prod_apply hE
    _ ≤ ∫⁻ x, S.indicator (fun _ => ENNReal.ofReal (4 * ε / b)) x ∂μ :=
      lintegral_mono hslice
    _ = ENNReal.ofReal (4 * ε / b) * μ S := lintegral_indicator_const hS _
    _ = μ S * ENNReal.ofReal (4 * ε / b) := mul_comm _ _

end Submission.Lib.K4CoreTools

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory

/-- A lower Jacobian bound on a set covered by finitely many injective pieces bounds
its measure by the number of pieces times the measure of a containing image region. -/
theorem measure_le_of_finite_injective_cover {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} (I : Finset ι) (T : ι → Set E) (S U : Set E)
    (f : E → E) (f' : E → E →L[ℝ] E) (c : ℝ)
    (hcover : S ⊆ ⋃ i ∈ I, T i)
    (hT : ∀ i ∈ I, MeasurableSet (T i) ∧ T i ⊆ S ∧ Set.InjOn f (T i))
    (hderiv : ∀ x ∈ S, HasFDerivWithinAt f (f' x) S x)
    (hdet : ∀ x ∈ S, c ≤ |(f' x).det|) (himage : Set.MapsTo f S U) :
    ENNReal.ofReal c * μ S ≤ (I.card : ENNReal) * μ U := by
  have hpiece (i : ι) (hi : i ∈ I) : ENNReal.ofReal c * μ (T i) ≤ μ U := by
    calc
      ENNReal.ofReal c * μ (T i) = ∫⁻ x in T i, ENNReal.ofReal c ∂μ := by
        simp only [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in T i, ENNReal.ofReal |(f' x).det| ∂μ :=
        setLIntegral_mono' (hT i hi).1 (fun x hx =>
          ENNReal.ofReal_le_ofReal (hdet x ((hT i hi).2.1 hx)))
      _ ≤ μ (f '' T i) := lintegral_abs_det_fderiv_le_addHaar_image μ (hT i hi).1
        (fun x hx => (hderiv x ((hT i hi).2.1 hx)).mono (hT i hi).2.1) (hT i hi).2.2
      _ ≤ μ U := measure_mono (by
        rintro _ ⟨x, hx, rfl⟩
        exact himage ((hT i hi).2.1 hx))
  calc
    ENNReal.ofReal c * μ S ≤ ENNReal.ofReal c * ∑ i ∈ I, μ (T i) :=
      mul_le_mul' le_rfl ((measure_mono hcover).trans (measure_biUnion_finset_le I T))
    _ = ∑ i ∈ I, ENNReal.ofReal c * μ (T i) := Finset.mul_sum I (fun i => μ (T i)) _
    _ ≤ ∑ i ∈ I, μ U := Finset.sum_le_sum hpiece
    _ = (I.card : ENNReal) * μ U := by simp

end Submission.Lib.K4CoreTools

namespace Submission.Lib.K4CoreTools

open Filter

/-- Countably many eventual requirements admit a monotone, slowly increasing finite
initial segment that is satisfied simultaneously. -/
theorem exists_eventually_valid_initial_segments (P : ℕ → ℕ → Prop)
    (hP : ∀ i, ∀ᶠ k in atTop, P i k) :
    ∃ r : ℕ → ℕ, Monotone r ∧ Tendsto r atTop atTop ∧ (∀ k, r k ≤ k) ∧
      ∀ᶠ k in atTop, ∀ i ≤ r k, P i k := by
  classical
  have hfinite (m : ℕ) : ∀ᶠ k in atTop, ∀ i ≤ m, P i k := by
    have h := (Filter.eventually_all_finset (Finset.range (m + 1))).mpr
      (fun i _ => hP i)
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using h
  choose N hN using fun m => Filter.eventually_atTop.mp (hfinite m)
  let r : ℕ → ℕ := fun k => Nat.findGreatest (fun m => N m ≤ k) k
  have hrmono : Monotone r := by
    intro k l hkl
    exact Nat.findGreatest_mono (fun m hm => hm.trans hkl) hkl
  have hrtop : Tendsto r atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [Filter.eventually_ge_atTop (max m (N m))] with k hk
    exact Nat.le_findGreatest ((le_max_left m (N m)).trans hk)
      ((le_max_right m (N m)).trans hk)
  refine ⟨r, hrmono, hrtop, fun k => Nat.findGreatest_le k, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (N 0)] with k hk
  have hvalid : N (r k) ≤ k := Nat.findGreatest_spec (P := fun m => N m ≤ k) (Nat.zero_le k) hk
  exact hN (r k) k hvalid

/-- The diagonal can be slowed below any prescribed function tending to infinity. -/
theorem exists_slow_eventually_valid_initial_segments (P : ℕ → ℕ → Prop)
    (hP : ∀ i, ∀ᶠ k in atTop, P i k) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ (∀ k, r k ≤ k ∧ r k ≤ g k) ∧
      ∀ᶠ k in atTop, ∀ i ≤ r k, P i k := by
  obtain ⟨r, _, hrtop, hrle, hrP⟩ := exists_eventually_valid_initial_segments P hP
  refine ⟨fun k => min (r k) (g k), ?_, ?_, ?_⟩
  · apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [Filter.tendsto_atTop.mp hrtop m, Filter.tendsto_atTop.mp hg m]
      with k hr hg
    exact le_min hr hg
  · intro k
    exact ⟨(min_le_left _ _).trans (hrle k), min_le_right _ _⟩
  · filter_upwards [hrP] with k hk
    intro i hi
    exact hk i (hi.trans (min_le_left _ _))

end Submission.Lib.K4CoreTools

namespace Submission.Lib.K4CoreTools

open Set

/-- The three initial density bounds produce an interior terminal depth and a
nonterminal angular depth, with both one-sided cap inequalities. -/
theorem exists_capped_endpoint (g : ℝ × ℝ → ℝ) {σ : ℝ}
    (hσ : 0 < σ)
    (hg : ContinuousOn g ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 4)))
    (hg₀ : ∀ u ∈ Set.Icc (0 : ℝ) 4, g (0, u) ≤ 0)
    (hg₁ : σ ≤ g (1, 0))
    (hg₄ : ∀ r ∈ Set.Icc (0 : ℝ) 1, g (r, 4) ≤ r - 6) :
    ∃ r₀ u₀ : ℝ, r₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ u₀ ∈ Set.Ico (0 : ℝ) 4 ∧
      3 * σ / 4 ≤ g (r₀, u₀) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        σ / 20 * (r₀ - r) ≤ g (r₀, u₀) - g (r, u₀)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 4,
        σ / 20 * (u - u₀) ≤ g (r₀, u₀) - g (r₀, u)) := by
  let B : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 4)
  let F : ℝ × ℝ → ℝ := fun p => g p - σ / 20 * p.1 + σ / 20 * p.2
  have hc : 0 ≤ σ / 20 := by positivity
  have hcont : ContinuousOn F B :=
    (hg.sub (continuous_fst.const_mul (σ / 20)).continuousOn).add
      (continuous_snd.const_mul (σ / 20)).continuousOn
  have hbase : (1, 0) ∈ B := by norm_num [B]
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(1, 0), hbase⟩ hcont
  have hr : p.1 ∈ Set.Icc (0 : ℝ) 1 := hp.1
  have hu : p.2 ∈ Set.Icc (0 : ℝ) 4 := hp.2
  have hF : 19 * σ / 20 ≤ F p := by
    have h := hmax hbase
    dsimp [F] at h ⊢
    linarith
  have hrpos : 0 < p.1 := by
    by_contra! h
    have hz : p.1 = 0 := le_antisymm h hr.1
    have hgzero := hg₀ p.2 hu
    have hPu : σ / 20 * p.2 ≤ σ / 20 * 4 := mul_le_mul_of_nonneg_left hu.2 hc
    dsimp [F] at hF
    rw [hz] at hF
    have hpz : p = (0, p.2) := by ext <;> simp [hz]
    rw [hpz] at hF
    dsimp at hF
    nlinarith
  have hult : p.2 < 4 := by
    by_contra! h
    have hz : p.2 = 4 := le_antisymm hu.2 h
    have hgtop := hg₄ p.1 hr
    have hPr : 0 ≤ σ / 20 * p.1 := mul_nonneg hc hr.1
    dsimp [F] at hF
    have hpz : p = (p.1, 4) := by ext <;> simp [hz]
    rw [hpz] at hF
    dsimp at hF
    nlinarith [hr.2]
  have hglarge : 3 * σ / 4 ≤ g p := by
    have hPr : 0 ≤ σ / 20 * p.1 := mul_nonneg hc hr.1
    have hPu : σ / 20 * p.2 ≤ σ / 20 * 4 := mul_le_mul_of_nonneg_left hu.2 hc
    dsimp [F] at hF
    nlinarith
  refine ⟨p.1, p.2, ⟨hrpos, hr.2⟩, ⟨hu.1, hult⟩, hglarge, ?_, ?_⟩
  · intro r hr'
    have h := hmax (show (r, p.2) ∈ B from ⟨hr', hu⟩)
    dsimp [F] at h
    nlinarith
  · intro u hu'
    have h := hmax (show (p.1, u) ∈ B from ⟨hr, hu'⟩)
    dsimp [F] at h
    nlinarith

/-- Density-profile form of endpoint selection: the terminal profile has slope at
most `1 - σ / 20`, and angular refinement has positive slope `σ / 20`. -/
theorem exists_capped_density_profile (f : ℝ × ℝ → ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ ≤ 1)
    (hf : ContinuousOn f ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 4)))
    (hf₀ : ∀ u ∈ Set.Icc (0 : ℝ) 4, 0 ≤ f (0, u))
    (hf₁ : f (1, 0) ≤ 1 - σ)
    (hf₄ : ∀ r ∈ Set.Icc (0 : ℝ) 1, 6 ≤ f (r, 4)) :
    0 < 1 - σ / 20 ∧ 1 - σ / 20 < 1 ∧
    ∃ r₀ u₀ : ℝ, r₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ u₀ ∈ Set.Ico (0 : ℝ) 4 ∧
      f (r₀, u₀) ≤ r₀ - 3 * σ / 4 ∧
      (∀ r ∈ Set.Icc (0 : ℝ) r₀,
        f (r₀, u₀) - f (r, u₀) ≤ (1 - σ / 20) * (r₀ - r)) ∧
      (∀ u ∈ Set.Icc u₀ 4,
        σ / 20 * (u - u₀) ≤ f (r₀, u) - f (r₀, u₀)) := by
  let g : ℝ × ℝ → ℝ := fun p => p.1 - f p
  have hg : ContinuousOn g ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 4)) :=
    continuous_fst.continuousOn.sub hf
  have hg₀ : ∀ u ∈ Set.Icc (0 : ℝ) 4, g (0, u) ≤ 0 := by
    intro u hu
    dsimp [g]
    linarith [hf₀ u hu]
  have hg₁ : σ ≤ g (1, 0) := by
    dsimp [g]
    linarith
  have hg₄ : ∀ r ∈ Set.Icc (0 : ℝ) 1, g (r, 4) ≤ r - 6 := by
    intro r hr
    dsimp [g]
    linarith [hf₄ r hr]
  obtain ⟨r₀, u₀, hr₀, hu₀, hlarge, hrcap, hucap⟩ :=
    exists_capped_endpoint g hσ hg hg₀ hg₁ hg₄
  refine ⟨by linarith, by linarith, r₀, u₀, hr₀, hu₀, ?_, ?_, ?_⟩
  · dsimp [g] at hlarge
    linarith
  · intro r hr
    have h := hrcap r ⟨hr.1, hr.2.trans hr₀.2⟩
    dsimp [g] at h
    nlinarith
  · intro u hu
    have h := hucap u ⟨hu₀.1.trans hu.1, hu.2⟩
    dsimp [g] at h
    linarith

end Submission.Lib.K4CoreTools

namespace Submission.Lib.K4CoreTools.Framework

abbrev Coefficients := ℕ × (Fin 6 → ℝ)
abbrev ObservationSpace := EuclideanSpace ℝ (Fin 3) × ℤ
abbrev AngularObservationSpace := ObservationSpace × (Fin 2 → ℤ)

def trajectoryPoint (l : Coefficients) (t : ℝ) : Fin 4 → ℝ :=
  ![t, l.2 0 + t * l.2 3, l.2 1 + t * l.2 4, l.2 2 + t * l.2 5]

def planarLine (l : Coefficients) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![trajectoryPoint l t 1, trajectoryPoint l t 2]

def planarVelocity (l : Coefficients) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![l.2 3, l.2 4]

def baseObservation (p : Coefficients × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.2, trajectoryPoint p.1 p.2 1, trajectoryPoint p.1 p.2 2]

noncomputable def pureObservation (B a : ℝ) (p : Coefficients × ℝ) : ObservationSpace :=
  (baseObservation p, ⌊B * trajectoryPoint p.1 p.2 3 / a⌋)

noncomputable def angularObservation (B a b : ℝ) (p : Coefficients × ℝ) :
    AngularObservationSpace :=
  (pureObservation B a p, fun j => ⌊planarVelocity p.1 j / b⌋)

theorem continuous_trajectoryPoint :
    Continuous (fun p : Coefficients × ℝ => trajectoryPoint p.1 p.2) := by
  unfold trajectoryPoint
  fun_prop

theorem continuous_planarLine :
    Continuous (fun p : Coefficients × ℝ => planarLine p.1 p.2) := by
  unfold planarLine trajectoryPoint
  fun_prop

theorem continuous_planarVelocity : Continuous planarVelocity := by
  unfold planarVelocity
  fun_prop

theorem continuous_baseObservation : Continuous baseObservation := by
  unfold baseObservation trajectoryPoint
  fun_prop

theorem continuous_signal (P : MvPolynomial (Fin 4) ℝ) :
    Continuous (fun p : Coefficients × ℝ => MvPolynomial.eval (trajectoryPoint p.1 p.2) P) :=
  (MvPolynomial.continuous_eval P).comp continuous_trajectoryPoint

theorem measurable_pureObservation (B a : ℝ) : Measurable (pureObservation B a) := by
  unfold pureObservation baseObservation trajectoryPoint
  fun_prop

theorem measurable_angularObservation (B a b : ℝ) :
    Measurable (angularObservation B a b) := by
  unfold angularObservation pureObservation baseObservation trajectoryPoint planarVelocity
  fun_prop

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory

/-- A measure with an absolutely continuous first marginal remains absolutely
continuous after adjoining a countable label, against counting measure. -/
theorem absolutelyContinuous_prod_count_of_fst {X B : Type*}
    [MeasurableSpace X] [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    (ξ : Measure (X × B)) (ν : Measure X) (h : ξ.map Prod.fst ≪ ν) :
    ξ ≪ ν.prod Measure.count := by
  classical
  apply Measure.AbsolutelyContinuous.mk
  intro S hS hnull
  let A : Set X := {x | ∃ b : B, (x, b) ∈ S}
  have hA : MeasurableSet A := by
    have heq : A = ⋃ b : B, (fun x : X => (x, b)) ⁻¹' S := by
      ext x
      simp [A]
    rw [heq]
    exact MeasurableSet.iUnion fun b => hS.preimage (measurable_id.prodMk measurable_const)
  have hsections := (Measure.measure_prod_null hS).mp hnull
  have hnot : ∀ᵐ x ∂ν, x ∉ A := by
    filter_upwards [hsections] with x hx
    rintro ⟨b, hb⟩
    have hempty := Measure.count_eq_zero_iff.mp hx
    have : b ∈ Prod.mk x ⁻¹' S := hb
    simp only [hempty, Set.mem_empty_iff_false] at this
  have hA₀ : ν A = 0 := by
    simpa [ae_iff] using hnot
  have hmap : ξ (Prod.fst ⁻¹' A) = 0 := by
    simpa only [Measure.map_apply measurable_fst hA] using h hA₀
  apply measure_mono_null (t := Prod.fst ⁻¹' A) ?_ hmap
  rintro ⟨x, b⟩ hx
  exact ⟨b, hx⟩

/-- A finite observation law admits a measurable density against base volume times
counting measure whenever its continuous base marginal is absolutely continuous. -/
theorem exists_counted_observation_density {A X B : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace B]
    [Countable B] [MeasurableSingletonClass B]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (f : A → X × B) (hf : Measurable f)
    (hbase : μ.map (fun a => (f a).1) ≪ ν) :
    ∃ ρ : X × B → ENNReal, Measurable ρ ∧ μ.map f = (ν.prod Measure.count).withDensity ρ := by
  have hfst : (μ.map f).map Prod.fst ≪ ν := by
    simpa only [Measure.map_map measurable_fst hf, Function.comp_def] using hbase
  have hfull := absolutelyContinuous_prod_count_of_fst (μ.map f) ν hfst
  exact ⟨(μ.map f).rnDeriv (ν.prod Measure.count), Measure.measurable_rnDeriv _ _,
    (Measure.withDensity_rnDeriv_eq _ _ hfull).symm⟩

/-- A finite absolutely continuous law supported on a measurable set admits a
measurable density that vanishes pointwise outside that set. -/
theorem exists_density_with_support {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [SigmaFinite ν] (hac : μ ≪ ν)
    (R : Set X) (hR : MeasurableSet R) (hsupport : ∀ᵐ x ∂μ, x ∈ R) :
    ∃ ρ : X → ENNReal, Measurable ρ ∧ μ = ν.withDensity ρ ∧ ∀ x ∉ R, ρ x = 0 := by
  classical
  let ρ := μ.rnDeriv ν
  have hρ : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hRN : ν.withDensity ρ = μ := Measure.withDensity_rnDeriv_eq _ _ hac
  refine ⟨R.indicator ρ, hρ.indicator hR, ?_, ?_⟩
  · calc
      μ = μ.restrict R := (Measure.restrict_eq_self_of_ae_mem hsupport).symm
      _ = (ν.withDensity ρ).restrict R := by rw [hRN]
      _ = ν.withDensity (R.indicator ρ) := by
        rw [restrict_withDensity hR, withDensity_indicator hR]
  · intro x hx
    exact Set.indicator_of_notMem hx ρ

/-- Countably labeled observations have a density with any measurable geometric
support relation respected pointwise by its chosen representative. -/
theorem exists_counted_observation_density_with_support {A X B : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace B]
    [Countable B] [MeasurableSingletonClass B]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (f : A → X × B) (hf : Measurable f)
    (hbase : μ.map (fun a => (f a).1) ≪ ν)
    (R : Set (X × B)) (hR : MeasurableSet R) (hsupport : ∀ᵐ a ∂μ, f a ∈ R) :
    ∃ ρ : X × B → ENNReal, Measurable ρ ∧
      μ.map f = (ν.prod Measure.count).withDensity ρ ∧ ∀ x ∉ R, ρ x = 0 := by
  have hfst : (μ.map f).map Prod.fst ≪ ν := by
    simpa only [Measure.map_map measurable_fst hf, Function.comp_def] using hbase
  have hfull := absolutelyContinuous_prod_count_of_fst (μ.map f) ν hfst
  apply exists_density_with_support (μ.map f) (ν.prod Measure.count) hfull R hR
  exact (ae_map_iff hf.aemeasurable hR).mpr hsupport

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory MeasureTheory.Measure

/-- A parameter-dependent family of quasi measure preserving maps remains quasi
measure preserving when the parameter is retained in the output. -/
theorem quasiMeasurePreserving_skew_product {A C D : Type*}
    [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure C) (ξ : Measure D) [SFinite ν] [SFinite ξ]
    (g : A × C → D) (hg : Measurable g)
    (hsections : ∀ᵐ a ∂μ, QuasiMeasurePreserving (fun c => g (a, c)) ν ξ) :
    QuasiMeasurePreserving (fun p : A × C => (p.1, g p)) (μ.prod ν) (μ.prod ξ) := by
  have hm : Measurable (fun p : A × C => (p.1, g p)) := measurable_fst.prodMk hg
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun S hS hnull => ?_⟩
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  have hzero : ∀ᵐ a ∂μ,
      ν (Prod.mk a ⁻¹' ((fun p : A × C => (p.1, g p)) ⁻¹' S)) = 0 := by
    filter_upwards [hsections, (Measure.measure_prod_null hS).mp hnull] with a ha hzero
    exact ha.preimage_null hzero
  rw [lintegral_congr_ae hzero, lintegral_zero]

/-- Surjective linear maps between finite dimensional real spaces preserve null
sets in the preimage direction, for arbitrary additive Haar measures. -/
theorem quasiMeasurePreserving_surjective_linear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) : QuasiMeasurePreserving L μ ν := by
  refine ⟨L.continuous_of_finiteDimensional.measurable.aemeasurable, ?_⟩
  obtain ⟨c, _, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar μ ν hL
  rw [hc]
  exact Measure.smul_absolutelyContinuous

/-- The planar part of line evaluation at a fixed time. -/
noncomputable def planarEvaluation (t : ℝ) : (Fin 6 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi fun i => if i = 0 then
    LinearMap.proj 0 + t • LinearMap.proj 3 else LinearMap.proj 1 + t • LinearMap.proj 4

theorem planarEvaluation_surjective (t : ℝ) : Function.Surjective (planarEvaluation t) := by
  intro y
  refine ⟨![y 0, y 1, 0, 0, 0, 0], ?_⟩
  ext i
  fin_cases i <;> simp [planarEvaluation]

/-- The native continuous observation map, before the unobserved label is added,
is quasi measure preserving for coefficient-time Lebesgue measure. -/
theorem quasiMeasurePreserving_coefficient_baseObservation :
    QuasiMeasurePreserving
      (fun p : (Fin 6 → ℝ) × ℝ => baseObservation ((0, p.1), p.2))
      (volume.prod volume) volume := by
  let g : ℝ × (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun p => planarEvaluation p.1 p.2
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    dsimp [g, planarEvaluation]
    split_ifs
    · change Measurable (fun p : ℝ × (Fin 6 → ℝ) => p.2 0 + p.1 * p.2 3)
      fun_prop
    · change Measurable (fun p : ℝ × (Fin 6 → ℝ) => p.2 1 + p.1 * p.2 4)
      fun_prop
  have hs : QuasiMeasurePreserving (fun p : ℝ × (Fin 6 → ℝ) => (p.1, g p))
      (volume.prod volume) (volume.prod volume) := by
    apply quasiMeasurePreserving_skew_product volume volume volume g hg
    exact Filter.Eventually.of_forall fun t =>
      quasiMeasurePreserving_surjective_linear volume volume (planarEvaluation t)
        (planarEvaluation_surjective t)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving
      (fun p : ℝ × (Fin 2 → ℝ) => WithLp.toLp 2 ![p.1, p.2 0, p.2 1]) volume volume := by
    convert (PiLp.volume_preserving_toLp (Fin 3)).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm e) using 1
    ext p i
    fin_cases i <;> rfl
  convert he.quasiMeasurePreserving.comp
    (hs.comp (measurePreserving_swap (μ := (volume : Measure (Fin 6 → ℝ)))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving) using 1
  ext p i
  fin_cases i <;> simp [Function.comp_def, baseObservation, trajectoryPoint, g, planarEvaluation]

/-- The unobserved natural index does not affect absolute continuity of the
continuous observation coordinates. -/
theorem quasiMeasurePreserving_baseObservation :
    QuasiMeasurePreserving baseObservation
      ((Measure.count.prod (volume : Measure (Fin 6 → ℝ))).prod volume) volume := by
  have hforget : QuasiMeasurePreserving
      (fun p : Coefficients × ℝ => (p.1.2, p.2))
      ((Measure.count.prod (volume : Measure (Fin 6 → ℝ))).prod volume)
      (volume.prod volume) :=
    (quasiMeasurePreserving_snd (μ := (Measure.count : Measure ℕ))
      (ν := (volume : Measure (Fin 6 → ℝ)).prod (volume : Measure ℝ))).comp
        (measurePreserving_prodAssoc Measure.count volume volume).quasiMeasurePreserving
  convert quasiMeasurePreserving_coefficient_baseObservation.comp hforget using 1
  rfl

/-- Selected incidence laws retain an absolutely continuous continuous observation
marginal whenever the coefficient prior is absolutely continuous. -/
theorem absolutelyContinuous_selected_baseObservation (ν : Measure Coefficients)
    (hν : ν ≪ Measure.count.prod (volume : Measure (Fin 6 → ℝ)))
    (E : Set (Coefficients × ℝ)) :
    ((ν.prod volume).restrict E).map baseObservation ≪ volume := by
  have hinc : (ν.prod volume).restrict E ≪
      (Measure.count.prod (volume : Measure (Fin 6 → ℝ))).prod volume :=
    restrict_le_self.absolutelyContinuous.trans (hν.prod Measure.AbsolutelyContinuous.rfl)
  exact (hinc.map continuous_baseObservation.measurable).trans
    quasiMeasurePreserving_baseObservation.absolutelyContinuous

/-- A finite incidence law whose continuous marginal has a density also has the
pure and angular observation densities required by the terminal-chart interface. -/
theorem exists_native_observation_densities
    (μ : Measure (Coefficients × ℝ)) [IsFiniteMeasure μ]
    (hbase : μ.map baseObservation ≪ volume) (B a b : ℝ) :
    ∃ (ρ : ObservationSpace → ENNReal) (ρa : AngularObservationSpace → ENNReal),
      Measurable ρ ∧ Measurable ρa ∧
      μ.map (pureObservation B a) = (volume.prod Measure.count).withDensity ρ ∧
      μ.map (angularObservation B a b) =
        ((volume.prod Measure.count).prod Measure.count).withDensity ρa := by
  obtain ⟨ρ, hρ, hmap⟩ := exists_counted_observation_density μ volume
    (pureObservation B a) (measurable_pureObservation B a) hbase
  have hpure : μ.map (pureObservation B a) ≪ volume.prod Measure.count := by
    rw [hmap]
    exact withDensity_absolutelyContinuous _ _
  obtain ⟨ρa, hρa, hmapa⟩ := exists_counted_observation_density μ (volume.prod Measure.count)
    (angularObservation B a b) (measurable_angularObservation B a b) hpure
  exact ⟨ρ, ρa, hρ, hρa, hmap, hmapa⟩

/-- A coefficient-volume component at a single unobserved label is absolutely
continuous against label counting measure times coefficient volume. -/
theorem absolutelyContinuous_labeled_coefficient_component (i : ℕ) (A : Set (Fin 6 → ℝ)) :
    (volume.restrict A).map (fun x => (i, x)) ≪
      Measure.count.prod (volume : Measure (Fin 6 → ℝ)) := by
  have hi : Measure.dirac i ≪ Measure.count := by
    intro S hS
    have hSempty := Measure.count_eq_zero_iff.mp hS
    simp [hSempty]
  rw [← Measure.dirac_prod]
  exact hi.prod restrict_le_self.absolutelyContinuous

/-- Every finite weighted sum of labeled coefficient-volume components has an
absolutely continuous prior. No regularity assumptions on the component sets are needed. -/
theorem absolutelyContinuous_native_prior {n : ℕ}
    (i : Fin n → ℕ) (A : Fin n → Set (Fin 6 → ℝ)) (c : Fin n → ENNReal) :
    (∑ j : Fin n, c j • (volume.restrict (A j)).map (fun x => (i j, x))) ≪
      Measure.count.prod (volume : Measure (Fin 6 → ℝ)) := by
  have hsum : ∀ S : Finset (Fin n),
      (∑ j ∈ S, c j • (volume.restrict (A j)).map (fun x => (i j, x))) ≪
        Measure.count.prod (volume : Measure (Fin 6 → ℝ)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.sum_insert hj]
      exact ((absolutelyContinuous_labeled_coefficient_component (i j) (A j)).smul_left
        (c j)).add_left ih
  simpa using hsum Finset.univ

/-- Restricting time to the native unit interval makes the incidence law finite. -/
theorem isFiniteMeasure_selected_prior (ν : Measure Coefficients) [IsFiniteMeasure ν]
    (E : Set (Coefficients × ℝ)) (hE : E ⊆ Set.univ ×ˢ Icc (0 : ℝ) 1) :
    IsFiniteMeasure ((ν.prod volume).restrict E) := by
  constructor
  rw [Measure.restrict_apply_univ]
  apply lt_of_le_of_lt (measure_mono hE)
  simp [Measure.prod_prod]

/-- The exact observation densities exist for every native finite prior and
selection supported in the unit time interval. -/
theorem exists_selected_native_observation_densities
    (ν : Measure Coefficients) [IsFiniteMeasure ν]
    (hν : ν ≪ Measure.count.prod (volume : Measure (Fin 6 → ℝ)))
    (E : Set (Coefficients × ℝ)) (hE : E ⊆ Set.univ ×ˢ Icc (0 : ℝ) 1) (B a b : ℝ) :
    ∃ (ρ : ObservationSpace → ENNReal) (ρa : AngularObservationSpace → ENNReal),
      Measurable ρ ∧ Measurable ρa ∧
      ((ν.prod volume).restrict E).map (pureObservation B a) =
        (volume.prod Measure.count).withDensity ρ ∧
      ((ν.prod volume).restrict E).map (angularObservation B a b) =
        ((volume.prod Measure.count).prod Measure.count).withDensity ρa := by
  let _ := isFiniteMeasure_selected_prior ν E hE
  exact exists_native_observation_densities _
    (absolutelyContinuous_selected_baseObservation ν hν E) B a b

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set
open scoped ENNReal

/-- An observation density transports by composing with the inverse coordinate
map. This formula is valid before any conditioning or renormalization. -/
theorem map_withDensity_measurableEquiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (e : X ≃ᵐ Y) (μ : Measure X)
    (ρ : X → ENNReal) (hρ : Measurable ρ) :
    (μ.withDensity ρ).map e = (μ.map e).withDensity (fun y => ρ (e.symm y)) := by
  ext S hS
  rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS]
  simpa only [e.symm_apply_apply] using
    (setLIntegral_map (μ := μ) (f := fun y => ρ (e.symm y)) (g := e) hS
      (hρ.comp e.symm.measurable) e.measurable).symm

/-- Exact density transport with a constant base Jacobian and an independent
normalization of the selected incidence law. -/
theorem normalized_density_transport {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y) (J budget : ENNReal)
    (hbase : μ.map e = J • ν) (ρ : X → ENNReal) (hρ : Measurable ρ) :
    (budget⁻¹ • μ.withDensity ρ).map e =
      ν.withDensity (fun y => (J / budget) * ρ (e.symm y)) := by
  rw [Measure.map_smul _ e.measurable.aemeasurable, map_withDensity_measurableEquiv e μ ρ hρ,
    hbase, withDensity_smul_measure, smul_smul]
  have hm : Measurable (fun y => ρ (e.symm y)) := hρ.comp e.symm.measurable
  rw [← withDensity_smul _ hm]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- A time-block base Jacobian `q*J` divided by the unchanged product-prior
budget `q*prior` leaves exactly `J/prior`. -/
theorem block_density_normalization (q J prior : ENNReal) (hq : q ≠ 0) (hqtop : q ≠ ∞) :
    (q * J) / (q * prior) = J / prior := by
  rw [ENNReal.mul_div_mul_left _ _ hq hqtop]

/-- Exact normalization for a retained time block. Its density factor contains
only the spatial Jacobian and the unchanged assigned prior mass. -/
theorem normalized_block_density_transport {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y) (q J prior : ENNReal)
    (hq : q ≠ 0) (hqtop : q ≠ ∞) (hbase : μ.map e = (q * J) • ν)
    (ρ : X → ENNReal) (hρ : Measurable ρ) :
    ((q * prior)⁻¹ • μ.withDensity ρ).map e =
      ν.withDensity (fun y => (J / prior) * ρ (e.symm y)) := by
  simpa only [block_density_normalization q J prior hq hqtop] using
    normalized_density_transport e μ ν (q * J) (q * prior) hbase ρ hρ

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The affine map from normalized to original continuous observation coordinates. -/
noncomputable def affineObservationEquiv (L : E ≃ₗ[ℝ] E) (b : E) : E ≃ᵐ E :=
  L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addRight b)

theorem affineObservationEquiv_apply (L : E ≃ₗ[ℝ] E) (b x : E) :
    affineObservationEquiv L b x = L x + b := rfl

theorem affineObservationEquiv_symm_apply (L : E ≃ₗ[ℝ] E) (b x : E) :
    (affineObservationEquiv L b).symm x = L.symm (x - b) := by
  simp [affineObservationEquiv, sub_eq_add_neg]

/-- The inverse coordinate map carries original base Haar measure to the
normalized base measure multiplied by the forward affine Jacobian. -/
theorem map_affineObservationEquiv_symm (μ : Measure E) [μ.IsAddHaarMeasure]
    (L : E ≃ₗ[ℝ] E) (b : E) :
    μ.map (affineObservationEquiv L b).symm =
      ENNReal.ofReal |LinearMap.det (L : E →ₗ[ℝ] E)| • μ := by
  have hsub : Measurable (fun x : E => x - b) := measurable_id.sub_const b
  have hL : Measurable (L.symm : E → E) := L.symm.toContinuousLinearEquiv.continuous.measurable
  have hcomp : (fun x : E => L.symm (x - b)) = L.symm ∘ (fun x => x - b) := rfl
  rw [show ((affineObservationEquiv L b).symm : E → E) =
    (fun x : E => L.symm (x - b)) from funext (affineObservationEquiv_symm_apply L b)]
  rw [hcomp, ← Measure.map_map hL hsub, (measurePreserving_sub_right μ b).map_eq]
  change μ.map ((L.symm : E →ₗ[ℝ] E) : E → E) = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar μ L.symm.isUnit_det'.ne_zero,
    LinearEquiv.det_coe_symm, inv_inv]

end Affine

/-- Matrix of the forward time and planar-space change of coordinates. -/
def chartBaseMatrix (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q, 0, 0;
    q * u 0, Q 0 0, Q 0 1;
    q * u 1, Q 1 0, Q 1 1]

theorem det_chartBaseMatrix (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (chartBaseMatrix q u Q).det = q * Q.det := by
  simp [chartBaseMatrix, Matrix.det_fin_three, Matrix.det_fin_two]
  ring

/-- The linear part of the chart's forward base-coordinate transformation. -/
noncomputable def chartBaseLinearEquiv (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (chartBaseMatrix q u Q) (isUnit_iff_ne_zero.mpr (by
      rw [det_chartBaseMatrix]
      exact mul_ne_zero hq hQ))

theorem det_chartBaseLinearEquiv (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    LinearMap.det (chartBaseLinearEquiv q u Q hq hQ).toLinearMap = q * Q.det := by
  change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (chartBaseMatrix q u Q)) = _
  rw [LinearMap.det_toLin, det_chartBaseMatrix]

theorem chartBaseLinearEquiv_apply (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    chartBaseLinearEquiv q u Q hq hQ x = Matrix.toEuclideanLin (chartBaseMatrix q u Q) x := rfl

/-- The chart maps normalized time and position to
`t=t0+q*tau`, `y=c+t*u+Q*z`. -/
noncomputable def chartBaseEquiv (t0 q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  affineObservationEquiv (chartBaseLinearEquiv q u Q hq hQ)
    (WithLp.toLp 2 ![t0, c 0 + t0 * u 0, c 1 + t0 * u 1])

theorem chartBaseEquiv_apply (t0 q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    chartBaseEquiv t0 q c u Q hq hQ x = WithLp.toLp 2
      ![t0 + q * x 0,
        c 0 + (t0 + q * x 0) * u 0 + Q 0 0 * x 1 + Q 0 1 * x 2,
        c 1 + (t0 + q * x 0) * u 1 + Q 1 0 * x 1 + Q 1 1 * x 2] := by
  rw [chartBaseEquiv, affineObservationEquiv_apply, chartBaseLinearEquiv_apply]
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, chartBaseMatrix,
      dotProduct, Fin.sum_univ_succ] <;> ring

/-- The chart normalization has exactly the forward base Jacobian `q*abs(det Q)`. -/
theorem map_chartBaseEquiv_symm (t0 q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : 0 < q) (hQ : Q.det ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).map
      (chartBaseEquiv t0 q c u Q hq.ne' hQ).symm =
      ENNReal.ofReal (q * |Q.det|) • volume := by
  rw [chartBaseEquiv, map_affineObservationEquiv_symm, det_chartBaseLinearEquiv,
    abs_mul, abs_of_pos hq]

/-- Retaining a discrete observation label leaves a constant base Jacobian unchanged. -/
theorem map_prod_count_equiv {X Y B : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]
    [Countable B] [MeasurableSingletonClass B]
    (e : X ≃ᵐ Y) (μ : Measure X) (ν : Measure Y) [SFinite μ]
    (J : ENNReal) (hbase : μ.map e = J • ν) :
    (μ.prod (Measure.count : Measure B)).map (e.prodCongr (MeasurableEquiv.refl B)) =
      J • ν.prod Measure.count := by
  change (μ.prod (Measure.count : Measure B)).map (Prod.map e id) = _
  rw [← Measure.map_prod_map μ Measure.count e.measurable measurable_id,
    Measure.map_id, hbase, Measure.prod_smul_left]

/-- For transported hidden bins the exact within-world chart density is
`abs(det Q)/prior` times the assigned original density. -/
theorem normalized_chart_observation_density {B : Type*} [MeasurableSpace B]
    [Countable B] [MeasurableSingletonClass B]
    (t0 q : ℝ) (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (prior : ENNReal)
    (ρ : EuclideanSpace ℝ (Fin 3) × B → ENNReal) (hρ : Measurable ρ) :
    ((ENNReal.ofReal q * prior)⁻¹ •
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod Measure.count).withDensity ρ).map
      ((chartBaseEquiv t0 q c u Q hq.ne' hQ).symm.prodCongr (MeasurableEquiv.refl B)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod Measure.count).withDensity
        (fun y => (ENNReal.ofReal |Q.det| / prior) *
          ρ ((chartBaseEquiv t0 q c u Q hq.ne' hQ).prodCongr (MeasurableEquiv.refl B) y)) := by
  have hbase := map_prod_count_equiv
    (B := B) (chartBaseEquiv t0 q c u Q hq.ne' hQ).symm volume volume
    (ENNReal.ofReal (q * |Q.det|)) (map_chartBaseEquiv_symm t0 q c u Q hq hQ)
  rw [ENNReal.ofReal_mul hq.le] at hbase
  convert normalized_block_density_transport
      ((chartBaseEquiv t0 q c u Q hq.ne' hQ).symm.prodCongr (MeasurableEquiv.refl B))
      (volume.prod Measure.count) (volume.prod Measure.count)
      (ENNReal.ofReal q) (ENNReal.ofReal |Q.det|) prior
      (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top hbase ρ hρ using 1
  congr 1

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set
open scoped ENNReal

/-- At most `D` possible refined labels give the usual `epsilon*D` charge for
states whose refined density is below `epsilon` times the base density. -/
theorem tsum_low_density_le_of_finite_support {B : Type*} (ε f : ENNReal)
    (g : B → ENNReal) (S : Finset B) (D : ℕ)
    (hD : S.card ≤ D) (hsupport : ∀ b ∉ S, g b = 0) :
    (∑' b, if g b < ε * f then g b else 0) ≤ ε * (D : ENNReal) * f := by
  classical
  rw [tsum_eq_sum (s := S) (fun b hb => by simp [hsupport b hb])]
  calc
    ∑ b ∈ S, (if g b < ε * f then g b else 0) ≤ ∑ _b ∈ S, ε * f := by
      apply Finset.sum_le_sum
      intro b _
      split_ifs with h
      · exact h.le
      · exact zero_le
    _ = (S.card : ENNReal) * (ε * f) := by simp
    _ ≤ (D : ENNReal) * (ε * f) := by
      exact mul_le_mul' (show (S.card : ENNReal) ≤ (D : ENNReal) by exact_mod_cast hD) le_rfl
    _ = ε * (D : ENNReal) * f := by ring

/-- Refinement by a countable label costs only the pointwise ambiguity bound,
not the size of the complete label set. This applies to the crop-label refinement. -/
theorem bounded_refinement_low_density_mass {X B : Type*}
    [MeasurableSpace X] [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    (μ : Measure X) (ε : ENNReal) (D : ℕ) (f : X → ENNReal) (g : X × B → ENNReal)
    (hf : Measurable f) (hg : Measurable g)
    (hlabels : ∀ᵐ x ∂μ, ∃ S : Finset B, S.card ≤ D ∧ ∀ b ∉ S, g (x, b) = 0) :
    (μ.prod Measure.count).withDensity g {p | g p < ε * f p.1} ≤
      ε * (D : ENNReal) * ∫⁻ x, f x ∂μ := by
  classical
  let A : Set (X × B) := {p | g p < ε * f p.1}
  have hA : MeasurableSet A :=
    measurableSet_lt hg (measurable_const.mul (hf.comp measurable_fst))
  rw [withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod _ (hg.indicator hA).aemeasurable]
  simp_rw [lintegral_count]
  calc
    (∫⁻ x, ∑' b, A.indicator g (x, b) ∂μ) ≤
        ∫⁻ x, ε * (D : ENNReal) * f x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hlabels] with x hx
      obtain ⟨S, hD, hs⟩ := hx
      simpa [A, Set.indicator_apply] using
        tsum_low_density_le_of_finite_support ε (f x) (fun b => g (x, b)) S D hD hs
    _ = _ := lintegral_const_mul _ hf

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory

/-- Taking the continuous marginal sums a joint density over counting labels. -/
theorem map_fst_withDensity_prod_count {X B : Type*}
    [MeasurableSpace X] [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    (ν : Measure X) (g : X × B → ENNReal) (hg : Measurable g) :
    ((ν.prod Measure.count).withDensity g).map Prod.fst =
      ν.withDensity (fun x => ∑' b, g (x, b)) := by
  ext S hS
  rw [Measure.map_apply measurable_fst hS,
    withDensity_apply _ (measurable_fst hS),
    ← lintegral_indicator (measurable_fst hS),
    lintegral_prod _ (hg.indicator (measurable_fst hS)).aemeasurable,
    withDensity_apply _ hS, ← lintegral_indicator hS]
  apply lintegral_congr
  intro x
  rw [lintegral_count]
  by_cases hx : x ∈ S <;> simp [hx]

/-- Equality of the coarse and refined marginal laws identifies the coarse
density with the sum of the refined densities. -/
theorem refinement_density_sum {X B : Type*}
    [MeasurableSpace X] [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    (ν : Measure X) [SigmaFinite ν] (f : X → ENNReal) (g : X × B → ENNReal)
    (hf : Measurable f) (hg : Measurable g)
    (hmargin : ((ν.prod Measure.count).withDensity g).map Prod.fst = ν.withDensity f) :
    ∀ᵐ x ∂ν, (∑' b, g (x, b)) = f x := by
  have hs : Measurable (fun x => ∑' b, g (x, b)) :=
    Measurable.tsum fun b => hg.comp (measurable_id.prodMk measurable_const)
  apply (withDensity_eq_iff_of_sigmaFinite hs.aemeasurable hf.aemeasurable).mp
  exact (map_fst_withDensity_prod_count ν g hg).symm.trans hmargin

/-- Every possible refined label has density at most the coarse density,
outside one common null set of base observations. -/
theorem refinement_density_le {X B : Type*}
    [MeasurableSpace X] [MeasurableSpace B] [Countable B] [MeasurableSingletonClass B]
    (ν : Measure X) [SigmaFinite ν] (f : X → ENNReal) (g : X × B → ENNReal)
    (hf : Measurable f) (hg : Measurable g)
    (hmargin : ((ν.prod Measure.count).withDensity g).map Prod.fst = ν.withDensity f) :
    ∀ᵐ x ∂ν, ∀ b, g (x, b) ≤ f x := by
  filter_upwards [refinement_density_sum ν f g hf hg hmargin] with x hx
  intro b
  exact (ENNReal.le_tsum b).trans_eq hx

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory

/-- Concatenate the first and second coordinate blocks in their natural order. -/
noncomputable def concatenateCoefficients (m n : ℕ) :
    ((Fin m → ℝ) × (Fin n → ℝ)) ≃ᵐ (Fin (m + n) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv)

theorem concatenateCoefficients_castAdd {m n : ℕ}
    (p : (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin m) :
    concatenateCoefficients m n p (Fin.castAdd n j) = p.1 j := by
  change (Equiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv)
    ((Equiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm p)
    (finSumFinEquiv (Sum.inl j)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem concatenateCoefficients_natAdd {m n : ℕ}
    (p : (Fin m → ℝ) × (Fin n → ℝ)) (j : Fin n) :
    concatenateCoefficients m n p (Fin.natAdd m j) = p.2 j := by
  change (Equiv.piCongrLeft (fun _ : Fin (m + n) => ℝ) finSumFinEquiv)
    ((Equiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm p)
    (finSumFinEquiv (Sum.inr j)) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem measurePreserving_concatenateCoefficients (m n : ℕ) :
    MeasurePreserving (concatenateCoefficients m n) (volume.prod volume) volume := by
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) => ℝ)
    finSumFinEquiv).comp
      (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ℝ))

theorem concatenateCoefficients_symm_fst {m n : ℕ} (x : Fin (m + n) → ℝ) (j : Fin m) :
    ((concatenateCoefficients m n).symm x).1 j = x (Fin.castAdd n j) := by
  simpa using (concatenateCoefficients_castAdd ((concatenateCoefficients m n).symm x) j).symm

theorem concatenateCoefficients_symm_snd {m n : ℕ} (x : Fin (m + n) → ℝ) (j : Fin n) :
    ((concatenateCoefficients m n).symm x).2 j = x (Fin.natAdd m j) := by
  simpa using (concatenateCoefficients_natAdd ((concatenateCoefficients m n).symm x) j).symm

/-- Packing two coordinate boxes produces one coordinate box in the native model. -/
theorem preimage_prod_Icc_concatenateCoefficients {m n : ℕ}
    (b0 b1 : Fin m → ℝ) (s0 s1 : Fin n → ℝ) :
    (concatenateCoefficients m n).symm ⁻¹' (Icc b0 b1 ×ˢ Icc s0 s1) =
      Icc (concatenateCoefficients m n (b0, s0)) (concatenateCoefficients m n (b1, s1)) := by
  ext x
  change (((concatenateCoefficients m n).symm x).1 ∈ Icc b0 b1 ∧
    ((concatenateCoefficients m n).symm x).2 ∈ Icc s0 s1) ↔ _
  constructor
  · rintro ⟨⟨hb0, hb1⟩, ⟨hs0, hs1⟩⟩
    constructor
    · intro i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      cases j with
      | inl j => simpa [concatenateCoefficients_castAdd,
          concatenateCoefficients_symm_fst] using hb0 j
      | inr j => simpa [concatenateCoefficients_natAdd,
          concatenateCoefficients_symm_snd] using hs0 j
    · intro i
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
      cases j with
      | inl j => simpa [concatenateCoefficients_castAdd,
          concatenateCoefficients_symm_fst] using hb1 j
      | inr j => simpa [concatenateCoefficients_natAdd,
          concatenateCoefficients_symm_snd] using hs1 j
  · rintro ⟨h0, h1⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro j
      simpa [concatenateCoefficients_castAdd, concatenateCoefficients_symm_fst] using
        h0 (Fin.castAdd n j)
    · intro j
      simpa [concatenateCoefficients_castAdd, concatenateCoefficients_symm_fst] using
        h1 (Fin.castAdd n j)
    · intro j
      simpa [concatenateCoefficients_natAdd, concatenateCoefficients_symm_snd] using
        h0 (Fin.natAdd m j)
    · intro j
      simpa [concatenateCoefficients_natAdd, concatenateCoefficients_symm_snd] using
        h1 (Fin.natAdd m j)

/-- Independent Lebesgue restrictions become a single native coefficient-volume
restriction under coordinate concatenation. -/
theorem map_prod_restrict_concatenateCoefficients {m n : ℕ}
    (A : Set (Fin m → ℝ)) (B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((volume.restrict A).prod (volume.restrict B)).map (concatenateCoefficients m n) =
      volume.restrict ((concatenateCoefficients m n).symm ⁻¹' (A ×ˢ B)) := by
  let e := concatenateCoefficients m n
  have hS : MeasurableSet (e.symm ⁻¹' (A ×ˢ B)) := e.symm.measurable (hA.prod hB)
  have he := measurePreserving_concatenateCoefficients m n
  rw [Measure.prod_restrict]
  have h := Measure.restrict_map (μ := (volume : Measure (Fin m → ℝ)).prod volume) e.measurable hS
  rw [he.map_eq] at h
  have hp : e ⁻¹' (e.symm ⁻¹' (A ×ˢ B)) = A ×ˢ B := by
    ext p
    simp
  rw [hp] at h
  exact h.symm

/-- Packing independent constant-density pieces multiplies their density heights. -/
theorem map_weighted_prod_restrict_concatenateCoefficients {m n : ℕ}
    (A : Set (Fin m → ℝ)) (B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) (c d : ENNReal) :
    ((c • volume.restrict A).prod (d • volume.restrict B)).map
      (concatenateCoefficients m n) =
      (c * d) • volume.restrict ((concatenateCoefficients m n).symm ⁻¹' (A ×ˢ B)) := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ (concatenateCoefficients m n).measurable.aemeasurable,
    map_prod_restrict_concatenateCoefficients A B hA hB]

/-- A packed component at an unobserved natural index has exactly the finite
coefficient-volume representation required by the native model. -/
theorem map_labeled_prod_restrict_concatenateCoefficients {m n : ℕ}
    (i : ℕ) (A : Set (Fin m → ℝ)) (B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ((volume.restrict A).prod (volume.restrict B)).map
      (fun p => (i, concatenateCoefficients m n p)) =
      (volume.restrict ((concatenateCoefficients m n).symm ⁻¹' (A ×ˢ B))).map
        (fun x => (i, x)) := by
  rw [← map_prod_restrict_concatenateCoefficients A B hA hB]
  have hf : Measurable (fun x : Fin (m + n) → ℝ => (i, x)) :=
    measurable_const.prodMk measurable_id
  simpa only [Function.comp_def] using
    (Measure.map_map (μ := (volume.restrict A).prod (volume.restrict B))
      (f := concatenateCoefficients m n) (g := fun x => (i, x)) hf
      (concatenateCoefficients m n).measurable).symm

/-- Finite constant-density mixtures on independent intercept/slope boxes
become finite sums of coefficient-volume restrictions, with the same weights. -/
theorem map_finite_product_prior {m n h : ℕ} (i : ℕ)
    (A : Fin h → Set (Fin m → ℝ)) (B : Fin h → Set (Fin n → ℝ))
    (hA : ∀ j, MeasurableSet (A j)) (hB : ∀ j, MeasurableSet (B j)) (c : Fin h → ENNReal) :
    (∑ j : Fin h, c j • (volume.restrict (A j)).prod (volume.restrict (B j))).map
      (fun p => (i, concatenateCoefficients m n p)) =
      ∑ j : Fin h, c j •
        (volume.restrict ((concatenateCoefficients m n).symm ⁻¹' (A j ×ˢ B j))).map
          (fun x => (i, x)) := by
  have hf : Measurable (fun p : (Fin m → ℝ) × (Fin n → ℝ) =>
      (i, concatenateCoefficients m n p)) :=
    measurable_const.prodMk (concatenateCoefficients m n).measurable
  rw [Measure.map_finset_sum' hf.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ hf.aemeasurable,
    map_labeled_prod_restrict_concatenateCoefficients i (A j) (B j) (hA j) (hB j)]

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory
open scoped ENNReal

def coefficientPlane (x : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 => x j.castSucc)

theorem continuous_coefficientPlane : Continuous coefficientPlane := by
  unfold coefficientPlane
  fun_prop

/-- The volume of a planar observation set cut by a slab in the remaining
coordinate is the planar volume times the slab width. -/
theorem volume_coefficientPlane_slab {A : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : MeasurableSet A) (a b : ℝ) :
    (volume : Measure (Fin 3 → ℝ))
      {x | coefficientPlane x ∈ A ∧ x 2 ∈ Icc a b} = volume A * ENNReal.ofReal (b - a) := by
  let e := concatenateCoefficients 2 1
  have he := measurePreserving_concatenateCoefficients 2 1
  have hp (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
      coefficientPlane (e p) = WithLp.toLp 2 p.1 := by
    ext j
    exact concatenateCoefficients_castAdd p j
  have hw (p : (Fin 2 → ℝ) × (Fin 1 → ℝ)) : (e p) 2 = p.2 0 :=
    concatenateCoefficients_natAdd p (0 : Fin 1)
  have hS : MeasurableSet {x : Fin 3 → ℝ | coefficientPlane x ∈ A ∧ x 2 ∈ Icc a b} :=
    (hA.preimage continuous_coefficientPlane.measurable).inter
      (measurableSet_Icc.preimage (measurable_pi_apply 2))
  have heq : e ⁻¹' {x | coefficientPlane x ∈ A ∧ x 2 ∈ Icc a b} =
      ((fun y : Fin 2 → ℝ => WithLp.toLp 2 y) ⁻¹' A) ×ˢ
        Icc (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) := by
    ext p
    change (coefficientPlane (e p) ∈ A ∧ (e p) 2 ∈ Icc a b) ↔ _
    rw [hp p, hw p]
    simp [Set.mem_Icc, Pi.le_def]
  rw [← he.map_eq, Measure.map_apply he.measurable hS, heq, Measure.prod_prod]
  have hbase : (volume : Measure (Fin 2 → ℝ))
      ((fun y : Fin 2 → ℝ => WithLp.toLp 2 y) ⁻¹' A) = volume A := by
    rw [← Measure.map_apply (PiLp.volume_preserving_toLp (Fin 2)).measurable hA,
      (PiLp.volume_preserving_toLp (Fin 2)).map_eq]
  rw [hbase, Real.volume_Icc_pi]
  simp

/-- A density ceiling in three coordinates and support in a slab give an honest
planar marginal ceiling, with the finite slab width as the only loss. -/
theorem coefficientPlane_density_bound (σ : Measure (Fin 3 → ℝ)) (C : ENNReal)
    (hdom : σ ≤ C • volume) (a b : ℝ)
    (hsupport : σ {x | x 2 ∉ Icc a b} = 0) :
    σ.map coefficientPlane ≤ (C * ENNReal.ofReal (b - a)) • volume := by
  let H : Set (Fin 3 → ℝ) := {x | x 2 ∈ Icc a b}
  have hae : ∀ᵐ x ∂σ, x ∈ H := (ae_iff).mpr hsupport
  have hrestrict := Measure.restrict_eq_self_of_ae_mem hae
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply continuous_coefficientPlane.measurable hA,
    Measure.smul_apply, smul_eq_mul]
  have hinter : σ (coefficientPlane ⁻¹' A) = σ ((coefficientPlane ⁻¹' A) ∩ H) := by
    have h := Measure.restrict_apply (μ := σ) (s := H) (t := coefficientPlane ⁻¹' A)
      (continuous_coefficientPlane.measurable hA)
    rwa [hrestrict] at h
  have hvolume : (volume : Measure (Fin 3 → ℝ)) ((coefficientPlane ⁻¹' A) ∩ H) =
      volume A * ENNReal.ofReal (b - a) := volume_coefficientPlane_slab hA a b
  calc
    _ = σ ((coefficientPlane ⁻¹' A) ∩ H) := hinter
    _ ≤ C * (volume : Measure (Fin 3 → ℝ)) ((coefficientPlane ⁻¹' A) ∩ H) := by
      simpa only [Measure.smul_apply, smul_eq_mul] using hdom ((coefficientPlane ⁻¹' A) ∩ H)
    _ = _ := by rw [hvolume]; ring


end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open Set

/-- The three possible images of a unit scalar bin under a positive scale at most two. -/
noncomputable def affineFloorCandidates (a b : ℝ) (k : ℤ) : Finset ℤ :=
  Finset.Icc ⌊a * (k : ℝ) + b⌋ (⌊a * (k : ℝ) + b⌋ + 2)

theorem card_affineFloorCandidates (a b : ℝ) (k : ℤ) :
    (affineFloorCandidates a b k).card = 3 := by
  rw [affineFloorCandidates, Int.card_Icc]
  omega

theorem affine_floor_mem_candidates {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2)
    (b x : ℝ) : ⌊a * x + b⌋ ∈ affineFloorCandidates a b ⌊x⌋ := by
  have hlo : a * (⌊x⌋ : ℝ) + b ≤ a * x + b := by
    nlinarith [Int.floor_le x]
  have hhi : a * x + b < a * (⌊x⌋ : ℝ) + b + 2 := by
    nlinarith [Int.lt_floor_add_one x]
  have htop : ⌊a * x + b⌋ < ⌊a * (⌊x⌋ : ℝ) + b⌋ + 3 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith [Int.lt_floor_add_one (a * (⌊x⌋ : ℝ) + b)]
  exact Finset.mem_Icc.mpr ⟨Int.floor_mono hlo, by omega⟩

/-- Possible new planar bins above one old planar bin. -/
noncomputable def planarRebinCandidates (a : ℝ) (b : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    Finset (Fin 2 → ℤ) :=
  ((affineFloorCandidates a (b 0) (k 0)).product
    (affineFloorCandidates a (b 1) (k 1))).image (fun p => ![p.1, p.2])

theorem card_planarRebinCandidates (a : ℝ) (b : Fin 2 → ℝ) (k : Fin 2 → ℤ) :
    (planarRebinCandidates a b k).card ≤ 9 := by
  unfold planarRebinCandidates
  exact Finset.card_image_le.trans (by simp [Finset.card_product, card_affineFloorCandidates])

theorem planar_rebin_mem_candidates {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2)
    (b x : Fin 2 → ℝ) :
    (fun j => ⌊a * x j + b j⌋) ∈ planarRebinCandidates a b (fun j => ⌊x j⌋) := by
  classical
  apply Finset.mem_image.mpr
  refine ⟨(⌊a * x 0 + b 0⌋, ⌊a * x 1 + b 1⌋), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨affine_floor_mem_candidates ha ha2 (b 0) (x 0),
      affine_floor_mem_candidates ha ha2 (b 1) (x 1)⟩
  · ext j
    fin_cases j <;> rfl

/-- If the inverse scale is also at most two, the reverse ambiguity is nine as well. -/
theorem planar_rebin_inverse_mem_candidates {a : ℝ} (ha : 0 < a) (hainv : a⁻¹ ≤ 2)
    (b x : Fin 2 → ℝ) :
    (fun j => ⌊x j⌋) ∈ planarRebinCandidates a⁻¹ (fun j => -(a⁻¹ * b j))
      (fun j => ⌊a * x j + b j⌋) := by
  have h := planar_rebin_mem_candidates (inv_pos.mpr ha) hainv
    (fun j => -(a⁻¹ * b j)) (fun j => a * x j + b j)
  have heq : (fun j => ⌊a⁻¹ * (a * x j + b j) + -(a⁻¹ * b j)⌋) =
      (fun j => ⌊x j⌋) := by
    funext j
    congr 1
    field_simp
    ring
  rwa [heq] at h

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set
open scoped ENNReal

noncomputable section
variable {X B C : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace C]
  [Countable B] [Countable C] [MeasurableSingletonClass B] [MeasurableSingletonClass C]

def leftLabelDensity (g : (X × B) × C → ENNReal) (p : X × B) : ENNReal :=
  ∑' c, g (p, c)

def rightLabelDensity (g : (X × B) × C → ENNReal) (p : X × C) : ENNReal :=
  ∑' b, g ((p.1, b), p.2)

omit [Countable B] [MeasurableSingletonClass B] [MeasurableSingletonClass C] in
theorem measurable_leftLabelDensity {g : (X × B) × C → ENNReal} (hg : Measurable g) :
    Measurable (leftLabelDensity g) :=
  Measurable.tsum fun _ => hg.comp (measurable_id.prodMk measurable_const)

omit [Countable C] [MeasurableSingletonClass B] [MeasurableSingletonClass C] in
theorem measurable_rightLabelDensity {g : (X × B) × C → ENNReal} (hg : Measurable g) :
    Measurable (rightLabelDensity g) :=
  Measurable.tsum fun _ => hg.comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

/- The common refinement is no larger than either marginal density. -/
omit [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace C] [Countable B] [Countable C]
  [MeasurableSingletonClass B] [MeasurableSingletonClass C] in
theorem common_density_le_marginals (g : (X × B) × C → ENNReal) (p : (X × B) × C) :
    g p ≤ leftLabelDensity g p.1 ∧ g p ≤ rightLabelDensity g (p.1.1, p.2) := by
  rcases p with ⟨⟨x, b⟩, c⟩
  exact ⟨ENNReal.le_tsum (f := fun c => g ((x, b), c)) c,
    ENNReal.le_tsum (f := fun b => g ((x, b), c)) b⟩

omit [Countable B] [MeasurableSingletonClass B] in
/-- One direction of rebinning: finite ambiguity of the new label over each old
observation controls where the new marginal is much smaller than the old one. -/
theorem rebin_low_density_mass (μ : Measure X) (g : (X × B) × C → ENNReal)
    (hg : Measurable g) (ε : ENNReal) (D : ℕ)
    (hlabels : ∀ᵐ p ∂μ.prod (Measure.count : Measure B),
      ∃ S : Finset C, S.card ≤ D ∧ ∀ c ∉ S, g (p, c) = 0) :
    ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g
      {p | rightLabelDensity g (p.1.1, p.2) < ε * leftLabelDensity g p.1} ≤
        ε * (D : ENNReal) *
          ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ := by
  have hm : (∫⁻ p, leftLabelDensity g p ∂μ.prod (Measure.count : Measure B)) =
      ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_prod _ hg.aemeasurable]
    simp only [lintegral_count, leftLabelDensity]
  calc
    _ ≤ ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g
        {p | g p < ε * leftLabelDensity g p.1} := by
      apply measure_mono
      intro p hp
      exact (common_density_le_marginals g p).2.trans_lt hp
    _ ≤ ε * (D : ENNReal) * ∫⁻ p, leftLabelDensity g p ∂μ.prod Measure.count :=
      bounded_refinement_low_density_mass _ ε D _ g (measurable_leftLabelDensity hg) hg hlabels
    _ = _ := by rw [hm]

/-- Swapping the two countable labels keeps their common continuous observation. -/
def rebinSwap : ((X × B) × C) ≃ᵐ ((X × C) × B) where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  measurable_invFun := (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd

/-- Integrating over two counting coordinates is independent of their order. -/
theorem lintegral_count_labels_comm (μ : Measure X)
    (f : (X × B) × C → ENNReal) (hf : Measurable f) :
    (∫⁻ p, f p ∂(μ.prod (Measure.count : Measure B)).prod Measure.count) =
      ∫⁻ p, f (rebinSwap.symm p) ∂(μ.prod (Measure.count : Measure C)).prod Measure.count := by
  have hswap : Measurable (fun p : (X × C) × B => f (rebinSwap.symm p)) :=
    hf.comp rebinSwap.symm.measurable
  rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ hswap.aemeasurable]
  simp only [lintegral_count]
  have hB : Measurable (fun p : X × B => ∑' c, f (p, c)) :=
    Measurable.tsum fun _ => hf.comp (measurable_id.prodMk measurable_const)
  have hC : Measurable (fun p : X × C => ∑' b, f (rebinSwap.symm (p, b))) :=
    Measurable.tsum fun _ => hswap.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_prod _ hB.aemeasurable, lintegral_prod _ hC.aemeasurable]
  simp only [lintegral_count]
  apply lintegral_congr
  intro x
  exact ENNReal.tsum_comm

/-- The reference measure is preserved by switching the two counting labels. -/
theorem map_rebinSwap (μ : Measure X) :
    ((μ.prod (Measure.count : Measure B)).prod Measure.count).map rebinSwap =
      (μ.prod (Measure.count : Measure C)).prod Measure.count := by
  ext S hS
  rw [Measure.map_apply rebinSwap.measurable hS]
  have h := lintegral_count_labels_comm μ (indicator (rebinSwap ⁻¹' S) (fun _ => 1))
    (measurable_const.indicator (rebinSwap.measurable hS))
  have heq : (fun p : (X × C) × B =>
      (rebinSwap ⁻¹' S).indicator (fun _ => (1 : ENNReal)) (rebinSwap.symm p)) =
      S.indicator (fun _ => 1) := by
    funext p
    by_cases hp : p ∈ S
    · have hp' : rebinSwap.symm p ∈ rebinSwap ⁻¹' S := by simpa only [mem_preimage,
          rebinSwap.apply_symm_apply] using hp
      rw [indicator_of_mem hp', indicator_of_mem hp]
    · have hp' : rebinSwap.symm p ∉ rebinSwap ⁻¹' S := by simpa only [mem_preimage,
          rebinSwap.apply_symm_apply] using hp
      rw [indicator_of_notMem hp', indicator_of_notMem hp]
  rw [heq] at h
  simpa only [lintegral_indicator (rebinSwap.measurable hS),
    lintegral_indicator hS, setLIntegral_one] using h

/-- Joint density laws transport exactly when the countable labels are switched. -/
theorem map_rebinSwap_withDensity (μ : Measure X)
    (g : (X × B) × C → ENNReal) (hg : Measurable g) :
    (((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g).map rebinSwap =
      ((μ.prod (Measure.count : Measure C)).prod Measure.count).withDensity
        (fun p => g (rebinSwap.symm p)) := by
  rw [map_withDensity_measurableEquiv _ _ _ hg, map_rebinSwap]

/-- The reverse comparison charges only the number of old labels compatible
with one fixed new observation. -/
theorem rebin_reverse_low_density_mass (μ : Measure X) (g : (X × B) × C → ENNReal)
    (hg : Measurable g) (ε : ENNReal) (D : ℕ)
    (hlabels : ∀ᵐ p ∂μ.prod (Measure.count : Measure C),
      ∃ S : Finset B, S.card ≤ D ∧ ∀ b ∉ S, g ((p.1, b), p.2) = 0) :
    ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g
      {p | leftLabelDensity g p.1 < ε * rightLabelDensity g (p.1.1, p.2)} ≤
        ε * (D : ENNReal) *
          ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ := by
  let g' : (X × C) × B → ENNReal := fun p => g (rebinSwap.symm p)
  have hg' : Measurable g' := hg.comp rebinSwap.symm.measurable
  have h := rebin_low_density_mass μ g' hg' ε D hlabels
  change ((μ.prod (Measure.count : Measure C)).prod Measure.count).withDensity g'
      {p | leftLabelDensity g (p.1.1, p.2) < ε * rightLabelDensity g p.1} ≤
        ε * (D : ENNReal) *
          ((μ.prod (Measure.count : Measure C)).prod Measure.count).withDensity g' univ at h
  have hm := map_rebinSwap_withDensity μ g hg
  have hA : MeasurableSet {p : (X × C) × B |
      leftLabelDensity g (p.1.1, p.2) < ε * rightLabelDensity g p.1} :=
    measurableSet_lt ((measurable_leftLabelDensity hg).comp
      (measurable_fst.fst.prodMk measurable_snd))
      (measurable_const.mul ((measurable_rightLabelDensity hg).comp measurable_fst))
  have hmass :
      ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ =
        ((μ.prod (Measure.count : Measure C)).prod Measure.count).withDensity g' univ := by
    simpa only [Measure.map_apply rebinSwap.measurable MeasurableSet.univ,
      preimage_univ] using congrArg (fun m => m univ) hm
  calc
    _ = ((μ.prod (Measure.count : Measure C)).prod Measure.count).withDensity g'
        {p | leftLabelDensity g (p.1.1, p.2) < ε * rightLabelDensity g p.1} := by
      rw [← hm, Measure.map_apply rebinSwap.measurable hA]
      rfl
    _ ≤ _ := h
    _ = _ := by rw [← hmass]

/-- The two marginal densities differ by more than a factor `epsilon` only on
mass at most `epsilon*(Dleft+Dright)` times the entire unnormalized mass. -/
theorem rebin_density_ratio_mass (μ : Measure X) (g : (X × B) × C → ENNReal)
    (hg : Measurable g) (ε : ENNReal) (Dleft Dright : ℕ)
    (hleft : ∀ᵐ p ∂μ.prod (Measure.count : Measure B),
      ∃ S : Finset C, S.card ≤ Dleft ∧ ∀ c ∉ S, g (p, c) = 0)
    (hright : ∀ᵐ p ∂μ.prod (Measure.count : Measure C),
      ∃ S : Finset B, S.card ≤ Dright ∧ ∀ b ∉ S, g ((p.1, b), p.2) = 0) :
    ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g
      {p | rightLabelDensity g (p.1.1, p.2) < ε * leftLabelDensity g p.1 ∨
        leftLabelDensity g p.1 < ε * rightLabelDensity g (p.1.1, p.2)} ≤
      ε * ((Dleft + Dright : ℕ) : ENNReal) *
        ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ := by
  calc
    _ ≤ _ + _ := measure_union_le _ _
    _ ≤ ε * (Dleft : ENNReal) *
          ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ +
        ε * (Dright : ENNReal) *
          ((μ.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ :=
      add_le_add (rebin_low_density_mass μ g hg ε Dleft hleft)
        (rebin_reverse_low_density_mass μ g hg ε Dright hright)
    _ = _ := by rw [Nat.cast_add]; ring

/-- Two countable observations of the same finite law admit density
representatives with an original-law two-sided comparison. Finite support of the
common refinement is enough; neither observation has to refine the other. -/
theorem exists_rebin_density_comparison {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (a : A → X) (b : A → B) (c : A → C)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hac : μ.map a ≪ ν) (R : Set ((X × B) × C)) (hR : MeasurableSet R)
    (hsupport : ∀ᵐ s ∂μ, ((a s, b s), c s) ∈ R) (Dleft Dright : ℕ)
    (hleft : ∀ p : X × B, ∃ S : Finset C, S.card ≤ Dleft ∧ ∀ c ∉ S, (p, c) ∉ R)
    (hright : ∀ p : X × C, ∃ S : Finset B, S.card ≤ Dright ∧ ∀ b ∉ S,
      ((p.1, b), p.2) ∉ R) :
    ∃ f : X × B → ENNReal, ∃ h : X × C → ENNReal,
      Measurable f ∧ Measurable h ∧
      μ.map (fun s => (a s, b s)) = (ν.prod Measure.count).withDensity f ∧
      μ.map (fun s => (a s, c s)) = (ν.prod Measure.count).withDensity h ∧
      ∀ ε : ENNReal,
        μ {s | h (a s, c s) < ε * f (a s, b s) ∨
          f (a s, b s) < ε * h (a s, c s)} ≤
            ε * ((Dleft + Dright : ℕ) : ENNReal) * μ univ := by
  let F : A → (X × B) × C := fun s => ((a s, b s), c s)
  have hF : Measurable F := (ha.prodMk hb).prodMk hc
  have hbaseold : μ.map (fun s => (a s, b s)) ≪ ν.prod Measure.count := by
    apply absolutelyContinuous_prod_count_of_fst
    simpa only [Measure.map_map measurable_fst (ha.prodMk hb), Function.comp_def] using hac
  obtain ⟨g, hg, hglaw, hgsupport⟩ :=
    exists_counted_observation_density_with_support μ (ν.prod Measure.count) F hF
      hbaseold R hR hsupport
  refine ⟨leftLabelDensity g, rightLabelDensity g, measurable_leftLabelDensity hg,
    measurable_rightLabelDensity hg, ?_, ?_, ?_⟩
  · calc
      _ = (μ.map F).map Prod.fst := by rw [Measure.map_map measurable_fst hF]; rfl
      _ = _ := by rw [hglaw, map_fst_withDensity_prod_count _ _ hg]; rfl
  · calc
      _ = ((μ.map F).map rebinSwap).map Prod.fst := by
        rw [Measure.map_map measurable_fst rebinSwap.measurable,
          Measure.map_map (measurable_fst.comp rebinSwap.measurable) hF]
        rfl
      _ = _ := by
        rw [hglaw, map_rebinSwap_withDensity ν g hg]
        have hs : Measurable (fun p : (X × C) × B => g (rebinSwap.symm p)) :=
          hg.comp rebinSwap.symm.measurable
        exact map_fst_withDensity_prod_count (ν.prod (Measure.count : Measure C)) _ hs
  · intro ε
    have hl : ∀ᵐ p ∂ν.prod (Measure.count : Measure B),
        ∃ S : Finset C, S.card ≤ Dleft ∧ ∀ c ∉ S, g (p, c) = 0 := by
      apply Filter.Eventually.of_forall
      intro p
      obtain ⟨S, hS, hs⟩ := hleft p
      exact ⟨S, hS, fun c hc => hgsupport _ (hs c hc)⟩
    have hr : ∀ᵐ p ∂ν.prod (Measure.count : Measure C),
        ∃ S : Finset B, S.card ≤ Dright ∧ ∀ b ∉ S, g ((p.1, b), p.2) = 0 := by
      apply Filter.Eventually.of_forall
      intro p
      obtain ⟨S, hS, hs⟩ := hright p
      exact ⟨S, hS, fun b hb => hgsupport _ (hs b hb)⟩
    have hmass :
        ((ν.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ =
          μ univ := by
      rw [← hglaw, Measure.map_apply hF MeasurableSet.univ, preimage_univ]
    have hfobs : Measurable (fun p : (X × B) × C => leftLabelDensity g p.1) :=
      (measurable_leftLabelDensity hg).comp measurable_fst
    have hhobs : Measurable (fun p : (X × B) × C => rightLabelDensity g (p.1.1, p.2)) :=
      (measurable_rightLabelDensity hg).comp (measurable_fst.fst.prodMk measurable_snd)
    have hbad : MeasurableSet {p : (X × B) × C |
        rightLabelDensity g (p.1.1, p.2) < ε * leftLabelDensity g p.1 ∨
          leftLabelDensity g p.1 < ε * rightLabelDensity g (p.1.1, p.2)} :=
      (measurableSet_lt hhobs (measurable_const.mul hfobs)).union
        (measurableSet_lt hfobs (measurable_const.mul hhobs))
    have h := rebin_density_ratio_mass ν g hg ε Dleft Dright hl hr
    rw [hmass, ← hglaw, Measure.map_apply hF hbad] at h
    exact h

end
end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set
open scoped ENNReal

/-- Densities of the same observation law agree at almost every original state,
so exceptional-mass claims do not depend on the chosen representative. -/
theorem observed_density_ae_eq {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Measure X) [SigmaFinite ν] (f : A → X) (hf : Measurable f)
    (g h : X → ENNReal) (hg : Measurable g) (hh : Measurable h)
    (hglaw : μ.map f = ν.withDensity g) (hhlaw : μ.map f = ν.withDensity h) :
    ∀ᵐ a ∂μ, g (f a) = h (f a) := by
  have heq : g =ᵐ[ν] h :=
    (withDensity_eq_iff_of_sigmaFinite hg.aemeasurable hh.aemeasurable).mp
      (hglaw.symm.trans hhlaw)
  have hac : μ.map f ≪ ν := by
    rw [hglaw]
    exact withDensity_absolutelyContinuous ν g
  exact (ae_map_iff hf.aemeasurable (measurableSet_eq_fun hg hh)).mp (hac.ae_le heq)

/-- Both directional overlap conditions, retaining at most nine labels in either direction. -/
noncomputable def planarRebinRelation (a : ℝ) (b : Fin 2 → ℝ) :
    Set ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
  {p | p.2 ∈ planarRebinCandidates a b p.1 ∧
    p.1 ∈ planarRebinCandidates a⁻¹ (fun j => -(a⁻¹ * b j)) p.2}

theorem measurableSet_planarRebinRelation (a : ℝ) (b : Fin 2 → ℝ) :
    MeasurableSet (planarRebinRelation a b) := (Set.to_countable _).measurableSet

theorem planar_bins_mem_rebin_relation {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2)
    (hainv : a⁻¹ ≤ 2) (b x : Fin 2 → ℝ) :
    ((fun j => ⌊x j⌋), (fun j => ⌊a * x j + b j⌋)) ∈ planarRebinRelation a b :=
  ⟨planar_rebin_mem_candidates ha ha2 b x, planar_rebin_inverse_mem_candidates ha hainv b x⟩

/-- Comparable translated velocity meshes have exact marginal density laws whose
values are within the same factor outside mass at most `18*epsilon` times the
original mass. No event is normalized in this statement. -/
theorem exists_planar_rebin_density_comparison {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → Fin 2 → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hainv : a⁻¹ ≤ 2)
    (b : Fin 2 → ℝ) :
    ∃ f : X × (Fin 2 → ℤ) → ENNReal, ∃ h : X × (Fin 2 → ℤ) → ENNReal,
      Measurable f ∧ Measurable h ∧
      μ.map (fun s => (base s, fun j => ⌊v s j⌋)) = (ν.prod Measure.count).withDensity f ∧
      μ.map (fun s => (base s, fun j => ⌊a * v s j + b j⌋)) =
        (ν.prod Measure.count).withDensity h ∧
      ∀ ε : ENNReal,
        μ {s | h (base s, fun j => ⌊a * v s j + b j⌋) <
            ε * f (base s, fun j => ⌊v s j⌋) ∨
          f (base s, fun j => ⌊v s j⌋) <
            ε * h (base s, fun j => ⌊a * v s j + b j⌋)} ≤
          ε * 18 * μ univ := by
  let R : Set ((X × (Fin 2 → ℤ)) × (Fin 2 → ℤ)) :=
    {p | (p.1.2, p.2) ∈ planarRebinRelation a b}
  have hR : MeasurableSet R :=
    (measurableSet_planarRebinRelation a b).preimage
      (measurable_fst.snd.prodMk measurable_snd)
  have hold : Measurable (fun s : A => fun j : Fin 2 => ⌊v s j⌋) := by fun_prop
  have hnew : Measurable (fun s : A => fun j : Fin 2 => ⌊a * v s j + b j⌋) := by fun_prop
  have hsupport : ∀ᵐ s ∂μ,
      ((base s, fun j => ⌊v s j⌋), fun j => ⌊a * v s j + b j⌋) ∈ R :=
    Filter.Eventually.of_forall fun s => planar_bins_mem_rebin_relation ha ha2 hainv b (v s)
  have hleft (p : X × (Fin 2 → ℤ)) : ∃ S : Finset (Fin 2 → ℤ),
      S.card ≤ 9 ∧ ∀ c ∉ S, (p, c) ∉ R := by
    refine ⟨planarRebinCandidates a b p.2, card_planarRebinCandidates _ _ _, ?_⟩
    intro c hc hrel
    exact hc hrel.1
  have hright (p : X × (Fin 2 → ℤ)) : ∃ S : Finset (Fin 2 → ℤ),
      S.card ≤ 9 ∧ ∀ c ∉ S, ((p.1, c), p.2) ∉ R := by
    refine ⟨planarRebinCandidates a⁻¹ (fun j => -(a⁻¹ * b j)) p.2,
      card_planarRebinCandidates _ _ _, ?_⟩
    intro c hc hrel
    exact hc hrel.2
  simpa only [Nat.cast_add, Nat.cast_ofNat, show (9 : ENNReal) + 9 = 18 by norm_num] using
    exists_rebin_density_comparison μ ν base _ _ hbase hold hnew hac R hR hsupport 9 9
      hleft hright

/-- The planar rebin estimate holds for any measurable representatives of the
two exact observation laws, as required by the frozen typical-density clauses. -/
theorem planar_rebin_density_comparison_of_laws {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → Fin 2 → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hainv : a⁻¹ ≤ 2)
    (b : Fin 2 → ℝ) (f h : X × (Fin 2 → ℤ) → ENNReal)
    (hf : Measurable f) (hh : Measurable h)
    (hflaw : μ.map (fun s => (base s, fun j => ⌊v s j⌋)) = (ν.prod Measure.count).withDensity f)
    (hhlaw : μ.map (fun s => (base s, fun j => ⌊a * v s j + b j⌋)) =
      (ν.prod Measure.count).withDensity h) (ε : ENNReal) :
    μ {s | h (base s, fun j => ⌊a * v s j + b j⌋) <
        ε * f (base s, fun j => ⌊v s j⌋) ∨
      f (base s, fun j => ⌊v s j⌋) <
        ε * h (base s, fun j => ⌊a * v s j + b j⌋)} ≤ ε * 18 * μ univ := by
  obtain ⟨f₀, h₀, hf₀, hh₀, hflaw₀, hhlaw₀, hbound⟩ :=
    exists_planar_rebin_density_comparison μ ν base v hbase hv hac ha ha2 hainv b
  have hold : Measurable (fun s : A => (base s, fun j : Fin 2 => ⌊v s j⌋)) := by fun_prop
  have hnew : Measurable (fun s : A => (base s, fun j : Fin 2 => ⌊a * v s j + b j⌋)) := by fun_prop
  have heqf := observed_density_ae_eq μ (ν.prod Measure.count) _ hold f f₀ hf hf₀ hflaw hflaw₀
  have heqh := observed_density_ae_eq μ (ν.prod Measure.count) _ hnew h h₀ hh hh₀ hhlaw hhlaw₀
  have heq :
      μ {s | h (base s, fun j => ⌊a * v s j + b j⌋) <
          ε * f (base s, fun j => ⌊v s j⌋) ∨
        f (base s, fun j => ⌊v s j⌋) <
          ε * h (base s, fun j => ⌊a * v s j + b j⌋)} =
      μ {s | h₀ (base s, fun j => ⌊a * v s j + b j⌋) <
          ε * f₀ (base s, fun j => ⌊v s j⌋) ∨
        f₀ (base s, fun j => ⌊v s j⌋) <
          ε * h₀ (base s, fun j => ⌊a * v s j + b j⌋)} := by
    apply measure_congr
    filter_upwards [heqf, heqh] with s hs ht
    simp only [hs, ht]
  rw [heq]
  exact hbound ε

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set
open scoped ENNReal

/-- Membership in the explicit nine-bin list is coordinatewise membership in
its three-bin scalar lists. -/
theorem mem_planarRebinCandidates_iff (a : ℝ) (b : Fin 2 → ℝ) (k l : Fin 2 → ℤ) :
    l ∈ planarRebinCandidates a b k ↔ ∀ j, l j ∈ affineFloorCandidates a (b j) (k j) := by
  constructor
  · intro hl
    obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp hl
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    rw [← heq]
    intro j
    fin_cases j
    · exact hu
    · exact hv
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨(l 0, l 1), Finset.mem_product.mpr ⟨h 0, h 1⟩, ?_⟩
    ext j
    fin_cases j <;> rfl

/-- The common support relation for two comparable meshes, with translations
allowed to depend on the exact retained base observation. -/
noncomputable def parametricRebinRelation {X : Type*} (a : ℝ) (b : X → Fin 2 → ℝ) :
    Set ((X × (Fin 2 → ℤ)) × (Fin 2 → ℤ)) :=
  {p | (∀ j, p.2 j ∈ affineFloorCandidates a (b p.1.1 j) (p.1.2 j)) ∧
    ∀ j, p.1.2 j ∈ affineFloorCandidates a⁻¹ (-(a⁻¹ * b p.1.1 j)) (p.2 j)}

theorem measurableSet_parametricRebinRelation {X : Type*} [MeasurableSpace X]
    (a : ℝ) (b : X → Fin 2 → ℝ) (hb : Measurable b) :
    MeasurableSet (parametricRebinRelation a b) := by
  have hforward : MeasurableSet {p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) |
      ∀ j, p.2 j ∈ affineFloorCandidates a (b p.1.1 j) (p.1.2 j)} := by
    have heq : {p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) |
        ∀ j, p.2 j ∈ affineFloorCandidates a (b p.1.1 j) (p.1.2 j)} =
        ⋂ j : Fin 2, {p | p.2 j ∈ affineFloorCandidates a (b p.1.1 j) (p.1.2 j)} := by
      ext p
      simp
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    simp only [affineFloorCandidates, Finset.mem_Icc]
    have hf : Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) =>
        ⌊a * (p.1.2 j : ℝ) + b p.1.1 j⌋) := by fun_prop
    have hn : Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) => p.2 j) := by fun_prop
    exact (measurableSet_le hf hn).inter (measurableSet_le hn (hf.add_const 2))
  have hreverse : MeasurableSet {p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) |
      ∀ j, p.1.2 j ∈ affineFloorCandidates a⁻¹ (-(a⁻¹ * b p.1.1 j)) (p.2 j)} := by
    have heq : {p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) |
        ∀ j, p.1.2 j ∈ affineFloorCandidates a⁻¹ (-(a⁻¹ * b p.1.1 j)) (p.2 j)} =
        ⋂ j : Fin 2, {p | p.1.2 j ∈ affineFloorCandidates a⁻¹ (-(a⁻¹ * b p.1.1 j)) (p.2 j)} := by
      ext p
      simp
    rw [heq]
    apply MeasurableSet.iInter
    intro j
    simp only [affineFloorCandidates, Finset.mem_Icc]
    have hf : Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) =>
        ⌊a⁻¹ * (p.2 j : ℝ) + -(a⁻¹ * b p.1.1 j)⌋) := by fun_prop
    have hn : Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) => p.1.2 j) := by fun_prop
    exact (measurableSet_le hf hn).inter (measurableSet_le hn (hf.add_const 2))
  exact hforward.inter hreverse

/-- Exact density laws and the original-law comparison when the rebinning
translation depends measurably on the retained base observation. -/
theorem exists_parametric_planar_rebin_density_comparison {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → Fin 2 → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hainv : a⁻¹ ≤ 2)
    (b : X → Fin 2 → ℝ) (hb : Measurable b) :
    ∃ f : X × (Fin 2 → ℤ) → ENNReal, ∃ h : X × (Fin 2 → ℤ) → ENNReal,
      Measurable f ∧ Measurable h ∧
      μ.map (fun s => (base s, fun j => ⌊v s j⌋)) = (ν.prod Measure.count).withDensity f ∧
      μ.map (fun s => (base s, fun j => ⌊a * v s j + b (base s) j⌋)) =
        (ν.prod Measure.count).withDensity h ∧
      ∀ ε : ENNReal,
        μ {s | h (base s, fun j => ⌊a * v s j + b (base s) j⌋) <
            ε * f (base s, fun j => ⌊v s j⌋) ∨
          f (base s, fun j => ⌊v s j⌋) <
            ε * h (base s, fun j => ⌊a * v s j + b (base s) j⌋)} ≤
          ε * 18 * μ univ := by
  have hold : Measurable (fun s : A => fun j : Fin 2 => ⌊v s j⌋) := by fun_prop
  have hnew : Measurable (fun s : A => fun j : Fin 2 => ⌊a * v s j + b (base s) j⌋) := by fun_prop
  have hsupport : ∀ᵐ s ∂μ,
      ((base s, fun j => ⌊v s j⌋), fun j => ⌊a * v s j + b (base s) j⌋) ∈
        parametricRebinRelation a b := by
    apply Filter.Eventually.of_forall
    intro s
    have h := planar_bins_mem_rebin_relation ha ha2 hainv (b (base s)) (v s)
    exact ⟨(mem_planarRebinCandidates_iff _ _ _ _).mp h.1,
      (mem_planarRebinCandidates_iff _ _ _ _).mp h.2⟩
  have hleft (p : X × (Fin 2 → ℤ)) : ∃ S : Finset (Fin 2 → ℤ),
      S.card ≤ 9 ∧ ∀ c ∉ S, (p, c) ∉ parametricRebinRelation a b := by
    refine ⟨planarRebinCandidates a (b p.1) p.2, card_planarRebinCandidates _ _ _, ?_⟩
    intro c hc hrel
    exact hc ((mem_planarRebinCandidates_iff _ _ _ _).mpr hrel.1)
  have hright (p : X × (Fin 2 → ℤ)) : ∃ S : Finset (Fin 2 → ℤ),
      S.card ≤ 9 ∧ ∀ c ∉ S, ((p.1, c), p.2) ∉ parametricRebinRelation a b := by
    refine ⟨planarRebinCandidates a⁻¹ (fun j => -(a⁻¹ * b p.1 j)) p.2,
      card_planarRebinCandidates _ _ _, ?_⟩
    intro c hc hrel
    exact hc ((mem_planarRebinCandidates_iff _ _ _ _).mpr hrel.2)
  simpa only [Nat.cast_add, Nat.cast_ofNat, show (9 : ENNReal) + 9 = 18 by norm_num] using
    exists_rebin_density_comparison μ ν base _ _ hbase hold hnew hac (parametricRebinRelation a b)
      (measurableSet_parametricRebinRelation a b hb) hsupport 9 9 hleft hright

/-- The planar rebin estimate holds for any measurable representatives of the
two exact observation laws, as required by the frozen typical-density clauses. -/
theorem parametric_planar_rebin_density_comparison_of_laws {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → Fin 2 → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν) {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 2) (hainv : a⁻¹ ≤ 2)
    (b : X → Fin 2 → ℝ) (hb : Measurable b) (f h : X × (Fin 2 → ℤ) → ENNReal)
    (hf : Measurable f) (hh : Measurable h)
    (hflaw : μ.map (fun s => (base s, fun j => ⌊v s j⌋)) = (ν.prod Measure.count).withDensity f)
    (hhlaw : μ.map (fun s => (base s, fun j => ⌊a * v s j + b (base s) j⌋)) =
      (ν.prod Measure.count).withDensity h) (ε : ENNReal) :
    μ {s | h (base s, fun j => ⌊a * v s j + b (base s) j⌋) <
        ε * f (base s, fun j => ⌊v s j⌋) ∨
      f (base s, fun j => ⌊v s j⌋) <
        ε * h (base s, fun j => ⌊a * v s j + b (base s) j⌋)} ≤ ε * 18 * μ univ := by
  obtain ⟨f₀, h₀, hf₀, hh₀, hflaw₀, hhlaw₀, hbound⟩ :=
    exists_parametric_planar_rebin_density_comparison μ ν base v hbase hv hac ha ha2 hainv b hb
  have hold : Measurable (fun s : A => (base s, fun j : Fin 2 => ⌊v s j⌋)) := by fun_prop
  have hnew : Measurable (fun s : A => (base s, fun j : Fin 2 => ⌊a * v s j + b (base s) j⌋)) := by fun_prop
  have heqf := observed_density_ae_eq μ (ν.prod Measure.count) _ hold f f₀ hf hf₀ hflaw hflaw₀
  have heqh := observed_density_ae_eq μ (ν.prod Measure.count) _ hnew h h₀ hh hh₀ hhlaw hhlaw₀
  have heq :
      μ {s | h (base s, fun j => ⌊a * v s j + b (base s) j⌋) <
          ε * f (base s, fun j => ⌊v s j⌋) ∨
        f (base s, fun j => ⌊v s j⌋) <
          ε * h (base s, fun j => ⌊a * v s j + b (base s) j⌋)} =
      μ {s | h₀ (base s, fun j => ⌊a * v s j + b (base s) j⌋) <
          ε * f₀ (base s, fun j => ⌊v s j⌋) ∨
        f₀ (base s, fun j => ⌊v s j⌋) <
          ε * h₀ (base s, fun j => ⌊a * v s j + b (base s) j⌋)} := by
    apply measure_congr
    filter_upwards [heqf, heqh] with s hs ht
    simp only [hs, ht]
  rw [heq]
  exact hbound ε

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools

open Set Filter
open scoped Topology

/-- A strict secant deficit yields an endpoint separated quantitatively from
the left edge, with the desired local cap and a strict global cap below one. -/
theorem exists_secant_capped_endpoint (f : ℝ → ℝ) {a b d γ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hd : 0 < d) (hd1 : d < 1) (hγ : 0 < γ)
    (hf : ContinuousOn f (Icc 0 b))
    (hinc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ b →
      0 ≤ f t - f s ∧ f t - f s ≤ t - s)
    (hsecant : f b - f a ≤ d * (b - a) - γ) :
    ∃ r D : ℝ, r ∈ Ioc a b ∧ γ ≤ d * (r - a) ∧ d ≤ D ∧ D < 1 ∧
      (∀ x ∈ Icc a r, f r - f x ≤ d * (r - x)) ∧
      (∀ x ∈ Icc 0 r, f r - f x ≤ D * (r - x)) := by
  have hcont : ContinuousOn (fun x => f x - d * x) (Icc a b) :=
    (hf.mono (Icc_subset_Icc ha le_rfl)).sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hcont
  have hmono : 0 ≤ f r - f a := (hinc a r ha hr.1 hr.2).1
  have hminb := hmin (show b ∈ Icc a b from ⟨hab.le, le_rfl⟩)
  have hsep : γ ≤ d * (r - a) := by
    dsimp at hminb
    nlinarith
  have hra : a < r := by
    by_contra h
    have hneg : d * (r - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le (by linarith)
    linarith
  have hr0 : 0 < r := ha.trans_lt hra
  have hlocal (x : ℝ) (hx : x ∈ Icc a r) : f r - f x ≤ d * (r - x) := by
    have h := hmin (show x ∈ Icc a b from ⟨hx.1, hx.2.trans hr.2⟩)
    dsimp at h
    nlinarith
  let D := 1 - (1 - d) * (r - a) / r
  have hDr : D * r = r - (1 - d) * (r - a) := by
    dsimp [D]
    field_simp [hr0.ne']
  have hprod : 0 ≤ (1 - d) * a := mul_nonneg (by linarith) ha
  have hdD : d ≤ D := by
    have hmul : d * r ≤ D * r := by nlinarith [hDr]
    exact le_of_mul_le_mul_right hmul hr0
  have hD1 : D < 1 := by
    have hprodpos : 0 < (1 - d) * (r - a) := mul_pos (by linarith) (by linarith)
    by_contra h
    have hnonneg : 0 ≤ (D - 1) * r := mul_nonneg (by linarith) hr0.le
    nlinarith [hDr]
  refine ⟨r, D, ⟨hra, hr.2⟩, hsep, hdD, hD1, hlocal, ?_⟩
  intro x hx
  by_cases hax : a ≤ x
  · exact (hlocal x ⟨hax, hx.2⟩).trans
      (mul_le_mul_of_nonneg_right hdD (sub_nonneg.mpr hx.2))
  · have hxa : x ≤ a := le_of_lt (lt_of_not_ge hax)
    have hleft := (hinc x a hx.1 hxa hab.le).2
    have hright := hlocal a ⟨le_rfl, hra.le⟩
    have hprodX : 0 ≤ (1 - D) * x := mul_nonneg (by linarith) hx.1
    nlinarith [hDr]

/-- A tilt larger than the uniform profile error forces a minimizing capped
endpoint to lie within `2*error/tilt` of the prescribed right endpoint. -/
theorem exists_capped_endpoint_near_target (f : ℝ → ℝ) {T c d ε δ : ℝ}
    (hT : 0 ≤ T) (hδ : 0 < δ) (hf : ContinuousOn f (Icc 0 T))
    (happrox : ∀ x ∈ Icc 0 T, |f x - c - d * x| ≤ ε) :
    ∃ r : ℝ, r ∈ Icc 0 T ∧ T - r ≤ 2 * ε / δ ∧
      ∀ x ∈ Icc 0 r, f r - f x ≤ (d + δ) * (r - x) := by
  have hcont : ContinuousOn (fun x => f x - (d + δ) * x) (Icc 0 T) :=
    hf.sub (continuous_const.mul continuous_id).continuousOn
  obtain ⟨r, hr, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hcont
  have hminT := hmin (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)
  have hlo := (abs_le.mp (happrox r hr)).1
  have hhi := (abs_le.mp (happrox T ⟨hT, le_rfl⟩)).2
  have hbound : T - r ≤ 2 * ε / δ := by
    apply (le_div_iff₀ hδ).mpr
    dsimp at hminT
    nlinarith
  refine ⟨r, hr, hbound, ?_⟩
  intro x hx
  have h := hmin (show x ∈ Icc 0 T from ⟨hx.1, hx.2.trans hr.2⟩)
  dsimp at h
  nlinarith

/-- Relative profiles close to a fixed line have capped endpoints converging to
any prescribed target when the approximation error is smaller than the tilt.
The additive offsets may vary without any bound. -/
theorem exists_capped_endpoint_sequence_near_target
    (f : ℕ → ℝ → ℝ) (c ε δ : ℕ → ℝ) (d : ℝ) {T : ℝ}
    (hT : 0 ≤ T) (hδ : ∀ n, 0 < δ n)
    (hf : ∀ n, ContinuousOn (f n) (Icc 0 T))
    (happrox : ∀ n x, x ∈ Icc 0 T → |f n x - c n - d * x| ≤ ε n)
    (herror : Tendsto (fun n => ε n / δ n) atTop (𝓝 0)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 T) ∧
      ∀ n, r n ∈ Icc 0 T ∧ T - r n ≤ 2 * ε n / δ n ∧
        ∀ x ∈ Icc 0 (r n), f n (r n) - f n x ≤ (d + δ n) * (r n - x) := by
  classical
  choose r hr hbound hcap using fun n =>
    exists_capped_endpoint_near_target (f n) hT (hδ n) (hf n) (happrox n)
  refine ⟨r, ?_, fun n => ⟨hr n, hbound n, hcap n⟩⟩
  have htwo : Tendsto (fun n => 2 * (ε n / δ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul herror
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hsmall : ∀ᶠ n in atTop, 2 * (ε n / δ n) < η := (tendsto_order.mp htwo).2 η hη
  filter_upwards [hsmall] with n hn
  have hdist : dist (r n) T ≤ 2 * (ε n / δ n) := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hr n).2)]
    simpa only [mul_div_assoc] using hbound n
  exact hdist.trans_lt hn

/-- A continuous relative profile with no lower interior secant and the matching
terminal cap is exactly linear. Endpoint values follow by continuity. -/
theorem profile_linear_of_interior_secant_lower (f : ℝ → ℝ) (d : ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (hterminal : f 1 - f 0 ≤ d)
    (hsecant : ∀ a b : ℝ, 0 < a → a < b → b < 1 → d * (b - a) ≤ f b - f a) :
    ∀ r ∈ Icc (0 : ℝ) 1, f r - f 0 = d * r := by
  have hinterior (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : f r - f 0 = d * r := by
    have hfleft : ContinuousOn f (closure (Ioo (0 : ℝ) r)) := by
      rw [closure_Ioo hr.1.ne]
      exact hf.mono (Icc_subset_Icc le_rfl hr.2.le)
    have hfright : ContinuousOn f (closure (Ioo r (1 : ℝ))) := by
      rw [closure_Ioo hr.2.ne]
      exact hf.mono (Icc_subset_Icc hr.1.le le_rfl)
    have hleft : d * (r - 0) ≤ f r - f 0 := by
      apply le_on_closure (s := Ioo (0 : ℝ) r) (fun a ha => hsecant a r ha.1 ha.2 hr.2)
        (show ContinuousOn (fun a : ℝ => d * (r - a)) _ from (by fun_prop))
        (continuous_const.continuousOn.sub hfleft)
      rw [closure_Ioo hr.1.ne]
      exact ⟨le_rfl, hr.1.le⟩
    have hright : d * (1 - r) ≤ f 1 - f r := by
      apply le_on_closure (s := Ioo r (1 : ℝ)) (fun b hb => hsecant r b hr.1 hb.1 hb.2)
        (show ContinuousOn (fun b : ℝ => d * (b - r)) _ from (by fun_prop))
        (hfright.sub continuous_const.continuousOn)
      rw [closure_Ioo hr.2.ne]
      exact ⟨hr.2.le, le_rfl⟩
    nlinarith
  have hcont : ContinuousOn (fun r => f r - f 0) (closure (Ioo (0 : ℝ) 1)) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact hf.sub continuous_const.continuousOn
  have hlin : ContinuousOn (fun r : ℝ => d * r) (closure (Ioo (0 : ℝ) 1)) := by fun_prop
  intro r hr
  have hrclosure : r ∈ closure (Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  exact le_antisymm
    (le_on_closure (fun x hx => (hinterior x hx).le) hcont hlin hrclosure)
    (le_on_closure (fun x hx => (hinterior x hx).ge) hlin hcont hrclosure)

/-- Uniform approximate lower secants and an endpoint cap give a uniform
relative-profile error, with no condition on the additive offset. -/
theorem profile_linear_error_of_secant_bounds (f : ℝ → ℝ) (d ε η : ℝ)
    (_hε : 0 ≤ ε) (hη : 0 ≤ η) (hterminal : f 1 - f 0 ≤ d + η)
    (hsecant : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      d * (b - a) - ε ≤ f b - f a) :
    ∀ r ∈ Icc (0 : ℝ) 1, |f r - f 0 - d * r| ≤ ε + η := by
  intro r hr
  have hlo := hsecant 0 r le_rfl hr.1 hr.2
  have hhi := hsecant r 1 hr.1 hr.2 le_rfl
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end Submission.Lib.K4CoreTools


namespace Submission.Lib.K4CoreTools

open Set Filter
open scoped Topology BoundedContinuousFunction

/-- A uniformly bounded family with one common Lipschitz constant has a
subsequence converging in the bounded-continuous-function norm. -/
theorem bounded_lipschitz_subsequence {X : Type*} [MetricSpace X] [CompactSpace X]
    (F : ℕ → X →ᵇ ℝ) (C : NNReal) (M : ℝ)
    (hLip : ∀ n, LipschitzWith C (F n)) (hbound : ∀ n x, |F n x| ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : X →ᵇ ℝ), StrictMono φ ∧
      Tendsto (F ∘ φ) atTop (𝓝 g) ∧ LipschitzWith C g ∧ ∀ x, |g x| ≤ M := by
  let A : Set (X →ᵇ ℝ) := range F
  have hA : ∀ (f : X →ᵇ ℝ) (x : X), f ∈ A → f x ∈ Icc (-M) M := by
    intro f x hf
    obtain ⟨n, rfl⟩ := hf
    exact abs_le.mp (hbound n x)
  have hLipA : ∀ f : A, LipschitzWith C (f.1 : X → ℝ) := by
    rintro ⟨f, ⟨n, rfl⟩⟩
    exact hLip n
  have hequi : Equicontinuous (fun f : A => (f.1 : X → ℝ)) :=
    (LipschitzWith.uniformEquicontinuous _ C hLipA).equicontinuous
  have hc := BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A hA hequi
  obtain ⟨g, _hg, φ, hφ, hlim⟩ := hc.tendsto_subseq
    (x := F) (fun n => subset_closure (mem_range_self n))
  have hpoint (x : X) : Tendsto (fun n => F (φ n) x) atTop (𝓝 (g x)) :=
    ((show Continuous (fun f : X →ᵇ ℝ => f x) from (by fun_prop)).tendsto g).comp hlim
  refine ⟨φ, g, hφ, hlim, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    exact le_of_tendsto ((hpoint x).dist (hpoint y))
      (Eventually.of_forall fun n => (hLip (φ n)).dist_le_mul x y)
  · intro x
    exact le_of_tendsto (hpoint x).abs (Eventually.of_forall fun n => hbound (φ n) x)

/-- The relative profile restricted to the compact unit depth interval. -/
noncomputable def relativeProfileMap (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Icc (0 : ℝ) 1 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => f x - f 0,
    (hf.sub continuous_const.continuousOn).domRestrict⟩

theorem relativeProfileMap_apply (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (x : Icc (0 : ℝ) 1) : relativeProfileMap f hf x = f x - f 0 := rfl

/-- The increment bounds of an exact density profile give a common Lipschitz
constant for its relative profile on the compact unit interval. -/
theorem relativeProfileMap_lipschitz (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hinc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      0 ≤ f t - f s ∧ f t - f s ≤ t - s) :
    LipschitzWith 1 (relativeProfileMap f hf) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |f x - f 0 - (f y - f 0)| ≤ (1 : ℝ) * |(x : ℝ) - y|
  rw [sub_sub_sub_cancel_right, one_mul]
  rcases le_total (x : ℝ) y with hxy | hyx
  · have h := hinc x y x.property.1 hxy y.property.2
    rw [abs_of_nonpos (by linarith : f x - f y ≤ 0), abs_of_nonpos (by linarith : (x : ℝ) - y ≤ 0)]
    linarith
  · have h := hinc y x y.property.1 hyx x.property.2
    rw [abs_of_nonneg h.1, abs_of_nonneg (by linarith : 0 ≤ (x : ℝ) - y)]
    exact h.2

/-- Relative monotone one-Lipschitz profiles have a uniformly convergent
subsequence even when their values at zero are unbounded. -/
theorem exists_uniform_relative_profile_subsequence (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, ContinuousOn (f n) (Icc (0 : ℝ) 1))
    (hinc : ∀ (n : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
      0 ≤ f n t - f n s ∧ f n t - f n s ≤ t - s) :
    ∃ (φ : ℕ → ℕ) (g : Icc (0 : ℝ) 1 →ᵇ ℝ), StrictMono φ ∧
      g ⟨0, by norm_num⟩ = 0 ∧
      (∀ x y : Icc (0 : ℝ) 1, (x : ℝ) ≤ y →
        0 ≤ g y - g x ∧ g y - g x ≤ (y : ℝ) - x) ∧
      TendstoUniformly (fun n (x : Icc (0 : ℝ) 1) => f (φ n) x - f (φ n) 0) g atTop := by
  let F (n : ℕ) := relativeProfileMap (f n) (hf n)
  have hLip : ∀ n, LipschitzWith 1 (F n) := fun n => relativeProfileMap_lipschitz _ _ (hinc n)
  have hbound : ∀ n x, |F n x| ≤ 1 := by
    intro n x
    have h := hinc n 0 x le_rfl x.property.1 x.property.2
    rw [relativeProfileMap_apply, abs_of_nonneg h.1]
    linarith [x.property.2]
  obtain ⟨φ, g, hφ, hlim, _hLip, _hbound⟩ := bounded_lipschitz_subsequence F 1 1 hLip hbound
  have hpoint (x : Icc (0 : ℝ) 1) : Tendsto (fun n => F (φ n) x) atTop (𝓝 (g x)) :=
    ((show Continuous (fun q : (Icc (0 : ℝ) 1 →ᵇ ℝ) => q x) from (by fun_prop)).tendsto g).comp hlim
  have hzero : g ⟨0, by norm_num⟩ = 0 := by
    apply tendsto_nhds_unique (hpoint ⟨0, by norm_num⟩)
    simpa only [F, relativeProfileMap_apply, sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  refine ⟨φ, g, hφ, hzero, ?_, ?_⟩
  · intro x y hxy
    have hdiff := (hpoint y).sub (hpoint x)
    have hinc' (n : ℕ) : 0 ≤ F (φ n) y - F (φ n) x ∧
        F (φ n) y - F (φ n) x ≤ (y : ℝ) - x := by
      simpa only [F, relativeProfileMap_apply, sub_sub_sub_cancel_right] using
        hinc (φ n) x y x.property.1 hxy y.property.2
    exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hdiff
        (Eventually.of_forall fun n => (hinc' n).1),
      le_of_tendsto_of_tendsto hdiff tendsto_const_nhds
        (Eventually.of_forall fun n => (hinc' n).2)⟩
  · exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim

/-- A real-variable limit profile, in the same form as the exact-problem input.
Its behavior outside the depth interval is immaterial. -/
theorem exists_uniform_relative_profile_limit (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, ContinuousOn (f n) (Icc (0 : ℝ) 1))
    (hinc : ∀ (n : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
      0 ≤ f n t - f n s ∧ f n t - f n s ≤ t - s) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ), StrictMono φ ∧
      ContinuousOn g (Icc (0 : ℝ) 1) ∧ g 0 = 0 ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        0 ≤ g t - g s ∧ g t - g s ≤ t - s) ∧
      TendstoUniformlyOn (fun n x => f (φ n) x - f (φ n) 0) g atTop (Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨φ, q, hφ, hq0, hqinc, hqunif⟩ := exists_uniform_relative_profile_subsequence f hf hinc
  let g : ℝ → ℝ := fun x => if hx : x ∈ Icc (0 : ℝ) 1 then q ⟨x, hx⟩ else 0
  have hg (x : Icc (0 : ℝ) 1) : g x = q x := by simp only [g, dite_eq_left x.property]
  have hfun : (Icc (0 : ℝ) 1).domRestrict g = (q : Icc (0 : ℝ) 1 → ℝ) := funext hg
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict, hfun]
    exact q.continuous
  refine ⟨φ, g, hφ, hcont, (hg ⟨0, by norm_num⟩).trans hq0, ?_, ?_⟩
  · intro s t hs hst ht
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, hst.trans ht⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨hs.trans hst, ht⟩
    rw [show g s = q ⟨s, hs'⟩ from hg ⟨s, hs'⟩,
      show g t = q ⟨t, ht'⟩ from hg ⟨t, ht'⟩]
    exact hqinc ⟨s, hs'⟩ ⟨t, ht'⟩ hst
  · apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
    change TendstoUniformly (fun n (x : Icc (0 : ℝ) 1) => f (φ n) x - f (φ n) 0)
      (fun x : Icc (0 : ℝ) 1 => g x) atTop
    simpa only [hg] using hqunif

end Submission.Lib.K4CoreTools


namespace Submission.Lib.K4CoreTools

open Set Filter
open scoped Topology BoundedContinuousFunction

/-- If every uniform limit of relative profiles has the critical endpoint cap
and no lower interior secant, the entire relative-profile sequence tends
uniformly to the critical line. All limits here are outer profile limits. -/
theorem relative_profiles_tendsto_linear_of_limit_caps (f : ℕ → ℝ → ℝ) (d : ℝ)
    (hf : ∀ n, ContinuousOn (f n) (Icc (0 : ℝ) 1))
    (hinc : ∀ (n : ℕ) (s t : ℝ), 0 ≤ s → s ≤ t → t ≤ 1 →
      0 ≤ f n t - f n s ∧ f n t - f n s ≤ t - s)
    (hlimits : ∀ (ns : ℕ → ℕ), Tendsto ns atTop atTop → ∀ g : ℝ → ℝ,
      ContinuousOn g (Icc (0 : ℝ) 1) → g 0 = 0 →
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        0 ≤ g t - g s ∧ g t - g s ≤ t - s) →
      TendstoUniformlyOn (fun n x => f (ns n) x - f (ns n) 0) g atTop (Icc (0 : ℝ) 1) →
      g 1 ≤ d ∧ ∀ a b : ℝ, 0 < a → a < b → b < 1 → d * (b - a) ≤ g b - g a) :
    TendstoUniformlyOn (fun n x => f n x - f n 0) (fun x => d * x) atTop (Icc (0 : ℝ) 1) := by
  let F (n : ℕ) := relativeProfileMap (f n) (hf n)
  let line : Icc (0 : ℝ) 1 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun x => d * (x : ℝ), by fun_prop⟩
  have hnorm : Tendsto F atTop (𝓝 line) := by
    apply Filter.tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, g, hms, hgcont, hg0, hginc, hgunif⟩ :=
      exists_uniform_relative_profile_limit (fun n => f (ns n)) (fun n => hf (ns n))
        (fun n => hinc (ns n))
    have hlimits' := hlimits (ns ∘ ms) (hns.comp hms.tendsto_atTop) g hgcont hg0 hginc hgunif
    have hgline : ∀ x ∈ Icc (0 : ℝ) 1, g x = d * x := by
      have hterminal : g 1 - g 0 ≤ d := by simpa only [hg0, sub_zero] using hlimits'.1
      intro x hx
      have h := profile_linear_of_interior_secant_lower g d hgcont hterminal hlimits'.2 x hx
      simpa only [hg0, sub_zero] using h
    have hrestrict : (fun x : Icc (0 : ℝ) 1 => g x) = (line : Icc (0 : ℝ) 1 → ℝ) := by
      funext x
      exact hgline x x.property
    have hsubunif := tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mp hgunif
    change TendstoUniformly
      (fun n (x : Icc (0 : ℝ) 1) => f (ns (ms n)) x - f (ns (ms n)) 0)
      (fun x : Icc (0 : ℝ) 1 => g x) atTop at hsubunif
    rw [hrestrict] at hsubunif
    refine ⟨ms, ?_⟩
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mpr hsubunif
  apply tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hnorm

end Submission.Lib.K4CoreTools


/-!
# Full native coefficient transport through a chart

The observed spatial map is extended by the unchanged hidden coordinate.
The forward coefficient matrix is upper block triangular, with coefficient
Jacobian `abs(det Q)^2/q^3`. This keeps coefficient-volume priors explicit.
-/

namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set
open scoped ENNReal

def chartSpatialMatrix (Q : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Q 0 0, Q 0 1, 0; Q 1 0, Q 1 1, 0; 0, 0, 1]

theorem det_chartSpatialMatrix (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (chartSpatialMatrix Q).det = Q.det := by
  simp [chartSpatialMatrix, Matrix.det_fin_three, Matrix.det_fin_two]

noncomputable def chartCoefficientBlockMatrix (t₀ q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (chartSpatialMatrix Q) (-(t₀ / q) • chartSpatialMatrix Q) 0
    (q⁻¹ • chartSpatialMatrix Q)

theorem det_chartCoefficientBlockMatrix (t₀ q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (chartCoefficientBlockMatrix t₀ q Q).det = Q.det ^ 2 / q ^ 3 := by
  rw [chartCoefficientBlockMatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul]
  simp only [Fintype.card_fin, det_chartSpatialMatrix, div_eq_mul_inv, inv_pow]
  ring

noncomputable def chartCoefficientMatrix (t₀ q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (chartCoefficientBlockMatrix t₀ q Q)

theorem det_chartCoefficientMatrix (t₀ q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (chartCoefficientMatrix t₀ q Q).det = Q.det ^ 2 / q ^ 3 := by
  rw [chartCoefficientMatrix, Matrix.det_reindex_self, det_chartCoefficientBlockMatrix]

noncomputable def chartCoefficientLinearEquiv (t₀ q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  Matrix.toLinearEquiv (Pi.basisFun ℝ (Fin 6)) (chartCoefficientMatrix t₀ q Q)
    (isUnit_iff_ne_zero.mpr (by
      rw [det_chartCoefficientMatrix]
      exact div_ne_zero (pow_ne_zero _ hQ) (pow_ne_zero _ hq)))

theorem det_chartCoefficientLinearEquiv (t₀ q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    LinearMap.det (chartCoefficientLinearEquiv t₀ q Q hq hQ).toLinearMap =
      Q.det ^ 2 / q ^ 3 := by
  change LinearMap.det (Matrix.toLin (Pi.basisFun ℝ (Fin 6)) (Pi.basisFun ℝ (Fin 6))
    (chartCoefficientMatrix t₀ q Q)) = _
  rw [LinearMap.det_toLin, det_chartCoefficientMatrix]

/-- The affine forward map from normalized to original native coefficients. -/
noncomputable def chartCoefficientEquiv (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    (Fin 6 → ℝ) ≃ᵐ (Fin 6 → ℝ) :=
  affineObservationEquiv (chartCoefficientLinearEquiv t₀ q Q hq hQ)
    ![c 0, c 1, 0, u 0, u 1, 0]

/-- The exact six-dimensional Haar Jacobian for normalization of the prior. -/
theorem map_chartCoefficientEquiv_symm (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : 0 < q) (hQ : Q.det ≠ 0) :
    (volume : Measure (Fin 6 → ℝ)).map (chartCoefficientEquiv t₀ q c u Q hq.ne' hQ).symm =
      ENNReal.ofReal (|Q.det| ^ 2 / q ^ 3) • volume := by
  rw [chartCoefficientEquiv, map_affineObservationEquiv_symm,
    det_chartCoefficientLinearEquiv, abs_div, abs_pow, abs_pow, abs_of_pos hq]

/-- The coefficient map in the frozen six-coordinate order. -/
theorem chartCoefficientLinearEquiv_apply (t₀ q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) (x : Fin 6 → ℝ) :
    chartCoefficientLinearEquiv t₀ q Q hq hQ x =
      ![Q 0 0 * x 0 + Q 0 1 * x 1 - (t₀ / q) * (Q 0 0 * x 3 + Q 0 1 * x 4),
        Q 1 0 * x 0 + Q 1 1 * x 1 - (t₀ / q) * (Q 1 0 * x 3 + Q 1 1 * x 4),
        x 2 - (t₀ / q) * x 5,
        (Q 0 0 * x 3 + Q 0 1 * x 4) / q,
        (Q 1 0 * x 3 + Q 1 1 * x 4) / q,
        x 5 / q] := by
  change (chartCoefficientMatrix t₀ q Q).mulVec x = _
  ext i
  fin_cases i <;>
    simp [chartCoefficientMatrix, chartCoefficientBlockMatrix, chartSpatialMatrix,
      Matrix.reindex, Matrix.fromBlocks, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, finSumFinEquiv, Fin.addCases] <;> ring


/-- Explicit affine forward coordinates, preserving the native coefficient order. -/
theorem chartCoefficientEquiv_apply (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0)
    (x : Fin 6 → ℝ) :
    chartCoefficientEquiv t₀ q c u Q hq hQ x =
      ![c 0 + Q 0 0 * x 0 + Q 0 1 * x 1 - (t₀ / q) * (Q 0 0 * x 3 + Q 0 1 * x 4),
        c 1 + Q 1 0 * x 0 + Q 1 1 * x 1 - (t₀ / q) * (Q 1 0 * x 3 + Q 1 1 * x 4),
        x 2 - (t₀ / q) * x 5,
        u 0 + (Q 0 0 * x 3 + Q 0 1 * x 4) / q,
        u 1 + (Q 1 0 * x 3 + Q 1 1 * x 4) / q,
        x 5 / q] := by
  rw [chartCoefficientEquiv, affineObservationEquiv_apply, chartCoefficientLinearEquiv_apply]
  ext i
  fin_cases i <;> simp <;> ring

/-- The unobserved index is retained while the six real coefficients change. -/
noncomputable def chartNativeEquiv (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    Coefficients ≃ᵐ Coefficients :=
  (MeasurableEquiv.refl ℕ).prodCongr (chartCoefficientEquiv t₀ q c u Q hq hQ)

/-- Native trajectories agree exactly with the physical chart map at the rescaled time. -/
theorem trajectoryPoint_chartNativeEquiv (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0)
    (l : Coefficients) (τ : ℝ) :
    trajectoryPoint (chartNativeEquiv t₀ q c u Q hq hQ l) (t₀ + q * τ) =
      ![t₀ + q * τ,
        c 0 + (t₀ + q * τ) * u 0 + Q 0 0 * (l.2 0 + τ * l.2 3) +
          Q 0 1 * (l.2 1 + τ * l.2 4),
        c 1 + (t₀ + q * τ) * u 1 + Q 1 0 * (l.2 0 + τ * l.2 3) +
          Q 1 1 * (l.2 1 + τ * l.2 4),
        l.2 2 + τ * l.2 5] := by
  change trajectoryPoint (l.1, chartCoefficientEquiv t₀ q c u Q hq hQ l.2) _ = _
  rw [chartCoefficientEquiv_apply]
  ext i
  fin_cases i <;> simp [trajectoryPoint] <;> field_simp [hq] <;> ring

/-- The coefficient and continuous observation transformations form the same chart. -/
theorem baseObservation_chartNativeEquiv (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0)
    (l : Coefficients) (τ : ℝ) :
    baseObservation (chartNativeEquiv t₀ q c u Q hq hQ l, t₀ + q * τ) =
      chartBaseEquiv t₀ q c u Q hq hQ (baseObservation (l, τ)) := by
  rw [baseObservation, trajectoryPoint_chartNativeEquiv, chartBaseEquiv_apply]
  simp [baseObservation, trajectoryPoint]

/-- Hidden coordinates, and hence hidden bins, retain exactly their original values. -/
theorem pureObservation_chartNativeEquiv (t₀ q B a : ℝ)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) (l : Coefficients) (τ : ℝ) :
    pureObservation B a (chartNativeEquiv t₀ q c u Q hq hQ l, t₀ + q * τ) =
      ((chartBaseEquiv t₀ q c u Q hq hQ).prodCongr (MeasurableEquiv.refl ℤ))
        (pureObservation B a (l, τ)) := by
  apply Prod.ext
  · exact baseObservation_chartNativeEquiv t₀ q c u Q hq hQ l τ
  · change ⌊B * trajectoryPoint _ _ 3 / a⌋ = ⌊B * trajectoryPoint l τ 3 / a⌋
    rw [trajectoryPoint_chartNativeEquiv]
    rfl


set_option maxRecDepth 4096 in
/-- Restricting a component commutes with its exact chart normalization. -/
theorem map_restrict_chartCoefficientEquiv_symm (t₀ q : ℝ)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (S : Set (Fin 6 → ℝ)) :
    (volume.restrict S).map (chartCoefficientEquiv t₀ q c u Q hq.ne' hQ).symm =
      ENNReal.ofReal (|Q.det| ^ 2 / q ^ 3) •
        volume.restrict ((chartCoefficientEquiv t₀ q c u Q hq.ne' hQ) ⁻¹' S) := by
  let e := chartCoefficientEquiv t₀ q c u Q hq.ne' hQ
  calc
    (volume.restrict S).map e.symm = (volume.map e.symm).restrict (e ⁻¹' S) := by
      rw [e.symm.restrict_map]
      have hpre : e.symm ⁻¹' (e ⁻¹' S) = S :=
        e.symm_preimage_preimage S
      rw [hpre]
    _ = _ := by rw [map_chartCoefficientEquiv_symm t₀ q c u Q hq hQ, Measure.restrict_smul]

/-- A coefficient-volume component keeps its natural-number label. -/
theorem map_component_chartNativeEquiv_symm (t₀ q : ℝ)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (i : ℕ) (S : Set (Fin 6 → ℝ)) :
    ((volume.restrict S).map (fun x => (i, x))).map
        (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm =
      ENNReal.ofReal (|Q.det| ^ 2 / q ^ 3) •
        (volume.restrict ((chartCoefficientEquiv t₀ q c u Q hq.ne' hQ) ⁻¹' S)).map
          (fun x => (i, x)) := by
  have hi : Measurable (fun x : Fin 6 → ℝ => (i, x)) := measurable_const.prodMk measurable_id
  rw [Measure.map_map (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm.measurable hi]
  change (volume.restrict S).map
    ((fun x => (i, x)) ∘ (chartCoefficientEquiv t₀ q c u Q hq.ne' hQ).symm) = _
  rw [← Measure.map_map hi (chartCoefficientEquiv t₀ q c u Q hq.ne' hQ).symm.measurable,
    map_restrict_chartCoefficientEquiv_symm t₀ q c u Q hq hQ, Measure.map_smul _ hi.aemeasurable]

/-- Normalization preserves the finite coefficient-volume prior representation,
with an explicit ordinary real height for every component. -/
theorem map_finite_prior_chartNativeEquiv_symm {h : ℕ} (t₀ q : ℝ)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (i : Fin h → ℕ)
    (a : Fin h → ℝ) (ha : ∀ j, 0 ≤ a j) (S : Fin h → Set (Fin 6 → ℝ)) :
    (∑ j, ENNReal.ofReal (a j) • (volume.restrict (S j)).map (fun x => (i j, x))).map
        (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm =
      ∑ j, ENNReal.ofReal (a j * (|Q.det| ^ 2 / q ^ 3)) •
        (volume.restrict ((chartCoefficientEquiv t₀ q c u Q hq.ne' hQ) ⁻¹' S j)).map
          (fun x => (i j, x)) := by
  rw [Measure.map_finset_sum' (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm.measurable.aemeasurable]
  apply Finset.sum_congr rfl
  intro j _
  rw [Measure.map_smul _ (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm.measurable.aemeasurable,
    map_component_chartNativeEquiv_symm t₀ q c u Q hq hQ, smul_smul, ENNReal.ofReal_mul (ha j)]

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open MvPolynomial

noncomputable def matrixAffinePolynomials {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    MvPolynomial (Fin m) ℝ := C (b i) + ∑ j, C (M i j) * X j

theorem totalDegree_matrixAffinePolynomials_le_one {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (i : Fin n) :
    (matrixAffinePolynomials M b i).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp only [totalDegree_C]; omega
  · apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)

theorem eval_matrixAffinePolynomials {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ) (x : Fin m → ℝ) :
    (fun i => eval x (matrixAffinePolynomials M b i)) = M.mulVec x + b := by
  ext i
  simp only [matrixAffinePolynomials, map_add, map_sum, map_mul, eval_C, eval_X,
    Matrix.mulVec, dotProduct, Pi.add_apply]
  ring

end Submission.Lib.K4CoreTools.Framework


/-!
# Velocity-bin overlap under a general planar affine map

Entries bounded by a natural number `K` give at most `(4K+3)^2` possible image
bins above each unit planar bin. The same statement applied to an inverse
matrix gives the reverse overlap bound.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set

noncomputable def integerFloorNeighborhood (R : ℕ) (z : ℝ) : Finset ℤ :=
  Finset.Icc (⌊z⌋ - (R + 1 : ℕ)) (⌊z⌋ + (R + 1 : ℕ))

theorem card_integerFloorNeighborhood (R : ℕ) (z : ℝ) :
    (integerFloorNeighborhood R z).card = 2 * R + 3 := by
  rw [integerFloorNeighborhood, Int.card_Icc]
  omega

theorem floor_mem_integerFloorNeighborhood (R : ℕ) (x z : ℝ) (h : |x - z| ≤ R) :
    ⌊x⌋ ∈ integerFloorNeighborhood R z := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  apply Finset.mem_Icc.mpr
  constructor
  · apply Int.le_floor.mpr
    push_cast
    linarith [Int.floor_le z]
  · have htop : ⌊x⌋ < ⌊z⌋ + (R + 1 : ℕ) + 1 := by
      apply Int.floor_lt.mpr
      push_cast
      linarith [Int.lt_floor_add_one z]
    omega

/-- A bound on each matrix entry controls the image of a unit velocity cell. -/
theorem matrix_unit_bin_error_le (M : Matrix (Fin 2) (Fin 2) ℝ) (K : ℕ)
    (hM : ∀ i j, |M i j| ≤ K) (x : Fin 2 → ℝ) (i : Fin 2) :
    |M.mulVec x i - M.mulVec (fun j => (⌊x j⌋ : ℝ)) i| ≤ 2 * K := by
  have hfrac (j : Fin 2) : |x j - (⌊x j⌋ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith [Int.lt_floor_add_one (x j)]
  have hterm (j : Fin 2) : |M i j * (x j - (⌊x j⌋ : ℝ))| ≤ K := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hfrac j) (abs_nonneg _)).trans
      (by simpa only [mul_one] using hM i j)
  have heq : M.mulVec x i - M.mulVec (fun j => (⌊x j⌋ : ℝ)) i =
      M i 0 * (x 0 - (⌊x 0⌋ : ℝ)) + M i 1 * (x 1 - (⌊x 1⌋ : ℝ)) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith [hterm 0, hterm 1])

noncomputable def matrixRebinCandidates (M : Matrix (Fin 2) (Fin 2) ℝ)
    (b : Fin 2 → ℝ) (K : ℕ) (k : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  ((integerFloorNeighborhood (2 * K) (M.mulVec (fun j => (k j : ℝ)) 0 + b 0)).product
    (integerFloorNeighborhood (2 * K) (M.mulVec (fun j => (k j : ℝ)) 1 + b 1))).image
      (fun p => ![p.1, p.2])

theorem card_matrixRebinCandidates (M : Matrix (Fin 2) (Fin 2) ℝ)
    (b : Fin 2 → ℝ) (K : ℕ) (k : Fin 2 → ℤ) :
    (matrixRebinCandidates M b K k).card ≤ (4 * K + 3) ^ 2 := by
  unfold matrixRebinCandidates
  apply Finset.card_image_le.trans
  simp [Finset.card_product, card_integerFloorNeighborhood, pow_two,
    show 2 * (2 * K) + 3 = 4 * K + 3 by omega]

theorem mem_matrixRebinCandidates_iff (M : Matrix (Fin 2) (Fin 2) ℝ)
    (b : Fin 2 → ℝ) (K : ℕ) (k l : Fin 2 → ℤ) :
    l ∈ matrixRebinCandidates M b K k ↔ ∀ i,
      l i ∈ integerFloorNeighborhood (2 * K) (M.mulVec (fun j => (k j : ℝ)) i + b i) := by
  constructor
  · intro hl
    obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp hl
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    rw [← heq]
    intro i
    fin_cases i
    · exact hu
    · exact hv
  · intro h
    apply Finset.mem_image.mpr
    refine ⟨(l 0, l 1), Finset.mem_product.mpr ⟨h 0, h 1⟩, ?_⟩
    ext i
    fin_cases i <;> rfl

theorem matrix_rebin_mem_candidates (M : Matrix (Fin 2) (Fin 2) ℝ)
    (b : Fin 2 → ℝ) (K : ℕ) (hM : ∀ i j, |M i j| ≤ K) (x : Fin 2 → ℝ) :
    (fun i => ⌊M.mulVec x i + b i⌋) ∈
      matrixRebinCandidates M b K (fun i => ⌊x i⌋) := by
  apply (mem_matrixRebinCandidates_iff _ _ _ _ _).mpr
  intro i
  apply floor_mem_integerFloorNeighborhood
  simpa only [Nat.cast_mul, Nat.cast_ofNat, add_sub_add_right_eq_sub] using
    matrix_unit_bin_error_le M K hM x i

/-- The inverse ambiguity has the same bound when the inverse entries do. -/
theorem matrix_rebin_inverse_mem_candidates (M L : Matrix (Fin 2) (Fin 2) ℝ)
    (hinv : ∀ x, L.mulVec (M.mulVec x) = x) (b : Fin 2 → ℝ) (K : ℕ)
    (hL : ∀ i j, |L i j| ≤ K) (x : Fin 2 → ℝ) :
    (fun i => ⌊x i⌋) ∈ matrixRebinCandidates L (-(L.mulVec b)) K
      (fun i => ⌊M.mulVec x i + b i⌋) := by
  have h := matrix_rebin_mem_candidates L (-(L.mulVec b)) K hL (M.mulVec x + b)
  have heq : (fun i => ⌊L.mulVec (M.mulVec x + b) i + (-L.mulVec b) i⌋) =
      (fun i => ⌊x i⌋) := by
    funext i
    rw [Matrix.mulVec_add, hinv]
    simp
  rwa [heq] at h

end Submission.Lib.K4CoreTools.Framework


/-!
# Density comparison for general affine changes of planar velocity bins

Matrices and translations may depend on the exact retained base observation.
A common bound for the matrix and inverse entries controls both ambiguities,
so the original-law comparison does not charge the number of retained worlds.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory
open scoped ENNReal

noncomputable def matrixCandidateRelation {X : Type*}
    (M : X → Matrix (Fin 2) (Fin 2) ℝ) (b : X → Fin 2 → ℝ) (K : ℕ) :
    Set ((X × (Fin 2 → ℤ)) × (Fin 2 → ℤ)) :=
  {p | p.2 ∈ matrixRebinCandidates (M p.1.1) (b p.1.1) K p.1.2}

theorem measurableSet_matrixCandidateRelation {X : Type*} [MeasurableSpace X]
    (M : X → Matrix (Fin 2) (Fin 2) ℝ) (b : X → Fin 2 → ℝ) (K : ℕ)
    (hM : Measurable M) (hb : Measurable b) :
    MeasurableSet (matrixCandidateRelation M b K) := by
  have heq : matrixCandidateRelation M b K = ⋂ i : Fin 2,
      {p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) |
        p.2 i ∈ integerFloorNeighborhood (2 * K)
          ((M p.1.1).mulVec (fun j => (p.1.2 j : ℝ)) i + b p.1.1 i)} := by
    ext p
    simp only [matrixCandidateRelation, mem_ofPred_eq, mem_iInter,
      mem_matrixRebinCandidates_iff]
  rw [heq]
  apply MeasurableSet.iInter
  intro i
  simp only [integerFloorNeighborhood, Finset.mem_Icc]
  have hf : Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) =>
      ⌊(M p.1.1).mulVec (fun j => (p.1.2 j : ℝ)) i + b p.1.1 i⌋) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have hn : Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) => p.2 i) := by fun_prop
  exact (measurableSet_le (hf.sub_const _) hn).inter (measurableSet_le hn (hf.add_const _))

noncomputable def matrixRebinRelation {X : Type*}
    (M L : X → Matrix (Fin 2) (Fin 2) ℝ) (b : X → Fin 2 → ℝ) (K : ℕ) :
    Set ((X × (Fin 2 → ℤ)) × (Fin 2 → ℤ)) :=
  {p | p.2 ∈ matrixRebinCandidates (M p.1.1) (b p.1.1) K p.1.2 ∧
    p.1.2 ∈ matrixRebinCandidates (L p.1.1) (-((L p.1.1).mulVec (b p.1.1))) K p.2}

theorem measurableSet_matrixRebinRelation {X : Type*} [MeasurableSpace X]
    (M L : X → Matrix (Fin 2) (Fin 2) ℝ) (b : X → Fin 2 → ℝ) (K : ℕ)
    (hM : Measurable M) (hL : Measurable L) (hb : Measurable b) :
    MeasurableSet (matrixRebinRelation M L b K) := by
  have hb' : Measurable (fun x => -((L x).mulVec (b x))) := by
    apply Measurable.of_eval
    intro i
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have hreverse : MeasurableSet {p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) |
      p.1.2 ∈ matrixRebinCandidates (L p.1.1) (-((L p.1.1).mulVec (b p.1.1))) K p.2} :=
    (measurableSet_matrixCandidateRelation L _ K hL hb').preimage
      (show Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) =>
        ((p.1.1, p.2), p.1.2)) by fun_prop)
  exact (measurableSet_matrixCandidateRelation M b K hM hb).inter hreverse

/-- Exact observation laws and a two-sided original-law density comparison for
base-dependent planar affine maps and their inverses. -/
theorem exists_matrix_rebin_density_comparison {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → Fin 2 → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν)
    (M L : X → Matrix (Fin 2) (Fin 2) ℝ) (b : X → Fin 2 → ℝ) (K : ℕ)
    (hM : Measurable M) (hL : Measurable L) (hb : Measurable b)
    (hMb : ∀ z i j, |M z i j| ≤ K) (hLb : ∀ z i j, |L z i j| ≤ K)
    (hinv : ∀ z x, (L z).mulVec ((M z).mulVec x) = x) :
    ∃ f : X × (Fin 2 → ℤ) → ENNReal, ∃ h : X × (Fin 2 → ℤ) → ENNReal,
      Measurable f ∧ Measurable h ∧
      μ.map (fun s => (base s, fun j => ⌊v s j⌋)) = (ν.prod Measure.count).withDensity f ∧
      μ.map (fun s => (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)) =
        (ν.prod Measure.count).withDensity h ∧
      ∀ ε : ENNReal,
        μ {s | h (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋) <
            ε * f (base s, fun j => ⌊v s j⌋) ∨
          f (base s, fun j => ⌊v s j⌋) <
            ε * h (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)} ≤
          ε * (2 * ((4 * K + 3) ^ 2 : ℕ)) * μ univ := by
  have hold : Measurable (fun s : A => fun j => ⌊v s j⌋) := by fun_prop
  have hnew : Measurable (fun s : A => fun j =>
      ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋) := by
    apply Measurable.of_eval
    intro j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have hsupport : ∀ᵐ s ∂μ,
      ((base s, fun j => ⌊v s j⌋), fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋) ∈
        matrixRebinRelation M L b K := by
    apply Filter.Eventually.of_forall
    intro s
    exact ⟨matrix_rebin_mem_candidates _ _ K (hMb _) _,
      matrix_rebin_inverse_mem_candidates _ _ (hinv _) _ K (hLb _) _⟩
  have hleft (p : X × (Fin 2 → ℤ)) : ∃ S : Finset (Fin 2 → ℤ),
      S.card ≤ (4 * K + 3) ^ 2 ∧ ∀ c ∉ S, (p, c) ∉ matrixRebinRelation M L b K := by
    exact ⟨matrixRebinCandidates (M p.1) (b p.1) K p.2,
      card_matrixRebinCandidates _ _ _ _, fun _ hc hrel => hc hrel.1⟩
  have hright (p : X × (Fin 2 → ℤ)) : ∃ S : Finset (Fin 2 → ℤ),
      S.card ≤ (4 * K + 3) ^ 2 ∧ ∀ c ∉ S, ((p.1, c), p.2) ∉ matrixRebinRelation M L b K := by
    exact ⟨matrixRebinCandidates (L p.1) (-((L p.1).mulVec (b p.1))) K p.2,
      card_matrixRebinCandidates _ _ _ _, fun _ hc hrel => hc hrel.2⟩
  have h := exists_rebin_density_comparison μ ν base _ _ hbase hold hnew hac
    (matrixRebinRelation M L b K) (measurableSet_matrixRebinRelation M L b K hM hL hb)
    hsupport ((4 * K + 3) ^ 2) ((4 * K + 3) ^ 2) hleft hright
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, two_mul] using h


/-- The comparison is independent of the chosen exact density representatives. -/
theorem matrix_rebin_density_comparison_of_laws {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → Fin 2 → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν)
    (M L : X → Matrix (Fin 2) (Fin 2) ℝ) (b : X → Fin 2 → ℝ) (K : ℕ)
    (hM : Measurable M) (hL : Measurable L) (hb : Measurable b)
    (hMb : ∀ z i j, |M z i j| ≤ K) (hLb : ∀ z i j, |L z i j| ≤ K)
    (hinv : ∀ z x, (L z).mulVec ((M z).mulVec x) = x)
    (f h : X × (Fin 2 → ℤ) → ENNReal) (hf : Measurable f) (hh : Measurable h)
    (hflaw : μ.map (fun s => (base s, fun j => ⌊v s j⌋)) = (ν.prod Measure.count).withDensity f)
    (hhlaw : μ.map (fun s => (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)) =
      (ν.prod Measure.count).withDensity h) (ε : ENNReal) :
    μ {s | h (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋) <
        ε * f (base s, fun j => ⌊v s j⌋) ∨
      f (base s, fun j => ⌊v s j⌋) <
        ε * h (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)} ≤
      ε * (2 * ((4 * K + 3) ^ 2 : ℕ)) * μ univ := by
  obtain ⟨f₀, h₀, hf₀, hh₀, hflaw₀, hhlaw₀, hbound⟩ :=
    exists_matrix_rebin_density_comparison μ ν base v hbase hv hac M L b K
      hM hL hb hMb hLb hinv
  have hold : Measurable (fun s : A => (base s, fun j : Fin 2 => ⌊v s j⌋)) := by fun_prop
  have hnew : Measurable (fun s : A => (base s,
      fun j : Fin 2 => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)) := by
    apply hbase.prodMk
    apply Measurable.of_eval
    intro j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have heqf := observed_density_ae_eq μ (ν.prod Measure.count) _ hold f f₀ hf hf₀ hflaw hflaw₀
  have heqh := observed_density_ae_eq μ (ν.prod Measure.count) _ hnew h h₀ hh hh₀ hhlaw hhlaw₀
  have heq :
      μ {s | h (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋) <
          ε * f (base s, fun j => ⌊v s j⌋) ∨
        f (base s, fun j => ⌊v s j⌋) <
          ε * h (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)} =
      μ {s | h₀ (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋) <
          ε * f₀ (base s, fun j => ⌊v s j⌋) ∨
        f₀ (base s, fun j => ⌊v s j⌋) <
          ε * h₀ (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)} := by
    apply measure_congr
    filter_upwards [heqf, heqh] with s hs ht
    simp only [hs, ht]
  rw [heq]
  exact hbound ε

end Submission.Lib.K4CoreTools.Framework


/-!
# Original product priors through a complete chart

Changing the time coordinate contributes exactly the block length `q`.
Normalizing the selected incidence law by `q*prior` leaves the coefficient
prior normalized by its assigned prior mass, with no conditioning on success.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory
open scoped ENNReal

noncomputable def chartTimeEquiv (t₀ q : ℝ) (hq : q ≠ 0) : ℝ ≃ᵐ ℝ where
  toFun τ := t₀ + q * τ
  invFun t := (t - t₀) / q
  left_inv τ := by dsimp; field_simp [hq]; ring
  right_inv t := by dsimp; field_simp [hq]; ring
  measurable_toFun := by change Measurable (fun τ : ℝ => t₀ + q * τ); fun_prop
  measurable_invFun := by change Measurable (fun t : ℝ => (t - t₀) / q); fun_prop

theorem chartTimeEquiv_apply (t₀ q : ℝ) (hq : q ≠ 0) (τ : ℝ) :
    chartTimeEquiv t₀ q hq τ = t₀ + q * τ := rfl

theorem chartTimeEquiv_symm_apply (t₀ q : ℝ) (hq : q ≠ 0) (t : ℝ) :
    (chartTimeEquiv t₀ q hq).symm t = (t - t₀) / q := rfl

theorem map_chartTimeEquiv_symm (t₀ q : ℝ) (hq : 0 < q) :
    (volume : Measure ℝ).map (chartTimeEquiv t₀ q hq.ne').symm =
      ENNReal.ofReal q • volume := by
  have hcomp : (fun t : ℝ => (t - t₀) / q) =
      (fun t => q⁻¹ * t) ∘ (fun t => t - t₀) := by
    funext t
    simp [div_eq_mul_inv, mul_comm]
  have hsub : Measurable (fun t : ℝ => t - t₀) := by fun_prop
  have hmul : Measurable (fun t : ℝ => q⁻¹ * t) := by fun_prop
  change volume.map (fun t : ℝ => (t - t₀) / q) = _
  rw [hcomp, ← Measure.map_map hmul hsub,
    (measurePreserving_sub_right volume t₀).map_eq,
    Real.map_volume_mul_left (inv_ne_zero hq.ne'), inv_inv, abs_of_pos hq]

/-- The forward coefficient-time map from normalized to original incidences. -/
noncomputable def chartIncidenceEquiv (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    (Coefficients × ℝ) ≃ᵐ (Coefficients × ℝ) :=
  (chartNativeEquiv t₀ q c u Q hq hQ).prodCongr (chartTimeEquiv t₀ q hq)

/-- The time Jacobian multiplies the pushed original coefficient prior exactly. -/
theorem map_chartIncidenceEquiv_symm (ν : Measure Coefficients) [SFinite ν]
    (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) :
    (ν.prod volume).map (chartIncidenceEquiv t₀ q c u Q hq.ne' hQ).symm =
      ENNReal.ofReal q •
        ((ν.map (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm).prod volume) := by
  change (ν.prod volume).map (Prod.map (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm
    (chartTimeEquiv t₀ q hq.ne').symm) = _
  rw [← Measure.map_prod_map ν volume (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm.measurable
    (chartTimeEquiv t₀ q hq.ne').symm.measurable,
    map_chartTimeEquiv_symm t₀ q hq, Measure.prod_smul_right]

set_option maxRecDepth 4096 in
/-- Selection remains restriction of the transported original product law. -/
theorem map_selected_chartIncidenceEquiv_symm (ν : Measure Coefficients) [SFinite ν]
    (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (F : Set (Coefficients × ℝ)) :
    ((ν.prod volume).restrict F).map (chartIncidenceEquiv t₀ q c u Q hq.ne' hQ).symm =
      ENNReal.ofReal q •
        (((ν.map (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm).prod volume).restrict
          ((chartIncidenceEquiv t₀ q c u Q hq.ne' hQ) ⁻¹' F)) := by
  let e := chartIncidenceEquiv t₀ q c u Q hq.ne' hQ
  calc
    ((ν.prod volume).restrict F).map e.symm =
        ((ν.prod volume).map e.symm).restrict (e ⁻¹' F) := by
      rw [e.symm.restrict_map]
      have hpre : e.symm ⁻¹' (e ⁻¹' F) = F :=
        e.symm_preimage_preimage F
      rw [hpre]
    _ = _ := by rw [map_chartIncidenceEquiv_symm ν t₀ q c u Q hq hQ, Measure.restrict_smul]

/-- The original assigned prior budget cancels only the time Jacobian.
The transported coefficient prior retains its own assigned normalization. -/
theorem normalized_selected_chart_prior (ν : Measure Coefficients) [SFinite ν]
    (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (prior : ENNReal) (F : Set (Coefficients × ℝ)) :
    ((ENNReal.ofReal q * prior)⁻¹ • (ν.prod volume).restrict F).map
        (chartIncidenceEquiv t₀ q c u Q hq.ne' hQ).symm =
      ((prior⁻¹ • ν.map (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm).prod volume).restrict
        ((chartIncidenceEquiv t₀ q c u Q hq.ne' hQ) ⁻¹' F) := by
  have hcancel : (ENNReal.ofReal q * prior)⁻¹ * ENNReal.ofReal q = prior⁻¹ := by
    have h := block_density_normalization (ENNReal.ofReal q) 1 prior
      (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top
    simpa only [mul_one, one_div, div_eq_mul_inv, mul_comm] using h
  rw [Measure.map_smul _ (chartIncidenceEquiv t₀ q c u Q hq.ne' hQ).symm.measurable.aemeasurable,
    map_selected_chartIncidenceEquiv_symm ν t₀ q c u Q hq hQ, smul_smul, hcancel,
    Measure.prod_smul_left, Measure.restrict_smul]


/-- The normalized selected law stays below the normalized original product prior. -/
theorem normalized_selected_chart_prior_le (ν : Measure Coefficients) [SFinite ν]
    (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (prior : ENNReal) (F : Set (Coefficients × ℝ)) :
    ((ENNReal.ofReal q * prior)⁻¹ • (ν.prod volume).restrict F).map
        (chartIncidenceEquiv t₀ q c u Q hq.ne' hQ).symm ≤
      (prior⁻¹ • ν.map (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm).prod volume := by
  rw [normalized_selected_chart_prior ν t₀ q c u Q hq hQ]
  exact Measure.restrict_le_self

/-- Normalization retains the original successful mass divided by its assigned budget. -/
theorem normalized_selected_chart_mass (ν : Measure Coefficients)
    (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) (prior : ENNReal) (F : Set (Coefficients × ℝ)) :
    (((ENNReal.ofReal q * prior)⁻¹ • (ν.prod volume).restrict F).map
      (chartIncidenceEquiv t₀ q c u Q hq hQ).symm) univ =
        (ENNReal.ofReal q * prior)⁻¹ * (ν.prod volume) F := by
  rw [Measure.map_apply (chartIncidenceEquiv t₀ q c u Q hq hQ).symm.measurable MeasurableSet.univ]
  simp


/-- Dividing the transported assigned coefficient prior by its original mass
gives a probability prior. -/
theorem normalized_chart_prior_probability (ν : Measure Coefficients) [IsFiniteMeasure ν]
    (hν : ν univ ≠ 0) (t₀ q : ℝ) (c u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    IsProbabilityMeasure ((ν univ)⁻¹ •
      ν.map (chartNativeEquiv t₀ q c u Q hq hQ).symm) := by
  constructor
  rw [Measure.smul_apply,
    Measure.map_apply (chartNativeEquiv t₀ q c u Q hq hQ).symm.measurable MeasurableSet.univ,
    Set.preimage_univ, smul_eq_mul, ENNReal.inv_mul_cancel hν (measure_ne_top ν univ)]

end Submission.Lib.K4CoreTools.Framework


namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set
open scoped ENNReal

noncomputable def chartSlopeMatrix (q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ := q⁻¹ • chartSpatialMatrix Q

theorem det_chartSlopeMatrix (q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (chartSlopeMatrix q Q).det = Q.det / q ^ 3 := by
  rw [chartSlopeMatrix, Matrix.det_smul, det_chartSpatialMatrix]
  simp [div_eq_mul_inv, inv_pow, mul_comm]

noncomputable def chartSlopeLinearEquiv (q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Matrix.toLinearEquiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (chartSlopeMatrix q Q) (isUnit_iff_ne_zero.mpr (by
      rw [det_chartSlopeMatrix]
      exact div_ne_zero hQ (pow_ne_zero _ hq)))

theorem det_chartSlopeLinearEquiv (q : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    LinearMap.det (chartSlopeLinearEquiv q Q hq hQ).toLinearMap = Q.det / q ^ 3 := by
  change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (chartSlopeMatrix q Q)) = _
  rw [LinearMap.det_toLin, det_chartSlopeMatrix]

noncomputable def chartSlopeEquiv (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  affineObservationEquiv (chartSlopeLinearEquiv q Q hq hQ) (WithLp.toLp 2 ![u 0, u 1, 0])

theorem chartSlopeEquiv_apply (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : q ≠ 0) (hQ : Q.det ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    chartSlopeEquiv q u Q hq hQ x = WithLp.toLp 2
      ![u 0 + (Q 0 0 * x 0 + Q 0 1 * x 1) / q,
        u 1 + (Q 1 0 * x 0 + Q 1 1 * x 1) / q, x 2 / q] := by
  rw [chartSlopeEquiv, affineObservationEquiv_apply]
  change Matrix.toEuclideanLin (chartSlopeMatrix q Q) x + _ = _
  ext i
  fin_cases i <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, chartSlopeMatrix,
      chartSpatialMatrix, dotProduct, Fin.sum_univ_succ] <;> ring

theorem map_chartSlopeEquiv_symm (q : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (hq : 0 < q) (hQ : Q.det ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).map (chartSlopeEquiv q u Q hq.ne' hQ).symm =
      ENNReal.ofReal (|Q.det| / q ^ 3) • volume := by
  rw [chartSlopeEquiv, map_affineObservationEquiv_symm, det_chartSlopeLinearEquiv,
    abs_div, abs_pow, abs_of_pos hq]

end Submission.Lib.K4CoreTools.Framework


/-!
# Observation densities of the actual normalized incidence law

This connects the exact coefficient-time transport with the base observation
Jacobian. The resulting density is `abs(det Q)/prior` times the old density,
with the unchanged hidden bin retained as a discrete label.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory
open scoped ENNReal

theorem pureObservation_ratio_congr (B a B' a' : ℝ) (h : B / a = B' / a')
    (p : Coefficients × ℝ) : pureObservation B a p = pureObservation B' a' p := by
  apply Prod.ext
  · rfl
  · change ⌊B * trajectoryPoint p.1 p.2 3 / a⌋ = ⌊B' * trajectoryPoint p.1 p.2 3 / a'⌋
    congr 1
    calc
      _ = (B / a) * trajectoryPoint p.1 p.2 3 := by ring
      _ = (B' / a') * trajectoryPoint p.1 p.2 3 := by rw [h]
      _ = _ := by ring

theorem pureObservation_chartIncidenceEquiv (t₀ q B a : ℝ)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) (p : Coefficients × ℝ) :
    pureObservation B a (chartIncidenceEquiv t₀ q c u Q hq hQ p) =
      ((chartBaseEquiv t₀ q c u Q hq hQ).prodCongr (MeasurableEquiv.refl ℤ))
        (pureObservation B a p) :=
  pureObservation_chartNativeEquiv t₀ q B a c u Q hq hQ p.1 p.2

theorem pureObservation_chartIncidenceEquiv_symm (t₀ q B a : ℝ)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : q ≠ 0) (hQ : Q.det ≠ 0) (p : Coefficients × ℝ) :
    pureObservation B a ((chartIncidenceEquiv t₀ q c u Q hq hQ).symm p) =
      ((chartBaseEquiv t₀ q c u Q hq hQ).prodCongr (MeasurableEquiv.refl ℤ)).symm
        (pureObservation B a p) := by
  apply ((chartBaseEquiv t₀ q c u Q hq hQ).prodCongr (MeasurableEquiv.refl ℤ)).injective
  rw [MeasurableEquiv.apply_symm_apply]
  have h := pureObservation_chartIncidenceEquiv t₀ q B a c u Q hq hQ
    ((chartIncidenceEquiv t₀ q c u Q hq hQ).symm p)
  simpa only [MeasurableEquiv.apply_symm_apply] using h.symm

/-- Exact density of the selected incidence law formed from the normalized
original coefficient prior. The normalization uses its assigned budget. -/
theorem normalized_selected_chart_pure_density (ν : Measure Coefficients) [SFinite ν]
    (F : Set (Coefficients × ℝ)) (B a t₀ q : ℝ)
    (c u : EuclideanSpace ℝ (Fin 2)) (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hq : 0 < q) (hQ : Q.det ≠ 0) (prior : ENNReal)
    (ρ : ObservationSpace → ENNReal) (hρ : Measurable ρ)
    (hlaw : ((ν.prod volume).restrict F).map (pureObservation B a) =
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod Measure.count).withDensity ρ) :
    (((prior⁻¹ • ν.map (chartNativeEquiv t₀ q c u Q hq.ne' hQ).symm).prod volume).restrict
      ((chartIncidenceEquiv t₀ q c u Q hq.ne' hQ) ⁻¹' F)).map (pureObservation B a) =
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod Measure.count).withDensity
        (fun y => (ENNReal.ofReal |Q.det| / prior) *
          ρ (((chartBaseEquiv t₀ q c u Q hq.ne' hQ).prodCongr (MeasurableEquiv.refl ℤ)) y)) := by
  let e := chartIncidenceEquiv t₀ q c u Q hq.ne' hQ
  let g := (chartBaseEquiv t₀ q c u Q hq.ne' hQ).prodCongr (MeasurableEquiv.refl ℤ)
  have hobs := measurable_pureObservation B a
  have hcomp : pureObservation B a ∘ e.symm = g.symm ∘ pureObservation B a := by
    funext p
    exact pureObservation_chartIncidenceEquiv_symm t₀ q B a c u Q hq.ne' hQ p
  rw [← normalized_selected_chart_prior ν t₀ q c u Q hq hQ prior F]
  change (((ENNReal.ofReal q * prior)⁻¹ • (ν.prod volume).restrict F).map e.symm).map
    (pureObservation B a) = _
  rw [Measure.map_map hobs e.symm.measurable, hcomp,
    ← Measure.map_map g.symm.measurable hobs,
    Measure.map_smul _ hobs.aemeasurable, hlaw]
  exact normalized_chart_observation_density t₀ q c u Q hq hQ prior ρ hρ

end Submission.Lib.K4CoreTools.Framework


/- Adapted from original code of this LOT tree, obligation o006, session x0154, commit 9f91b43, Submission/Obl/k4_core/TypicalDensity.lean, as integrated and maintained on x0006. -/

/-!
# Typical densities under restriction and normalization

The comparison step in Lemmas a01:density-operations and a01:homogenization.
The underlying restriction estimate is an input here; this module converts it,
uniform bounds for the old density, and subpower normalization losses into the
power-small exceptional sets required by the exact-problem interface.
-/

namespace Submission.Lib.K4CoreTools

open Set Filter MeasureTheory
open scoped Topology ENNReal

/-- A varying nonnegative quantity is bounded by a fixed negative power,
eventually. -/
def IsPowerSmall (N : ℕ → ℝ) (a : ℕ → ℝ≥0∞) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, a k ≤ ENNReal.ofReal (N k ^ (-c))

theorem IsPowerSmall.mono {N : ℕ → ℝ} {a b : ℕ → ℝ≥0∞}
    (ha : IsPowerSmall N a) (hba : ∀ᶠ k in atTop, b k ≤ a k) : IsPowerSmall N b := by
  obtain ⟨c, hc, hbound⟩ := ha
  exact ⟨c, hc, (hba.and hbound).mono fun _ h => h.1.trans h.2⟩

/-- Adding finitely many power-small exceptional masses still gives a power-small
exceptional mass. -/
theorem IsPowerSmall.add {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {a b : ℕ → ℝ≥0∞} (ha : IsPowerSmall N a) (hb : IsPowerSmall N b) :
    IsPowerSmall N (fun k => a k + b k) := by
  obtain ⟨c, hc, ha⟩ := ha
  obtain ⟨d, hd, hb⟩ := hb
  let e : ℝ := min c d
  have he : 0 < e := lt_min hc hd
  have hetop : ∀ᶠ k in atTop, 2 ≤ N k ^ (e / 2) :=
    ((tendsto_rpow_atTop (by positivity : 0 < e / 2)).comp hN).eventually
      (eventually_ge_atTop 2)
  refine ⟨e / 2, by positivity, ?_⟩
  filter_upwards [ha, hb, hetop, hN.eventually (eventually_ge_atTop 1)]
    with k hak hbk he₂ hNk
  have hNpos : 0 < N k := by linarith
  have hc' : N k ^ (-c) ≤ N k ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hNk (neg_le_neg (min_le_left _ _))
  have hd' : N k ^ (-d) ≤ N k ^ (-e) :=
    Real.rpow_le_rpow_of_exponent_le hNk (neg_le_neg (min_le_right _ _))
  calc
    a k + b k ≤ ENNReal.ofReal (N k ^ (-e)) + ENNReal.ofReal (N k ^ (-e)) :=
      add_le_add (hak.trans (ENNReal.ofReal_le_ofReal hc'))
        (hbk.trans (ENNReal.ofReal_le_ofReal hd'))
    _ = ENNReal.ofReal (2 * N k ^ (-e)) := by
      rw [two_mul, ENNReal.ofReal_add (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _)]
    _ ≤ ENNReal.ofReal (N k ^ (-(e / 2))) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        2 * N k ^ (-e) ≤ N k ^ (e / 2) * N k ^ (-e) :=
          mul_le_mul_of_nonneg_right he₂ (Real.rpow_nonneg hNpos.le _)
        _ = N k ^ (-(e / 2)) := by
          rw [← Real.rpow_add hNpos]
          congr 1
          ring

/-- A density has a fixed logarithmic exponent outside a power-small exceptional
set, for every fixed positive tolerance. Measures and state spaces may vary. -/
def HasTypicalDensity {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (μ : (k : ℕ) → Measure (α k))
    (g : (k : ℕ) → α k → ℝ≥0∞) (e : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
    μ k {x | g k x < ENNReal.ofReal (N k ^ (-e - τ)) ∨
      ENNReal.ofReal (N k ^ (-e + τ)) < g k x} ≤ ENNReal.ofReal (N k ^ (-c))

/-- A fixed exponent for the old density persists for the current density when
small relative densities have the restriction bound and normalization is subpower.
This also allows the upper bound to grow by that normalization factor. -/
theorem hasTypicalDensity_of_comparison {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (μ : (k : ℕ) → Measure (α k))
    (old current : (k : ℕ) → α k → ℝ≥0∞) (e : ℝ)
    (K : ℕ → ℝ)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    (hold : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᵐ x ∂μ k,
      ENNReal.ofReal (N k ^ (-e - ε)) ≤ old k x ∧
        old k x ≤ ENNReal.ofReal (N k ^ (-e + ε)))
    (hupper : ∀ k, ∀ᵐ x ∂μ k, current k x ≤ ENNReal.ofReal (K k) * old k x)
    (hdrop : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      μ k {x | current k x < ENNReal.ofReal (N k ^ (-ε)) * old k x} ≤
        ENNReal.ofReal (N k ^ (-ε) * K k)) :
    HasTypicalDensity N μ current e := by
  intro τ hτ
  have hτ₃ : 0 < τ / 3 := by positivity
  have hτ₆ : 0 < τ / 6 := by positivity
  refine ⟨τ / 6, hτ₆, ?_⟩
  filter_upwards [hold (τ / 3) hτ₃, hK (τ / 3) hτ₃, hK (τ / 6) hτ₆,
    hdrop (τ / 3) hτ₃] with k holdk hK₃ hK₆ hdropk
  have hNk : 0 < N k := by linarith [hN k]
  have hlow : ENNReal.ofReal (N k ^ (-e - τ)) ≤
      ENNReal.ofReal (N k ^ (-(τ / 3))) * ENNReal.ofReal (N k ^ (-e - τ / 3)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hNk.le _), ← Real.rpow_add hNk]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))
  have hhigh : ENNReal.ofReal (N k ^ (τ / 3)) * ENNReal.ofReal (N k ^ (-e + τ / 3)) ≤
      ENNReal.ofReal (N k ^ (-e + τ)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hNk.le _), ← Real.rpow_add hNk]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))
  have hincl : ∀ᵐ x ∂μ k,
      (current k x < ENNReal.ofReal (N k ^ (-e - τ)) ∨
        ENNReal.ofReal (N k ^ (-e + τ)) < current k x) →
      current k x < ENNReal.ofReal (N k ^ (-(τ / 3))) * old k x := by
    filter_upwards [holdk, hupper k] with x hx hcur hbad
    rcases hbad with hbad | hbad
    · exact hbad.trans_le (hlow.trans (mul_le_mul' le_rfl hx.1))
    · have hu : current k x ≤ ENNReal.ofReal (N k ^ (-e + τ)) :=
        hcur.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hK₃) hx.2).trans hhigh)
      exact (not_lt_of_ge hu hbad).elim
  calc
    μ k {x | current k x < ENNReal.ofReal (N k ^ (-e - τ)) ∨
        ENNReal.ofReal (N k ^ (-e + τ)) < current k x} ≤
        μ k {x | current k x < ENNReal.ofReal (N k ^ (-(τ / 3))) * old k x} :=
      measure_mono_ae hincl
    _ ≤ ENNReal.ofReal (N k ^ (-(τ / 3)) * K k) := hdropk
    _ ≤ ENNReal.ofReal (N k ^ (-(τ / 6))) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        N k ^ (-(τ / 3)) * K k ≤ N k ^ (-(τ / 3)) * N k ^ (τ / 6) :=
          mul_le_mul_of_nonneg_left hK₆ (Real.rpow_nonneg hNk.le _)
        _ = N k ^ (-(τ / 6)) := by
          rw [← Real.rpow_add hNk]
          congr 1
          ring

/-- Nested observations extend typical density exponents from any dense depth grid
to every depth. Continuity of the limiting profile supplies arbitrarily close
bracketing exponents; only two exceptional sets are used for each depth/tolerance. -/
theorem hasTypicalDensity_of_dense_antitone {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (hN₁ : ∀ k, 1 ≤ N k) (hN : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (α k))
    (g : ℝ → (k : ℕ) → α k → ℝ≥0∞) (f : ℝ → ℝ) (hf : Continuous f)
    (grid : Set ℝ) (hgrid : Dense grid)
    (htypical : ∀ r ∈ grid, HasTypicalDensity N μ (g r) (f r))
    (hmono : ∀ r s : ℝ, r ≤ s → ∀ k, ∀ᵐ x ∂μ k, g s k x ≤ g r k x) :
    ∀ r : ℝ, HasTypicalDensity N μ (g r) (f r) := by
  intro r τ hτ
  have hτ₂ : 0 < τ / 2 := by positivity
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := r)) (τ / 2) hτ₂
  obtain ⟨lo, hloGrid, hlo⟩ := hgrid.exists_between (show r - δ < r by linarith)
  obtain ⟨hi, hhiGrid, hhi⟩ := hgrid.exists_between (show r < r + δ by linarith)
  have hfl : |f lo - f r| < τ / 2 := by
    simpa only [Real.dist_eq] using hfδ (show dist lo r < δ by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlo.2)]
      linarith [hlo.1])
  have hfh : |f hi - f r| < τ / 2 := by
    simpa only [Real.dist_eq] using hfδ (show dist hi r < δ by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hhi.1)]
      linarith [hhi.2])
  let bad : ℝ → (k : ℕ) → Set (α k) := fun q k =>
    {x | g q k x < ENNReal.ofReal (N k ^ (-f q - τ / 2)) ∨
      ENNReal.ofReal (N k ^ (-f q + τ / 2)) < g q k x}
  have hsmallLo : IsPowerSmall N (fun k => μ k (bad lo k)) := htypical lo hloGrid (τ / 2) hτ₂
  have hsmallHi : IsPowerSmall N (fun k => μ k (bad hi k)) := htypical hi hhiGrid (τ / 2) hτ₂
  apply (hsmallLo.add hN hsmallHi).mono
  apply Eventually.of_forall
  intro k
  have hset : ∀ᵐ x ∂μ k,
      (g r k x < ENNReal.ofReal (N k ^ (-f r - τ)) ∨
        ENNReal.ofReal (N k ^ (-f r + τ)) < g r k x) →
      x ∈ bad lo k ∪ bad hi k := by
    filter_upwards [hmono lo r hlo.2.le k, hmono r hi hhi.1.le k] with x hxlo hxhi hbad
    by_cases hxl : x ∈ bad lo k
    · exact Or.inl hxl
    by_cases hxh : x ∈ bad hi k
    · exact Or.inr hxh
    simp only [bad, mem_ofPred_eq, not_or, not_lt] at hxl hxh
    have hlow : ENNReal.ofReal (N k ^ (-f r - τ)) ≤
        ENNReal.ofReal (N k ^ (-f hi - τ / 2)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le (hN₁ k)
      linarith [(abs_lt.mp hfh).2]
    have hhigh : ENNReal.ofReal (N k ^ (-f lo + τ / 2)) ≤
        ENNReal.ofReal (N k ^ (-f r + τ)) := by
      apply ENNReal.ofReal_le_ofReal
      apply Real.rpow_le_rpow_of_exponent_le (hN₁ k)
      linarith [(abs_lt.mp hfl).1]
    rcases hbad with hbad | hbad
    · exact (not_lt_of_ge (hlow.trans (hxh.1.trans hxhi)) hbad).elim
    · exact (not_lt_of_ge (hxlo.trans (hxl.2.trans hhigh)) hbad).elim
  exact (measure_mono_ae (μ := μ k) (t := bad lo k ∪ bad hi k)
    (s := {x | g r k x < ENNReal.ofReal (N k ^ (-f r - τ)) ∨
      ENNReal.ofReal (N k ^ (-f r + τ)) < g r k x}) hset).trans (measure_union_le _ _)

end Submission.Lib.K4CoreTools


/-!
# Arithmetic and changes of law for typical density exponents

Ratios subtract exponents. A pullback whose measure is dominated by a subpower
multiple of the original law preserves every typical exponent. Both statements
allow varying measured state spaces and arbitrary density representatives.
-/

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory Filter
open scoped ENNReal

/-- Multiplying a power-small error by a subpower budget leaves it power-small. -/
theorem IsPowerSmall.mul_subpower {N : ℕ → ℝ} {err : ℕ → ENNReal}
    (hN : ∀ k, 0 < N k) (herr : IsPowerSmall N err) (K : ℕ → ENNReal)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ ENNReal.ofReal (N k ^ ε)) :
    IsPowerSmall N (fun k => K k * err k) := by
  obtain ⟨c, hc, hbound⟩ := herr
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hbound, hK (c / 2) (by positivity)] with k hk hKk
  calc
    K k * err k ≤ ENNReal.ofReal (N k ^ (c / 2)) * ENNReal.ofReal (N k ^ (-c)) :=
      mul_le_mul' hKk hk
    _ = ENNReal.ofReal (N k ^ (-(c / 2))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hN k).le _), ← Real.rpow_add (hN k)]
      congr 2
      ring

/-- Relative profile exponents are obtained by dividing by the birth density. -/
theorem HasTypicalDensity.div {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k) (hNt : Tendsto N atTop atTop)
    {μ : (k : ℕ) → Measure (α k)} {f g : (k : ℕ) → α k → ENNReal} {e d : ℝ}
    (hf : HasTypicalDensity N μ f e) (hg : HasTypicalDensity N μ g d) :
    HasTypicalDensity N μ (fun k x => f k x / g k x) (e - d) := by
  intro τ hτ
  have hsmall := IsPowerSmall.add hNt (hf (τ / 2) (by positivity))
    (hg (τ / 2) (by positivity))
  apply hsmall.mono
  apply Eventually.of_forall
  intro k
  have hlo : ENNReal.ofReal (N k ^ (-(e - d) - τ)) =
      ENNReal.ofReal (N k ^ (-e - τ / 2)) / ENNReal.ofReal (N k ^ (-d + τ / 2)) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (hN k) _), ← Real.rpow_sub (hN k)]
    congr 2
    ring
  have hhi : ENNReal.ofReal (N k ^ (-(e - d) + τ)) =
      ENNReal.ofReal (N k ^ (-e + τ / 2)) / ENNReal.ofReal (N k ^ (-d - τ / 2)) := by
    rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos (hN k) _), ← Real.rpow_sub (hN k)]
    congr 2
    ring
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_contra hbad
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hbad
  have hlow : ENNReal.ofReal (N k ^ (-(e - d) - τ)) ≤ f k x / g k x := by
    rw [hlo]
    exact ENNReal.div_le_div hbad.1.1 hbad.2.2
  have hhigh : f k x / g k x ≤ ENNReal.ofReal (N k ^ (-(e - d) + τ)) := by
    rw [hhi]
    exact ENNReal.div_le_div hbad.1.2 hbad.2.1
  exact hx.elim (fun h => (not_lt_of_ge hlow h).elim) (fun h => (not_lt_of_ge hhigh h).elim)

/-- Typicality transfers through a measurable change of state whose pushed
measure is bounded by a subpower multiple of the old law. -/
theorem HasTypicalDensity.pullback_of_subpower_domination {α β : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSpace (β k)]
    {N : ℕ → ℝ} (hN : ∀ k, 0 < N k)
    {μ : (k : ℕ) → Measure (β k)} {ν : (k : ℕ) → Measure (α k)}
    (T : (k : ℕ) → α k → β k) (hT : ∀ k, Measurable (T k))
    (K : ℕ → ENNReal)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ ENNReal.ofReal (N k ^ ε))
    (hdom : ∀ k, (ν k).map (T k) ≤ K k • μ k)
    {g : (k : ℕ) → β k → ENNReal} {e : ℝ} (hg : HasTypicalDensity N μ g e) :
    HasTypicalDensity N ν (fun k x => g k (T k x)) e := by
  intro τ hτ
  have hsmall := IsPowerSmall.mul_subpower hN (hg τ hτ) K hK
  apply hsmall.mono
  apply Eventually.of_forall
  intro k
  let S : Set (β k) := {x | g k x < ENNReal.ofReal (N k ^ (-e - τ)) ∨
    ENNReal.ofReal (N k ^ (-e + τ)) < g k x}
  change ν k (T k ⁻¹' S) ≤ K k * μ k S
  exact (Measure.le_map_apply (hT k).aemeasurable S).trans (hdom k S)

end Submission.Lib.K4CoreTools


/-!
# Typical density exponents under finite-overlap rebinning

A two-sided ratio estimate outside power-small mass preserves the density
exponent. This applies to overlapping observation meshes even when neither
observation refines the other.
-/

namespace Submission.Lib.K4CoreTools

open Set Filter MeasureTheory
open scoped ENNReal

/-- A negative power times an arbitrary subpower ENNReal budget is power-small. -/
theorem isPowerSmall_of_subpower_relative_bound
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (K : ℕ → ENNReal)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ ENNReal.ofReal (N k ^ ε))
    (error : ℝ → ℕ → ENNReal)
    (herror : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      error ε k ≤ ENNReal.ofReal (N k ^ (-ε)) * K k) :
    ∀ ε : ℝ, 0 < ε → IsPowerSmall N (error ε) := by
  intro ε hε
  refine ⟨ε / 2, by positivity, ?_⟩
  filter_upwards [herror ε hε, hK (ε / 2) (by positivity)] with k hk hKk
  have hNpos : 0 < N k := by linarith [hN k]
  calc
    error ε k ≤ ENNReal.ofReal (N k ^ (-ε)) * ENNReal.ofReal (N k ^ (ε / 2)) :=
      hk.trans (mul_le_mul' le_rfl hKk)
    _ = ENNReal.ofReal (N k ^ (-(ε / 2))) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _), ← Real.rpow_add hNpos]
      congr 2
      ring

/-- Typical density exponents do not depend on null changes of density values. -/
theorem HasTypicalDensity.congr_ae {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] {N : ℕ → ℝ} {μ : (k : ℕ) → Measure (α k)}
    {g h : (k : ℕ) → α k → ENNReal} {e : ℝ}
    (htyp : HasTypicalDensity N μ g e) (heq : ∀ k, g k =ᵐ[μ k] h k) :
    HasTypicalDensity N μ h e := by
  intro τ hτ
  obtain ⟨c, hc, htail⟩ := htyp τ hτ
  refine ⟨c, hc, htail.mono fun k hk => ?_⟩
  convert hk using 1
  apply measure_congr
  filter_upwards [heq k] with x hx
  simp only [hx]

/-- Two-sided comparisons up to every fixed power, outside power-small mass,
preserve the typical density exponent. -/
theorem hasTypicalDensity_of_two_sided_ratio {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (α k))
    (old current : (k : ℕ) → α k → ENNReal) (e : ℝ)
    (htyp : HasTypicalDensity N μ old e)
    (hratio : ∀ ε : ℝ, 0 < ε → IsPowerSmall N
      (fun k => μ k {x | current k x < ENNReal.ofReal (N k ^ (-ε)) * old k x ∨
        old k x < ENNReal.ofReal (N k ^ (-ε)) * current k x})) :
    HasTypicalDensity N μ current e := by
  intro τ hτ
  have hδ : 0 < τ / 3 := by positivity
  let O (k : ℕ) : Set (α k) :=
    {x | old k x < ENNReal.ofReal (N k ^ (-e - τ / 3)) ∨
      ENNReal.ofReal (N k ^ (-e + τ / 3)) < old k x}
  let R (k : ℕ) : Set (α k) :=
    {x | current k x < ENNReal.ofReal (N k ^ (-(τ / 3))) * old k x ∨
      old k x < ENNReal.ofReal (N k ^ (-(τ / 3))) * current k x}
  have hO : IsPowerSmall N (fun k => μ k (O k)) := htyp (τ / 3) hδ
  have hR : IsPowerSmall N (fun k => μ k (R k)) := hratio (τ / 3) hδ
  apply (hO.add hNt hR).mono
  apply Eventually.of_forall
  intro k
  have hNpos : 0 < N k := by linarith [hN k]
  have hincl : {x | current k x < ENNReal.ofReal (N k ^ (-e - τ)) ∨
      ENNReal.ofReal (N k ^ (-e + τ)) < current k x} ⊆ O k ∪ R k := by
    intro x hbad
    by_cases ho : x ∈ O k
    · exact Or.inl ho
    by_cases hr : x ∈ R k
    · exact Or.inr hr
    simp only [O, mem_ofPred_eq, not_or, not_lt] at ho
    simp only [R, mem_ofPred_eq, not_or, not_lt] at hr
    have hlow : ENNReal.ofReal (N k ^ (-e - τ)) ≤ current k x := by
      calc
        _ ≤ ENNReal.ofReal (N k ^ (-(τ / 3))) *
            ENNReal.ofReal (N k ^ (-e - τ / 3)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _), ← Real.rpow_add hNpos]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))
        _ ≤ _ := (mul_le_mul' le_rfl ho.1).trans hr.1
    have hε0 : ENNReal.ofReal (N k ^ (-(τ / 3))) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hNpos _)
    have hεtop : ENNReal.ofReal (N k ^ (-(τ / 3))) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hinv : (ENNReal.ofReal (N k ^ (-(τ / 3))))⁻¹ =
        ENNReal.ofReal (N k ^ (τ / 3)) := by
      rw [Real.rpow_neg hNpos.le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hNpos _), inv_inv]
    have hhigh : current k x ≤ ENNReal.ofReal (N k ^ (-e + τ)) := by
      calc
        current k x = (ENNReal.ofReal (N k ^ (-(τ / 3))))⁻¹ *
            (ENNReal.ofReal (N k ^ (-(τ / 3))) * current k x) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε0 hεtop, one_mul]
        _ ≤ (ENNReal.ofReal (N k ^ (-(τ / 3))))⁻¹ *
            ENNReal.ofReal (N k ^ (-e + τ / 3)) :=
          mul_le_mul' le_rfl (hr.2.trans ho.2)
        _ ≤ _ := by
          rw [hinv, ← ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _), ← Real.rpow_add hNpos]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))
    exact (hbad.elim (fun h => (not_lt_of_ge hlow h).elim)
      (fun h => (not_lt_of_ge hhigh h).elim))
  exact (measure_mono hincl).trans (measure_union_le _ _)

/-- A finite-overlap rebin estimate with a subpower original-mass budget is
sufficient to preserve typical density exponents. -/
theorem hasTypicalDensity_of_subpower_rebin {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (α k))
    (old current : (k : ℕ) → α k → ENNReal) (e : ℝ)
    (htyp : HasTypicalDensity N μ old e) (K : ℕ → ENNReal)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ ENNReal.ofReal (N k ^ ε))
    (hbound : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      μ k {x | current k x < ENNReal.ofReal (N k ^ (-ε)) * old k x ∨
        old k x < ENNReal.ofReal (N k ^ (-ε)) * current k x} ≤
          ENNReal.ofReal (N k ^ (-ε)) * K k) :
    HasTypicalDensity N μ current e :=
  hasTypicalDensity_of_two_sided_ratio N hN hNt μ old current e htyp
    (isPowerSmall_of_subpower_relative_bound N hN K hK _ hbound)

/-- Subpower losses remain subpower after the crop's positive-power change of base. -/
theorem subpower_bound_rpow_base {N K : ℕ → ℝ} (hN : ∀ k, 0 < N k)
    (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ N k ^ ε)
    {L : ℝ} (hL : 0 < L) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, K k ≤ (N k ^ L) ^ ε := by
  intro ε hε
  filter_upwards [hK (L * ε) (mul_pos hL hε)] with k hk
  rwa [Real.rpow_mul (hN k).le] at hk

/-- Changing the asymptotic base from `N` to `N^L` divides each exceptional-mass
exponent by `L`. -/
theorem IsPowerSmall.rpow_base {N : ℕ → ℝ} {a : ℕ → ENNReal}
    (ha : IsPowerSmall N a) (hN : ∀ k, 0 < N k) {L : ℝ} (hL : 0 < L) :
    IsPowerSmall (fun k => N k ^ L) a := by
  obtain ⟨c, hc, htail⟩ := ha
  refine ⟨c / L, div_pos hc hL, htail.mono fun k hk => ?_⟩
  have heq : (N k ^ L) ^ (-(c / L)) = N k ^ (-c) := by
    rw [← Real.rpow_mul (hN k).le]
    congr 1
    field_simp
  rwa [heq]

/-- The crop's new asymptotic scale `N^L` changes a density exponent `e` to `e/L`.
This is an exact statement, without any change to the incidence measure. -/
theorem HasTypicalDensity.rpow_base {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] {N : ℕ → ℝ} {μ : (k : ℕ) → Measure (α k)}
    {g : (k : ℕ) → α k → ENNReal} {e : ℝ}
    (htyp : HasTypicalDensity N μ g e) (hN : ∀ k, 0 < N k) {L : ℝ} (hL : 0 < L) :
    HasTypicalDensity (fun k => N k ^ L) μ g (e / L) := by
  intro τ hτ
  have htol : 0 < L * τ := mul_pos hL hτ
  have hold : IsPowerSmall N (fun k => μ k
      {x | g k x < ENNReal.ofReal (N k ^ (-e - L * τ)) ∨
        ENNReal.ofReal (N k ^ (-e + L * τ)) < g k x}) := htyp (L * τ) htol
  have hnew := hold.rpow_base hN hL
  apply hnew.mono
  apply Eventually.of_forall
  intro k
  have hlo : (N k ^ L) ^ (-(e / L) - τ) = N k ^ (-e - L * τ) := by
    rw [← Real.rpow_mul (hN k).le]
    congr 1
    field_simp
  have hhi : (N k ^ L) ^ (-(e / L) + τ) = N k ^ (-e + L * τ) := by
    rw [← Real.rpow_mul (hN k).le]
    congr 1
    field_simp
  rw [hlo, hhi]

end Submission.Lib.K4CoreTools


/-!
# Preservation of typical exponents for actual planar velocity bins

A connected version of the finite-overlap estimate, applied to any exact density
representatives and the original finite incidence measures.
-/

namespace Submission.Lib.K4CoreTools.Framework

open MeasureTheory Set Filter
open scoped ENNReal

/-- Replacing `floor(v)` by `floor(a*v+b)` preserves the typical density exponent
when the mesh scales differ by at most two and the original mass is at most one. -/
theorem hasTypicalDensity_of_planar_rebin {A X : ℕ → Type*}
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (X k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (A k)) [∀ k, IsFiniteMeasure (μ k)]
    (ν : (k : ℕ) → Measure (X k)) [∀ k, SigmaFinite (ν k)]
    (base : (k : ℕ) → A k → X k) (v : (k : ℕ) → A k → Fin 2 → ℝ)
    (hbase : ∀ k, Measurable (base k)) (hv : ∀ k, Measurable (v k))
    (hac : ∀ k, (μ k).map (base k) ≪ ν k)
    (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (ha2 : ∀ k, a k ≤ 2) (hainv : ∀ k, (a k)⁻¹ ≤ 2)
    (b : ℕ → Fin 2 → ℝ)
    (f h : (k : ℕ) → X k × (Fin 2 → ℤ) → ENNReal)
    (hf : ∀ k, Measurable (f k)) (hh : ∀ k, Measurable (h k))
    (hflaw : ∀ k, (μ k).map (fun s => (base k s, fun j => ⌊v k s j⌋)) =
      ((ν k).prod Measure.count).withDensity (f k))
    (hhlaw : ∀ k, (μ k).map (fun s => (base k s, fun j => ⌊a k * v k s j + b k j⌋)) =
      ((ν k).prod Measure.count).withDensity (h k))
    (hmass : ∀ k, μ k univ ≤ 1) (e : ℝ)
    (htyp : HasTypicalDensity N μ (fun k s => f k (base k s, fun j => ⌊v k s j⌋)) e) :
    HasTypicalDensity N μ
      (fun k s => h k (base k s, fun j => ⌊a k * v k s j + b k j⌋)) e := by
  apply hasTypicalDensity_of_subpower_rebin N hN hNt μ _ _ e htyp (fun _ => 18)
  · intro ε hε
    have hlarge : ∀ᶠ k in atTop, (18 : ℝ) ≤ N k ^ ε :=
      ((tendsto_rpow_atTop hε).comp hNt).eventually (eventually_ge_atTop 18)
    filter_upwards [hlarge] with k hk
    simpa using ENNReal.ofReal_le_ofReal hk
  · intro ε _hε
    apply Eventually.of_forall
    intro k
    have h := planar_rebin_density_comparison_of_laws (μ k) (ν k) (base k) (v k)
      (hbase k) (hv k) (hac k) (ha k) (ha2 k) (hainv k) (b k) (f k) (h k)
      (hf k) (hh k) (hflaw k) (hhlaw k) (ENNReal.ofReal (N k ^ (-ε)))
    calc
      _ ≤ ENNReal.ofReal (N k ^ (-ε)) * 18 * μ k univ := h
      _ ≤ ENNReal.ofReal (N k ^ (-ε)) * 18 * 1 := mul_le_mul' le_rfl (hmass k)
      _ = _ := by rw [mul_one]

/-- Allowing a world-dependent translation, replacing `floor(v)` by `floor(a*v+b)` preserves the typical density exponent
when the mesh scales differ by at most two and the original mass is at most one. -/
theorem hasTypicalDensity_of_parametric_planar_rebin {A X : ℕ → Type*}
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (X k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (A k)) [∀ k, IsFiniteMeasure (μ k)]
    (ν : (k : ℕ) → Measure (X k)) [∀ k, SigmaFinite (ν k)]
    (base : (k : ℕ) → A k → X k) (v : (k : ℕ) → A k → Fin 2 → ℝ)
    (hbase : ∀ k, Measurable (base k)) (hv : ∀ k, Measurable (v k))
    (hac : ∀ k, (μ k).map (base k) ≪ ν k)
    (a : ℕ → ℝ) (ha : ∀ k, 0 < a k) (ha2 : ∀ k, a k ≤ 2) (hainv : ∀ k, (a k)⁻¹ ≤ 2)
    (b : (k : ℕ) → X k → Fin 2 → ℝ) (hb : ∀ k, Measurable (b k))
    (f h : (k : ℕ) → X k × (Fin 2 → ℤ) → ENNReal)
    (hf : ∀ k, Measurable (f k)) (hh : ∀ k, Measurable (h k))
    (hflaw : ∀ k, (μ k).map (fun s => (base k s, fun j => ⌊v k s j⌋)) =
      ((ν k).prod Measure.count).withDensity (f k))
    (hhlaw : ∀ k, (μ k).map (fun s => (base k s, fun j => ⌊a k * v k s j + b k (base k s) j⌋)) =
      ((ν k).prod Measure.count).withDensity (h k))
    (hmass : ∀ k, μ k univ ≤ 1) (e : ℝ)
    (htyp : HasTypicalDensity N μ (fun k s => f k (base k s, fun j => ⌊v k s j⌋)) e) :
    HasTypicalDensity N μ
      (fun k s => h k (base k s, fun j => ⌊a k * v k s j + b k (base k s) j⌋)) e := by
  apply hasTypicalDensity_of_subpower_rebin N hN hNt μ _ _ e htyp (fun _ => 18)
  · intro ε hε
    have hlarge : ∀ᶠ k in atTop, (18 : ℝ) ≤ N k ^ ε :=
      ((tendsto_rpow_atTop hε).comp hNt).eventually (eventually_ge_atTop 18)
    filter_upwards [hlarge] with k hk
    simpa using ENNReal.ofReal_le_ofReal hk
  · intro ε _hε
    apply Eventually.of_forall
    intro k
    have h := parametric_planar_rebin_density_comparison_of_laws (μ k) (ν k) (base k) (v k)
      (hbase k) (hv k) (hac k) (ha k) (ha2 k) (hainv k) (b k) (hb k) (f k) (h k)
      (hf k) (hh k) (hflaw k) (hhlaw k) (ENNReal.ofReal (N k ^ (-ε)))
    calc
      _ ≤ ENNReal.ofReal (N k ^ (-ε)) * 18 * μ k univ := h
      _ ≤ ENNReal.ofReal (N k ^ (-ε)) * 18 * 1 := mul_le_mul' le_rfl (hmass k)
      _ = _ := by rw [mul_one]

end Submission.Lib.K4CoreTools.Framework


/-!
# Measurable images of native observation maps

Countable labels whose fibers preserve sigma compactness can be adjoined to a
continuous observation without losing sigma compactness of images. This applies
to the hidden and velocity floor bins.

The closed/open slicing helpers are adapted from this LOT tree, obligation o118,
session x0400, commit e02697f,
Submission/Obl/k4_extremal_profile_setup/SigmaFormat.lean. The observation-image
and native-coordinate lemmas below are original extensions by x0006.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set

theorem sigmaCompact_inter_closed {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsSigmaCompact s) (ht : IsClosed t) : IsSigmaCompact (s ∩ t) := by
  obtain ⟨K, hK, hKs⟩ := hs
  rw [← hKs, iUnion_inter]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun n => (hK n).inter_right ht)

theorem sigmaCompact_inter_open {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {s t : Set X} (hs : IsSigmaCompact s) (ht : IsOpen t) : IsSigmaCompact (s ∩ t) := by
  obtain ⟨U, hU, htU⟩ := isGδ_iff_eq_iInter_nat.mp ht.isClosed_compl.isGδ
  have heq : t = ⋃ n, (U n)ᶜ := by rw [← compl_iInter, ← htU, compl_compl]
  rw [heq, inter_iUnion]
  exact isSigmaCompact_iUnion _ (fun n => sigmaCompact_inter_closed hs (hU n).isClosed_compl)

/-- Continuous coordinates together with a countable label have sigma-compact
images whenever every label fiber in the source is sigma compact. -/
theorem sigmaCompact_image_countable_labels {X Y B : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B] [Countable B]
    (f : X → Y) (hf : Continuous f) (b : X → B) (S : Set X)
    (hfiber : ∀ k, IsSigmaCompact (S ∩ {x | b x = k})) :
    IsSigmaCompact ((fun x => (f x, b x)) '' S) := by
  have heq : (fun x => (f x, b x)) '' S =
      ⋃ k : B, (fun x => (f x, k)) '' (S ∩ {x | b x = k}) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_iUnion.mpr ⟨b x, x, ⟨hx, rfl⟩, rfl⟩
    · intro hp
      obtain ⟨k, x, ⟨hx, hbx⟩, hxp⟩ := mem_iUnion.mp hp
      refine ⟨x, hx, ?_⟩
      change b x = k at hbx
      change (f x, b x) = p
      rw [hbx]
      exact hxp
  rw [heq]
  exact isSigmaCompact_iUnion _ (fun k => (hfiber k).image (hf.prodMk continuous_const))

theorem sigmaCompact_floor_fiber {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    (S : Set X) (hS : IsSigmaCompact S) (h : X → ℝ) (hh : Continuous h) (k : ℤ) :
    IsSigmaCompact (S ∩ {x | ⌊h x⌋ = k}) := by
  have hcut := sigmaCompact_inter_open
    (sigmaCompact_inter_closed hS (isClosed_le
      (continuous_const : Continuous (fun _ : X => (k : ℝ))) hh))
    (isOpen_lt hh (continuous_const : Continuous (fun _ : X => (k : ℝ) + 1)))
  have heq : S ∩ {x | ⌊h x⌋ = k} =
      (S ∩ {x | (k : ℝ) ≤ h x}) ∩ {x | h x < (k : ℝ) + 1} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, Int.floor_eq_iff, and_assoc]
  rwa [heq]

theorem sigmaCompact_floor_tuple_fiber {X ι : Type*}
    [TopologicalSpace X] [PerfectlyNormalSpace X] [Fintype ι]
    (S : Set X) (hS : IsSigmaCompact S) (h : ι → X → ℝ)
    (hh : ∀ i, Continuous (h i)) (k : ι → ℤ) :
    IsSigmaCompact (S ∩ {x | (fun i => ⌊h i x⌋) = k}) := by
  classical
  have hfin (s : Finset ι) : IsSigmaCompact (S ∩ {x | ∀ i ∈ s, ⌊h i x⌋ = k i}) := by
    induction s using Finset.induction_on with
    | empty => simpa using hS
    | insert i s hi ih =>
      have heq : S ∩ {x | ∀ j ∈ insert i s, ⌊h j x⌋ = k j} =
          (S ∩ {x | ∀ j ∈ s, ⌊h j x⌋ = k j}) ∩ {x | ⌊h i x⌋ = k i} := by
        ext x
        simp [and_left_comm, and_comm]
      rw [heq]
      exact sigmaCompact_floor_fiber _ ih _ (hh i) _
  simpa only [Finset.mem_univ, forall_const, funext_iff] using hfin Finset.univ

theorem sigmaCompact_image_floor_tuple {X Y ι : Type*}
    [TopologicalSpace X] [PerfectlyNormalSpace X] [TopologicalSpace Y] [Fintype ι]
    (S : Set X) (hS : IsSigmaCompact S) (f : X → Y) (hf : Continuous f)
    (h : ι → X → ℝ) (hh : ∀ i, Continuous (h i)) :
    IsSigmaCompact ((fun x => (f x, fun i => ⌊h i x⌋)) '' S) := by
  exact sigmaCompact_image_countable_labels f hf _ S
    (sigmaCompact_floor_tuple_fiber S hS h hh)

/-- Sigma compactness of all seven-coordinate slices gives it for the full
native incidence set, including its unobserved natural-number index. -/
theorem sigmaCompact_native_of_slices (E : Set (Coefficients × ℝ))
    (hE : ∀ i : ℕ, IsSigmaCompact
      {x : Fin 7 → ℝ | ((i, fun j : Fin 6 => x j.castSucc), x 6) ∈ E}) :
    IsSigmaCompact E := by
  let emb (i : ℕ) (x : Fin 7 → ℝ) : Coefficients × ℝ :=
    ((i, fun j => x j.castSucc), x 6)
  have hemb (i : ℕ) : Continuous (emb i) := by unfold emb; fun_prop
  have heq : E = ⋃ i : ℕ, emb i '' {x | emb i x ∈ E} := by
    ext p
    constructor
    · intro hp
      have hlast : (Fin.snoc p.1.2 p.2 : Fin 7 → ℝ) 6 = p.2 :=
        Fin.snoc_last (α := fun _ : Fin 7 => ℝ) p.2 p.1.2
      have hpack : emb p.1.1 (Fin.snoc p.1.2 p.2) = p := by
        simp only [emb, Fin.snoc_castSucc (α := fun _ : Fin 7 => ℝ), hlast]
      refine mem_iUnion.mpr ⟨p.1.1, (Fin.snoc p.1.2 p.2 : Fin 7 → ℝ), ?_, hpack⟩
      change emb p.1.1 (Fin.snoc p.1.2 p.2) ∈ E
      rwa [hpack]
    · intro hp
      obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hp
      exact hx
  rw [heq]
  exact isSigmaCompact_iUnion _ (fun i => (hE i).image (hemb i))

theorem sigmaCompact_image_pureObservation (E : Set (Coefficients × ℝ))
    (hE : IsSigmaCompact E) (B a : ℝ) : IsSigmaCompact (pureObservation B a '' E) := by
  have hh : Continuous (fun p : Coefficients × ℝ => B * trajectoryPoint p.1 p.2 3 / a) := by
    unfold trajectoryPoint
    fun_prop
  exact sigmaCompact_image_countable_labels baseObservation continuous_baseObservation _ E
    (sigmaCompact_floor_fiber E hE _ hh)

/-- The actual pure-observation image is Borel measurable, so it can be used
as the support of its Radon-Nikodym density. -/
theorem measurableSet_image_pureObservation (E : Set (Coefficients × ℝ))
    (hE : IsSigmaCompact E) (B a : ℝ) : MeasurableSet (pureObservation B a '' E) := by
  obtain ⟨K, hK, hcover⟩ := sigmaCompact_image_pureObservation E hE B a
  rw [← hcover]
  exact MeasurableSet.iUnion (fun n => (hK n).isClosed.measurableSet)


/-- The joint hidden and planar velocity floor bins also have sigma-compact images. -/
theorem sigmaCompact_image_angularObservation (E : Set (Coefficients × ℝ))
    (hE : IsSigmaCompact E) (B a b : ℝ) :
    IsSigmaCompact (angularObservation B a b '' E) := by
  let h : Fin 3 → (Coefficients × ℝ) → ℝ := fun i p =>
    ![B * trajectoryPoint p.1 p.2 3 / a, planarVelocity p.1 0 / b, planarVelocity p.1 1 / b] i
  have hh (i : Fin 3) : Continuous (h i) := by
    fin_cases i <;> dsimp [h, trajectoryPoint, planarVelocity] <;> fun_prop
  let F : (EuclideanSpace ℝ (Fin 3) × (Fin 3 → ℤ)) → AngularObservationSpace :=
    fun z => ((z.1, z.2 0), ![z.2 1, z.2 2])
  have hF : Continuous F := by unfold F; fun_prop
  have hfun : F ∘ (fun p => (baseObservation p, fun i => ⌊h i p⌋)) = angularObservation B a b := by
    funext p
    apply Prod.ext
    · rfl
    · ext j
      fin_cases j <;> rfl
  have hs := (sigmaCompact_image_floor_tuple E hE baseObservation
    continuous_baseObservation h hh).image hF
  have himage : F '' ((fun p => (baseObservation p, fun i => ⌊h i p⌋)) '' E) =
      angularObservation B a b '' E := by
    rw [image_image]
    exact congrArg (fun f => f '' E) hfun
  rwa [himage] at hs

theorem measurableSet_image_angularObservation (E : Set (Coefficients × ℝ))
    (hE : IsSigmaCompact E) (B a b : ℝ) :
    MeasurableSet (angularObservation B a b '' E) := by
  obtain ⟨K, hK, hcover⟩ := sigmaCompact_image_angularObservation E hE B a b
  rw [← hcover]
  exact MeasurableSet.iUnion (fun n => (hK n).isClosed.measurableSet)

end Submission.Lib.K4CoreTools.Framework


/-!
# Returning typical exponents from a positive-power base

Together with the forward base change in RebinTypical, these give exact
conversions between the scales N and N^L for every fixed positive L.
-/

namespace Submission.Lib.K4CoreTools

open MeasureTheory Filter
open scoped ENNReal

private theorem rpow_inverse_base_eq (N : ℕ → ℝ) (hN : ∀ k, 0 < N k)
    {L : ℝ} (hL : 0 < L) : (fun k => (N k ^ L) ^ L⁻¹) = N := by
  funext k
  rw [← Real.rpow_mul (hN k).le, mul_inv_cancel₀ hL.ne', Real.rpow_one]

theorem IsPowerSmall.of_rpow_base {N : ℕ → ℝ} {a : ℕ → ENNReal}
    {L : ℝ} (ha : IsPowerSmall (fun k => N k ^ L) a)
    (hN : ∀ k, 0 < N k) (hL : 0 < L) : IsPowerSmall N a := by
  have h := ha.rpow_base (fun k => Real.rpow_pos_of_pos (hN k) L) (inv_pos.mpr hL)
  rwa [rpow_inverse_base_eq N hN hL] at h

theorem HasTypicalDensity.of_rpow_base {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)] {N : ℕ → ℝ} {μ : (k : ℕ) → Measure (α k)}
    {g : (k : ℕ) → α k → ENNReal} {e L : ℝ}
    (htyp : HasTypicalDensity (fun k => N k ^ L) μ g e)
    (hN : ∀ k, 0 < N k) (hL : 0 < L) : HasTypicalDensity N μ g (L * e) := by
  have h := htyp.rpow_base (fun k => Real.rpow_pos_of_pos (hN k) L) (inv_pos.mpr hL)
  simpa only [rpow_inverse_base_eq N hN hL, div_eq_mul_inv, inv_inv, mul_comm] using h

end Submission.Lib.K4CoreTools



/-!
# Recombining charts with their original prior budgets

The world weight is proportional to the old world weight times the assigned
chart budget. The budget cancels the chart law's normalization before the laws
are recombined. This gives domination by the original law and preserves the
retained mass floor.
-/

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory
open scoped ENNReal

noncomputable def atlasBudget {ι : Type*} [Fintype ι] (w b : ι → ENNReal) : ENNReal :=
  ∑ i, w i * b i

noncomputable def atlasWeight {ι : Type*} [Fintype ι] (w b : ι → ENNReal) (i : ι) : ENNReal :=
  w i * b i / atlasBudget w b

theorem sum_atlasWeight {ι : Type*} [Fintype ι] (w b : ι → ENNReal)
    (h0 : atlasBudget w b ≠ 0) (htop : atlasBudget w b ≠ ∞) :
    ∑ i, atlasWeight w b i = 1 := by
  simp only [atlasWeight, div_eq_mul_inv, ← Finset.sum_mul]
  exact ENNReal.mul_inv_cancel h0 htop

theorem atlasWeight_le_one {ι : Type*} [Fintype ι] (w b : ι → ENNReal)
    (h0 : atlasBudget w b ≠ 0) (htop : atlasBudget w b ≠ ∞) (i : ι) :
    atlasWeight w b i ≤ 1 := by
  have hi : w i * b i ≤ atlasBudget w b := by
    change w i * b i ≤ ∑ j, w j * b j
    exact Finset.single_le_sum (fun j _ => (show 0 ≤ w j * b j from bot_le))
      (Finset.mem_univ i)
  exact (ENNReal.div_le_div hi le_rfl).trans_eq (ENNReal.div_self h0 htop)

/-- The actual frozen world weights can be ordinary nonnegative real numbers. -/
theorem sum_atlasWeight_toReal {ι : Type*} [Fintype ι] (w b : ι → ENNReal)
    (h0 : atlasBudget w b ≠ 0) (htop : atlasBudget w b ≠ ∞) :
    (∑ i, (atlasWeight w b i).toReal) = 1 := by
  have hfinite (i : ι) : atlasWeight w b i ≠ ∞ :=
    (lt_of_le_of_lt (atlasWeight_le_one w b h0 htop i) ENNReal.one_lt_top).ne
  have h := congrArg ENNReal.toReal (sum_atlasWeight w b h0 htop)
  rw [ENNReal.toReal_sum (fun i _ => hfinite i)] at h
  simpa only [ENNReal.toReal_one] using h

/-- Local chart normalizers cancel against their original prior budget weights. -/
theorem normalized_component_mixture {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (w b : ι → ENNReal) (hb0 : ∀ i, b i ≠ 0) (hbtop : ∀ i, b i ≠ ∞)
    (ν : ι → Measure X) (μ : ι → Measure Y) (T : ι → X → Y)
    (hlaw : ∀ i, (ν i).map (T i) = (b i)⁻¹ • μ i) :
    (∑ i, atlasWeight w b i • (ν i).map (T i)) =
      (atlasBudget w b)⁻¹ • ∑ i, w i • μ i := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [hlaw i, smul_smul]
  congr 1
  calc
    atlasWeight w b i * (b i)⁻¹ =
        ((atlasBudget w b)⁻¹ * w i) * (b i * (b i)⁻¹) := by
      simp only [atlasWeight, div_eq_mul_inv]
      ring
    _ = (atlasBudget w b)⁻¹ * w i := by
      rw [ENNReal.mul_inv_cancel (hb0 i) (hbtop i), mul_one]

theorem measurable_family_map {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (T : ι → X → Y) (hT : ∀ i, Measurable (T i)) :
    Measurable (fun p : ι × X => T p.1 p.2) := by
  intro S hS
  have heq : (fun p : ι × X => T p.1 p.2) ⁻¹' S =
      ⋃ i : ι, ({i} ×ˢ (T i ⁻¹' S)) := by
    ext p
    simp
  rw [heq]
  exact MeasurableSet.iUnion (fun i => (measurableSet_singleton i).prod (hT i hS))

/-- Exact pushforward of the recombined normalized chart family, including its
new chart index before that index is forgotten. -/
theorem normalized_family_map {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (w b : ι → ENNReal) (hb0 : ∀ i, b i ≠ 0) (hbtop : ∀ i, b i ≠ ∞)
    (ν : ι → Measure X) (μ : ι → Measure Y) (T : ι → X → Y)
    (hT : ∀ i, Measurable (T i))
    (hlaw : ∀ i, (ν i).map (T i) = (b i)⁻¹ • μ i) :
    (∑ i, atlasWeight w b i • (ν i).map (fun x => (i, x))).map
        (fun p : ι × X => T p.1 p.2) =
      (atlasBudget w b)⁻¹ • ∑ i, w i • μ i := by
  have hjoint := measurable_family_map T hT
  rw [Measure.map_finset_sum' hjoint.aemeasurable]
  have hcomponent (i : ι) :
      (atlasWeight w b i • (ν i).map (fun x => (i, x))).map
          (fun p : ι × X => T p.1 p.2) =
        atlasWeight w b i • (ν i).map (T i) := by
    have hemb : Measurable (fun x : X => (i, x)) := measurable_const.prodMk measurable_id
    rw [Measure.map_smul _ hjoint.aemeasurable, Measure.map_map hjoint hemb]
    rfl
  simp_rw [hcomponent]
  exact normalized_component_mixture w b hb0 hbtop ν μ T hlaw

/-- The retained total mass is divided by the total assigned prior budget. -/
theorem normalized_family_mass {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (w b : ι → ENNReal) (hb0 : ∀ i, b i ≠ 0) (hbtop : ∀ i, b i ≠ ∞)
    (ν : ι → Measure X) (μ : ι → Measure Y) (T : ι → X → Y)
    (hT : ∀ i, Measurable (T i))
    (hlaw : ∀ i, (ν i).map (T i) = (b i)⁻¹ • μ i) :
    (∑ i, atlasWeight w b i • (ν i).map (fun x => (i, x))) univ =
      (∑ i, w i * μ i univ) / atlasBudget w b := by
  have h := congrArg (fun m : Measure Y => m univ)
    (normalized_family_map w b hb0 hbtop ν μ T hT hlaw)
  rw [Measure.map_apply (measurable_family_map T hT) MeasurableSet.univ] at h
  simpa only [preimage_univ, Measure.smul_apply, Measure.finsetSum_apply,
    smul_eq_mul, div_eq_mul_inv, mul_comm] using h

/-- Original disjointness or a list budget gives domination of the normalized
family by the unchanged original law, divided by its total assigned budget. -/
theorem normalized_family_map_le {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (w b : ι → ENNReal) (hb0 : ∀ i, b i ≠ 0) (hbtop : ∀ i, b i ≠ ∞)
    (ν : ι → Measure X) (μ : ι → Measure Y) (T : ι → X → Y)
    (hT : ∀ i, Measurable (T i))
    (hlaw : ∀ i, (ν i).map (T i) = (b i)⁻¹ • μ i)
    (original : Measure Y) (hdom : (∑ i, w i • μ i) ≤ original) :
    (∑ i, atlasWeight w b i • (ν i).map (fun x => (i, x))).map
        (fun p : ι × X => T p.1 p.2) ≤ (atlasBudget w b)⁻¹ • original := by
  rw [normalized_family_map w b hb0 hbtop ν μ T hT hlaw]
  gcongr

/-- Retaining an original mass floor makes the inverse budget small and keeps
the normalized retained mass between the original floor and one. -/
theorem atlas_budget_bounds {ι : Type*} [Fintype ι]
    (w b m : ι → ENNReal) (hm : ∀ i, m i ≤ b i)
    (K : ENNReal) (hKtop : K ≠ ∞)
    (hfloor : K⁻¹ ≤ ∑ i, w i * m i) (hbudget : atlasBudget w b ≤ 1) :
    atlasBudget w b ≠ 0 ∧ atlasBudget w b ≠ ∞ ∧ (atlasBudget w b)⁻¹ ≤ K ∧
      K⁻¹ ≤ (∑ i, w i * m i) / atlasBudget w b ∧
      (∑ i, w i * m i) / atlasBudget w b ≤ 1 := by
  have hMP : (∑ i, w i * m i) ≤ atlasBudget w b :=
    Finset.sum_le_sum (fun i _ => mul_le_mul' le_rfl (hm i))
  have hpos : 0 < atlasBudget w b :=
    lt_of_lt_of_le (ENNReal.inv_pos.mpr hKtop) (hfloor.trans hMP)
  have htop : atlasBudget w b ≠ ∞ := (lt_of_le_of_lt hbudget ENNReal.one_lt_top).ne
  refine ⟨hpos.ne', htop, ?_, ?_, ?_⟩
  · simpa only [inv_inv] using ENNReal.inv_le_inv.mpr (hfloor.trans hMP)
  · refine hfloor.trans ?_
    simpa only [div_one] using ENNReal.div_le_div (le_refl (∑ i, w i * m i)) hbudget
  · exact (ENNReal.div_le_div hMP le_rfl).trans_eq (ENNReal.div_self hpos.ne' htop)

end Submission.Lib.K4CoreTools



/-!
# Ordering typical density exponents

The maximum of two densities has the smaller logarithmic exponent. This finite
lattice rule separates the pointwise density comparison from exponent uniqueness.
-/

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory Filter
open scoped ENNReal

/-- A maximum density has the minimum of the two typical exponents. -/
theorem HasTypicalDensity.max {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {N : ℕ → ℝ} (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    {μ : (k : ℕ) → Measure (α k)}
    {f g : (k : ℕ) → α k → ENNReal} {e d : ℝ}
    (hf : HasTypicalDensity N μ f e) (hg : HasTypicalDensity N μ g d) :
    HasTypicalDensity N μ (fun k x => Max.max (f k x) (g k x)) (min e d) := by
  intro τ hτ
  apply (IsPowerSmall.add hNt (hf τ hτ) (hg τ hτ)).mono
  apply Eventually.of_forall
  intro k
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_contra hbad
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hbad
  have hupper : Max.max (f k x) (g k x) ≤ ENNReal.ofReal (N k ^ (-min e d + τ)) := by
    apply max_le
    · exact hbad.1.2.trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith [min_le_left e d])))
    · exact hbad.2.2.trans (ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith [min_le_right e d])))
  have hlower : ENNReal.ofReal (N k ^ (-min e d - τ)) ≤ Max.max (f k x) (g k x) := by
    rcases le_total e d with hed | hde
    · rw [min_eq_left hed]
      exact hbad.1.1.trans (le_max_left _ _)
    · rw [min_eq_right hde]
      exact hbad.2.1.trans (le_max_right _ _)
  exact hx.elim (not_lt_of_ge hlower) (not_lt_of_ge hupper)

/-- Clipping a density from above preserves its exponent when the clipping
loses no fixed power outside a power-small set. -/
theorem hasTypicalDensity_min_of_powerSmall_order {α : ℕ → Type*}
    [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (α k))
    (f g : (k : ℕ) → α k → ENNReal) (e : ℝ)
    (hf : HasTypicalDensity N μ f e)
    (horder : ∀ ε : ℝ, 0 < ε → IsPowerSmall N
      (fun k => μ k {x | g k x < ENNReal.ofReal (N k ^ (-ε)) * f k x})) :
    HasTypicalDensity N μ (fun k x => min (f k x) (g k x)) e := by
  apply hasTypicalDensity_of_two_sided_ratio N hN hNt μ f _ e hf
  intro ε hε
  apply (horder ε hε).mono
  apply Eventually.of_forall
  intro k
  apply measure_mono
  intro x hx
  have hc : ENNReal.ofReal (N k ^ (-ε)) ≤ 1 := by
    calc
      ENNReal.ofReal (N k ^ (-ε)) ≤ ENNReal.ofReal (N k ^ (0 : ℝ)) :=
        ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))
      _ = 1 := by simp
  have hcf : ENNReal.ofReal (N k ^ (-ε)) * f k x ≤ f k x := by
    simpa only [one_mul] using mul_le_mul' hc (le_refl (f k x))
  have hcm : ENNReal.ofReal (N k ^ (-ε)) * min (f k x) (g k x) ≤ f k x := by
    simpa only [one_mul] using mul_le_mul' hc (min_le_left (f k x) (g k x))
  rcases hx with hx | hx
  · rcases min_lt_iff.mp hx with hx | hx
    · exact (not_lt_of_ge hcf hx).elim
    · exact hx
  · exact (not_lt_of_ge hcm hx).elim

end Submission.Lib.K4CoreTools



/-!
# Comparable hidden-coordinate meshes

Scalar floor labels at comparable widths have three possible images in either
direction. The scales and translations may depend measurably on the retained
base, so all worlds can be treated together without a world-count loss.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory Filter
open scoped ENNReal

/-- Any exact measurable versions satisfy the common-refinement ratio estimate. -/
theorem rebin_density_comparison_of_laws {A X B C : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace C]
    [Countable B] [Countable C] [MeasurableSingletonClass B] [MeasurableSingletonClass C]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (a : A → X) (b : A → B) (c : A → C)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hac : μ.map a ≪ ν) (R : Set ((X × B) × C)) (hR : MeasurableSet R)
    (hsupport : ∀ᵐ s ∂μ, ((a s, b s), c s) ∈ R) (Dleft Dright : ℕ)
    (hleft : ∀ p : X × B, ∃ S : Finset C, S.card ≤ Dleft ∧ ∀ c ∉ S, (p, c) ∉ R)
    (hright : ∀ p : X × C, ∃ S : Finset B, S.card ≤ Dright ∧ ∀ b ∉ S,
      ((p.1, b), p.2) ∉ R)
    (f : X × B → ENNReal) (h : X × C → ENNReal)
    (hf : Measurable f) (hh : Measurable h)
    (hflaw : μ.map (fun s => (a s, b s)) = (ν.prod Measure.count).withDensity f)
    (hhlaw : μ.map (fun s => (a s, c s)) = (ν.prod Measure.count).withDensity h)
    (ε : ENNReal) :
    μ {s | h (a s, c s) < ε * f (a s, b s) ∨
      f (a s, b s) < ε * h (a s, c s)} ≤
        ε * ((Dleft + Dright : ℕ) : ENNReal) * μ univ := by
  obtain ⟨f₀, h₀, hf₀, hh₀, hflaw₀, hhlaw₀, hbound⟩ :=
    exists_rebin_density_comparison μ ν a b c ha hb hc hac R hR hsupport
      Dleft Dright hleft hright
  have heqf := observed_density_ae_eq μ (ν.prod Measure.count) _ (ha.prodMk hb)
    f f₀ hf hf₀ hflaw hflaw₀
  have heqh := observed_density_ae_eq μ (ν.prod Measure.count) _ (ha.prodMk hc)
    h h₀ hh hh₀ hhlaw hhlaw₀
  have heq : μ {s | h (a s, c s) < ε * f (a s, b s) ∨
        f (a s, b s) < ε * h (a s, c s)} =
      μ {s | h₀ (a s, c s) < ε * f₀ (a s, b s) ∨
        f₀ (a s, b s) < ε * h₀ (a s, c s)} := by
    apply measure_congr
    filter_upwards [heqf, heqh] with s hs ht
    simp only [hs, ht]
  rw [heq]
  exact hbound ε

noncomputable def scalarRebinRelation {X : Type*} (a b : X → ℝ) :
    Set ((X × ℤ) × ℤ) :=
  {p | p.2 ∈ affineFloorCandidates (a p.1.1) (b p.1.1) p.1.2 ∧
    p.1.2 ∈ affineFloorCandidates (a p.1.1)⁻¹ (-(a p.1.1)⁻¹ * b p.1.1) p.2}

theorem measurableSet_scalarRebinRelation {X : Type*} [MeasurableSpace X]
    (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet (scalarRebinRelation a b) := by
  have hforward : Measurable (fun p : (X × ℤ) × ℤ =>
      ⌊a p.1.1 * (p.1.2 : ℝ) + b p.1.1⌋) := by fun_prop
  have hreverse : Measurable (fun p : (X × ℤ) × ℤ =>
      ⌊(a p.1.1)⁻¹ * (p.2 : ℝ) + -(a p.1.1)⁻¹ * b p.1.1⌋) := by fun_prop
  have hold : Measurable (fun p : (X × ℤ) × ℤ => p.1.2) := by fun_prop
  have hnew : Measurable (fun p : (X × ℤ) × ℤ => p.2) := by fun_prop
  simpa only [scalarRebinRelation, affineFloorCandidates, Finset.mem_Icc, Set.ofPred_and] using
    ((measurableSet_le hforward hnew).inter
    (measurableSet_le hnew (hforward.add_const 2))).inter
      ((measurableSet_le hreverse hold).inter
        (measurableSet_le hold (hreverse.add_const 2)))

theorem scalar_rebin_inverse_mem_candidates {a : ℝ} (ha : 0 < a) (hainv : a⁻¹ ≤ 2)
    (b x : ℝ) :
    ⌊x⌋ ∈ affineFloorCandidates a⁻¹ (-a⁻¹ * b) ⌊a * x + b⌋ := by
  have h := affine_floor_mem_candidates (inv_pos.mpr ha) hainv (-a⁻¹ * b) (a * x + b)
  have heq : a⁻¹ * (a * x + b) + -a⁻¹ * b = x := by
    field_simp
    ring
  rwa [heq] at h

/-- The two scalar density versions disagree by a large ratio only on mass
at most six epsilon times the unchanged original law's total mass. -/
theorem scalar_rebin_density_comparison_of_laws {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν) (a b : X → ℝ) (ha : Measurable a) (hb : Measurable b)
    (hapos : ∀ x, 0 < a x) (ha2 : ∀ x, a x ≤ 2) (hainv : ∀ x, (a x)⁻¹ ≤ 2)
    (f h : X × ℤ → ENNReal) (hf : Measurable f) (hh : Measurable h)
    (hflaw : μ.map (fun s => (base s, ⌊v s⌋)) = (ν.prod Measure.count).withDensity f)
    (hhlaw : μ.map (fun s => (base s, ⌊a (base s) * v s + b (base s)⌋)) =
      (ν.prod Measure.count).withDensity h) (ε : ENNReal) :
    μ {s | h (base s, ⌊a (base s) * v s + b (base s)⌋) < ε * f (base s, ⌊v s⌋) ∨
      f (base s, ⌊v s⌋) < ε * h (base s, ⌊a (base s) * v s + b (base s)⌋)} ≤
      ε * 6 * μ univ := by
  have hold : Measurable (fun s : A => (⌊v s⌋ : ℤ)) := by fun_prop
  have hnew : Measurable (fun s : A => (⌊a (base s) * v s + b (base s)⌋ : ℤ)) := by fun_prop
  have hsupport : ∀ᵐ s ∂μ,
      ((base s, ⌊v s⌋), ⌊a (base s) * v s + b (base s)⌋) ∈ scalarRebinRelation a b := by
    apply ae_of_all
    intro s
    exact ⟨affine_floor_mem_candidates (hapos _) (ha2 _) (b _) (v s),
      scalar_rebin_inverse_mem_candidates (hapos _) (hainv _) (b _) (v s)⟩
  have hleft (p : X × ℤ) : ∃ S : Finset ℤ,
      S.card ≤ 3 ∧ ∀ c ∉ S, (p, c) ∉ scalarRebinRelation a b := by
    refine ⟨affineFloorCandidates (a p.1) (b p.1) p.2,
      (card_affineFloorCandidates _ _ _).le, ?_⟩
    exact fun c hc hrel => hc hrel.1
  have hright (p : X × ℤ) : ∃ S : Finset ℤ,
      S.card ≤ 3 ∧ ∀ c ∉ S, ((p.1, c), p.2) ∉ scalarRebinRelation a b := by
    refine ⟨affineFloorCandidates (a p.1)⁻¹ (-(a p.1)⁻¹ * b p.1) p.2,
      (card_affineFloorCandidates _ _ _).le, ?_⟩
    exact fun c hc hrel => hc hrel.2
  simpa only [show (3 + 3 : ℕ) = 6 by norm_num, Nat.cast_ofNat] using
    rebin_density_comparison_of_laws μ ν base _ _ hbase hold hnew hac
      (scalarRebinRelation a b) (measurableSet_scalarRebinRelation a b ha hb)
      hsupport 3 3 hleft hright f h hf hh hflaw hhlaw ε

/-- Comparable scalar hidden bins preserve their typical exponent, uniformly
over every world retained in the base observation. -/
theorem hasTypicalDensity_of_scalar_rebin {A X : ℕ → Type*}
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (X k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (A k)) [∀ k, IsFiniteMeasure (μ k)]
    (ν : (k : ℕ) → Measure (X k)) [∀ k, SigmaFinite (ν k)]
    (base : (k : ℕ) → A k → X k) (v : (k : ℕ) → A k → ℝ)
    (hbase : ∀ k, Measurable (base k)) (hv : ∀ k, Measurable (v k))
    (hac : ∀ k, (μ k).map (base k) ≪ ν k)
    (a b : (k : ℕ) → X k → ℝ) (ha : ∀ k, Measurable (a k)) (hb : ∀ k, Measurable (b k))
    (hapos : ∀ k x, 0 < a k x) (ha2 : ∀ k x, a k x ≤ 2) (hainv : ∀ k x, (a k x)⁻¹ ≤ 2)
    (f h : (k : ℕ) → X k × ℤ → ENNReal)
    (hf : ∀ k, Measurable (f k)) (hh : ∀ k, Measurable (h k))
    (hflaw : ∀ k, (μ k).map (fun s => (base k s, ⌊v k s⌋)) =
      ((ν k).prod Measure.count).withDensity (f k))
    (hhlaw : ∀ k, (μ k).map (fun s =>
      (base k s, ⌊a k (base k s) * v k s + b k (base k s)⌋)) =
      ((ν k).prod Measure.count).withDensity (h k))
    (hmass : ∀ k, μ k univ ≤ 1) (e : ℝ)
    (htyp : HasTypicalDensity N μ (fun k s => f k (base k s, ⌊v k s⌋)) e) :
    HasTypicalDensity N μ
      (fun k s => h k (base k s, ⌊a k (base k s) * v k s + b k (base k s)⌋)) e := by
  apply hasTypicalDensity_of_subpower_rebin N hN hNt μ _ _ e htyp (fun _ => 6)
  · intro ε hε
    have hlarge : ∀ᶠ k in atTop, (6 : ℝ) ≤ N k ^ ε :=
      ((tendsto_rpow_atTop hε).comp hNt).eventually (eventually_ge_atTop 6)
    filter_upwards [hlarge] with k hk
    simpa using ENNReal.ofReal_le_ofReal hk
  · intro ε _hε
    apply Eventually.of_forall
    intro k
    have h := scalar_rebin_density_comparison_of_laws (μ k) (ν k) (base k) (v k)
      (hbase k) (hv k) (hac k) (a k) (b k) (ha k) (hb k) (hapos k) (ha2 k) (hainv k)
      (f k) (h k) (hf k) (hh k) (hflaw k) (hhlaw k) (ENNReal.ofReal (N k ^ (-ε)))
    calc
      _ ≤ ENNReal.ofReal (N k ^ (-ε)) * 6 * μ k univ := h
      _ ≤ ENNReal.ofReal (N k ^ (-ε)) * 6 * 1 := mul_le_mul' le_rfl (hmass k)
      _ = _ := by rw [mul_one]

end Submission.Lib.K4CoreTools.Framework



/-!
# Exact laws of finite weighted families

Retaining the world as a counting coordinate turns a weighted finite family of
observation densities into a single density. This connects the finite-family
interfaces to the varying-state typical-density and rebinning lemmas.
-/

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory
open scoped ENNReal

noncomputable def familyLaw {ι X : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSpace X] (w : ι → ENNReal) (μ : ι → Measure X) : Measure (ι × X) :=
  ∑ i, w i • (μ i).map (fun x => (i, x))

theorem familyLaw_apply {ι X : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSpace X] (w : ι → ENNReal) (μ : ι → Measure X)
    {S : Set (ι × X)} (hS : MeasurableSet S) :
    familyLaw w μ S = ∑ i, w i * μ i {x | (i, x) ∈ S} := by
  simp only [familyLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hemb : Measurable (fun x : X => (i, x)) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply hemb hS]
  rfl

theorem familyLaw_mass {ι X : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSpace X] (w : ι → ENNReal) (μ : ι → Measure X) :
    familyLaw w μ univ = ∑ i, w i * μ i univ := by
  simpa only [mem_univ, ofPred_true] using familyLaw_apply w μ MeasurableSet.univ

/-- Apply a different measurable observation in each retained world. -/
theorem map_familyLaw {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (w : ι → ENNReal) (μ : ι → Measure X) (T : ι → X → Y)
    (hT : ∀ i, Measurable (T i)) :
    (familyLaw w μ).map (fun p => (p.1, T p.1 p.2)) =
      familyLaw w (fun i => (μ i).map (T i)) := by
  have hjoint : Measurable (fun p : ι × X => (p.1, T p.1 p.2)) :=
    measurable_fst.prodMk (measurable_family_map T hT)
  unfold familyLaw
  rw [Measure.map_finset_sum' hjoint.aemeasurable]
  apply Finset.sum_congr rfl
  intro i _
  have hembX : Measurable (fun x : X => (i, x)) := measurable_const.prodMk measurable_id
  have hembY : Measurable (fun y : Y => (i, y)) := measurable_const.prodMk measurable_id
  rw [Measure.map_smul _ hjoint.aemeasurable,
    Measure.map_map hjoint hembX, Measure.map_map hembY (hT i)]
  rfl

/-- The density of a finite family over its retained counting coordinate is
its original world weight times its within-world density. -/
theorem familyLaw_withDensity {ι X : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
    (w : ι → ENNReal) (ν : Measure X) [SigmaFinite ν]
    (f : ι → X → ENNReal) (hf : ∀ i, Measurable (f i)) :
    familyLaw w (fun i => ν.withDensity (f i)) =
      ((Measure.count : Measure ι).prod ν).withDensity (fun p => w p.1 * f p.1 p.2) := by
  have hD : Measurable (fun p : ι × X => w p.1 * f p.1 p.2) :=
    ((measurable_of_countable w).comp measurable_fst).mul (measurable_family_map f hf)
  ext S hS
  rw [familyLaw_apply w _ hS, withDensity_apply _ hS,
    ← lintegral_indicator hS, lintegral_prod _ (hD.indicator hS).aemeasurable, lintegral_count, tsum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  have hslice : MeasurableSet {x : X | (i, x) ∈ S} :=
    hS.preimage (measurable_const.prodMk measurable_id)
  rw [withDensity_apply _ hslice, ← lintegral_indicator hslice,
    ← lintegral_const_mul _ ((hf i).indicator hslice)]
  apply lintegral_congr
  intro x
  by_cases hx : (i, x) ∈ S <;> simp [hx]

/-- Exact within-world RN laws give an exact RN law for the weighted family. -/
theorem family_observation_density {ι X Y : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace X] [MeasurableSpace Y]
    (w : ι → ENNReal) (μ : ι → Measure X) (ν : Measure Y) [SigmaFinite ν]
    (T : ι → X → Y) (hT : ∀ i, Measurable (T i))
    (f : ι → Y → ENNReal) (hf : ∀ i, Measurable (f i))
    (hlaw : ∀ i, (μ i).map (T i) = ν.withDensity (f i)) :
    (familyLaw w μ).map (fun p => (p.1, T p.1 p.2)) =
      ((Measure.count : Measure ι).prod ν).withDensity (fun p => w p.1 * f p.1 p.2) := by
  rw [map_familyLaw w μ T hT]
  simp_rw [hlaw]
  exact familyLaw_withDensity w ν f hf

end Submission.Lib.K4CoreTools



/-!
# Comparable meshes for finite weighted worlds

Every error is multiplied by its original world weight before summing. The
resulting budget is the original weighted mass, with no factor for the number
of worlds and no assumptions on the logarithmic sizes of individual weights.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory Filter
open scoped ENNReal

/-- Sum the scalar ratio estimate against the unchanged world weights. -/
theorem weighted_scalar_rebin_density_comparison {ι A X : Type*} [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace X]
    (w : ι → ENNReal) (μ : ι → Measure A) [∀ i, IsFiniteMeasure (μ i)]
    (ν : ι → Measure X) [∀ i, SigmaFinite (ν i)]
    (base : ι → A → X) (v : ι → A → ℝ)
    (hbase : ∀ i, Measurable (base i)) (hv : ∀ i, Measurable (v i))
    (hac : ∀ i, (μ i).map (base i) ≪ ν i)
    (a b : ι → X → ℝ) (ha : ∀ i, Measurable (a i)) (hb : ∀ i, Measurable (b i))
    (hapos : ∀ i x, 0 < a i x) (ha2 : ∀ i x, a i x ≤ 2) (hainv : ∀ i x, (a i x)⁻¹ ≤ 2)
    (f h : ι → X × ℤ → ENNReal) (hf : ∀ i, Measurable (f i)) (hh : ∀ i, Measurable (h i))
    (hflaw : ∀ i, (μ i).map (fun s => (base i s, ⌊v i s⌋)) =
      ((ν i).prod Measure.count).withDensity (f i))
    (hhlaw : ∀ i, (μ i).map (fun s =>
      (base i s, ⌊a i (base i s) * v i s + b i (base i s)⌋)) =
      ((ν i).prod Measure.count).withDensity (h i)) (ε : ENNReal) :
    (∑ i, w i * μ i {s |
      h i (base i s, ⌊a i (base i s) * v i s + b i (base i s)⌋) < ε * f i (base i s, ⌊v i s⌋) ∨
      f i (base i s, ⌊v i s⌋) < ε * h i (base i s, ⌊a i (base i s) * v i s + b i (base i s)⌋)}) ≤
      ε * 6 * (∑ i, w i * μ i univ) := by
  calc
    _ ≤ ∑ i, w i * (ε * 6 * μ i univ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul' le_rfl (scalar_rebin_density_comparison_of_laws
        (μ i) (ν i) (base i) (v i) (hbase i) (hv i) (hac i)
        (a i) (b i) (ha i) (hb i) (hapos i) (ha2 i) (hainv i)
        (f i) (h i) (hf i) (hh i) (hflaw i) (hhlaw i) ε)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- A typical exponent for the unweighted within-world densities persists under
comparable scalar meshes, with only the total original weighted mass charged. -/
theorem hasTypicalDensity_of_weighted_scalar_rebin {ι A X : ℕ → Type*}
    [∀ k, Fintype (ι k)] [∀ k, MeasurableSpace (ι k)]
    [∀ k, MeasurableSingletonClass (ι k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (X k)]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (hNt : Tendsto N atTop atTop)
    (w : (k : ℕ) → ι k → ENNReal)
    (μ : (k : ℕ) → ι k → Measure (A k)) [∀ k i, IsFiniteMeasure (μ k i)]
    (ν : (k : ℕ) → ι k → Measure (X k)) [∀ k i, SigmaFinite (ν k i)]
    (base : (k : ℕ) → ι k → A k → X k) (v : (k : ℕ) → ι k → A k → ℝ)
    (hbase : ∀ k i, Measurable (base k i)) (hv : ∀ k i, Measurable (v k i))
    (hac : ∀ k i, (μ k i).map (base k i) ≪ ν k i)
    (a b : (k : ℕ) → ι k → X k → ℝ)
    (ha : ∀ k i, Measurable (a k i)) (hb : ∀ k i, Measurable (b k i))
    (hapos : ∀ k i x, 0 < a k i x) (ha2 : ∀ k i x, a k i x ≤ 2)
    (hainv : ∀ k i x, (a k i x)⁻¹ ≤ 2)
    (f h : (k : ℕ) → ι k → X k × ℤ → ENNReal)
    (hf : ∀ k i, Measurable (f k i)) (hh : ∀ k i, Measurable (h k i))
    (hflaw : ∀ k i, (μ k i).map (fun s => (base k i s, ⌊v k i s⌋)) =
      ((ν k i).prod Measure.count).withDensity (f k i))
    (hhlaw : ∀ k i, (μ k i).map (fun s =>
      (base k i s, ⌊a k i (base k i s) * v k i s + b k i (base k i s)⌋)) =
      ((ν k i).prod Measure.count).withDensity (h k i))
    (hmass : ∀ k, (∑ i, w k i * μ k i univ) ≤ 1) (e : ℝ)
    (htyp : HasTypicalDensity N (fun k => familyLaw (w k) (μ k))
      (fun k p => f k p.1 (base k p.1 p.2, ⌊v k p.1 p.2⌋)) e) :
    HasTypicalDensity N (fun k => familyLaw (w k) (μ k))
      (fun k p => h k p.1 (base k p.1 p.2,
        ⌊a k p.1 (base k p.1 p.2) * v k p.1 p.2 + b k p.1 (base k p.1 p.2)⌋)) e := by
  apply hasTypicalDensity_of_subpower_rebin N hN hNt _ _ _ e htyp (fun _ => 6)
  · intro ε hε
    have hlarge : ∀ᶠ k in atTop, (6 : ℝ) ≤ N k ^ ε :=
      ((tendsto_rpow_atTop hε).comp hNt).eventually (eventually_ge_atTop 6)
    filter_upwards [hlarge] with k hk
    simpa using ENNReal.ofReal_le_ofReal hk
  · intro ε _hε
    apply Eventually.of_forall
    intro k
    have hold (i : ι k) : Measurable (fun s => f k i (base k i s, ⌊v k i s⌋)) := by
      apply (hf k i).comp
      fun_prop
    have hnew (i : ι k) : Measurable (fun s => h k i
        (base k i s, ⌊a k i (base k i s) * v k i s + b k i (base k i s)⌋)) := by
      apply (hh k i).comp
      fun_prop
    have hOld := measurable_family_map _ hold
    have hNew := measurable_family_map _ hnew
    have hεm : Measurable (fun _ : ι k × A k => ENNReal.ofReal (N k ^ (-ε))) :=
      measurable_const
    have hBad := (measurableSet_lt hNew (hεm.mul hOld)).union
      (measurableSet_lt hOld (hεm.mul hNew))
    simp only [← Set.ofPred_or, Pi.mul_apply] at hBad
    rw [familyLaw_apply (w k) (μ k) hBad]
    have hbound := weighted_scalar_rebin_density_comparison (w k) (μ k) (ν k) (base k) (v k)
      (hbase k) (hv k) (hac k) (a k) (b k) (ha k) (hb k) (hapos k) (ha2 k) (hainv k)
      (f k) (h k) (hf k) (hh k) (hflaw k) (hhlaw k) (ENNReal.ofReal (N k ^ (-ε)))
    exact hbound.trans (by simpa only [mul_one] using mul_le_mul' le_rfl (hmass k))

end Submission.Lib.K4CoreTools.Framework



/-!
# One-sided typical density exponents

Adjoining a deterministic power cutoff turns an upper-only density exponent into
a full typical exponent. This permits relative-exponent arguments with the
angular cap, which assumes no old joint-density lower bound.
-/

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory Filter
open scoped ENNReal

/-- The upper half of a typical density exponent, with power-small exceptions. -/
def HasTypicalUpperDensity {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (μ : (k : ℕ) → Measure (α k))
    (g : (k : ℕ) → α k → ENNReal) (e : ℝ) : Prop :=
  ∀ τ : ℝ, 0 < τ → IsPowerSmall N
    (fun k => μ k {x | ENNReal.ofReal (N k ^ (-e + τ)) < g k x})

/-- A full typical exponent gives every weaker upper exponent. -/
theorem HasTypicalDensity.upper_of_le {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {N : ℕ → ℝ} (hN : ∀ k, 1 ≤ N k) {μ : (k : ℕ) → Measure (α k)}
    {g : (k : ℕ) → α k → ENNReal} {e d : ℝ}
    (hg : HasTypicalDensity N μ g e) (hde : d ≤ e) : HasTypicalUpperDensity N μ g d := by
  intro τ hτ
  apply IsPowerSmall.mono (hg τ hτ)
  apply Eventually.of_forall
  intro k
  apply measure_mono
  intro x hx
  exact Or.inr ((ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))).trans_lt hx)

/-- Adjoining the cutoff turns an upper-only exponent into a full typical one. -/
theorem HasTypicalUpperDensity.max_power {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    {N : ℕ → ℝ} (hN : ∀ k, 1 ≤ N k) {μ : (k : ℕ) → Measure (α k)}
    {g : (k : ℕ) → α k → ENNReal} {e : ℝ}
    (hg : HasTypicalUpperDensity N μ g e) :
    HasTypicalDensity N μ (fun k x => max (g k x) (ENNReal.ofReal (N k ^ (-e)))) e := by
  intro τ hτ
  apply (hg τ hτ).mono
  apply Eventually.of_forall
  intro k
  apply measure_mono
  intro x hx
  have hlo : ENNReal.ofReal (N k ^ (-e - τ)) ≤
      max (g k x) (ENNReal.ofReal (N k ^ (-e))) := by
    exact (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))).trans (le_max_right _ _)
  have hhi : ENNReal.ofReal (N k ^ (-e)) ≤ ENNReal.ofReal (N k ^ (-e + τ)) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (hN k) (by linarith))
  rcases hx with hx | hx
  · exact (not_lt_of_ge hlo hx).elim
  · rcases lt_max_iff.mp hx with hx | hx
    · exact hx
    · exact (not_lt_of_ge hhi hx).elim

end Submission.Lib.K4CoreTools



/-!
# One-sided density comparison between countable meshes

For an upper bound on the new density, only the number of old labels above a
new observation is charged. No bound in the opposite direction is needed.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory
open scoped ENNReal

/-- The new density cannot exceed the old one by a large ratio on much original
mass when each new observation meets at most D old labels. -/
theorem one_sided_rebin_density_comparison_of_laws {A X B C : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace C]
    [Countable B] [Countable C] [MeasurableSingletonClass B] [MeasurableSingletonClass C]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (a : A → X) (b : A → B) (c : A → C)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (hac : μ.map a ≪ ν) (R : Set ((X × B) × C)) (hR : MeasurableSet R)
    (hsupport : ∀ᵐ s ∂μ, ((a s, b s), c s) ∈ R) (D : ℕ)
    (hright : ∀ p : X × C, ∃ S : Finset B, S.card ≤ D ∧ ∀ b ∉ S,
      ((p.1, b), p.2) ∉ R)
    (f : X × B → ENNReal) (h : X × C → ENNReal)
    (hf : Measurable f) (hh : Measurable h)
    (hflaw : μ.map (fun s => (a s, b s)) = (ν.prod Measure.count).withDensity f)
    (hhlaw : μ.map (fun s => (a s, c s)) = (ν.prod Measure.count).withDensity h)
    (ε : ENNReal) :
    μ {s | f (a s, b s) < ε * h (a s, c s)} ≤ ε * D * μ univ := by
  let F : A → (X × B) × C := fun s => ((a s, b s), c s)
  have hF : Measurable F := (ha.prodMk hb).prodMk hc
  have hbaseold : μ.map (fun s => (a s, b s)) ≪ ν.prod Measure.count := by
    apply absolutelyContinuous_prod_count_of_fst
    simpa only [Measure.map_map measurable_fst (ha.prodMk hb), Function.comp_def] using hac
  obtain ⟨g, hg, hglaw, hgsupport⟩ :=
    exists_counted_observation_density_with_support μ (ν.prod Measure.count) F hF
      hbaseold R hR hsupport
  have hflaw₀ : μ.map (fun s => (a s, b s)) =
      (ν.prod Measure.count).withDensity (leftLabelDensity g) := by
    calc
      _ = (μ.map F).map Prod.fst := by rw [Measure.map_map measurable_fst hF]; rfl
      _ = _ := by rw [hglaw, map_fst_withDensity_prod_count _ _ hg]; rfl
  have hhlaw₀ : μ.map (fun s => (a s, c s)) =
      (ν.prod Measure.count).withDensity (rightLabelDensity g) := by
    calc
      _ = ((μ.map F).map rebinSwap).map Prod.fst := by
        rw [Measure.map_map measurable_fst rebinSwap.measurable,
          Measure.map_map (measurable_fst.comp rebinSwap.measurable) hF]
        rfl
      _ = _ := by
        rw [hglaw, map_rebinSwap_withDensity ν g hg]
        have hs : Measurable (fun p : (X × C) × B => g (rebinSwap.symm p)) :=
          hg.comp rebinSwap.symm.measurable
        exact map_fst_withDensity_prod_count (ν.prod (Measure.count : Measure C)) _ hs
  have hr : ∀ᵐ p ∂ν.prod (Measure.count : Measure C),
      ∃ S : Finset B, S.card ≤ D ∧ ∀ b ∉ S, g ((p.1, b), p.2) = 0 := by
    apply Filter.Eventually.of_forall
    intro p
    obtain ⟨S, hS, hs⟩ := hright p
    exact ⟨S, hS, fun b hb => hgsupport _ (hs b hb)⟩
  have hmass :
      ((ν.prod (Measure.count : Measure B)).prod Measure.count).withDensity g univ = μ univ := by
    rw [← hglaw, Measure.map_apply hF MeasurableSet.univ, preimage_univ]
  have hBad : MeasurableSet {p : (X × B) × C |
      leftLabelDensity g p.1 < ε * rightLabelDensity g (p.1.1, p.2)} :=
    measurableSet_lt ((measurable_leftLabelDensity hg).comp measurable_fst)
      (measurable_const.mul ((measurable_rightLabelDensity hg).comp
        (measurable_fst.fst.prodMk measurable_snd)))
  have hbound := rebin_reverse_low_density_mass ν g hg ε D hr
  rw [hmass, ← hglaw, Measure.map_apply hF hBad] at hbound
  have heqf := observed_density_ae_eq μ (ν.prod Measure.count) _ (ha.prodMk hb)
    f (leftLabelDensity g) hf (measurable_leftLabelDensity hg) hflaw hflaw₀
  have heqh := observed_density_ae_eq μ (ν.prod Measure.count) _ (ha.prodMk hc)
    h (rightLabelDensity g) hh (measurable_rightLabelDensity hg) hhlaw hhlaw₀
  have heq : μ {s | f (a s, b s) < ε * h (a s, c s)} =
      μ {s | leftLabelDensity g (a s, b s) < ε * rightLabelDensity g (a s, c s)} := by
    apply measure_congr
    filter_upwards [heqf, heqh] with s hs ht
    simp only [hs, ht]
  rw [heq]
  exact hbound

end Submission.Lib.K4CoreTools.Framework



/-!
# Upper density comparison with a bound on only the forward frame

A new velocity cell maps into at most (4K+3)^2 old cells when the new-to-old
matrix entries are bounded by K. The inverse frame may be arbitrarily large.
-/

namespace Submission.Lib.K4CoreTools.Framework

open Set MeasureTheory
open scoped ENNReal

/-- A bound on the new-to-old matrix alone controls the mass where the new
observed density is much larger than the old observed density. -/
theorem matrix_upper_rebin_density_comparison {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure X) [SigmaFinite ν]
    (base : A → X) (v : A → Fin 2 → ℝ) (hbase : Measurable base) (hv : Measurable v)
    (hac : μ.map base ≪ ν)
    (M : X → Matrix (Fin 2) (Fin 2) ℝ) (b : X → Fin 2 → ℝ) (K : ℕ)
    (hM : Measurable M) (hb : Measurable b) (hMb : ∀ z i j, |M z i j| ≤ K)
    (f h : X × (Fin 2 → ℤ) → ENNReal) (hf : Measurable f) (hh : Measurable h)
    (hflaw : μ.map (fun s => (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋)) =
      (ν.prod Measure.count).withDensity f)
    (hhlaw : μ.map (fun s => (base s, fun j => ⌊v s j⌋)) =
      (ν.prod Measure.count).withDensity h) (ε : ENNReal) :
    μ {s | f (base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋) <
      ε * h (base s, fun j => ⌊v s j⌋)} ≤ ε * ((4 * K + 3) ^ 2 : ℕ) * μ univ := by
  have hold : Measurable (fun s : A => fun j : Fin 2 =>
      (⌊(M (base s)).mulVec (v s) j + b (base s) j⌋ : ℤ)) := by
    apply Measurable.of_eval
    intro j
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have hnew : Measurable (fun s : A => fun j : Fin 2 => (⌊v s j⌋ : ℤ)) := by fun_prop
  let R : Set ((X × (Fin 2 → ℤ)) × (Fin 2 → ℤ)) :=
    {p | p.1.2 ∈ matrixRebinCandidates (M p.1.1) (b p.1.1) K p.2}
  have hR : MeasurableSet R :=
    (measurableSet_matrixCandidateRelation M b K hM hb).preimage
      (show Measurable (fun p : (X × (Fin 2 → ℤ)) × (Fin 2 → ℤ) =>
        ((p.1.1, p.2), p.1.2)) by fun_prop)
  have hsupport : ∀ᵐ s ∂μ,
      ((base s, fun j => ⌊(M (base s)).mulVec (v s) j + b (base s) j⌋),
        fun j => ⌊v s j⌋) ∈ R := by
    apply ae_of_all
    intro s
    exact matrix_rebin_mem_candidates _ _ K (hMb _) _
  have hright (p : X × (Fin 2 → ℤ)) : ∃ S : Finset (Fin 2 → ℤ),
      S.card ≤ (4 * K + 3) ^ 2 ∧ ∀ c ∉ S, ((p.1, c), p.2) ∉ R := by
    exact ⟨matrixRebinCandidates (M p.1) (b p.1) K p.2,
      card_matrixRebinCandidates _ _ _ _, fun c hc hrel => hc hrel⟩
  exact one_sided_rebin_density_comparison_of_laws μ ν base _ _ hbase hold hnew hac
    R hR hsupport ((4 * K + 3) ^ 2) hright f h hf hh hflaw hhlaw ε

/-- The same one-sided comparison for all original weighted worlds at once. -/
theorem weighted_matrix_upper_rebin_density_comparison {ι A X : Type*} [Fintype ι]
    [MeasurableSpace A] [MeasurableSpace X]
    (w : ι → ENNReal) (μ : ι → Measure A) [∀ i, IsFiniteMeasure (μ i)]
    (ν : ι → Measure X) [∀ i, SigmaFinite (ν i)]
    (base : ι → A → X) (v : ι → A → Fin 2 → ℝ)
    (hbase : ∀ i, Measurable (base i)) (hv : ∀ i, Measurable (v i))
    (hac : ∀ i, (μ i).map (base i) ≪ ν i)
    (M : ι → X → Matrix (Fin 2) (Fin 2) ℝ) (b : ι → X → Fin 2 → ℝ) (K : ℕ)
    (hM : ∀ i, Measurable (M i)) (hb : ∀ i, Measurable (b i))
    (hMb : ∀ i z j l, |M i z j l| ≤ K)
    (f h : ι → X × (Fin 2 → ℤ) → ENNReal)
    (hf : ∀ i, Measurable (f i)) (hh : ∀ i, Measurable (h i))
    (hflaw : ∀ i, (μ i).map (fun s =>
      (base i s, fun j => ⌊(M i (base i s)).mulVec (v i s) j + b i (base i s) j⌋)) =
      ((ν i).prod Measure.count).withDensity (f i))
    (hhlaw : ∀ i, (μ i).map (fun s => (base i s, fun j => ⌊v i s j⌋)) =
      ((ν i).prod Measure.count).withDensity (h i)) (ε : ENNReal) :
    (∑ i, w i * μ i {s |
      f i (base i s, fun j => ⌊(M i (base i s)).mulVec (v i s) j + b i (base i s) j⌋) <
        ε * h i (base i s, fun j => ⌊v i s j⌋)}) ≤
      ε * ((4 * K + 3) ^ 2 : ℕ) * (∑ i, w i * μ i univ) := by
  calc
    _ ≤ ∑ i, w i * (ε * ((4 * K + 3) ^ 2 : ℕ) * μ i univ) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul' le_rfl (matrix_upper_rebin_density_comparison
        (μ i) (ν i) (base i) (v i) (hbase i) (hv i) (hac i)
        (M i) (b i) K (hM i) (hb i) (hMb i)
        (f i) (h i) (hf i) (hh i) (hflaw i) (hhlaw i) ε)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end Submission.Lib.K4CoreTools.Framework



/-!
# Composing density comparisons with power-small exceptional sets

The hidden-grid correction and the velocity-frame correction can be made in
succession. Splitting the tolerance in half composes their ratio comparisons.
-/

namespace Submission.Lib.K4CoreTools

open Set MeasureTheory Filter
open scoped ENNReal

/-- Lower density comparisons up to every fixed power are transitive. -/
theorem powerSmall_lower_ratio_trans {α : ℕ → Type*} [∀ k, MeasurableSpace (α k)]
    (N : ℕ → ℝ) (hN : ∀ k, 0 < N k) (hNt : Tendsto N atTop atTop)
    (μ : (k : ℕ) → Measure (α k)) (f g h : (k : ℕ) → α k → ENNReal)
    (hfg : ∀ ε : ℝ, 0 < ε → IsPowerSmall N
      (fun k => μ k {x | f k x < ENNReal.ofReal (N k ^ (-ε)) * g k x}))
    (hgh : ∀ ε : ℝ, 0 < ε → IsPowerSmall N
      (fun k => μ k {x | g k x < ENNReal.ofReal (N k ^ (-ε)) * h k x})) :
    ∀ ε : ℝ, 0 < ε → IsPowerSmall N
      (fun k => μ k {x | f k x < ENNReal.ofReal (N k ^ (-ε)) * h k x}) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  apply (IsPowerSmall.add hNt (hfg (ε / 2) hhalf) (hgh (ε / 2) hhalf)).mono
  apply Eventually.of_forall
  intro k
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_contra hbad
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hbad
  have hprod : ENNReal.ofReal (N k ^ (-(ε / 2))) *
      ENNReal.ofReal (N k ^ (-(ε / 2))) = ENNReal.ofReal (N k ^ (-ε)) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (hN k).le _), ← Real.rpow_add (hN k)]
    congr 2
    ring
  have hbound := (mul_le_mul' le_rfl hbad.2).trans hbad.1
  rw [← mul_assoc, hprod] at hbound
  exact not_lt_of_ge hbound hx

end Submission.Lib.K4CoreTools

/- From this LOT tree, o006/x0006 commit 10cddf7, FiniteEntropy.lean. -/

/-!
Finite readings and conditional information, using the pinned Shannon entropy API.
The probability vector may itself be the joint law of readings on a continuous space.
-/

namespace Submission.Lib.K4CoreTools.FiniteEntropy

open Finset
open LeanPool.Shannon1948Formalization

noncomputable section

variable {Ω α β γ δ : Type} [Fintype Ω] [Fintype α] [Fintype β]
  [Fintype γ] [Fintype δ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

/-- The law of a finite reading. -/
def push (p : ProbDist Ω) (X : Ω → α) : ProbDist α := by
  classical
  refine ⟨fun a => ∑ ω, if X ω = a then p ω else 0, ?_, ?_⟩
  · intro a
    exact sum_nonneg fun ω _ => by split_ifs; exact prob_nonneg p ω; exact le_rfl
  · rw [sum_comm]
    simpa using prob_sum_eq_one p

lemma push_apply (p : ProbDist Ω) (X : Ω → α) (a : α) :
    push p X a = ∑ ω, if X ω = a then p ω else 0 := by
  classical
  rfl

lemma push_expectation (p : ProbDist Ω) (X : Ω → α) (f : α → ℝ) :
    ∑ a, push p X a * f a = ∑ ω, p ω * f (X ω) := by
  classical
  simp_rw [push_apply, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  simp

lemma push_comp (p : ProbDist Ω) (X : Ω → α) (f : α → β) :
    push (push p X) f = push p (f ∘ X) := by
  classical
  apply Subtype.ext
  funext b
  change (∑ a, if f a = b then push p X a else 0) =
    ∑ ω, if f (X ω) = b then p ω else 0
  simpa only [mul_ite, mul_one, mul_zero] using
    push_expectation p X (fun a => if f a = b then 1 else 0)

lemma push_id [DecidableEq Ω] (p : ProbDist Ω) : push p id = p := by
  classical
  apply Subtype.ext
  funext ω
  simp [push_apply]

/-- Entropy of a finite reading, in natural logarithms. -/
def readingEntropy (p : ProbDist Ω) (X : Ω → α) : ℝ := entropyNat (push p X)

/-- Conditional entropy as a difference of joint and marginal entropies. -/
def conditionalEntropy (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) : ℝ :=
  readingEntropy p (fun ω => (C ω, X ω)) - readingEntropy p C

/-- Conditional mutual information. -/
def conditionalMutualInformation (p : ProbDist Ω) (X : Ω → α)
    (Y : Ω → β) (C : Ω → γ) : ℝ :=
  conditionalEntropy p X C + conditionalEntropy p Y C -
    conditionalEntropy p (fun ω => (X ω, Y ω)) C


lemma marginalFst_push_pair (p : ProbDist Ω) (X : Ω → α) (Y : Ω → β) :
    marginalFst (push p (fun ω => (X ω, Y ω))) = push p X := by
  classical
  apply Subtype.ext
  funext a
  change (∑ b, ∑ ω, if (X ω, Y ω) = (a, b) then p ω else 0) =
    ∑ ω, if X ω = a then p ω else 0
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases h : X ω = a <;> simp [Prod.mk.injEq, h]

lemma marginalSnd_push_pair (p : ProbDist Ω) (X : Ω → α) (Y : Ω → β) :
    marginalSnd (push p (fun ω => (X ω, Y ω))) = push p Y := by
  classical
  apply Subtype.ext
  funext b
  change (∑ a, ∑ ω, if (X ω, Y ω) = (a, b) then p ω else 0) =
    ∑ ω, if Y ω = b then p ω else 0
  rw [sum_comm]
  apply sum_congr rfl
  intro ω _
  by_cases h : Y ω = b <;> simp [Prod.mk.injEq, h]

lemma readingEntropy_sample (p : ProbDist Ω) (X : Ω → α) :
    readingEntropy p X = -∑ ω, p ω * Real.log (push p X (X ω)) := by
  unfold readingEntropy entropyNat
  rw [push_expectation]

lemma readingEntropy_eq_of_fibers (p : ProbDist Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') :
    readingEntropy p X = readingEntropy p Y := by
  classical
  rw [readingEntropy_sample, readingEntropy_sample]
  congr 1
  apply sum_congr rfl
  intro ω _
  have hm : push p X (X ω) = push p Y (Y ω) := by
    simp_rw [push_apply, h]
  rw [hm]

lemma readingEntropy_pair_comm (p : ProbDist Ω) (X : Ω → α) (Y : Ω → β) :
    readingEntropy p (fun ω => (X ω, Y ω)) =
      readingEntropy p (fun ω => (Y ω, X ω)) :=
  readingEntropy_eq_of_fibers p _ _ (by simp [and_comm])

lemma readingEntropy_pair_assoc (p : ProbDist Ω) (X : Ω → α)
    (Y : Ω → β) (Z : Ω → γ) :
    readingEntropy p (fun ω => ((X ω, Y ω), Z ω)) =
      readingEntropy p (fun ω => (X ω, (Y ω, Z ω))) :=
  readingEntropy_eq_of_fibers p _ _ (by simp [and_assoc])

lemma conditionalEntropy_eq_library (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) :
    conditionalEntropy p X C = condEntropy (push p (fun ω => (C ω, X ω))) := by
  have h := chain_rule (push p (fun ω => (C ω, X ω)))
  rw [marginalFst_push_pair] at h
  unfold conditionalEntropy readingEntropy
  linarith

lemma conditionalEntropy_nonneg (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) :
    0 ≤ conditionalEntropy p X C := by
  rw [conditionalEntropy_eq_library]
  exact condEntropy_nonneg _

lemma conditionalEntropy_le_entropy (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) :
    conditionalEntropy p X C ≤ readingEntropy p X := by
  rw [conditionalEntropy_eq_library]
  have h := condEntropy_le_entropyNat (push p (fun ω => (C ω, X ω)))
  simpa only [marginalSnd_push_pair, readingEntropy] using h

lemma conditional_chain_rule (p : ProbDist Ω) (X : Ω → α)
    (Y : Ω → β) (C : Ω → γ) :
    conditionalEntropy p (fun ω => (X ω, Y ω)) C =
      conditionalEntropy p X C + conditionalEntropy p Y (fun ω => (C ω, X ω)) := by
  unfold conditionalEntropy
  rw [readingEntropy_pair_assoc]
  ring


lemma self_le_push (p : ProbDist Ω) (C : Ω → γ) (ω : Ω) :
    p ω ≤ push p C (C ω) := by
  classical
  rw [push_apply]
  have h := single_le_sum (s := univ)
    (f := fun ω' => if C ω' = C ω then p ω' else 0)
    (fun ω' _ => by split_ifs; exact prob_nonneg p ω'; exact le_rfl) (mem_univ ω)
  simpa using h

/-- Conditioning on a positive-mass reading; a null fiber uses the original law. -/
def condition (p : ProbDist Ω) (C : Ω → γ) (c : γ) : ProbDist Ω := by
  classical
  by_cases h : 0 < push p C c
  · refine ⟨fun ω => (if C ω = c then p ω else 0) / push p C c, ?_, ?_⟩
    · intro ω
      exact div_nonneg (by split_ifs; exact prob_nonneg p ω; exact le_rfl) h.le
    · rw [← sum_div]
      change push p C c / push p C c = 1
      exact div_self h.ne'
  · exact p

lemma condition_weight (p : ProbDist Ω) (C : Ω → γ) (c : γ) (ω : Ω) :
    push p C c * condition p C c ω = if C ω = c then p ω else 0 := by
  classical
  by_cases h : 0 < push p C c
  · simp [condition, h, mul_div_cancel₀, h.ne']
  · have h0 : push p C c = 0 := le_antisymm (le_of_not_gt h) (prob_nonneg _ _)
    simp only [h0, zero_mul]
    split_ifs with hc
    · have hle := self_le_push p C ω
      rw [hc, h0] at hle
      exact (le_antisymm hle (prob_nonneg p ω)).symm
    · rfl

lemma conditional_reading_weight (p : ProbDist Ω) (X : Ω → α)
    (C : Ω → γ) (c : γ) (a : α) :
    push p C c * push (condition p C c) X a =
      push p (fun ω => (C ω, X ω)) (c, a) := by
  classical
  rw [push_apply (condition p C c) X a, push_apply p (fun ω => (C ω, X ω)) (c, a),
    mul_sum]
  apply sum_congr rfl
  intro ω _
  by_cases hX : X ω = a
  · simp only [hX, ite_true]
    rw [condition_weight]
    simp [Prod.mk.injEq]
  · simp [hX, Prod.mk.injEq]

/-- Conditional entropy is the mean entropy of the conditional laws. -/
lemma conditionalEntropy_average (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) :
    conditionalEntropy p X C =
      ∑ c, push p C c * readingEntropy (condition p C c) X := by
  classical
  rw [conditionalEntropy_eq_library]
  unfold condEntropy readingEntropy entropyNat
  rw [Fintype.sum_prod_type, ← sum_neg_distrib]
  apply sum_congr rfl
  intro c _
  rw [mul_neg, mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [marginalFst_push_pair]
  have hw := conditional_reading_weight p X C c a
  by_cases h : push p C c = 0
  · have hj : push p (fun ω => (C ω, X ω)) (c, a) = 0 := by
      simpa only [h, zero_mul] using hw.symm
    simp [h, hj]
  · have hq : push p (fun ω => (C ω, X ω)) (c, a) / push p C c =
        push (condition p C c) X a := by
      rw [← hw]
      exact mul_div_cancel_left₀ _ h
    rw [hq, ← hw]
    ring

lemma readingEntropy_pair_le (p : ProbDist Ω) (X : Ω → α) (Y : Ω → β) :
    readingEntropy p (fun ω => (X ω, Y ω)) ≤
      readingEntropy p X + readingEntropy p Y := by
  exact (entropyNat_jointLe_add (push p (fun ω => (X ω, Y ω)))).trans_eq
    (by rw [marginalFst_push_pair, marginalSnd_push_pair]; rfl)

/-- Nonnegativity of conditional mutual information, including null fibers. -/
lemma conditionalMutualInformation_nonneg (p : ProbDist Ω) (X : Ω → α)
    (Y : Ω → β) (C : Ω → γ) :
    0 ≤ conditionalMutualInformation p X Y C := by
  unfold conditionalMutualInformation
  rw [conditionalEntropy_average, conditionalEntropy_average, conditionalEntropy_average]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_nonneg
  intro c _
  have h := readingEntropy_pair_le (condition p C c) X Y
  nlinarith [prob_nonneg (push p C) c]


lemma conditionalEntropy_condition_comm (p : ProbDist Ω) (X : Ω → α)
    (A : Ω → β) (C : Ω → γ) :
    conditionalEntropy p X (fun ω => (A ω, C ω)) =
      conditionalEntropy p X (fun ω => (C ω, A ω)) := by
  unfold conditionalEntropy
  congr 1
  · exact readingEntropy_eq_of_fibers p _ _ (by simp [and_comm])
  · exact readingEntropy_pair_comm p A C

/-- Adding a finite reading to the conditioner cannot increase entropy. -/
lemma conditionalEntropy_condition_pair_le (p : ProbDist Ω) (X : Ω → α)
    (A : Ω → β) (C : Ω → γ) :
    conditionalEntropy p X (fun ω => (A ω, C ω)) ≤ conditionalEntropy p X A := by
  have h := conditionalMutualInformation_nonneg p C X A
  unfold conditionalMutualInformation at h
  rw [conditional_chain_rule] at h
  linarith

/-- The common-information inequality with the shared conditioner retained. -/
lemma common_information_retained (p : ProbDist Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) (Z : Ω → δ) :
    conditionalEntropy p Z C ≤
      conditionalEntropy p Z (fun ω => (C ω, A ω)) +
      conditionalEntropy p Z (fun ω => (C ω, B ω)) +
      conditionalMutualInformation p A B C := by
  have hI := conditionalMutualInformation_nonneg p A B (fun ω => (C ω, Z ω))
  have hZ := conditionalEntropy_nonneg p Z (fun ω => (C ω, (A ω, B ω)))
  have hA : readingEntropy p (fun ω => ((C ω, A ω), Z ω)) =
      readingEntropy p (fun ω => ((C ω, Z ω), A ω)) :=
    readingEntropy_eq_of_fibers p _ _ (by simp [and_comm, and_assoc])
  have hB : readingEntropy p (fun ω => ((C ω, B ω), Z ω)) =
      readingEntropy p (fun ω => ((C ω, Z ω), B ω)) :=
    readingEntropy_eq_of_fibers p _ _ (by simp [and_comm, and_assoc])
  have hAB : readingEntropy p (fun ω => ((C ω, (A ω, B ω)), Z ω)) =
      readingEntropy p (fun ω => ((C ω, Z ω), (A ω, B ω))) :=
    readingEntropy_eq_of_fibers p _ _ (by simp [and_comm, and_assoc])
  unfold conditionalMutualInformation conditionalEntropy at hI hZ ⊢
  rw [hA, hB]
  rw [hAB] at hZ
  linarith

/-- `H(Z|C) ≤ H(Z|B) + H(Z|A) + I(A;B|C)`, with no support or positivity
assumptions on individual conditioning fibers. -/
lemma common_information (p : ProbDist Ω) (A : Ω → α) (B : Ω → β)
    (C : Ω → γ) (Z : Ω → δ) :
    conditionalEntropy p Z C ≤ conditionalEntropy p Z B +
      conditionalEntropy p Z A + conditionalMutualInformation p A B C := by
  have h := common_information_retained p A B C Z
  have hA := conditionalEntropy_condition_pair_le p Z A C
  have hB := conditionalEntropy_condition_pair_le p Z B C
  rw [conditionalEntropy_condition_comm p Z A C] at hA
  rw [conditionalEntropy_condition_comm p Z B C] at hB
  linarith

end
end Submission.Lib.K4CoreTools.FiniteEntropy

/- From this LOT tree, o006/x0006 commit 10cddf7, MeasureEntropy.lean. -/

namespace Submission.Lib.K4CoreTools.MeasureEntropy

open MeasureTheory Finset
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
  [MeasurableSingletonClass α] [MeasurableSingletonClass β]
  [MeasurableSingletonClass γ] [MeasurableSingletonClass δ]

/-- A probability measure on a finite alphabet as a probability vector. -/
def ofMeasure (μ : Measure α) [IsProbabilityMeasure μ] : ProbDist α :=
  ⟨fun a => μ.real {a}, fun _ => measureReal_nonneg,
    by simp⟩

/-- The finite law of a measurable reading of a possibly continuous sample. -/
def law (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) : ProbDist α :=
  ofMeasure (μ.map X)

lemma push_ofMeasure [DecidableEq β] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → β) (hf : Measurable f) :
    push (ofMeasure μ) f = law μ f := by
  classical
  apply Subtype.ext
  funext b
  rw [push_apply]
  change (∑ a, if f a = b then μ.real {a} else 0) = ((μ.map f) {b}).toReal
  rw [Measure.map_apply hf (measurableSet_singleton b)]
  have h := sum_measureReal_singleton (μ := μ) (univ.filter (fun a => f a = b))
  simpa [sum_filter, Set.preimage, measureReal_def] using h

lemma push_law [DecidableEq β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (hX : Measurable X) (f : α → β) (hf : Measurable f) :
    push (law μ X) f = law μ (f ∘ X) := by
  unfold law
  rw [push_ofMeasure _ f hf]
  unfold law
  apply Subtype.ext
  funext b
  change (((μ.map X).map f) {b}).toReal = ((μ.map (f ∘ X)) {b}).toReal
  rw [Measure.map_map hf hX]

/-- Entropy of a finite reading under an arbitrary probability measure. -/
def entropy (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α) : ℝ :=
  entropyNat (law μ X)

/-- Conditional entropy of finite readings. -/
def condEntropy (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → α)
    (C : Ω → γ) : ℝ :=
  entropy μ (fun ω => (C ω, X ω)) - entropy μ C

/-- Conditional mutual information of finite readings. -/
def condMutualInformation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) : ℝ :=
  condEntropy μ A C + condEntropy μ B C - condEntropy μ (fun ω => (A ω, B ω)) C

lemma readingEntropy_law [DecidableEq β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (hX : Measurable X) (f : α → β) (hf : Measurable f) :
    readingEntropy (law μ X) f = entropy μ (f ∘ X) := by
  unfold readingEntropy entropy
  rw [push_law μ X hX f hf]

lemma conditionalEntropy_law [DecidableEq β] [DecidableEq γ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (hX : Measurable X) (f : α → β) (g : α → γ)
    (hf : Measurable f) (hg : Measurable g) :
    conditionalEntropy (law μ X) f g = condEntropy μ (f ∘ X) (g ∘ X) := by
  unfold conditionalEntropy condEntropy
  rw [readingEntropy_law μ X hX _ (hg.prodMk hf), readingEntropy_law μ X hX g hg]
  rfl

lemma conditionalMutualInformation_law [DecidableEq β] [DecidableEq γ] [DecidableEq δ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (hX : Measurable X) (f : α → β) (g : α → γ) (c : α → δ)
    (hf : Measurable f) (hg : Measurable g) (hc : Measurable c) :
    conditionalMutualInformation (law μ X) f g c =
      condMutualInformation μ (f ∘ X) (g ∘ X) (c ∘ X) := by
  unfold conditionalMutualInformation condMutualInformation
  rw [conditionalEntropy_law μ X hX f c hf hc,
    conditionalEntropy_law μ X hX g c hg hc,
    conditionalEntropy_law μ X hX _ c (hf.prodMk hg) hc]
  rfl


lemma condEntropy_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → α) (C : Ω → γ) (hX : Measurable X) (hC : Measurable C) :
    0 ≤ condEntropy μ X C := by
  classical
  have h := FiniteEntropy.conditionalEntropy_nonneg
    (law μ (fun ω => (C ω, X ω))) Prod.snd Prod.fst
  rw [conditionalEntropy_law μ _ (hC.prodMk hX) _ _ measurable_snd measurable_fst] at h
  exact h

/-- The common-information inequality for finite measurable readings of a continuous
probability space. -/
lemma common_information (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Ω → α) (B : Ω → β) (C : Ω → γ) (Z : Ω → δ)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hZ : Measurable Z) :
    condEntropy μ Z C ≤ condEntropy μ Z B + condEntropy μ Z A +
      condMutualInformation μ A B C := by
  classical
  let R : Ω → α × β × γ × δ := fun ω => (A ω, B ω, C ω, Z ω)
  have hR : Measurable R := hA.prodMk (hB.prodMk (hC.prodMk hZ))
  let a : α × β × γ × δ → α := Prod.fst
  let b : α × β × γ × δ → β := fun r => r.2.1
  let c : α × β × γ × δ → γ := fun r => r.2.2.1
  let z : α × β × γ × δ → δ := fun r => r.2.2.2
  have ha : Measurable a := measurable_fst
  have hb : Measurable b := measurable_fst.comp measurable_snd
  have hc : Measurable c := measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hz : Measurable z := measurable_snd.comp (measurable_snd.comp measurable_snd)
  have h := FiniteEntropy.common_information (law μ R) a b c z
  rw [conditionalEntropy_law μ R hR z c hz hc,
    conditionalEntropy_law μ R hR z b hz hb,
    conditionalEntropy_law μ R hR z a hz ha,
    conditionalMutualInformation_law μ R hR a b c ha hb hc] at h
  exact h

end
end Submission.Lib.K4CoreTools.MeasureEntropy

/- From this LOT tree, o006/x0006 commit 10cddf7, EntropyDistortion.lean. -/

/-! Entropy loss under bounded changes of law, including conditioning on dense events. -/

namespace Submission.Lib.K4CoreTools.EntropyDistortion

open Finset
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {Ω α : Type} [Fintype Ω] [Fintype α]

/-- Cross entropy of the selected law `q` against the reference law `p`. -/
def crossEntropy (q p : ProbDist α) : ℝ := -∑ a, q a * Real.log (p a)

/-- Relative entropy of `q` with respect to `p`. Support hypotheses belong to the lemmas. -/
def relativeEntropy (q p : ProbDist α) : ℝ :=
  ∑ a, q a * Real.log (q a / p a)

lemma relativeEntropy_eq_cross_sub_entropy (q p : ProbDist α)
    (hsupp : ∀ a, 0 < q a → 0 < p a) :
    relativeEntropy q p = crossEntropy q p - entropyNat q := by
  unfold relativeEntropy crossEntropy entropyNat
  calc
    (∑ a, q a * Real.log (q a / p a)) =
        ∑ a, (q a * Real.log (q a) - q a * Real.log (p a)) := by
      apply sum_congr rfl
      intro a _
      by_cases hq : q a = 0
      · simp [hq]
      · rw [Real.log_div hq (hsupp a (lt_of_le_of_ne (prob_nonneg q a) (Ne.symm hq))).ne']
        ring
    _ = -(∑ a, q a * Real.log (p a)) - -(∑ a, q a * Real.log (q a)) := by
      rw [sum_sub_distrib]
      ring

lemma relativeEntropy_nonneg (q p : ProbDist α)
    (hsupp : ∀ a, 0 < q a → 0 < p a) :
    0 ≤ relativeEntropy q p := by
  have h := gibbs_inequality q p hsupp
  have heq : (∑ a, q a * Real.log (p a / q a)) = -relativeEntropy q p := by
    unfold relativeEntropy
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [show p a / q a = (q a / p a)⁻¹ by simp [inv_div], Real.log_inv]
    ring
  rw [heq] at h
  linarith

lemma support_of_domination (q p : ProbDist α) {K : ℝ}
    (hdom : ∀ a, q a ≤ K * p a) : ∀ a, 0 < q a → 0 < p a := by
  intro a hq
  by_contra h
  have hp : p a = 0 := le_antisymm (le_of_not_gt h) (prob_nonneg p a)
  have := hdom a
  simp only [hp, mul_zero] at this
  linarith

lemma relativeEntropy_le_log (q p : ProbDist α) {K : ℝ}
    (hdom : ∀ a, q a ≤ K * p a) :
    relativeEntropy q p ≤ Real.log K := by
  have hsupp := support_of_domination q p hdom
  calc
    relativeEntropy q p ≤ ∑ a, q a * Real.log K := by
      apply sum_le_sum
      intro a _
      by_cases hq : q a = 0
      · simp [hq]
      · have hqpos := lt_of_le_of_ne (prob_nonneg q a) (Ne.symm hq)
        have hppos := hsupp a hqpos
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos hqpos hppos) ((div_le_iff₀ hppos).2 (hdom a)))
          hqpos.le
    _ = Real.log K := by rw [← sum_mul, prob_sum_eq_one q, one_mul]

/-- A change of law bounded by `K` loses at most `log K` entropy relative to the
reference surprisal. -/
lemma entropy_sandwich_of_domination (q p : ProbDist α) {K : ℝ}
    (hdom : ∀ a, q a ≤ K * p a) :
    crossEntropy q p - Real.log K ≤ entropyNat q ∧ entropyNat q ≤ crossEntropy q p := by
  have hsupp := support_of_domination q p hdom
  have h0 := relativeEntropy_nonneg q p hsupp
  have h1 := relativeEntropy_le_log q p hdom
  rw [relativeEntropy_eq_cross_sub_entropy q p hsupp] at h0 h1
  constructor <;> linarith

lemma push_domination [DecidableEq α] (q p : ProbDist Ω) (X : Ω → α) {K : ℝ}
    (hdom : ∀ ω, q ω ≤ K * p ω) :
    ∀ a, push q X a ≤ K * push p X a := by
  classical
  intro a
  rw [push_apply, push_apply, mul_sum]
  apply sum_le_sum
  intro ω _
  split_ifs
  · exact hdom ω
  · simp

/-- Entropy of a reading after selection is controlled by the original reading
probabilities and the single total selection loss. -/
lemma reading_entropy_sandwich [DecidableEq α] (q p : ProbDist Ω) (X : Ω → α)
    {K : ℝ} (hdom : ∀ ω, q ω ≤ K * p ω) :
    (-∑ ω, q ω * Real.log (push p X (X ω))) - Real.log K ≤ readingEntropy q X ∧
      readingEntropy q X ≤ -∑ ω, q ω * Real.log (push p X (X ω)) := by
  have h := entropy_sandwich_of_domination (push q X) (push p X)
    (push_domination q p X hdom)
  unfold crossEntropy at h
  rw [push_expectation] at h
  exact h

end
end Submission.Lib.K4CoreTools.EntropyDistortion

/- From this LOT tree, o006/x0006, DenseSelectionEntropy.lean. -/

/-! The time-fiber denominator budget for a dense tested event. -/

namespace Submission.Lib.K4CoreTools.DenseSelectionEntropy

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The logarithmic moment is controlled by the first moment, without a pointwise
upper bound for the random variable. -/
lemma log_moment_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    (h1 : ∀ᵐ x ∂μ, 1 ≤ f x) {M : ℝ} (hM : 0 < M)
    (hmean : (∫ x, f x ∂μ) ≤ M) :
    Integrable (fun x => Real.log (f x)) μ ∧
      (∫ x, Real.log (f x) ∂μ) ≤ Real.log M := by
  have hlog : Integrable (fun x => Real.log (f x)) μ := by
    apply hfi.mono' (Real.measurable_log.comp hf).aestronglyMeasurable
    filter_upwards [h1] with x hx
    change |Real.log (f x)| ≤ f x
    rw [abs_of_nonneg (Real.log_nonneg hx)]
    exact (Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hx)).trans
      (sub_le_self _ zero_le_one)
  refine ⟨hlog, ?_⟩
  have ht : Integrable (fun x => Real.log M + f x / M - 1) μ :=
    ((integrable_const _).add (hfi.div_const M)).sub (integrable_const _)
  have hle : (∫ x, Real.log (f x) ∂μ) ≤
      ∫ x, (Real.log M + f x / M - 1) ∂μ := by
    apply integral_mono_ae hlog ht
    filter_upwards [h1] with x hx
    have hxpos := lt_of_lt_of_le zero_lt_one hx
    have h := Real.log_le_sub_one_of_pos (div_pos hxpos hM)
    rw [Real.log_div hxpos.ne' hM.ne'] at h
    linarith
  have hc : Integrable (fun _ : Ω => Real.log M) μ := integrable_const _
  have hd : Integrable (fun x => f x / M) μ := hfi.div_const M
  have ho : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
  have hval : (∫ x, (Real.log M + f x / M - 1) ∂μ) =
      Real.log M + (∫ x, f x ∂μ) / M - 1 := by
    calc
      (∫ x, (Real.log M + f x / M - 1) ∂μ) =
          (∫ x, (Real.log M + f x / M) ∂μ) - (∫ _ : Ω, (1 : ℝ) ∂μ) :=
        integral_sub (hc.add hd) ho
      _ = Real.log M + (∫ x, f x ∂μ) / M - 1 := by
        rw [integral_add hc hd, integral_div]
        simp
  rw [hval] at hle
  have hquot := (div_le_one hM).2 hmean
  linarith

/-- The distribution of the time parameter after selection with success probability `s`.
The normalizer `m` is the single total selected mass. -/
def selectedLaw (μ : Measure Ω) (s : Ω → ℝ) (m : ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (s x / m))

lemma selectedLaw_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → ℝ) (hs : Measurable s) (hs01 : ∀ᵐ x ∂μ, 0 ≤ s x ∧ s x ≤ 1)
    {m : ℝ} (hm : 0 < m) (hmass : (∫ x, s x ∂μ) = m) :
    IsProbabilityMeasure (selectedLaw μ s m) := by
  have hsi : Integrable s μ := by
    apply (integrable_const (1 : ℝ)).mono' hs.aestronglyMeasurable
    filter_upwards [hs01] with x hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  constructor
  rw [selectedLaw, withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (hsi.div_const m)]
  · rw [integral_div, hmass, div_self hm.ne']
    simp
  · filter_upwards [hs01] with x hx
    exact div_nonneg hx.1 hm.le


/-- The reciprocal fiber success probability has mean at most the reciprocal total
selected mass. Null success fibers contribute no selected mass. -/
lemma selectedLaw_reciprocal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → ℝ) (hs : Measurable s) (hs0 : ∀ᵐ x ∂μ, 0 ≤ s x)
    {m : ℝ} (hm : 0 < m) :
    Integrable (fun x => (s x)⁻¹) (selectedLaw μ s m) ∧
      (∫ x, (s x)⁻¹ ∂selectedLaw μ s m) ≤ m⁻¹ := by
  have hd : Measurable (fun x => ENNReal.ofReal (s x / m)) :=
    (hs.div_const m).ennreal_ofReal
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (s x / m) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hb : ∀ᵐ x ∂μ,
      ‖(s x)⁻¹ * (ENNReal.ofReal (s x / m)).toReal‖ ≤ m⁻¹ := by
    filter_upwards [hs0] with x hx
    rw [ENNReal.toReal_ofReal (div_nonneg hx hm.le)]
    by_cases hzero : s x = 0
    · simp [hzero, inv_nonneg.mpr hm.le]
    · have heq : (s x)⁻¹ * (s x / m) = m⁻¹ := by field_simp
      rw [heq, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
  have hi : Integrable (fun x => (s x)⁻¹ * (ENNReal.ofReal (s x / m)).toReal) μ :=
    (integrable_const (m⁻¹)).mono'
      (hs.inv.mul hd.ennreal_toReal).aestronglyMeasurable hb
  refine ⟨(integrable_withDensity_iff hd htop).2 hi, ?_⟩
  rw [selectedLaw, integral_withDensity_eq_integral_toReal_smul hd htop]
  have hi' : Integrable (fun x => (ENNReal.ofReal (s x / m)).toReal • (s x)⁻¹) μ := by
    simpa only [smul_eq_mul, mul_comm] using hi
  have hle : (∫ x, (ENNReal.ofReal (s x / m)).toReal • (s x)⁻¹ ∂μ) ≤
      ∫ _ : Ω, m⁻¹ ∂μ := by
    apply integral_mono_ae hi' (integrable_const _)
    filter_upwards [hb] with x hx
    have hn : (s x)⁻¹ * (ENNReal.ofReal (s x / m)).toReal ≤
        ‖(s x)⁻¹ * (ENNReal.ofReal (s x / m)).toReal‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    simpa only [smul_eq_mul, mul_comm] using hn.trans hx
  simpa using hle

/-- The dense-event denominator loss is `log(1/m)` in expectation even when some
individual time fibers have arbitrarily small or zero success probability. -/
lemma selectedLaw_log_reciprocal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s : Ω → ℝ) (hs : Measurable s) (hs01 : ∀ᵐ x ∂μ, 0 ≤ s x ∧ s x ≤ 1)
    {m : ℝ} (hm : 0 < m) (hmass : (∫ x, s x ∂μ) = m) :
    Integrable (fun x => Real.log ((s x)⁻¹)) (selectedLaw μ s m) ∧
      (∫ x, Real.log ((s x)⁻¹) ∂selectedLaw μ s m) ≤ Real.log (m⁻¹) := by
  have := selectedLaw_probability μ s hs hs01 hm hmass
  have hrec := selectedLaw_reciprocal μ s hs (hs01.mono fun _ h => h.1) hm
  apply log_moment_le (selectedLaw μ s m) (fun x => (s x)⁻¹) hs.inv hrec.1 ?_
    (inv_pos.mpr hm) hrec.2
  have hd : Measurable (fun x => ENNReal.ofReal (s x / m)) :=
    (hs.div_const m).ennreal_ofReal
  apply (ae_withDensity_iff hd).2
  filter_upwards [hs01] with x hx hne
  have hdiv : 0 < s x / m := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hne)
  have hpos : 0 < s x := by
    have h := mul_pos hdiv hm
    rwa [div_mul_cancel₀ _ hm.ne'] at h
  have hrecip : (1 : ℝ) ≤ 1 / s x :=
    (le_div_iff₀ hpos).2 (by simpa using hx.2)
  simpa only [one_div] using hrecip

end
end Submission.Lib.K4CoreTools.DenseSelectionEntropy

/- From this LOT tree, o006/x0006, FibreEntropy.lean. -/

/-! Averaged finite-reading entropy bounds over a continuous conditioning parameter. -/

namespace Submission.Lib.K4CoreTools.FibreEntropy

open MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.EntropyDistortion
open Submission.Lib.K4CoreTools.DenseSelectionEntropy

noncomputable section

variable {T : Type*} [MeasurableSpace T] {α : Type} [Fintype α]

/-- The changes of law in individual fibers may have arbitrarily large costs;
only their mean logarithmic cost enters the entropy estimate. -/
lemma mean_entropy_sandwich (ν : Measure T) (p q : T → ProbDist α) (K : T → ℝ)
    (hdom : ∀ᵐ t ∂ν, ∀ a, q t a ≤ K t * p t a)
    (hH : Integrable (fun t => entropyNat (q t)) ν)
    (hC : Integrable (fun t => crossEntropy (q t) (p t)) ν)
    (hK : Integrable (fun t => Real.log (K t)) ν)
    {L : ℝ} (hbudget : (∫ t, Real.log (K t) ∂ν) ≤ L) :
    (∫ t, crossEntropy (q t) (p t) ∂ν) - L ≤ (∫ t, entropyNat (q t) ∂ν) ∧
      (∫ t, entropyNat (q t) ∂ν) ≤ ∫ t, crossEntropy (q t) (p t) ∂ν := by
  have hpoint := hdom.mono fun t ht => entropy_sandwich_of_domination (q t) (p t) ht
  have hlo := integral_mono_ae (hC.sub hK) hH (hpoint.mono fun _ h => h.1)
  have hup := integral_mono_ae hH hC (hpoint.mono fun _ h => h.2)
  have hlo' := (integral_sub hC hK).symm.trans_le hlo
  exact ⟨by linarith, hup⟩

/-- The entropy loss after a dense event is charged to its single total mass,
while its presampled-time fibers can have any positive success probabilities. -/
lemma dense_selected_entropy_sandwich (μ : Measure T) [IsProbabilityMeasure μ]
    (s : T → ℝ) (hs : Measurable s) (hs01 : ∀ᵐ t ∂μ, 0 ≤ s t ∧ s t ≤ 1)
    {m : ℝ} (hm : 0 < m) (hmass : (∫ t, s t ∂μ) = m)
    (p q : T → ProbDist α)
    (hdom : ∀ᵐ t ∂selectedLaw μ s m, ∀ a, q t a ≤ (s t)⁻¹ * p t a)
    (hH : Integrable (fun t => entropyNat (q t)) (selectedLaw μ s m))
    (hC : Integrable (fun t => crossEntropy (q t) (p t)) (selectedLaw μ s m)) :
    (∫ t, crossEntropy (q t) (p t) ∂selectedLaw μ s m) - Real.log (m⁻¹) ≤
        (∫ t, entropyNat (q t) ∂selectedLaw μ s m) ∧
      (∫ t, entropyNat (q t) ∂selectedLaw μ s m) ≤
        ∫ t, crossEntropy (q t) (p t) ∂selectedLaw μ s m := by
  have hlog := selectedLaw_log_reciprocal μ s hs hs01 hm hmass
  exact mean_entropy_sandwich (selectedLaw μ s m) p q (fun t => (s t)⁻¹)
    hdom hH hC hlog.1 hlog.2

/-- Common information can be averaged over a continuous parameter, for example
a presampled time tuple, once the four finite entropies are integrable. -/
lemma mean_common_information
    {S A B C Z : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype C] [Fintype Z]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq Z]
    (ν : Measure T) (p : T → ProbDist S)
    (a : T → S → A) (b : T → S → B) (c : T → S → C) (z : T → S → Z)
    (hZC : Integrable (fun t => FiniteEntropy.conditionalEntropy (p t) (z t) (c t)) ν)
    (hZB : Integrable (fun t => FiniteEntropy.conditionalEntropy (p t) (z t) (b t)) ν)
    (hZA : Integrable (fun t => FiniteEntropy.conditionalEntropy (p t) (z t) (a t)) ν)
    (hI : Integrable (fun t => FiniteEntropy.conditionalMutualInformation
      (p t) (a t) (b t) (c t)) ν) :
    (∫ t, FiniteEntropy.conditionalEntropy (p t) (z t) (c t) ∂ν) ≤
      (∫ t, FiniteEntropy.conditionalEntropy (p t) (z t) (b t) ∂ν) +
      (∫ t, FiniteEntropy.conditionalEntropy (p t) (z t) (a t) ∂ν) +
      ∫ t, FiniteEntropy.conditionalMutualInformation (p t) (a t) (b t) (c t) ∂ν := by
  have h := integral_mono hZC ((hZB.add hZA).add hI)
    (fun t => FiniteEntropy.common_information (p t) (a t) (b t) (c t) (z t))
  exact h.trans_eq ((integral_add (hZB.add hZA) hI).trans
    (congrArg (fun r => r + ∫ t, FiniteEntropy.conditionalMutualInformation
      (p t) (a t) (b t) (c t) ∂ν) (integral_add hZB hZA)))

end
end Submission.Lib.K4CoreTools.FibreEntropy

/- From this LOT tree, o006/x0006, EntropyConcentration.lean. -/

/-! Finite entropy bounds with an exceptional set of small probability mass. -/

namespace Submission.Lib.K4CoreTools.EntropyConcentration

open Finset Filter
open scoped Topology
open LeanPool.Shannon1948Formalization

noncomputable section

variable {α : Type} [Fintype α] [Nonempty α]

/-- Entropy of a nonnegative finite vector of mass `m` is at most
`m log |α| - m log m`, including the zero-mass case. -/
lemma finite_mass_entropy_le (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) :
    (∑ a, Real.negMulLog (w a)) ≤
      (∑ a, w a) * Real.log (Fintype.card α) + Real.negMulLog (∑ a, w a) := by
  classical
  let m := ∑ a, w a
  have hm0 : 0 ≤ m := sum_nonneg fun a _ => hw a
  by_cases hm : m = 0
  · have hw0 : ∀ a, w a = 0 := fun a =>
      (sum_eq_zero_iff_of_nonneg (fun a _ => hw a)).1 hm a (mem_univ a)
    simp [hw0]
  · have hmpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
    let q : ProbDist α := ⟨fun a => w a / m,
      fun a => div_nonneg (hw a) hm0, by rw [← sum_div]; exact div_self hm⟩
    have hdecomp : (∑ a, Real.negMulLog (w a)) =
        Real.negMulLog m + m * entropyNat q := by
      calc
        (∑ a, Real.negMulLog (w a)) =
            ∑ a, (q a * Real.negMulLog m + m * Real.negMulLog (q a)) := by
          apply sum_congr rfl
          intro a _
          have heq : w a = m * q a := by
            dsimp [q]
            field_simp
          rw [heq, Real.negMulLog_mul]
        _ = Real.negMulLog m + m * entropyNat q := by
          rw [sum_add_distrib, ← sum_mul, ← mul_sum, prob_sum_eq_one q,
            one_mul, ← entropyNat_eq_sum_negMulLog]
    have hmax := mul_le_mul_of_nonneg_left (entropyNat_le_log_card q) hm0
    change (∑ a, Real.negMulLog (w a)) ≤ m * Real.log (Fintype.card α) + Real.negMulLog m
    linarith

/-- Small exceptional probability mass cannot hide a large entropy contribution. -/
lemma entropy_on_set_le (p : ProbDist α) (S : Finset α) :
    (∑ a ∈ S, Real.negMulLog (p a)) ≤
      (∑ a ∈ S, p a) * Real.log (Fintype.card α) + Real.negMulLog (∑ a ∈ S, p a) := by
  classical
  have h := finite_mass_entropy_le (fun a => if a ∈ S then p a else 0)
    (fun a => by split_ifs; exact prob_nonneg p a; exact le_rfl)
  simpa [apply_ite] using h


/-- Quantitative conversion from typical surprisals to entropy. The exceptional
set is charged by its probability mass and the alphabet size. -/
lemma entropy_from_good_surprisal (p : ProbDist α) (S : Finset α) (L U : ℝ)
    (hgood : ∀ a, a ∉ S → 0 < p a → L ≤ -Real.log (p a) ∧ -Real.log (p a) ≤ U) :
    (1 - ∑ a ∈ S, p a) * L ≤ entropyNat p ∧
      entropyNat p ≤ (1 - ∑ a ∈ S, p a) * U +
        (∑ a ∈ S, p a) * Real.log (Fintype.card α) + Real.negMulLog (∑ a ∈ S, p a) := by
  classical
  have hmass : (∑ a ∈ Sᶜ, p a) = 1 - ∑ a ∈ S, p a := by
    have h := sum_add_sum_compl S (fun a => p a)
    rw [prob_sum_eq_one p] at h
    linarith
  have hpart := sum_add_sum_compl S (fun a => Real.negMulLog (p a))
  rw [← entropyNat_eq_sum_negMulLog] at hpart
  have hbad0 : 0 ≤ ∑ a ∈ S, Real.negMulLog (p a) :=
    sum_nonneg fun a _ => Real.negMulLog_nonneg (prob_nonneg p a) (prob_le_one p a)
  have hbad := entropy_on_set_le p S
  have hlo : (∑ a ∈ Sᶜ, p a) * L ≤ ∑ a ∈ Sᶜ, Real.negMulLog (p a) := by
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    by_cases hpa : p a = 0
    · simp [hpa]
    · have h := hgood a (mem_compl.mp ha) (lt_of_le_of_ne (prob_nonneg p a) (Ne.symm hpa))
      calc
        p a * L ≤ p a * -Real.log (p a) := mul_le_mul_of_nonneg_left h.1 (prob_nonneg p a)
        _ = Real.negMulLog (p a) := by unfold Real.negMulLog; ring
  have hup : (∑ a ∈ Sᶜ, Real.negMulLog (p a)) ≤ (∑ a ∈ Sᶜ, p a) * U := by
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    by_cases hpa : p a = 0
    · simp [hpa]
    · have h := hgood a (mem_compl.mp ha) (lt_of_le_of_ne (prob_nonneg p a) (Ne.symm hpa))
      calc
        Real.negMulLog (p a) = p a * -Real.log (p a) := by unfold Real.negMulLog; ring
        _ ≤ p a * U := mul_le_mul_of_nonneg_left h.2 (prob_nonneg p a)
  rw [hmass] at hlo hup
  constructor <;> linarith

/-- Probability values with power-law exponent `e` give entropy `e log N`, up
to the tolerance and an explicit exceptional-mass error. -/
lemma entropy_from_power_probabilities (p : ProbDist α) (S : Finset α)
    {N : ℝ} (hN : 0 < N) (e ε : ℝ)
    (hgood : ∀ a, a ∉ S → 0 < p a →
      N ^ (-(e + ε)) ≤ p a ∧ p a ≤ N ^ (-(e - ε))) :
    (1 - ∑ a ∈ S, p a) * ((e - ε) * Real.log N) ≤ entropyNat p ∧
      entropyNat p ≤ (1 - ∑ a ∈ S, p a) * ((e + ε) * Real.log N) +
        (∑ a ∈ S, p a) * Real.log (Fintype.card α) + Real.negMulLog (∑ a ∈ S, p a) := by
  apply entropy_from_good_surprisal p S
  intro a ha hpa
  have h := hgood a ha hpa
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hN _) h.1
  have hup := Real.log_le_log hpa h.2
  rw [Real.log_rpow hN] at hlo hup
  constructor <;> linarith


lemma normalized_entropy_bounds (p : ProbDist α) (S : Finset α)
    {N : ℝ} (hN : 1 < N) (e ε C : ℝ) (he : 0 ≤ e + ε)
    (hcard : Real.log (Fintype.card α) ≤ C * Real.log N)
    (hgood : ∀ a, a ∉ S → 0 < p a →
      N ^ (-(e + ε)) ≤ p a ∧ p a ≤ N ^ (-(e - ε))) :
    (1 - ∑ a ∈ S, p a) * (e - ε) ≤ entropyNat p / Real.log N ∧
      entropyNat p / Real.log N ≤ e + ε + C * (∑ a ∈ S, p a) + (Real.log N)⁻¹ := by
  have hlog := Real.log_pos hN
  have h := entropy_from_power_probabilities p S (lt_trans zero_lt_one hN) e ε hgood
  have hm : 0 ≤ ∑ a ∈ S, p a := sum_nonneg fun a _ => prob_nonneg p a
  refine ⟨(le_div_iff₀ hlog).2 (by simpa only [mul_assoc] using h.1), ?_⟩
  have hbad := mul_le_mul_of_nonneg_left hcard hm
  have hne := Real.negMulLog_le_one_sub_self hm
  have hdrop := mul_nonneg hm (mul_nonneg he hlog.le)
  have htotal : entropyNat p ≤ (e + ε + C * (∑ a ∈ S, p a)) * Real.log N + 1 := by
    nlinarith [h.2]
  apply (div_le_iff₀ hlog).2
  nlinarith [inv_mul_cancel₀ hlog.ne']

/-- Typical power-law atom probabilities determine the entropy exponent, provided
the alphabet has polynomial size. Exceptional probability only has to tend to zero. -/
lemma entropy_exponent_limit
    {A : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (N : ℕ → ℝ) (hN : ∀ k, 2 ≤ N k) (hNt : Tendsto N atTop atTop)
    (p : (k : ℕ) → ProbDist (A k)) (S : ℝ → (k : ℕ) → Finset (A k))
    {e : ℝ} (he : 0 ≤ e) (C : ℝ)
    (hcard : ∀ᶠ k in atTop, Real.log (Fintype.card (A k)) ≤ C * Real.log (N k))
    (hsmall : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k => ∑ a ∈ S ε k, p k a) atTop (𝓝 0))
    (hgood : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ a, a ∉ S ε k → 0 < p k a →
        N k ^ (-(e + ε)) ≤ p k a ∧ p k a ≤ N k ^ (-(e - ε))) :
    Tendsto (fun k => entropyNat (p k) / Real.log (N k)) atTop (𝓝 e) := by
  have hInv : Tendsto (fun k => (Real.log (N k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hNt)
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := (e - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let δ : ℕ → ℝ := fun k => ∑ x ∈ S ε k, p k x
    have hδ : Tendsto δ atTop (𝓝 0) := hsmall ε hε
    have hbase : Tendsto (fun k => 1 - δ k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hδ)
    have hconst : Tendsto (fun _ : ℕ => e - ε) atTop (𝓝 (e - ε)) := tendsto_const_nhds
    have hlim : Tendsto (fun k => (1 - δ k) * (e - ε)) atTop (𝓝 (e - ε)) := by
      simpa using hbase.mul hconst
    have hlt := (tendsto_order.1 hlim).1 a (by dsimp [ε]; linarith)
    filter_upwards [hlt, hcard, hgood ε hε] with k hk hck hgk
    have hb := normalized_entropy_bounds (p k) (S ε k)
      (lt_of_lt_of_le one_lt_two (hN k)) e ε C (by linarith) hck hgk
    exact hk.trans_le hb.1
  · intro b hb
    let ε := (b - e) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let δ : ℕ → ℝ := fun k => ∑ x ∈ S ε k, p k x
    have hδ : Tendsto δ atTop (𝓝 0) := hsmall ε hε
    have hscaled : Tendsto (fun k => C * δ k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hδ
    have hconst : Tendsto (fun _ : ℕ => e + ε) atTop (𝓝 (e + ε)) := tendsto_const_nhds
    have hlim : Tendsto (fun k => e + ε + C * δ k + (Real.log (N k))⁻¹)
        atTop (𝓝 (e + ε)) := by
      simpa using (hconst.add hscaled).add hInv
    have hlt := (tendsto_order.1 hlim).2 b (by dsimp [ε]; linarith)
    filter_upwards [hlt, hcard, hgood ε hε] with k hk hck hgk
    have hbound := normalized_entropy_bounds (p k) (S ε k)
      (lt_of_lt_of_le one_lt_two (hN k)) e ε C (by linarith) hck hgk
    exact hbound.2.trans_lt hk

end
end Submission.Lib.K4CoreTools.EntropyConcentration

/- From this LOT tree, o006/x0006, DenseEntropyConcentration.lean. -/

namespace Submission.Lib.K4CoreTools.DenseEntropyConcentration

open Finset MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.EntropyConcentration
open Submission.Lib.K4CoreTools.EntropyDistortion
open Submission.Lib.K4CoreTools.DenseSelectionEntropy

noncomputable section

variable {α : Type} [Fintype α] [Nonempty α]

/-- Typical reference probabilities still control entropy after selection. The
exceptional mass is measured in the selected law, and only `log K` is lost. -/
lemma selected_entropy_from_good_surprisal (q p : ProbDist α) (S : Finset α)
    {K : ℝ} (hdom : ∀ a, q a ≤ K * p a) (L U : ℝ)
    (hgood : ∀ a, a ∉ S → 0 < p a → L ≤ -Real.log (p a) ∧ -Real.log (p a) ≤ U) :
    (1 - ∑ a ∈ S, q a) * L - Real.log K ≤ entropyNat q ∧
      entropyNat q ≤ (1 - ∑ a ∈ S, q a) * U +
        (∑ a ∈ S, q a) * Real.log (Fintype.card α) +
        Real.negMulLog (∑ a ∈ S, q a) + Real.log K := by
  classical
  have hsupp := support_of_domination q p hdom
  have hK : 1 ≤ K := by
    calc
      1 = ∑ a, q a := (prob_sum_eq_one q).symm
      _ ≤ ∑ a, K * p a := sum_le_sum fun a _ => hdom a
      _ = K := by rw [← mul_sum, prob_sum_eq_one p, mul_one]
  have hlogK := Real.log_nonneg hK
  have hmass : (∑ a ∈ Sᶜ, q a) = 1 - ∑ a ∈ S, q a := by
    have h := sum_add_sum_compl S (fun a => q a)
    rw [prob_sum_eq_one q] at h
    linarith
  have hmassle : (∑ a ∈ S, q a) ≤ 1 := by
    rw [← prob_sum_eq_one q]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun a _ _ => prob_nonneg q a)
  have hlogmass := mul_le_mul_of_nonneg_right hmassle hlogK
  have hpart : crossEntropy q p =
      (∑ a ∈ S, -(q a * Real.log (p a))) +
      (∑ a ∈ Sᶜ, -(q a * Real.log (p a))) := by
    calc
      crossEntropy q p = ∑ a, -(q a * Real.log (p a)) := by
        unfold crossEntropy
        rw [sum_neg_distrib]
      _ = _ := (sum_add_sum_compl S (fun a => -(q a * Real.log (p a)))).symm
  have hbad0 : 0 ≤ ∑ a ∈ S, -(q a * Real.log (p a)) := by
    apply sum_nonneg
    intro a _
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (prob_nonneg q a)
      (Real.log_nonpos (prob_nonneg p a) (prob_le_one p a)))
  have hgoodlo : (∑ a ∈ Sᶜ, q a) * L ≤
      ∑ a ∈ Sᶜ, -(q a * Real.log (p a)) := by
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    by_cases hq : q a = 0
    · simp [hq]
    · have hqpos := lt_of_le_of_ne (prob_nonneg q a) (Ne.symm hq)
      have h := mul_le_mul_of_nonneg_left
        (hgood a (mem_compl.mp ha) (hsupp a hqpos)).1 (prob_nonneg q a)
      simpa only [mul_neg] using h
  have hgoodup : (∑ a ∈ Sᶜ, -(q a * Real.log (p a))) ≤
      (∑ a ∈ Sᶜ, q a) * U := by
    rw [sum_mul]
    apply sum_le_sum
    intro a ha
    by_cases hq : q a = 0
    · simp [hq]
    · have hqpos := lt_of_le_of_ne (prob_nonneg q a) (Ne.symm hq)
      have h := mul_le_mul_of_nonneg_left
        (hgood a (mem_compl.mp ha) (hsupp a hqpos)).2 (prob_nonneg q a)
      simpa only [mul_neg] using h
  have hbadup : (∑ a ∈ S, -(q a * Real.log (p a))) ≤
      (∑ a ∈ S, Real.negMulLog (q a)) + (∑ a ∈ S, q a) * Real.log K := by
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    by_cases hq : q a = 0
    · simp [hq]
    · have hqpos := lt_of_le_of_ne (prob_nonneg q a) (Ne.symm hq)
      have hp := hsupp a hqpos
      have h := Real.log_le_log (div_pos hqpos hp) ((div_le_iff₀ hp).2 (hdom a))
      rw [Real.log_div hq hp.ne'] at h
      have hh := mul_le_mul_of_nonneg_left h (prob_nonneg q a)
      unfold Real.negMulLog
      nlinarith
  have hbad := entropy_on_set_le q S
  have hH := entropy_sandwich_of_domination q p hdom
  rw [hmass] at hgoodlo hgoodup
  simp only [one_mul] at hlogmass
  constructor <;> linarith


/-- Finite probability-vector entropy is integrable whenever the coordinate
probabilities are measurable and the parameter measure is finite. -/
lemma entropy_integrable_of_measurable {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (q : T → ProbDist α)
    (hq : ∀ a, Measurable (fun t => q t a)) :
    Integrable (fun t => entropyNat (q t)) ν := by
  have hm : Measurable (fun t => entropyNat (q t)) := by
    unfold entropyNat
    exact (Finset.measurable_sum Finset.univ
      (fun a _ => (hq a).mul (Real.measurable_log.comp (hq a)))).neg
  apply (integrable_const (Real.log (Fintype.card α))).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_nonneg (entropyNat_nonneg (q t))]
  exact entropyNat_le_log_card (q t)

/-- The averaged estimate needs no uniform fiber selection floor. The only
selection penalty is the mean of `log K`. -/
lemma mean_selected_entropy_from_good_surprisal {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (p q : T → ProbDist α)
    (S : T → Finset α) (K : T → ℝ)
    (hq : ∀ a, Measurable (fun t => q t a))
    (hδ : Measurable (fun t => ∑ a ∈ S t, q t a))
    (hK : Integrable (fun t => Real.log (K t)) ν)
    (hdom : ∀ᵐ t ∂ν, ∀ a, q t a ≤ K t * p t a) (L U : ℝ)
    (hgood : ∀ᵐ t ∂ν, ∀ a, a ∉ S t → 0 < p t a →
      L ≤ -Real.log (p t a) ∧ -Real.log (p t a) ≤ U) :
    (1 - ∫ t, (∑ a ∈ S t, q t a) ∂ν) * L - (∫ t, Real.log (K t) ∂ν) ≤
        (∫ t, entropyNat (q t) ∂ν) ∧
      (∫ t, entropyNat (q t) ∂ν) ≤
        (1 - ∫ t, (∑ a ∈ S t, q t a) ∂ν) * U +
        (∫ t, (∑ a ∈ S t, q t a) ∂ν) * Real.log (Fintype.card α) +
        1 + (∫ t, Real.log (K t) ∂ν) := by
  let δ : T → ℝ := fun t => ∑ a ∈ S t, q t a
  have hδ0 : ∀ t, 0 ≤ δ t := fun t => sum_nonneg fun a _ => prob_nonneg (q t) a
  have hδ1 : ∀ t, δ t ≤ 1 := by
    intro t
    rw [← prob_sum_eq_one (q t)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ (S t))
      (fun a _ _ => prob_nonneg (q t) a)
  have hδi : Integrable δ ν := by
    apply (integrable_const (1 : ℝ)).mono' hδ.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      change ‖δ t‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (hδ0 t)]
      exact hδ1 t
  have hH := entropy_integrable_of_measurable ν q hq
  have hpoint := (hdom.and hgood).mono fun t h =>
    selected_entropy_from_good_surprisal (q t) (p t) (S t) h.1 L U h.2
  have hl : (∫ t, L - δ t * L - Real.log (K t) ∂ν) ≤
      ∫ t, entropyNat (q t) ∂ν := by
    apply integral_mono_ae
      (((integrable_const L).sub (hδi.mul_const L)).sub hK) hH
    filter_upwards [hpoint] with t ht
    change L - δ t * L - Real.log (K t) ≤ entropyNat (q t)
    have htl : (1 - δ t) * L - Real.log (K t) ≤ entropyNat (q t) := ht.1
    nlinarith
  have hu : (∫ t, entropyNat (q t) ∂ν) ≤
      ∫ t, (U + 1) + δ t * (Real.log (Fintype.card α) - U) + Real.log (K t) ∂ν := by
    apply integral_mono_ae hH
      (((integrable_const (U + 1)).add
        (hδi.mul_const (Real.log (Fintype.card α) - U))).add hK)
    filter_upwards [hpoint] with t ht
    change entropyNat (q t) ≤ (U + 1) + δ t * (Real.log (Fintype.card α) - U) +
      Real.log (K t)
    have htu : entropyNat (q t) ≤ (1 - δ t) * U + δ t * Real.log (Fintype.card α) +
      Real.negMulLog (δ t) + Real.log (K t) := ht.2
    have hn := Real.negMulLog_le_one_sub_self (hδ0 t)
    nlinarith [hδ0 t]
  have hleq : (∫ t, L - δ t * L - Real.log (K t) ∂ν) =
      L - (∫ t, δ t ∂ν) * L - (∫ t, Real.log (K t) ∂ν) := by
    have h := (integral_sub ((integrable_const L).sub (hδi.mul_const L)) hK).trans
      (congrArg (fun r => r - ∫ t, Real.log (K t) ∂ν)
        (integral_sub (integrable_const L) (hδi.mul_const L)))
    simpa only [Pi.sub_apply, integral_const, integral_mul_const, probReal_univ,
      smul_eq_mul, one_mul] using h
  have hueq : (∫ t, (U + 1) + δ t * (Real.log (Fintype.card α) - U) +
        Real.log (K t) ∂ν) =
      (U + 1) + (∫ t, δ t ∂ν) * (Real.log (Fintype.card α) - U) +
        (∫ t, Real.log (K t) ∂ν) := by
    have h := (integral_add ((integrable_const (U + 1)).add
      (hδi.mul_const (Real.log (Fintype.card α) - U))) hK).trans
        (congrArg (fun r => r + ∫ t, Real.log (K t) ∂ν)
          (integral_add (integrable_const (U + 1))
            (hδi.mul_const (Real.log (Fintype.card α) - U))))
    simpa only [Pi.add_apply, integral_const, integral_mul_const, probReal_univ,
      smul_eq_mul, one_mul] using h
  rw [hleq] at hl
  rw [hueq] at hu
  change (1 - ∫ t, δ t ∂ν) * L - (∫ t, Real.log (K t) ∂ν) ≤
        (∫ t, entropyNat (q t) ∂ν) ∧
      (∫ t, entropyNat (q t) ∂ν) ≤
        (1 - ∫ t, δ t ∂ν) * U + (∫ t, δ t ∂ν) * Real.log (Fintype.card α) +
          1 + (∫ t, Real.log (K t) ∂ν)
  constructor <;> nlinarith


/-- For a dense tested event the mean logarithmic fiber cost is bounded by
`log(1/m)`, where `m` is the single total event probability. -/
lemma dense_selected_entropy_from_good_surprisal {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ]
    (s : T → ℝ) (hs : Measurable s) (hs01 : ∀ᵐ t ∂μ, 0 ≤ s t ∧ s t ≤ 1)
    {m : ℝ} (hm : 0 < m) (hmass : (∫ t, s t ∂μ) = m)
    (p q : T → ProbDist α) (S : T → Finset α)
    (hq : ∀ a, Measurable (fun t => q t a))
    (hδ : Measurable (fun t => ∑ a ∈ S t, q t a))
    (hdom : ∀ᵐ t ∂selectedLaw μ s m, ∀ a, q t a ≤ (s t)⁻¹ * p t a) (L U : ℝ)
    (hgood : ∀ᵐ t ∂selectedLaw μ s m, ∀ a, a ∉ S t → 0 < p t a →
      L ≤ -Real.log (p t a) ∧ -Real.log (p t a) ≤ U) :
    (1 - ∫ t, (∑ a ∈ S t, q t a) ∂selectedLaw μ s m) * L - Real.log (m⁻¹) ≤
        (∫ t, entropyNat (q t) ∂selectedLaw μ s m) ∧
      (∫ t, entropyNat (q t) ∂selectedLaw μ s m) ≤
        (1 - ∫ t, (∑ a ∈ S t, q t a) ∂selectedLaw μ s m) * U +
        (∫ t, (∑ a ∈ S t, q t a) ∂selectedLaw μ s m) * Real.log (Fintype.card α) +
        1 + Real.log (m⁻¹) := by
  have := selectedLaw_probability μ s hs hs01 hm hmass
  have hlog := selectedLaw_log_reciprocal μ s hs hs01 hm hmass
  have h := mean_selected_entropy_from_good_surprisal (selectedLaw μ s m) p q S
    (fun t => (s t)⁻¹) hq hδ hlog.1 hdom L U hgood
  constructor <;> linarith [h.1, h.2, hlog.2]

end
end Submission.Lib.K4CoreTools.DenseEntropyConcentration

/- From this LOT tree, o006/x0006, FiniteReadingSelection.lean. -/

/-! Explicit finite reading laws before and after a tested event in a product sample. -/

namespace Submission.Lib.K4CoreTools.FiniteReadingSelection

open MeasureTheory Finset
open LeanPool.Shannon1948Formalization

noncomputable section

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The selected trajectories at a fixed presampled parameter. -/
def fiber (A : Set (X × T)) (t : T) : Set X := (fun x => (x, t)) ⁻¹' A

/-- Success probability of the tested event at a fixed parameter. -/
def success (ν : Measure X) (A : Set (X × T)) (t : T) : ℝ := ν.real (fiber A t)

/-- Joint mass of success and one reading value at a fixed parameter. -/
def jointMass (ν : Measure X) (A : Set (X × T)) (R : X × T → α)
    (t : T) (a : α) : ℝ :=
  ν.real ((fun x => (x, t)) ⁻¹' (A ∩ R ⁻¹' {a}))

/-- The finite reading law before the tested event is imposed. -/
def originalRow (ν : Measure X) [IsProbabilityMeasure ν] (R : X × T → α)
    (t : T) : ProbDist α := MeasureEntropy.law ν (fun x => R (x, t))

lemma measurable_success (ν : Measure X) [SFinite ν]
    {A : Set (X × T)} (hA : MeasurableSet A) : Measurable (success ν A) :=
  (measurable_measure_prodMk_right hA).ennreal_toReal

omit [Fintype α] in
lemma measurable_jointMass (ν : Measure X) [SFinite ν]
    {A : Set (X × T)} (hA : MeasurableSet A) {R : X × T → α} (hR : Measurable R)
    (a : α) : Measurable (fun t => jointMass ν A R t a) :=
  (measurable_measure_prodMk_right (hA.inter (hR (measurableSet_singleton a)))).ennreal_toReal

lemma originalRow_apply (ν : Measure X) [IsProbabilityMeasure ν]
    {R : X × T → α} (hR : Measurable R) (t : T) (a : α) :
    originalRow ν R t a = ν.real ((fun x => R (x, t)) ⁻¹' {a}) := by
  unfold originalRow MeasureEntropy.law MeasureEntropy.ofMeasure
  change ((ν.map (fun x => R (x, t))) {a}).toReal =
    (ν ((fun x => R (x, t)) ⁻¹' {a})).toReal
  have hRt : Measurable (fun x : X => R (x, t)) :=
    hR.comp (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply hRt (measurableSet_singleton a)]

lemma measurable_originalRow (ν : Measure X) [IsProbabilityMeasure ν]
    {R : X × T → α} (hR : Measurable R) (a : α) :
    Measurable (fun t => originalRow ν R t a) := by
  have h := (measurable_measure_prodMk_right (μ := ν)
    (hR (measurableSet_singleton a))).ennreal_toReal
  simpa only [originalRow_apply ν hR, measureReal_def, Set.preimage_preimage,
    Function.comp_def] using h

omit [Fintype α] in
lemma jointMass_eq_restrict (ν : Measure X) {A : Set (X × T)}
    {R : X × T → α} (hR : Measurable R) (t : T) (a : α) :
    jointMass ν A R t a =
      (ν.restrict (fiber A t)).real ((fun x => R (x, t)) ⁻¹' {a}) := by
  have hRt : Measurable (fun x : X => R (x, t)) :=
    hR.comp (measurable_id.prodMk measurable_const)
  unfold jointMass
  simp only [measureReal_def]
  rw [Measure.restrict_apply (hRt (measurableSet_singleton a))]
  have hset : ((fun x => (x, t)) ⁻¹' (A ∩ R ⁻¹' {a})) =
      ((fun x => R (x, t)) ⁻¹' {a}) ∩ fiber A t := by
    ext x
    simp [fiber, Set.inter_comm]
  rw [hset]

lemma sum_jointMass (ν : Measure X) [IsProbabilityMeasure ν]
    {A : Set (X × T)} {R : X × T → α} (hR : Measurable R) (t : T) :
    (∑ a, jointMass ν A R t a) = success ν A t := by
  simp_rw [jointMass_eq_restrict ν hR]
  have hRt : Measurable (fun x : X => R (x, t)) :=
    hR.comp (measurable_id.prodMk measurable_const)
  have h := sum_measureReal_preimage_singleton (μ := ν.restrict (fiber A t))
    (univ : Finset α) (fun a _ => hRt (measurableSet_singleton a))
  simpa [success, measureReal_def] using h

omit [MeasurableSpace T] in
lemma success_mem_Icc (ν : Measure X) [IsProbabilityMeasure ν] (A : Set (X × T)) (t : T) :
    0 ≤ success ν A t ∧ success ν A t ≤ 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  change ν.real (fiber A t) ≤ 1
  simpa only [probReal_univ] using measureReal_mono (μ := ν) (Set.subset_univ (fiber A t))

lemma jointMass_le_originalRow (ν : Measure X) [IsProbabilityMeasure ν]
    {A : Set (X × T)} {R : X × T → α} (hR : Measurable R) (t : T) (a : α) :
    jointMass ν A R t a ≤ originalRow ν R t a := by
  rw [originalRow_apply ν hR]
  exact measureReal_mono (Set.preimage_mono Set.inter_subset_right)

/-- The reading law conditioned on success. A null fiber uses the original law. -/
def selectedRow (ν : Measure X) [IsProbabilityMeasure ν] (A : Set (X × T))
    (R : X × T → α) (hR : Measurable R) (t : T) : ProbDist α := by
  classical
  by_cases h : 0 < success ν A t
  · refine ⟨fun a => jointMass ν A R t a / success ν A t, ?_, ?_⟩
    · intro a
      exact div_nonneg measureReal_nonneg h.le
    · rw [← sum_div, sum_jointMass ν hR t, div_self h.ne']
  · exact originalRow ν R t

lemma selectedRow_domination (ν : Measure X) [IsProbabilityMeasure ν]
    (A : Set (X × T)) (R : X × T → α) (hR : Measurable R)
    {t : T} (ht : 0 < success ν A t) (a : α) :
    selectedRow ν A R hR t a ≤ (success ν A t)⁻¹ * originalRow ν R t a := by
  simp only [selectedRow, dite_eq_left ht]
  rw [mul_comm, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (jointMass_le_originalRow ν hR t a) ht.le

lemma measurable_selectedRow (ν : Measure X) [IsProbabilityMeasure ν]
    {A : Set (X × T)} (hA : MeasurableSet A) {R : X × T → α} (hR : Measurable R) (a : α) :
    Measurable (fun t => selectedRow ν A R hR t a) := by
  classical
  have hs := measurable_success ν hA
  have hj := measurable_jointMass ν hA hR a
  have hp := measurable_originalRow ν hR a
  have hset : MeasurableSet {t : T | (0 : ℝ) < success ν A t} :=
    measurableSet_lt measurable_const hs
  have hpiece : Measurable (fun t => if (0 : ℝ) < success ν A t then
      jointMass ν A R t a / success ν A t else originalRow ν R t a) :=
    (hj.div hs).piecewise hset hp
  convert hpiece using 1
  funext t
  simp only [selectedRow]
  split_ifs <;> rfl


/-- The mean fiber success probability is the total original product probability. -/
lemma integral_success (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) [IsProbabilityMeasure π] {A : Set (X × T)} (hA : MeasurableSet A) :
    (∫ t, success ν A t ∂π) = (ν.prod π).real A := by
  have h := integral_toReal (μ := π)
    (measurable_measure_prodMk_right (μ := ν) hA).aemeasurable
    (Filter.Eventually.of_forall fun t => measure_lt_top ν (fiber A t))
  rw [measureReal_def, Measure.prod_apply_symm hA]
  exact h

/-- The time marginal of the selected product measure is the success-weighted
parameter law. This identity precedes normalization. -/
lemma map_time_restrict (ν : Measure X) [SFinite ν] (π : Measure T) [SFinite π]
    {A : Set (X × T)} (hA : MeasurableSet A) :
    ((ν.prod π).restrict A).map Prod.snd = π.withDensity (fun t => ν (fiber A t)) := by
  classical
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (measurable_snd hB),
    Measure.prod_apply_symm ((measurable_snd hB).inter hA),
    withDensity_apply _ hB, ← lintegral_indicator hB]
  apply lintegral_congr
  intro t
  have hset : ((fun x : X => (x, t)) ⁻¹' (Prod.snd ⁻¹' B ∩ A)) =
      if t ∈ B then fiber A t else ∅ := by
    ext x
    by_cases ht : t ∈ B <;> simp [ht, fiber]
  rw [hset]
  by_cases ht : t ∈ B <;> simp [ht, Set.indicator, fiber]

/-- The normalized time marginal is exactly the law used in the dense-event
logarithmic denominator estimate. -/
lemma normalized_selected_time_law (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) [IsProbabilityMeasure π] {A : Set (X × T)} (hA : MeasurableSet A)
    {m : ℝ} (hm : 0 < m) :
    ((ENNReal.ofReal m)⁻¹ • (ν.prod π).restrict A).map Prod.snd =
      DenseSelectionEntropy.selectedLaw π (success ν A) m := by
  rw [Measure.map_smul _ measurable_snd.aemeasurable, map_time_restrict ν π hA]
  unfold DenseSelectionEntropy.selectedLaw
  have hden : (fun t => ENNReal.ofReal (success ν A t / m)) =
      (ENNReal.ofReal m)⁻¹ • (fun t => ν (fiber A t)) := by
    funext t
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos hm]
    have hof : ENNReal.ofReal (success ν A t) = ν (fiber A t) :=
      ENNReal.ofReal_toReal (by finiteness)
    rw [hof, div_eq_mul_inv, mul_comm]
  rw [hden]
  have hf : Measurable (fun t => ν (fiber A t)) := measurable_measure_prodMk_right hA
  exact (withDensity_smul (μ := π) (ENNReal.ofReal m)⁻¹ hf).symm


lemma selectedRow_weight (ν : Measure X) [IsProbabilityMeasure ν]
    (A : Set (X × T)) (R : X × T → α) (hR : Measurable R) (t : T) (a : α) :
    success ν A t * selectedRow ν A R hR t a = jointMass ν A R t a := by
  by_cases ht : 0 < success ν A t
  · simp only [selectedRow, dite_eq_left ht]
    exact mul_div_cancel₀ _ ht.ne'
  · have hs : success ν A t = 0 :=
      le_antisymm (le_of_not_gt ht) (success_mem_Icc ν A t).1
    have hj : jointMass ν A R t a ≤ success ν A t :=
      measureReal_mono (Set.preimage_mono Set.inter_subset_left)
    have hj0 : jointMass ν A R t a = 0 :=
      le_antisymm (hs ▸ hj) measureReal_nonneg
    rw [hs, zero_mul, hj0]

lemma selectedRow_domination_ae (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) {A : Set (X × T)} (hA : MeasurableSet A)
    (R : X × T → α) (hR : Measurable R) {m : ℝ} (hm : 0 < m) :
    ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (success ν A) m,
      ∀ a, selectedRow ν A R hR t a ≤ (success ν A t)⁻¹ * originalRow ν R t a := by
  have hd : Measurable (fun t => ENNReal.ofReal (success ν A t / m)) :=
    ((measurable_success ν hA).div_const m).ennreal_ofReal
  apply (ae_withDensity_iff hd).2
  apply Filter.Eventually.of_forall
  intro t ht
  have hdiv : 0 < success ν A t / m := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr ht)
  have hs : 0 < success ν A t := by
    have h := mul_pos hdiv hm
    rwa [div_mul_cancel₀ _ hm.ne'] at h
  exact selectedRow_domination ν A R hR hs


/-- A tested event defined by a finite reading and a parameter-dependent label set. -/
def readingEvent (R : X × T → α) (S : T → Finset α) : Set (X × T) :=
  {z | R z ∈ S z.2}

lemma measurableSet_readingEvent {R : X × T → α} (hR : Measurable R)
    (S : T → Finset α) (hS : ∀ a, MeasurableSet {t | a ∈ S t}) :
    MeasurableSet (readingEvent R S) := by
  have heq : readingEvent R S = ⋃ a : α, R ⁻¹' {a} ∩ Prod.snd ⁻¹' {t | a ∈ S t} := by
    ext z
    simp only [readingEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨R z, rfl, h⟩
    · rintro ⟨a, ha, hs⟩
      simpa only [ha] using hs
  rw [heq]
  exact MeasurableSet.iUnion fun a =>
    (hR (measurableSet_singleton a)).inter (measurable_snd (hS a))

omit [Fintype α] in
lemma sum_jointMass_on_finset (ν : Measure X) [IsProbabilityMeasure ν]
    {A : Set (X × T)} {R : X × T → α} (hR : Measurable R) (t : T) (S : Finset α) :
    (∑ a ∈ S, jointMass ν A R t a) =
      ν.real (fiber A t ∩ (fun x => R (x, t)) ⁻¹' (S : Set α)) := by
  simp_rw [jointMass_eq_restrict ν hR]
  have hRt : Measurable (fun x : X => R (x, t)) :=
    hR.comp (measurable_id.prodMk measurable_const)
  have h := sum_measureReal_preimage_singleton (μ := ν.restrict (fiber A t)) S
    (fun a _ => hRt (measurableSet_singleton a))
  simp only [measureReal_def] at h ⊢
  rw [Measure.restrict_apply (hRt S.measurableSet)] at h
  simpa only [Set.inter_comm] using h

lemma selectedRow_bad_weight (ν : Measure X) [IsProbabilityMeasure ν]
    (A : Set (X × T)) (R : X × T → α) (hR : Measurable R) (S : T → Finset α) (t : T) :
    success ν A t * (∑ a ∈ S t, selectedRow ν A R hR t a) =
      success ν (A ∩ readingEvent R S) t := by
  rw [mul_sum]
  simp_rw [selectedRow_weight]
  have hset : fiber (A ∩ readingEvent R S) t =
      fiber A t ∩ (fun x => R (x, t)) ⁻¹' (S t : Set α) := by
    ext x
    rfl
  change (∑ a ∈ S t, jointMass ν A R t a) = ν.real (fiber (A ∩ readingEvent R S) t)
  rw [hset]
  exact sum_jointMass_on_finset ν hR t (S t)

lemma measurable_selected_bad_mass (ν : Measure X) [IsProbabilityMeasure ν]
    {A : Set (X × T)} (hA : MeasurableSet A) {R : X × T → α} (hR : Measurable R)
    (S : T → Finset α) (hS : ∀ a, MeasurableSet {t | a ∈ S t}) :
    Measurable (fun t => ∑ a ∈ S t, selectedRow ν A R hR t a) := by
  classical
  have hpart (a : α) : Measurable (fun t => if a ∈ S t then selectedRow ν A R hR t a else 0) :=
    (measurable_selectedRow ν hA hR a).piecewise (hS a) measurable_const
  have h := Finset.measurable_sum univ (fun a _ => hpart a)
  simpa using h

/-- Averaging the conditional bad mass exactly restores its original product
probability, divided by the single event normalizer. -/
lemma selected_exception_mass (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) [IsProbabilityMeasure π] {A : Set (X × T)} (hA : MeasurableSet A)
    (R : X × T → α) (hR : Measurable R) (S : T → Finset α)
    (hS : ∀ a, MeasurableSet {t | a ∈ S t}) {m : ℝ} (hm : 0 < m) :
    (∫ t, (∑ a ∈ S t, selectedRow ν A R hR t a)
      ∂DenseSelectionEntropy.selectedLaw π (success ν A) m) =
        (ν.prod π).real (A ∩ readingEvent R S) / m := by
  have hd : Measurable (fun t => ENNReal.ofReal (success ν A t / m)) :=
    ((measurable_success ν hA).div_const m).ennreal_ofReal
  rw [DenseSelectionEntropy.selectedLaw,
    integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    (∫ t, (ENNReal.ofReal (success ν A t / m)).toReal •
        (∑ a ∈ S t, selectedRow ν A R hR t a) ∂π) =
        ∫ t, success ν (A ∩ readingEvent R S) t / m ∂π := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro t
      change (ENNReal.ofReal (success ν A t / m)).toReal •
        (∑ a ∈ S t, selectedRow ν A R hR t a) = success ν (A ∩ readingEvent R S) t / m
      rw [ENNReal.toReal_ofReal (div_nonneg (success_mem_Icc ν A t).1 hm.le), smul_eq_mul]
      have h := selectedRow_bad_weight ν A R hR S t
      calc
        (success ν A t / m) * (∑ a ∈ S t, selectedRow ν A R hR t a) =
            (success ν A t * (∑ a ∈ S t, selectedRow ν A R hR t a)) / m := by ring
        _ = success ν (A ∩ readingEvent R S) t / m := by rw [h]
    _ = (ν.prod π).real (A ∩ readingEvent R S) / m := by
      rw [integral_div, integral_success ν π (hA.inter (measurableSet_readingEvent hR S hS))]

/-- Entropy of the finite reading after success, conditioned on the full parameter. -/
def entropyAfterEvent (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) (A : Set (X × T)) (R : X × T → α) (hR : Measurable R) (m : ℝ) : ℝ :=
  ∫ t, entropyNat (selectedRow ν A R hR t) ∂DenseSelectionEntropy.selectedLaw π (success ν A) m

/-- Dense tested events preserve finite-reading entropy up to an explicit
exceptional original-product probability and the total `log(1/m)` loss. -/
lemma entropy_after_product_event [Nonempty α]
    (ν : Measure X) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (X × T)} (hA : MeasurableSet A) (R : X × T → α) (hR : Measurable R)
    (S : T → Finset α) (hS : ∀ a, MeasurableSet {t | a ∈ S t})
    {m : ℝ} (hm : 0 < m) (hmass : (ν.prod π).real A = m) (L U : ℝ)
    (hgood : ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (success ν A) m,
      ∀ a, a ∉ S t → 0 < originalRow ν R t a →
        L ≤ -Real.log (originalRow ν R t a) ∧ -Real.log (originalRow ν R t a) ≤ U) :
    (1 - (ν.prod π).real (A ∩ readingEvent R S) / m) * L - Real.log (m⁻¹) ≤
        entropyAfterEvent ν π A R hR m ∧
      entropyAfterEvent ν π A R hR m ≤
        (1 - (ν.prod π).real (A ∩ readingEvent R S) / m) * U +
        ((ν.prod π).real (A ∩ readingEvent R S) / m) * Real.log (Fintype.card α) +
        1 + Real.log (m⁻¹) := by
  have h := DenseEntropyConcentration.dense_selected_entropy_from_good_surprisal
    π (success ν A) (measurable_success ν hA)
    (Filter.Eventually.of_forall (success_mem_Icc ν A)) hm
    ((integral_success ν π hA).trans hmass) (originalRow ν R) (selectedRow ν A R hR) S
    (measurable_selectedRow ν hA hR) (measurable_selected_bad_mass ν hA hR S hS)
    (selectedRow_domination_ae ν π hA R hR hm) L U hgood
  simpa only [entropyAfterEvent, selected_exception_mass ν π hA R hR S hS hm] using h


/-- The atoms whose original probabilities miss the requested power-law window. -/
def powerBadAtoms (ν : Measure X) [IsProbabilityMeasure ν] (R : X × T → α)
    (N e ε : ℝ) (t : T) : Finset α :=
  univ.filter (fun a => originalRow ν R t a < N ^ (-(e + ε)) ∨
    N ^ (-(e - ε)) < originalRow ν R t a)

lemma measurable_powerBadAtoms (ν : Measure X) [IsProbabilityMeasure ν]
    {R : X × T → α} (hR : Measurable R) (N e ε : ℝ) (a : α) :
    MeasurableSet {t | a ∈ powerBadAtoms ν R N e ε t} := by
  simp only [powerBadAtoms, mem_filter, mem_univ, true_and]
  exact (measurableSet_lt (measurable_originalRow ν hR a) measurable_const).union
    (measurableSet_lt measurable_const (measurable_originalRow ν hR a))

/-- The quantitative dense-event entropy estimate, with its exceptional event
specified directly by the original atom probabilities. -/
lemma entropy_after_product_event_power_bounds [Nonempty α]
    (ν : Measure X) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (X × T)} (hA : MeasurableSet A) (R : X × T → α) (hR : Measurable R)
    {m N : ℝ} (hm : 0 < m) (hmass : (ν.prod π).real A = m) (hN : 0 < N) (e ε : ℝ) :
    let δ := (ν.prod π).real (A ∩ readingEvent R (powerBadAtoms ν R N e ε)) / m
    (1 - δ) * ((e - ε) * Real.log N) - Real.log (m⁻¹) ≤
        entropyAfterEvent ν π A R hR m ∧
      entropyAfterEvent ν π A R hR m ≤ (1 - δ) * ((e + ε) * Real.log N) +
        δ * Real.log (Fintype.card α) + 1 + Real.log (m⁻¹) := by
  apply entropy_after_product_event ν π hA R hR (powerBadAtoms ν R N e ε)
    (measurable_powerBadAtoms ν hR N e ε) hm hmass
  apply Filter.Eventually.of_forall
  intro t a ha hpa
  simp only [powerBadAtoms, mem_filter, mem_univ, true_and, not_or, not_lt] at ha
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hN _) ha.1
  have hup := Real.log_le_log hpa ha.2
  rw [Real.log_rpow hN] at hlo hup
  constructor <;> linarith

end
end Submission.Lib.K4CoreTools.FiniteReadingSelection

/- From this LOT tree, o006/x0006, EntropyRateBounds.lean. -/

/-! Stability of entropy exponents under small exceptional masses and logarithmic losses. -/

namespace Submission.Lib.K4CoreTools.EntropyRateBounds

open Filter
open scoped Topology

lemma rate_limit_of_bounds (N : ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (H : ℕ → ℝ) (e C : ℝ) (D : ℝ → ℕ → ℝ) (R : ℕ → ℝ)
    (hD : ∀ ε : ℝ, 0 < ε → Tendsto (D ε) atTop (𝓝 0))
    (hR : Tendsto R atTop (𝓝 0))
    (hbounds : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (1 - D ε k) * (e - ε) - R k ≤ H k ∧
        H k ≤ e + ε + C * D ε k + (Real.log (N k))⁻¹ + R k) :
    Tendsto H atTop (𝓝 e) := by
  have hInv : Tendsto (fun k => (Real.log (N k))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hN)
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := (e - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hbase : Tendsto (fun k => 1 - D ε k) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub (hD ε hε))
    have hconst : Tendsto (fun _ : ℕ => e - ε) atTop (𝓝 (e - ε)) := tendsto_const_nhds
    have hlim : Tendsto (fun k => (1 - D ε k) * (e - ε) - R k) atTop (𝓝 (e - ε)) := by
      simpa using (hbase.mul hconst).sub hR
    have hlt := (tendsto_order.1 hlim).1 a (by dsimp [ε]; linarith)
    filter_upwards [hlt, hbounds ε hε] with k hk hbk
    exact hk.trans_le hbk.1
  · intro b hb
    let ε := (b - e) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hscaled : Tendsto (fun k => C * D ε k) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hD ε hε)
    have hconst : Tendsto (fun _ : ℕ => e + ε) atTop (𝓝 (e + ε)) := tendsto_const_nhds
    have hlim : Tendsto (fun k => e + ε + C * D ε k + (Real.log (N k))⁻¹ + R k)
        atTop (𝓝 (e + ε)) := by
      simpa using ((hconst.add hscaled).add hInv).add hR
    have hlt := (tendsto_order.1 hlim).2 b (by dsimp [ε]; linarith)
    filter_upwards [hlt, hbounds ε hε] with k hk hbk
    exact hbk.2.trans_lt hk

/-- A finite alphabet entropy estimate survives a loss which is negligible on
the logarithmic scale. This statement also applies to averaged conditional entropy. -/
lemma rate_limit_of_raw_bounds (N : ℕ → ℝ) (hN : ∀ k, 2 ≤ N k)
    (hNt : Tendsto N atTop atTop) (H B J : ℕ → ℝ) {e : ℝ} (he : 0 ≤ e) (C : ℝ)
    (D : ℝ → ℕ → ℝ) (hD0 : ∀ ε k, 0 ≤ D ε k)
    (hD : ∀ ε : ℝ, 0 < ε → Tendsto (D ε) atTop (𝓝 0))
    (hJ : Tendsto (fun k => J k / Real.log (N k)) atTop (𝓝 0))
    (hB : ∀ᶠ k in atTop, B k ≤ C * Real.log (N k))
    (hbounds : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (1 - D ε k) * ((e - ε) * Real.log (N k)) - J k ≤ H k ∧
        H k ≤ (1 - D ε k) * ((e + ε) * Real.log (N k)) + D ε k * B k + 1 + J k) :
    Tendsto (fun k => H k / Real.log (N k)) atTop (𝓝 e) := by
  apply rate_limit_of_bounds N hNt _ e C D (fun k => J k / Real.log (N k)) hD hJ
  intro ε hε
  filter_upwards [hB, hbounds ε hε] with k hBk hhk
  have hlog : 0 < Real.log (N k) := Real.log_pos (lt_of_lt_of_le one_lt_two (hN k))
  have hcancel := div_mul_cancel₀ (J k) hlog.ne'
  constructor
  · apply (le_div_iff₀ hlog).2
    nlinarith [hhk.1]
  · have hbad := mul_le_mul_of_nonneg_left hBk (hD0 ε k)
    have hdrop := mul_nonneg (hD0 ε k) (mul_nonneg (by linarith : 0 ≤ e + ε) hlog.le)
    have htotal : H k ≤ (e + ε + C * D ε k) * Real.log (N k) + 1 + J k := by
      nlinarith [hhk.2]
    apply (div_le_iff₀ hlog).2
    nlinarith [inv_mul_cancel₀ hlog.ne']

end Submission.Lib.K4CoreTools.EntropyRateBounds

/- From this LOT tree, o006/x0006, DenseEntropyRate.lean. -/

/-! Finite-reading conditional entropy on dense product-sampled events. -/

namespace Submission.Lib.K4CoreTools.DenseEntropyRate

open MeasureTheory Filter
open scoped Topology
open Submission.Lib.K4CoreTools.FiniteReadingSelection

/-- Reuse the accepted logarithmic subpower estimate for a dense total event mass. -/
lemma log_selection_loss_tendsto_zero (N m : ℕ → ℝ) (hN : Tendsto N atTop atTop)
    (hm : ∀ k, 0 < m k) (hm1 : ∀ k, m k ≤ 1)
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, (m k)⁻¹ ≤ N k ^ ε) :
    Tendsto (fun k => Real.log ((m k)⁻¹) / Real.log (N k)) atTop (𝓝 0) := by
  apply Submission.Lib.K4MeshListRecovery.subpower_log_ratio_tendsto_zero N
    (fun k => (m k)⁻¹) hN ?_ hsub
  intro k
  have h : (1 : ℝ) ≤ 1 / m k := (le_div_iff₀ (hm k)).2 (by simpa using hm1 k)
  simpa only [one_div] using h

/-- A typical power-law finite reading retains its entropy exponent on every
dense tested event. Both sample spaces and alphabets may vary with the scale. -/
lemma entropy_after_dense_events_limit
    {X T : ℕ → Type*} [∀ k, MeasurableSpace (X k)] [∀ k, MeasurableSpace (T k)]
    {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    [∀ k, MeasurableSpace (α k)] [∀ k, MeasurableSingletonClass (α k)]
    (N m : ℕ → ℝ) (hN : ∀ k, 2 ≤ N k) (hNt : Tendsto N atTop atTop)
    (hm : ∀ k, 0 < m k)
    (ν : (k : ℕ) → Measure (X k)) (π : (k : ℕ) → Measure (T k))
    [∀ k, IsProbabilityMeasure (ν k)] [∀ k, IsProbabilityMeasure (π k)]
    (A : (k : ℕ) → Set (X k × T k)) (hA : ∀ k, MeasurableSet (A k))
    (R : (k : ℕ) → X k × T k → α k) (hR : ∀ k, Measurable (R k))
    (hmass : ∀ k, ((ν k).prod (π k)).real (A k) = m k)
    {e : ℝ} (he : 0 ≤ e) (C : ℝ)
    (hcard : ∀ᶠ k in atTop, Real.log (Fintype.card (α k)) ≤ C * Real.log (N k))
    (hsmall : ∀ ε : ℝ, 0 < ε → Tendsto (fun k =>
      ((ν k).prod (π k)).real
        (A k ∩ readingEvent (R k) (powerBadAtoms (ν k) (R k) (N k) e ε)) / m k)
      atTop (𝓝 0))
    (hloss : Tendsto (fun k => Real.log ((m k)⁻¹) / Real.log (N k)) atTop (𝓝 0)) :
    Tendsto (fun k => entropyAfterEvent (ν k) (π k) (A k) (R k) (hR k) (m k) /
      Real.log (N k)) atTop (𝓝 e) := by
  let D : ℝ → ℕ → ℝ := fun ε k => ((ν k).prod (π k)).real
    (A k ∩ readingEvent (R k) (powerBadAtoms (ν k) (R k) (N k) e ε)) / m k
  apply EntropyRateBounds.rate_limit_of_raw_bounds N hN hNt
    (fun k => entropyAfterEvent (ν k) (π k) (A k) (R k) (hR k) (m k))
    (fun k => Real.log (Fintype.card (α k))) (fun k => Real.log ((m k)⁻¹)) he C D
    (fun ε k => div_nonneg measureReal_nonneg (hm k).le) hsmall hloss hcard
  intro ε _
  apply Filter.Eventually.of_forall
  intro k
  exact entropy_after_product_event_power_bounds (ν k) (π k) (hA k) (R k) (hR k)
    (hm k) (hmass k) (lt_of_lt_of_le zero_lt_two (hN k)) e ε

end Submission.Lib.K4CoreTools.DenseEntropyRate

/- From this LOT tree, o006/x0006, EntropySupport.lean. -/

/-! Entropy estimates from finite supports and absolute atom caps. -/

namespace Submission.Lib.K4CoreTools.EntropySupport

open Finset MeasureTheory
open LeanPool.Shannon1948Formalization

noncomputable section

variable {α : Type} [Fintype α]

lemma entropy_ge_neg_log_atom_cap (p : ProbDist α) {b : ℝ}
    (hcap : ∀ a, p a ≤ b) : -Real.log b ≤ entropyNat p := by
  have h : (∑ a, p a * Real.log (p a)) ≤ ∑ a, p a * Real.log b := by
    apply sum_le_sum
    intro a _
    by_cases hp : p a = 0
    · simp [hp]
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (lt_of_le_of_ne (prob_nonneg p a) (Ne.symm hp)) (hcap a))
        (prob_nonneg p a)
  rw [← sum_mul, prob_sum_eq_one p, one_mul] at h
  unfold entropyNat
  linarith

lemma support_nonempty (p : ProbDist α) (S : Finset α)
    (hsupport : ∀ a, 0 < p a → a ∈ S) : S.Nonempty := by
  classical
  by_contra h
  have hS : S = ∅ := not_nonempty_iff_eq_empty.mp h
  have hp : ∀ a, p a = 0 := by
    intro a
    by_contra ha
    have hpos := lt_of_le_of_ne (prob_nonneg p a) (Ne.symm ha)
    simpa [hS] using hsupport a hpos
  have hmass := prob_sum_eq_one p
  simp only [hp, sum_const_zero] at hmass
  linarith

lemma entropy_le_log_support_card (p : ProbDist α) (S : Finset α)
    (hsupport : ∀ a, 0 < p a → a ∈ S) :
    entropyNat p ≤ Real.log (S.card : ℝ) := by
  classical
  have hzero : ∀ a, a ∉ S → p a = 0 := by
    intro a ha
    by_contra hp
    exact ha (hsupport a (lt_of_le_of_ne (prob_nonneg p a) (Ne.symm hp)))
  have hmass : (∑ a ∈ S, p a) = 1 := by
    calc
      (∑ a ∈ S, p a) = ∑ a, p a :=
        sum_subset (subset_univ S) (fun a _ ha => hzero a ha)
      _ = 1 := prob_sum_eq_one p
  obtain ⟨a₀, ha₀⟩ := support_nonempty p S hsupport
  have : Nonempty S := ⟨⟨a₀, ha₀⟩⟩
  let q : ProbDist S := ⟨fun a => p a, fun a => prob_nonneg p a,
    by simpa only [Finset.sum_coe_sort, Finset.sum_attach] using hmass⟩
  have hE : entropyNat q = entropyNat p := by
    unfold entropyNat
    congr 1
    calc
      (∑ a : S, q a * Real.log (q a)) = ∑ a ∈ S, p a * Real.log (p a) :=
        sum_coe_sort S (fun a => p a * Real.log (p a))
      _ = ∑ a, p a * Real.log (p a) :=
        sum_subset (subset_univ S) (fun a _ ha => by simp [hzero a ha])
  have h := entropyNat_le_log_card q
  rw [hE] at h
  simpa using h

/-- A parameter-dependent atom ceiling gives an averaged entropy lower bound;
only its logarithmic cost must be integrable. -/
lemma mean_entropy_lower_of_atom_cap [Nonempty α] {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (q : T → ProbDist α)
    (hq : ∀ a, Measurable (fun t => q t a)) {b : ℝ} (hb : 0 < b)
    (K : T → ℝ) (hK : Integrable (fun t => Real.log (K t)) ν)
    (hKpos : ∀ᵐ t ∂ν, 0 < K t) (hcap : ∀ᵐ t ∂ν, ∀ a, q t a ≤ b * K t) :
    -Real.log b - (∫ t, Real.log (K t) ∂ν) ≤ ∫ t, entropyNat (q t) ∂ν := by
  have hH := DenseEntropyConcentration.entropy_integrable_of_measurable ν q hq
  have hle : (∫ t, -Real.log b - Real.log (K t) ∂ν) ≤
      ∫ t, entropyNat (q t) ∂ν := by
    apply integral_mono_ae ((integrable_const (-Real.log b)).sub hK) hH
    filter_upwards [hKpos, hcap] with t ht hc
    change -Real.log b - Real.log (K t) ≤ entropyNat (q t)
    have h := entropy_ge_neg_log_atom_cap (q t) hc
    rw [Real.log_mul hb.ne' ht.ne'] at h
    linarith
  have hval : (∫ t, -Real.log b - Real.log (K t) ∂ν) =
      -Real.log b - (∫ t, Real.log (K t) ∂ν) := by
    simpa only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
      using integral_sub (integrable_const (-Real.log b)) hK
  exact hval.symm.trans_le hle

lemma mean_entropy_upper_of_support [Nonempty α] {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (q : T → ProbDist α)
    (hq : ∀ a, Measurable (fun t => q t a)) (S : T → Finset α) (M : ℝ)
    (hsupport : ∀ᵐ t ∂ν, ∀ a, 0 < q t a → a ∈ S t)
    (hcard : ∀ᵐ t ∂ν, (S t).card ≤ M) :
    (∫ t, entropyNat (q t) ∂ν) ≤ Real.log M := by
  have hH := DenseEntropyConcentration.entropy_integrable_of_measurable ν q hq
  have hle : (∫ t, entropyNat (q t) ∂ν) ≤ ∫ _ : T, Real.log M ∂ν := by
    apply integral_mono_ae hH (integrable_const _)
    filter_upwards [hsupport, hcard] with t hs hc
    have hpos : (0 : ℝ) < (S t).card := by
      exact_mod_cast (card_pos.mpr (support_nonempty (q t) (S t) hs))
    exact (entropy_le_log_support_card (q t) (S t) hs).trans (Real.log_le_log hpos hc)
  simpa using hle


/-- An absolute joint-bin cap before selection gives a conditional entropy
lower bound with the single total event normalizer. -/
lemma entropy_after_event_lower_of_joint_cap [Nonempty α]
    {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (ν : Measure X) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (X × T)} (hA : MeasurableSet A) (R : X × T → α) (hR : Measurable R)
    {m b : ℝ} (hm : 0 < m) (hmass : (ν.prod π).real A = m) (hb : 0 < b)
    (hcap : ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m,
      ∀ a, FiniteReadingSelection.jointMass ν A R t a ≤ b) :
    -Real.log b - Real.log (m⁻¹) ≤ FiniteReadingSelection.entropyAfterEvent ν π A R hR m := by
  have hs := FiniteReadingSelection.measurable_success ν hA
  have hs01 : ∀ᵐ t ∂π, 0 ≤ FiniteReadingSelection.success ν A t ∧
      FiniteReadingSelection.success ν A t ≤ 1 :=
    Filter.Eventually.of_forall (FiniteReadingSelection.success_mem_Icc ν A)
  have hmmean := (FiniteReadingSelection.integral_success ν π hA).trans hmass
  have := DenseSelectionEntropy.selectedLaw_probability π _ hs hs01 hm hmmean
  have hlog := DenseSelectionEntropy.selectedLaw_log_reciprocal π _ hs hs01 hm hmmean
  have hdom := FiniteReadingSelection.selectedRow_domination_ae ν π hA R hR hm
  have hKpos : ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m,
      0 < (FiniteReadingSelection.success ν A t)⁻¹ := by
    filter_upwards [hdom] with t ht
    have hone : 1 ≤ (FiniteReadingSelection.success ν A t)⁻¹ := by
      calc
        1 = ∑ a, FiniteReadingSelection.selectedRow ν A R hR t a := (prob_sum_eq_one _).symm
        _ ≤ ∑ a, (FiniteReadingSelection.success ν A t)⁻¹ *
            FiniteReadingSelection.originalRow ν R t a := sum_le_sum fun a _ => ht a
        _ = (FiniteReadingSelection.success ν A t)⁻¹ := by
          rw [← mul_sum, prob_sum_eq_one, mul_one]
    exact zero_lt_one.trans_le hone
  have hqcap : ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m,
      ∀ a, FiniteReadingSelection.selectedRow ν A R hR t a ≤
        b * (FiniteReadingSelection.success ν A t)⁻¹ := by
    filter_upwards [hcap, hKpos] with t hc ht
    intro a
    have hspos : 0 < FiniteReadingSelection.success ν A t := inv_pos.mp ht
    simp only [FiniteReadingSelection.selectedRow, dite_eq_left hspos]
    simpa only [div_eq_mul_inv] using div_le_div_of_nonneg_right (hc a) hspos.le
  have h := mean_entropy_lower_of_atom_cap
    (DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m)
    (FiniteReadingSelection.selectedRow ν A R hR)
    (FiniteReadingSelection.measurable_selectedRow ν hA hR) hb
    (fun t => (FiniteReadingSelection.success ν A t)⁻¹) hlog.1 hKpos hqcap
  unfold FiniteReadingSelection.entropyAfterEvent
  linarith [hlog.2]

/-- A joint entropy lower bound and separate support counts determine the scalar
entropy and the tangential entropy conditioned on that scalar. -/
lemma mean_joint_entropy_squeeze [Nonempty α] {β : Type} [Fintype β] [Nonempty β]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (q : T → ProbDist (α × β)) (hq : ∀ a, Measurable (fun t => q t a))
    (S : T → Finset α) (B : T → Finset β) (MS MB L : ℝ)
    (hS : ∀ᵐ t ∂ν, ∀ a, 0 < marginalFst (q t) a → a ∈ S t)
    (hB : ∀ᵐ t ∂ν, ∀ a, 0 < marginalSnd (q t) a → a ∈ B t)
    (hSC : ∀ᵐ t ∂ν, (S t).card ≤ MS) (hBC : ∀ᵐ t ∂ν, (B t).card ≤ MB)
    (hjoint : L ≤ ∫ t, entropyNat (q t) ∂ν) :
    (L - Real.log MB ≤ (∫ t, entropyNat (marginalFst (q t)) ∂ν) ∧
      (∫ t, entropyNat (marginalFst (q t)) ∂ν) ≤ Real.log MS) ∧
    (L - Real.log MS ≤ (∫ t, condEntropy (q t) ∂ν) ∧
      (∫ t, condEntropy (q t) ∂ν) ≤ Real.log MB) := by
  have hFmeas (a : α) : Measurable (fun t => marginalFst (q t) a) :=
    Finset.measurable_sum univ (fun b _ => hq (a, b))
  have hGmeas (b : β) : Measurable (fun t => marginalSnd (q t) b) :=
    Finset.measurable_sum univ (fun a _ => hq (a, b))
  have hJ := DenseEntropyConcentration.entropy_integrable_of_measurable ν q hq
  have hF := DenseEntropyConcentration.entropy_integrable_of_measurable ν _ hFmeas
  have hG := DenseEntropyConcentration.entropy_integrable_of_measurable ν _ hGmeas
  have hC : Integrable (fun t => condEntropy (q t)) ν := by
    refine (hJ.sub hF).congr ?_
    apply Filter.Eventually.of_forall
    intro t
    change entropyNat (q t) - entropyNat (marginalFst (q t)) = condEntropy (q t)
    linarith [chain_rule (q t)]
  have hchain : (∫ t, condEntropy (q t) ∂ν) =
      (∫ t, entropyNat (q t) ∂ν) - (∫ t, entropyNat (marginalFst (q t)) ∂ν) := by
    calc
      (∫ t, condEntropy (q t) ∂ν) = ∫ t,
          (entropyNat (q t) - entropyNat (marginalFst (q t))) ∂ν := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro t
        change condEntropy (q t) = entropyNat (q t) - entropyNat (marginalFst (q t))
        linarith [chain_rule (q t)]
      _ = _ := integral_sub hJ hF
  have hcle : (∫ t, condEntropy (q t) ∂ν) ≤
      (∫ t, entropyNat (marginalSnd (q t)) ∂ν) :=
    integral_mono hC hG (fun t => condEntropy_le_entropyNat (q t))
  have hsupS := mean_entropy_upper_of_support ν (fun t => marginalFst (q t)) hFmeas S MS hS hSC
  have hsupB := mean_entropy_upper_of_support ν (fun t => marginalSnd (q t)) hGmeas B MB hB hBC
  constructor <;> constructor <;> linarith

end
end Submission.Lib.K4CoreTools.EntropySupport

/- From this LOT tree, o006/x0006, EntropyInformation.lean. -/

/-! Conditional information and the entropy cost of an additional finite reading. -/

namespace Submission.Lib.K4CoreTools.EntropyInformation

open Finset MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

lemma conditionalMutualInformation_eq_difference (p : ProbDist Ω)
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) :
    conditionalMutualInformation p X Y C =
      conditionalEntropy p Y C - conditionalEntropy p Y (fun ω => (C ω, X ω)) := by
  unfold conditionalMutualInformation
  rw [conditional_chain_rule]
  ring

lemma conditional_entropy_lower_after_conditioning (p : ProbDist Ω)
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) :
    conditionalEntropy p X C - conditionalEntropy p Y C ≤
      conditionalEntropy p X (fun ω => (C ω, Y ω)) := by
  have h0 := conditionalEntropy_nonneg p Y (fun ω => (C ω, X ω))
  have heq : readingEntropy p (fun ω => ((C ω, Y ω), X ω)) =
      readingEntropy p (fun ω => ((C ω, X ω), Y ω)) :=
    readingEntropy_eq_of_fibers p _ _ (by intro ω ω'; simp only [Prod.mk.injEq]; tauto)
  unfold conditionalEntropy at h0 ⊢
  rw [heq]
  linarith

lemma measurable_push {T : Type*} [MeasurableSpace T]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω)) (X : Ω → α) (a : α) :
    Measurable (fun t => push (q t) X a) := by
  classical
  simp_rw [push_apply]
  apply Finset.measurable_sum univ
  intro ω _
  by_cases h : X ω = a
  · simpa only [h, ite_true] using hq ω
  · simpa only [h, ite_false] using (measurable_const : Measurable (fun _ : T => (0 : ℝ)))

lemma conditional_entropy_integrable [Nonempty α] [Nonempty γ]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω))
    (X : Ω → α) (C : Ω → γ) :
    Integrable (fun t => conditionalEntropy (q t) X C) ν := by
  unfold conditionalEntropy readingEntropy
  exact (DenseEntropyConcentration.entropy_integrable_of_measurable ν
    (fun t => push (q t) (fun ω => (C ω, X ω)))
    (measurable_push q hq _)).sub
      (DenseEntropyConcentration.entropy_integrable_of_measurable ν
        (fun t => push (q t) C) (measurable_push q hq C))

lemma mean_entropy_lower_after_conditioning [Nonempty α] [Nonempty β] [Nonempty γ]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω))
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) :
    (∫ t, conditionalEntropy (q t) X C ∂ν) - (∫ t, conditionalEntropy (q t) Y C ∂ν) ≤
      ∫ t, conditionalEntropy (q t) X (fun ω => (C ω, Y ω)) ∂ν := by
  have hX := conditional_entropy_integrable ν q hq X C
  have hY := conditional_entropy_integrable ν q hq Y C
  have hXY := conditional_entropy_integrable ν q hq X (fun ω => (C ω, Y ω))
  have h := integral_mono (hX.sub hY) hXY
    (fun t => conditional_entropy_lower_after_conditioning (q t) X Y C)
  exact (integral_sub hX hY).symm.trans_le h

/-- Bounding the two conditional entropies on either side of the chain rule
bounds their conditional mutual information, also after a continuous conditioning. -/
lemma mean_conditional_information_bounds [Nonempty α] [Nonempty β] [Nonempty γ]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω))
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) (L U : ℝ)
    (hU : (∫ t, conditionalEntropy (q t) Y C ∂ν) ≤ U)
    (hL : L ≤ ∫ t, conditionalEntropy (q t) Y (fun ω => (C ω, X ω)) ∂ν) :
    0 ≤ (∫ t, conditionalMutualInformation (q t) X Y C ∂ν) ∧
      (∫ t, conditionalMutualInformation (q t) X Y C ∂ν) ≤ U - L := by
  have hY := conditional_entropy_integrable ν q hq Y C
  have hYX := conditional_entropy_integrable ν q hq Y (fun ω => (C ω, X ω))
  have heq : (∫ t, conditionalMutualInformation (q t) X Y C ∂ν) =
      (∫ t, conditionalEntropy (q t) Y C ∂ν) -
        (∫ t, conditionalEntropy (q t) Y (fun ω => (C ω, X ω)) ∂ν) := by
    calc
      (∫ t, conditionalMutualInformation (q t) X Y C ∂ν) = ∫ t,
          (conditionalEntropy (q t) Y C - conditionalEntropy (q t) Y (fun ω => (C ω, X ω))) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => conditionalMutualInformation_eq_difference (q t) X Y C
      _ = _ := integral_sub hY hYX
  refine ⟨integral_nonneg (fun t => conditionalMutualInformation_nonneg (q t) X Y C), ?_⟩
  linarith


/-- Common information averaged over a continuous conditioning parameter, with
integrability supplied by measurable finite probability coordinates. -/
lemma mean_common_information [Nonempty α] [Nonempty β] [Nonempty γ]
    {δ : Type} [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω))
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) (Z : Ω → δ) :
    (∫ t, conditionalEntropy (q t) Z C ∂ν) ≤
      (∫ t, conditionalEntropy (q t) Z Y ∂ν) +
      (∫ t, conditionalEntropy (q t) Z X ∂ν) +
      ∫ t, conditionalMutualInformation (q t) X Y C ∂ν := by
  have hZC := conditional_entropy_integrable ν q hq Z C
  have hZY := conditional_entropy_integrable ν q hq Z Y
  have hZX := conditional_entropy_integrable ν q hq Z X
  have hY := conditional_entropy_integrable ν q hq Y C
  have hYX := conditional_entropy_integrable ν q hq Y (fun ω => (C ω, X ω))
  have hI : Integrable (fun t => conditionalMutualInformation (q t) X Y C) ν := by
    refine (hY.sub hYX).congr ?_
    exact Filter.Eventually.of_forall fun t =>
      (conditionalMutualInformation_eq_difference (q t) X Y C).symm
  exact FibreEntropy.mean_common_information ν q
    (fun _ => X) (fun _ => Y) (fun _ => C) (fun _ => Z) hZC hZY hZX hI

end
end Submission.Lib.K4CoreTools.EntropyInformation

/- From this LOT tree, o006/x0006, EntropyCompression.lean. -/

/-! Entropy bounds from finite records recoverable with a known conditioner. -/

namespace Submission.Lib.K4CoreTools.EntropyCompression

open Finset MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ]
  [DecidableEq α] [DecidableEq γ]

lemma push_congr_on_positive (p : ProbDist Ω) (X Y : Ω → α)
    (h : ∀ ω, 0 < p ω → X ω = Y ω) : push p X = push p Y := by
  classical
  apply Subtype.ext
  funext a
  rw [push_apply, push_apply]
  apply sum_congr rfl
  intro ω _
  by_cases hp : p ω = 0
  · simp [hp]
  · rw [h ω (lt_of_le_of_ne (prob_nonneg p ω) (Ne.symm hp))]

lemma readingEntropy_congr_on_positive (p : ProbDist Ω) (X Y : Ω → α)
    (h : ∀ ω, 0 < p ω → X ω = Y ω) : readingEntropy p X = readingEntropy p Y := by
  unfold readingEntropy
  rw [push_congr_on_positive p X Y h]

lemma conditional_entropy_zero_of_recovery (p : ProbDist Ω) (X : Ω → α)
    (C : Ω → γ) (decode : γ → α) (h : ∀ ω, 0 < p ω → X ω = decode (C ω)) :
    conditionalEntropy p X C = 0 := by
  have hchange : readingEntropy p (fun ω => (C ω, X ω)) =
      readingEntropy p (fun ω => (C ω, decode (C ω))) :=
    readingEntropy_congr_on_positive p _ _ (fun ω hw => Prod.ext rfl (h ω hw))
  have hdet : readingEntropy p (fun ω => (C ω, decode (C ω))) = readingEntropy p C := by
    apply readingEntropy_eq_of_fibers
    intro ω ω'
    simp only [Prod.mk.injEq]
    exact ⟨And.left, fun hc => ⟨hc, congrArg decode hc⟩⟩
  unfold conditionalEntropy
  rw [hchange, hdet, sub_self]

/-- A finite auxiliary record bounds conditional entropy if the conditioner and
record together recover the reading on its positive-mass support. -/
lemma conditional_entropy_le_log_card_of_recovery (p : ProbDist Ω)
    (X : Ω → α) (C : Ω → γ) {M : ℕ} (hM : 0 < M) (code : Ω → Fin M)
    (decode : γ × Fin M → α)
    (h : ∀ ω, 0 < p ω → X ω = decode (C ω, code ω)) :
    conditionalEntropy p X C ≤ Real.log (M : ℝ) := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hz := conditional_entropy_zero_of_recovery p X (fun ω => (C ω, code ω)) decode h
  have hc := EntropyInformation.conditional_entropy_lower_after_conditioning p X code C
  have he := conditionalEntropy_le_entropy p code C
  have hcard : readingEntropy p code ≤ Real.log (M : ℝ) := by
    simpa only [readingEntropy, Fintype.card_fin] using entropyNat_le_log_card (push p code)
  linarith

/-- The auxiliary code and decoder may depend on the entire continuous parameter.
No measurability of the chosen code is needed for this entropy bound. -/
lemma mean_conditional_entropy_upper_of_recovery [Nonempty α] [Nonempty γ]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω))
    (X : Ω → α) (C : Ω → γ) {M : ℕ} (hM : 0 < M)
    (code : T → Ω → Fin M) (decode : T → γ × Fin M → α)
    (h : ∀ᵐ t ∂ν, ∀ ω, 0 < q t ω → X ω = decode t (C ω, code t ω)) :
    (∫ t, conditionalEntropy (q t) X C ∂ν) ≤ Real.log (M : ℝ) := by
  have hi := EntropyInformation.conditional_entropy_integrable ν q hq X C
  have hle : (∫ t, conditionalEntropy (q t) X C ∂ν) ≤ ∫ _ : T, Real.log (M : ℝ) ∂ν := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [h] with t ht
    exact conditional_entropy_le_log_card_of_recovery (q t) X C hM (code t) (decode t) ht
  simpa using hle

/-- Recovering a vector reading from a projection and a finite auxiliary record
forces the projection to carry all but the record's entropy. -/
lemma mean_projection_entropy_lower_of_recovery [Nonempty α] [Nonempty γ]
    {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω))
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) {M : ℕ} (hM : 0 < M)
    (code : T → Ω → Fin M) (decode : T → (γ × β) × Fin M → α)
    (h : ∀ᵐ t ∂ν, ∀ ω, 0 < q t ω → X ω = decode t ((C ω, Y ω), code t ω)) :
    (∫ t, conditionalEntropy (q t) X C ∂ν) - Real.log (M : ℝ) ≤
      ∫ t, conditionalEntropy (q t) Y C ∂ν := by
  have hc := EntropyInformation.mean_entropy_lower_after_conditioning ν q hq X Y C
  have hm := mean_conditional_entropy_upper_of_recovery ν q hq X
    (fun ω => (C ω, Y ω)) hM code decode h
  linarith

end
end Submission.Lib.K4CoreTools.EntropyCompression

/- From this LOT tree, o006/x0006, ScalarEntropy.lean. -/

/-! The scalar and tangential entropy bounds from scalar-normal joint caps and supports. -/

namespace Submission.Lib.K4CoreTools.ScalarEntropy

open MeasureTheory
open LeanPool.Shannon1948Formalization

noncomputable section

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
variable {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
  [MeasurableSpace α] [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]

abbrev timeLaw (ν : Measure X) (π : Measure T) (A : Set (X × T)) (m : ℝ) : Measure T :=
  DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m

abbrev jointRow (ν : Measure X) [IsProbabilityMeasure ν] (A : Set (X × T))
    (R : X × T → α × β) (hR : Measurable R) (t : T) : ProbDist (α × β) :=
  FiniteReadingSelection.selectedRow ν A R hR t

def scalarEntropy (ν : Measure X) [IsProbabilityMeasure ν] (π : Measure T)
    (A : Set (X × T)) (R : X × T → α × β) (hR : Measurable R) (m : ℝ) : ℝ :=
  ∫ t, entropyNat (marginalFst (jointRow ν A R hR t)) ∂timeLaw ν π A m

def tangentialEntropy (ν : Measure X) [IsProbabilityMeasure ν] (π : Measure T)
    (A : Set (X × T)) (R : X × T → α × β) (hR : Measurable R) (m : ℝ) : ℝ :=
  ∫ t, condEntropy (jointRow ν A R hR t) ∂timeLaw ν π A m

/-- Quantitative forms of the scalar and tangential dense-event entropy estimates.
The only selection loss is the logarithm of the total event probability. -/
lemma scalar_tangential_bounds (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) [IsProbabilityMeasure π] {A : Set (X × T)} (hA : MeasurableSet A)
    (R : X × T → α × β) (hR : Measurable R) (S : T → Finset α) (B : T → Finset β)
    {m K r : ℝ} (hm : 0 < m) (hmass : (ν.prod π).real A = m) (hK : 1 ≤ K) (hr : 0 < r)
    (j d : ℝ)
    (hcap : ∀ᵐ t ∂timeLaw ν π A m, ∀ a,
      FiniteReadingSelection.jointMass ν A R t a ≤ K * r ^ (j + d))
    (hS : ∀ᵐ t ∂timeLaw ν π A m, ∀ a, 0 < marginalFst (jointRow ν A R hR t) a → a ∈ S t)
    (hB : ∀ᵐ t ∂timeLaw ν π A m, ∀ a, 0 < marginalSnd (jointRow ν A R hR t) a → a ∈ B t)
    (hSC : ∀ᵐ t ∂timeLaw ν π A m, ((S t).card : ℝ) ≤ K * r ^ (-d))
    (hBC : ∀ᵐ t ∂timeLaw ν π A m, ((B t).card : ℝ) ≤ K * r ^ (-j)) :
    (d * Real.log (r⁻¹) - 2 * Real.log K - Real.log (m⁻¹) ≤ scalarEntropy ν π A R hR m ∧
      scalarEntropy ν π A R hR m ≤ d * Real.log (r⁻¹) + Real.log K) ∧
    (j * Real.log (r⁻¹) - 2 * Real.log K - Real.log (m⁻¹) ≤ tangentialEntropy ν π A R hR m ∧
      tangentialEntropy ν π A R hR m ≤ j * Real.log (r⁻¹) + Real.log K) := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hs := FiniteReadingSelection.measurable_success ν hA
  have hs01 : ∀ᵐ t ∂π, 0 ≤ FiniteReadingSelection.success ν A t ∧
      FiniteReadingSelection.success ν A t ≤ 1 :=
    Filter.Eventually.of_forall (FiniteReadingSelection.success_mem_Icc ν A)
  have := DenseSelectionEntropy.selectedLaw_probability π _ hs hs01 hm
    ((FiniteReadingSelection.integral_success ν π hA).trans hmass)
  have hq (a : α × β) : Measurable (fun t => jointRow ν A R hR t a) :=
    FiniteReadingSelection.measurable_selectedRow ν hA hR a
  have hL : -Real.log (K * r ^ (j + d)) - Real.log (m⁻¹) ≤
      ∫ t, entropyNat (jointRow ν A R hR t) ∂timeLaw ν π A m :=
    EntropySupport.entropy_after_event_lower_of_joint_cap ν π hA R hR hm hmass
      (mul_pos hKpos (Real.rpow_pos_of_pos hr _)) hcap
  have h := EntropySupport.mean_joint_entropy_squeeze (timeLaw ν π A m)
    (jointRow ν A R hR) hq S B (K * r ^ (-d)) (K * r ^ (-j))
    (-Real.log (K * r ^ (j + d)) - Real.log (m⁻¹)) hS hB hSC hBC hL
  have hJL : Real.log (K * r ^ (j + d)) = Real.log K + (j + d) * Real.log r := by
    rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr]
  have hSL : Real.log (K * r ^ (-d)) = Real.log K - d * Real.log r := by
    rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr]
    ring
  have hBL : Real.log (K * r ^ (-j)) = Real.log K - j * Real.log r := by
    rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos hr _).ne', Real.log_rpow hr]
    ring
  rw [hJL, hSL, hBL] at h
  unfold scalarEntropy tangentialEntropy
  simp only [Real.log_inv] at h ⊢
  constructor <;> constructor <;> nlinarith [h.1.1, h.1.2, h.2.1, h.2.2]

end
end Submission.Lib.K4CoreTools.ScalarEntropy

/- From this LOT tree, o006/x0006, EntropyFiberCodes.lean. -/

/-! Finite auxiliary records obtained from counts of readings in each known fiber. -/

namespace Submission.Lib.K4CoreTools.EntropyFiberCodes

open Finset MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {Ω α γ : Type} [Fintype Ω] [DecidableEq α] [DecidableEq γ]

/-- Positive-mass values of the reading in one conditioner fiber. -/
def fiberReadings (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) (c : γ) : Finset α :=
  (univ.filter (fun ω => 0 < p ω ∧ C ω = c)).image X

lemma mem_fiberReadings (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) {ω : Ω}
    (hω : 0 < p ω) : X ω ∈ fiberReadings p X C (C ω) := by
  exact mem_image_of_mem X (by simp [hω])

/-- A uniform fiber count produces a finite auxiliary record. The decoder is
allowed to use the full known conditioner, and null atoms impose no constraints. -/
lemma exists_recovery_record_of_fiber_card [Nonempty α]
    (p : ProbDist Ω) (X : Ω → α) (C : Ω → γ) {M : ℕ} (hM : 0 < M)
    (hcard : ∀ c, (fiberReadings p X C c).card ≤ M) :
    ∃ code : Ω → Fin M, ∃ decode : γ × Fin M → α,
      ∀ ω, 0 < p ω → X ω = decode (C ω, code ω) := by
  classical
  let F (c : γ) := fiberReadings p X C c
  let f (c : γ) (a : F c) : Fin M :=
    ⟨((F c).equivFin a).val, lt_of_lt_of_le ((F c).equivFin a).isLt (hcard c)⟩
  have hf (c : γ) : Function.Injective (f c) := by
    intro a b hab
    apply (F c).equivFin.injective
    apply Fin.ext
    exact congrArg (fun i : Fin M => i.val) hab
  let code : Ω → Fin M := fun ω => if hp : 0 < p ω then
    f (C ω) ⟨X ω, mem_fiberReadings p X C hp⟩ else ⟨0, hM⟩
  let decode : γ × Fin M → α := fun ci =>
    Function.extend (f ci.1) (fun a : F ci.1 => a.val) (fun _ => Classical.arbitrary α) ci.2
  refine ⟨code, decode, ?_⟩
  intro ω hω
  dsimp [code, decode]
  rw [dite_eq_left hω]
  exact ((hf (C ω)).extend_apply (fun a : F (C ω) => a.val)
    (fun _ => Classical.arbitrary α) ⟨X ω, mem_fiberReadings p X C hω⟩).symm

lemma mean_conditional_entropy_upper_from_fiber_card [Fintype α] [Nonempty α]
    [Fintype γ] [Nonempty γ] {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (q : T → ProbDist Ω)
    (hq : ∀ ω, Measurable (fun t => q t ω)) (X : Ω → α) (C : Ω → γ)
    {M : ℕ} (hM : 0 < M)
    (hcard : ∀ᵐ t ∂ν, ∀ c, (fiberReadings (q t) X C c).card ≤ M) :
    (∫ t, conditionalEntropy (q t) X C ∂ν) ≤ Real.log (M : ℝ) := by
  have hi := EntropyInformation.conditional_entropy_integrable ν q hq X C
  have hle : (∫ t, conditionalEntropy (q t) X C ∂ν) ≤ ∫ _ : T, Real.log (M : ℝ) ∂ν := by
    apply integral_mono_ae hi (integrable_const _)
    filter_upwards [hcard] with t ht
    obtain ⟨code, decode, hrec⟩ := exists_recovery_record_of_fiber_card (q t) X C hM ht
    exact EntropyCompression.conditional_entropy_le_log_card_of_recovery (q t) X C hM code decode hrec
  simpa using hle

lemma mean_projection_entropy_lower_from_fiber_card [Fintype α] [Nonempty α]
    [Fintype γ] [Nonempty γ] {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    (q : T → ProbDist Ω) (hq : ∀ ω, Measurable (fun t => q t ω))
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) {M : ℕ} (hM : 0 < M)
    (hcard : ∀ᵐ t ∂ν, ∀ c,
      (fiberReadings (q t) X (fun ω => (C ω, Y ω)) c).card ≤ M) :
    (∫ t, conditionalEntropy (q t) X C ∂ν) - Real.log (M : ℝ) ≤
      ∫ t, conditionalEntropy (q t) Y C ∂ν := by
  have hc := EntropyInformation.mean_entropy_lower_after_conditioning ν q hq X Y C
  have hm := mean_conditional_entropy_upper_from_fiber_card ν q hq X
    (fun ω => (C ω, Y ω)) hM hcard
  linarith

end
end Submission.Lib.K4CoreTools.EntropyFiberCodes

/- From this LOT tree, o006/x0006, ScalarEntropyProtocol.lean. -/

/-! Entropy bookkeeping for scalar refinement, coefficient bins, and jet readings. -/

namespace Submission.Lib.K4CoreTools.ScalarEntropyProtocol

open MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [Nonempty α] [Nonempty β] [Nonempty γ]

/-- A coefficient-bin entropy lower bound, a small coarse record, and the scalar
refinement upper bound force small conditional information. -/
lemma coefficient_information_bound {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsFiniteMeasure ν] (p : T → ProbDist Ω)
    (hp : ∀ ω, Measurable (fun t => p t ω))
    (B : Ω → α) (F : Ω → β) (C : Ω → γ) (a E L : ℝ)
    (hFineBin : a - E ≤ ∫ t, conditionalEntropy (p t) F B ∂ν)
    (hCoarseBin : (∫ t, conditionalEntropy (p t) C B ∂ν) ≤ L)
    (hFineCoarse : (∫ t, conditionalEntropy (p t) F C ∂ν) ≤ a + L) :
    0 ≤ (∫ t, conditionalMutualInformation (p t) B F C ∂ν) ∧
      (∫ t, conditionalMutualInformation (p t) B F C ∂ν) ≤ E + 2 * L := by
  have hcost := EntropyInformation.mean_entropy_lower_after_conditioning ν p hp F C B
  have hswap : (∫ t, conditionalEntropy (p t) F (fun ω => (B ω, C ω)) ∂ν) =
      (∫ t, conditionalEntropy (p t) F (fun ω => (C ω, B ω)) ∂ν) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => conditionalEntropy_condition_comm (p t) F B C
  have hlo : a - E - L ≤ ∫ t, conditionalEntropy (p t) F (fun ω => (C ω, B ω)) ∂ν := by
    linarith
  have h := EntropyInformation.mean_conditional_information_bounds ν p hp B F C
    (a - E - L) (a + L) hFineCoarse hlo
  exact ⟨h.1, by linarith [h.2]⟩

/-- A jet readable from each of the fine scalar record and the coefficient bin
is readable from the coarse scalar record up to the same entropy errors. -/
lemma coarse_jet_entropy_bound {δ : Type} [Fintype δ] [DecidableEq δ] [Nonempty δ]
    {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
    (p : T → ProbDist Ω) (hp : ∀ ω, Measurable (fun t => p t ω))
    (B : Ω → α) (F : Ω → β) (C : Ω → γ) (Z : Ω → δ)
    (a E L eB eF : ℝ)
    (hFineBin : a - E ≤ ∫ t, conditionalEntropy (p t) F B ∂ν)
    (hCoarseBin : (∫ t, conditionalEntropy (p t) C B ∂ν) ≤ L)
    (hFineCoarse : (∫ t, conditionalEntropy (p t) F C ∂ν) ≤ a + L)
    (hJetBin : (∫ t, conditionalEntropy (p t) Z B ∂ν) ≤ eB)
    (hJetFine : (∫ t, conditionalEntropy (p t) Z F ∂ν) ≤ eF) :
    (∫ t, conditionalEntropy (p t) Z C ∂ν) ≤ E + 2 * L + eB + eF := by
  have hi := coefficient_information_bound ν p hp B F C a E L hFineBin hCoarseBin hFineCoarse
  have hc := EntropyInformation.mean_common_information ν p hp B F C Z
  linarith [hi.2]

/-- A projection bin whose fibers contain at most `K*r*q^(-j)` vector bins
retains one spatial dimension of conditional entropy. -/
lemma projected_entropy_lower {T : Type*} [MeasurableSpace T]
    (ν : Measure T) [IsProbabilityMeasure ν] (p : T → ProbDist Ω)
    (hp : ∀ ω, Measurable (fun t => p t ω))
    (X : Ω → α) (Y : Ω → β) (C : Ω → γ) {M : ℕ} (hM : 0 < M)
    (hcard : ∀ᵐ t ∂ν, ∀ c,
      (EntropyFiberCodes.fiberReadings (p t) X (fun ω => (C ω, Y ω)) c).card ≤ M)
    {K r q : ℝ} (hK : 0 < K) (hr : 0 < r) (hq : 0 < q) (j E : ℝ)
    (hMcap : (M : ℝ) ≤ K * r * q ^ (-j))
    (hTangential : j * Real.log (q⁻¹) - E ≤ ∫ t, conditionalEntropy (p t) X C ∂ν) :
    Real.log (r⁻¹) - E - Real.log K ≤ ∫ t, conditionalEntropy (p t) Y C ∂ν := by
  have hc := EntropyFiberCodes.mean_projection_entropy_lower_from_fiber_card ν p hp X Y C hM hcard
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog := Real.log_le_log hMpos hMcap
  rw [Real.log_mul (mul_pos hK hr).ne' (Real.rpow_pos_of_pos hq _).ne',
    Real.log_mul hK.ne' hr.ne', Real.log_rpow hq] at hlog
  simp only [Real.log_inv] at hTangential ⊢
  nlinarith

end
end Submission.Lib.K4CoreTools.ScalarEntropyProtocol



/-! Quantitative all-label bounds for independent binary time trees. The split
at each level is conditional averaging over a fixed time partition, before
any trajectory labels are imposed. -/

namespace Submission.Lib.K4CoreTools.TimeTree

open MeasureTheory Filter

noncomputable section

variable {T : Type*} {m : MeasurableSpace T} [mT : MeasurableSpace T]

/-- The success function after retaining the old root and independently
resampling a second root in the same partition cell. -/
def split (μ : Measure T) (m : MeasurableSpace T) (f : T → ℝ) : T → ℝ :=
  fun t => f t * μ[f | m] t

lemma integrable_of_unit_bounds (μ : Measure T) [IsFiniteMeasure μ]
    {f : T → ℝ} (hf : AEStronglyMeasurable[mT] f μ)
    (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) : Integrable f μ := by
  apply (integrable_const (1 : ℝ)).mono' hf
  filter_upwards [h01] with t ht
  simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2

lemma condExp_unit_bounds (μ : Measure T) (m : MeasurableSpace T)
    {f : T → ℝ} (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) :
    ∀ᵐ t ∂μ, 0 ≤ μ[f | m] t ∧ μ[f | m] t ≤ 1 := by
  exact (condExp_nonneg (m := m) (h01.mono fun _ h => h.1)).and
    (condExp_le_nonneg_const (m := m) zero_le_one (h01.mono fun _ h => h.2))

lemma split_unit_bounds (μ : Measure T) (m : MeasurableSpace T)
    {f : T → ℝ} (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) :
    ∀ᵐ t ∂μ, 0 ≤ split (mT := mT) μ m f t ∧ split (mT := mT) μ m f t ≤ 1 := by
  filter_upwards [h01, condExp_unit_bounds (mT := mT) μ m h01] with t ht hc
  exact ⟨mul_nonneg ht.1 hc.1, (mul_le_mul_of_nonneg_left hc.2 ht.1).trans (by simpa using ht.2)⟩

lemma split_integrable (μ : Measure T) [IsFiniteMeasure μ]
    {m : MeasurableSpace T} (hm : m ≤ mT) {f : T → ℝ}
    (hf : AEStronglyMeasurable[mT] f μ) (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) :
    Integrable (split (mT := mT) μ m f) μ := by
  exact integrable_of_unit_bounds (mT := mT) μ
    (hf.mul ((stronglyMeasurable_condExp.mono hm).aestronglyMeasurable))
    (split_unit_bounds (mT := mT) μ m h01)

/-- One independent split squares the lower bound for total success. This
uses the original probability law, without conditioning on successful labels. -/
lemma square_mean_le_split (μ : Measure T) [IsProbabilityMeasure μ]
    {m : MeasurableSpace T} (hm : m ≤ mT) {f : T → ℝ}
    (hf : AEStronglyMeasurable[mT] f μ) (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) :
    (∫ t, f t ∂μ) ^ 2 ≤ ∫ t, split (mT := mT) μ m f t ∂μ := by
  have hfi := integrable_of_unit_bounds (mT := mT) μ hf h01
  have hc := condExp_unit_bounds (mT := mT) μ m h01
  have hcsm : StronglyMeasurable[mT] (μ[f | m]) := stronglyMeasurable_condExp.mono hm
  have hci : Integrable (μ[f | m]) μ := integrable_condExp
  have hcsq : Integrable (fun t => μ[f | m] t * μ[f | m] t) μ := by
    apply hci.mul_bdd hcsm.aestronglyMeasurable
    filter_upwards [hc] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  have hj := (convexOn_pow 2).map_integral_le (continuousOn_pow 2) isClosed_Ici
    (hc.mono fun _ ht => ht.1) hci (by simpa only [Function.comp_def, pow_two] using hcsq)
  rw [integral_condExp hm] at hj
  have hfg : Integrable (f * μ[f | m]) μ := split_integrable (mT := mT) μ hm hf h01
  have hpull := condExp_mul_of_stronglyMeasurable_right
    (stronglyMeasurable_condExp (m := m) (μ := μ) (f := f)) hfg hfi
  have heq : (∫ t, split (mT := mT) μ m f t ∂μ) = ∫ t, μ[f | m] t ^ 2 ∂μ := by
    change (∫ t, (f * μ[f | m]) t ∂μ) = _
    rw [← integral_condExp hm]
    exact integral_congr_ae (hpull.mono fun t ht => by simpa only [Pi.mul_apply, pow_two] using ht)
  exact hj.trans_eq heq.symm

/-- Subtree success functions, built from the leaves upward. The partitions
may vary with the level; no compatibility between them is needed for the mass bound. -/
def success (μ : Measure T) (m : ℕ → MeasurableSpace T) (f : T → ℝ) : ℕ → T → ℝ
  | 0 => f
  | n + 1 => split (mT := mT) μ (m n) (success μ m f n)

lemma success_unit_bounds (μ : Measure T) (m : ℕ → MeasurableSpace T)
    {f : T → ℝ} (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) (n : ℕ) :
    ∀ᵐ t ∂μ, 0 ≤ success μ m f n t ∧ success μ m f n t ≤ 1 := by
  induction n with
  | zero => exact h01
  | succ n ih => exact split_unit_bounds (mT := mT) μ (m n) ih

lemma success_integrable (μ : Measure T) [IsFiniteMeasure μ]
    (m : ℕ → MeasurableSpace T) (hm : ∀ n, m n ≤ mT)
    {f : T → ℝ} (hf : AEStronglyMeasurable[mT] f μ)
    (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) (n : ℕ) :
    Integrable (success μ m f n) μ := by
  induction n with
  | zero => exact integrable_of_unit_bounds (mT := mT) μ hf h01
  | succ n ih => exact split_integrable (mT := mT) μ (hm n) ih.aestronglyMeasurable (success_unit_bounds μ m h01 n)

/-- A tree with `2^n` leaves has all-label probability at least the
`2^n`-th power of the original single-time success probability. -/
theorem mean_success_lower (μ : Measure T) [IsProbabilityMeasure μ]
    (m : ℕ → MeasurableSpace T) (hm : ∀ n, m n ≤ mT)
    {f : T → ℝ} (hf : AEStronglyMeasurable[mT] f μ)
    (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) (n : ℕ) :
    (∫ t, f t ∂μ) ^ (2 ^ n) ≤ ∫ t, success μ m f n t ∂μ := by
  have hmean : 0 ≤ ∫ t, f t ∂μ := integral_nonneg_of_ae (h01.mono fun _ ht => ht.1)
  induction n with
  | zero => simp [success]
  | succ n ih =>
    have hni := success_integrable μ m hm hf h01 n
    have hsq := square_mean_le_split (mT := mT) μ (hm n) hni.aestronglyMeasurable (success_unit_bounds μ m h01 n)
    have hpow := pow_le_pow_left₀ (pow_nonneg hmean _) ih 2
    rw [← pow_mul, ← pow_succ] at hpow
    exact hpow.trans hsq

end

end Submission.Lib.K4CoreTools.TimeTree



/-! Averaging the time-tree success bound over the original trajectory and
world law, including a separately presampled time. -/

namespace Submission.Lib.K4CoreTools.TimeTree

open MeasureTheory Filter

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Jensen's inequality on the bounded interval needed by the sampling argument. -/
lemma power_mean_le_mean_power (ν : Measure X) [IsProbabilityMeasure ν]
    {a : X → ℝ} (ha : AEStronglyMeasurable a ν)
    (ha01 : ∀ᵐ x ∂ν, 0 ≤ a x ∧ a x ≤ 1) (n : ℕ) :
    (∫ x, a x ∂ν) ^ n ≤ ∫ x, a x ^ n ∂ν := by
  have hpi : Integrable (fun x => a x ^ n) ν := by
    apply integrable_of_unit_bounds ν (ha.pow n)
    filter_upwards [ha01] with x hx
    exact ⟨pow_nonneg hx.1 _, by simpa using pow_le_pow_left₀ hx.1 hx.2 n⟩
  exact (convexOn_pow n).map_integral_le (continuousOn_pow n) isClosed_Ici
    (ha01.mono fun _ h => h.1) (integrable_of_unit_bounds ν ha ha01) hpi

/-- If the tree succeeds with probability at least `a^n` in each original
world/trajectory/block fiber, an additional independent single-time test
raises the total lower bound to the `(n+1)`-st power of the global label mass. -/
theorem independent_test_mean_lower (ν : Measure X) [IsProbabilityMeasure ν]
    {a b : X → ℝ} (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν)
    (ha01 : ∀ᵐ x ∂ν, 0 ≤ a x ∧ a x ≤ 1)
    (hb01 : ∀ᵐ x ∂ν, 0 ≤ b x ∧ b x ≤ 1)
    (n : ℕ) (hba : ∀ᵐ x ∂ν, a x ^ n ≤ b x) :
    (∫ x, a x ∂ν) ^ (n + 1) ≤ ∫ x, a x * b x ∂ν := by
  have hi : Integrable (fun x => a x * b x) ν := by
    apply integrable_of_unit_bounds ν (ha.mul hb)
    filter_upwards [ha01, hb01] with x hx hy
    exact ⟨mul_nonneg hx.1 hy.1,
      (mul_le_mul_of_nonneg_left hy.2 hx.1).trans (by simpa using hx.2)⟩
  have hpi : Integrable (fun x => a x ^ (n + 1)) ν := by
    apply integrable_of_unit_bounds ν (ha.pow (n + 1))
    filter_upwards [ha01] with x hx
    exact ⟨pow_nonneg hx.1 _, by simpa using pow_le_pow_left₀ hx.1 hx.2 (n + 1)⟩
  refine (power_mean_le_mean_power ν ha ha01 (n + 1)).trans (integral_mono_ae hpi hi ?_)
  filter_upwards [ha01, hba] with x hx hxb
  simpa only [pow_succ', mul_comm] using mul_le_mul_of_nonneg_left hxb hx.1

/-- The exponent in the higher-jet experiment, with `2^n` tree leaves
and one separate time. Only the global single-time label mass enters. -/
theorem binary_tree_independent_test_lower (ν : Measure X) [IsProbabilityMeasure ν]
    {a b : X → ℝ} (ha : AEStronglyMeasurable a ν) (hb : AEStronglyMeasurable b ν)
    (ha01 : ∀ᵐ x ∂ν, 0 ≤ a x ∧ a x ≤ 1)
    (hb01 : ∀ᵐ x ∂ν, 0 ≤ b x ∧ b x ≤ 1)
    (n : ℕ) (hba : ∀ᵐ x ∂ν, a x ^ (2 ^ n) ≤ b x) :
    (∫ x, a x ∂ν) ^ (2 ^ n + 1) ≤ ∫ x, a x * b x ∂ν :=
  independent_test_mean_lower ν ha hb ha01 hb01 (2 ^ n) hba

end

end Submission.Lib.K4CoreTools.TimeTree



/-! Actual resampling in a finite measurable partition agrees with the
conditional averaging used by the time-tree bound. Null cells contribute zero. -/

namespace Submission.Lib.K4CoreTools.TimeTree

open MeasureTheory Filter Finset

noncomputable section

variable {T ι : Type*} [mT : MeasurableSpace T]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The average of `f` in one original partition cell. -/
def cellAverageAt (μ : Measure T) (C : T → ι) (f : T → ℝ) (c : ι) : ℝ :=
  (μ.real {t | C t = c})⁻¹ * ∫ t in {t | C t = c}, f t ∂μ

/-- Independent resampling in the cell of the observed root. -/
def cellAverage (μ : Measure T) (C : T → ι) (f : T → ℝ) : T → ℝ :=
  fun t => cellAverageAt μ C f (C t)

lemma cellAverage_measurable (μ : Measure T) {C : T → ι} (hC : Measurable C)
    (f : T → ℝ) : Measurable (cellAverage μ C f) :=
  (measurable_of_countable (cellAverageAt μ C f)).comp hC

lemma cellAverage_partition_measurable (μ : Measure T) (C : T → ι) (f : T → ℝ) :
    Measurable[(MeasurableSpace.comap C inferInstance)] (cellAverage μ C f) :=
  (measurable_of_countable (cellAverageAt μ C f)).comp (comap_measurable C)

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma cellAverageAt_unit_bounds (μ : Measure T) [IsFiniteMeasure μ]
    (C : T → ι) {f : T → ℝ} (hf : AEStronglyMeasurable f μ)
    (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) (c : ι) :
    0 ≤ cellAverageAt μ C f c ∧ cellAverageAt μ C f c ≤ 1 := by
  have hfi := integrable_of_unit_bounds μ hf h01
  have hI0 : 0 ≤ ∫ t in {t | C t = c}, f t ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae (h01.mono fun _ h => h.1))
  have hI1 : (∫ t in {t | C t = c}, f t ∂μ) ≤ μ.real {t | C t = c} := by
    simpa only [integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ] using
      integral_mono_ae (μ := μ.restrict {t | C t = c}) hfi.restrict (integrable_const (1 : ℝ))
        (ae_restrict_of_ae (h01.mono fun _ h => h.2))
  unfold cellAverageAt
  constructor
  · positivity
  · by_cases hd : μ.real {t | C t = c} = 0
    · simp [hd]
    · calc
        _ ≤ (μ.real {t | C t = c})⁻¹ * μ.real {t | C t = c} :=
          mul_le_mul_of_nonneg_left hI1 (inv_nonneg.mpr measureReal_nonneg)
        _ = 1 := inv_mul_cancel₀ hd

lemma cellAverage_integrable (μ : Measure T) [IsFiniteMeasure μ]
    {C : T → ι} (hC : Measurable C) {f : T → ℝ}
    (hf : AEStronglyMeasurable f μ) (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) :
    Integrable (cellAverage μ C f) μ := by
  apply integrable_of_unit_bounds μ (cellAverage_measurable μ hC f).aestronglyMeasurable
  exact .of_forall fun t => cellAverageAt_unit_bounds μ C hf h01 (C t)

omit [Fintype ι] in
lemma integral_cellAverage_cell (μ : Measure T) [IsFiniteMeasure μ]
    {C : T → ι} (hC : Measurable C) (f : T → ℝ) (c : ι) :
    (∫ t in {t | C t = c}, cellAverage μ C f t ∂μ) =
      ∫ t in {t | C t = c}, f t ∂μ := by
  have hcell : MeasurableSet {t | C t = c} := hC (measurableSet_singleton c)
  calc
    _ = ∫ _t in {t | C t = c}, cellAverageAt μ C f c ∂μ := by
      apply setIntegral_congr_fun hcell
      intro t ht
      change cellAverageAt μ C f (C t) = cellAverageAt μ C f c
      rw [show C t = c from ht]
    _ = μ.real {t | C t = c} * cellAverageAt μ C f c := by
      simp only [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ]
    _ = _ := by
      unfold cellAverageAt
      by_cases hd : μ.real {t | C t = c} = 0
      · have hz : μ {t | C t = c} = 0 := (measureReal_eq_zero_iff (μ := μ)).mp hd
        simp [hd, setIntegral_measure_zero _ hz]
      · rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

/-- The conditional expectation is the actual uniform conditional-cell
average, including the null-cell convention. -/
theorem cellAverage_ae_condExp (μ : Measure T) [IsFiniteMeasure μ]
    {C : T → ι} (hC : Measurable C) {f : T → ℝ}
    (hf : AEStronglyMeasurable f μ) (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) :
    cellAverage μ C f =ᵐ[μ] μ[f | MeasurableSpace.comap C inferInstance] := by
  have hfi := integrable_of_unit_bounds μ hf h01
  have hgi := cellAverage_integrable μ hC hf h01
  have hcells (c : ι) : MeasurableSet {t | C t = c} := hC (measurableSet_singleton c)
  refine ae_eq_condExp_of_forall_setIntegral_eq hC.comap_le hfi
    (fun s _ _ => hgi.restrict) ?_ (cellAverage_partition_measurable μ C f).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨U, _hU, rfl⟩ := hs
  rw [← Submission.Lib.K4MeshListRecovery.sum_integral_code_fibers
    (μ.restrict (C ⁻¹' U)) C hcells (fun _ t => cellAverage μ C f t) (fun _ => hgi.restrict),
    ← Submission.Lib.K4MeshListRecovery.sum_integral_code_fibers
    (μ.restrict (C ⁻¹' U)) C hcells (fun _ t => f t) (fun _ => hfi.restrict)]
  apply sum_congr rfl
  intro c _
  rw [Measure.restrict_restrict (hcells c)]
  by_cases hcU : c ∈ U
  · have heq : {t | C t = c} ∩ C ⁻¹' U = {t | C t = c} := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
      exact ⟨And.left, fun h => ⟨h, h ▸ hcU⟩⟩
    rw [heq]
    exact integral_cellAverage_cell μ hC f c
  · have heq : {t | C t = c} ∩ C ⁻¹' U = ∅ := by
      ext t
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
      intro ht
      simpa only [ht] using hcU
    simp [heq]

/-- The explicit independent-cell experiment has the required square lower bound. -/
theorem square_mean_le_cell_split (μ : Measure T) [IsProbabilityMeasure μ]
    {C : T → ι} (hC : Measurable C) {f : T → ℝ}
    (hf : AEStronglyMeasurable f μ) (h01 : ∀ᵐ t ∂μ, 0 ≤ f t ∧ f t ≤ 1) :
    (∫ t, f t ∂μ) ^ 2 ≤ ∫ t, f t * cellAverage μ C f t ∂μ := by
  have heq := cellAverage_ae_condExp μ hC hf h01
  have h := square_mean_le_split μ hC.comap_le hf h01
  exact h.trans_eq (integral_congr_ae (heq.mono fun t ht => congrArg (f t * ·) ht.symm))

end

end Submission.Lib.K4CoreTools.TimeTree



/-! Geometry on the original tested event passes to every positive-mass
finite reading atom, without assuming a pointwise success floor. -/

namespace Submission.Lib.K4CoreTools.FiniteReadingSelection

open MeasureTheory Filter

noncomputable section

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
variable {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Every atom of positive conditional mass has an actual original sample
witness whenever the parameter fiber has positive success mass. -/
lemma positive_selected_reading_witness (ν : Measure X) [IsProbabilityMeasure ν]
    (A : Set (X × T)) (R : X × T → α) (hR : Measurable R) (t : T)
    (hs : 0 < success ν A t) (a : α) (ha : 0 < selectedRow ν A R hR t a) :
    ∃ x : X, (x, t) ∈ A ∧ R (x, t) = a := by
  have hj : 0 < jointMass ν A R t a := by
    rw [← selectedRow_weight ν A R hR t a]
    exact mul_pos hs ha
  have hne : ν.real ((fun x => (x, t)) ⁻¹' (A ∩ R ⁻¹' {a})) ≠ 0 := ne_of_gt hj
  have hμne := (measureReal_ne_zero_iff (μ := ν)).mp hne
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hμne
  exact ⟨x, hx⟩

/-- Zero-success parameter fibers disappear under the actual selected-time law. -/
lemma success_positive_ae_selected_time (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) {A : Set (X × T)} (hA : MeasurableSet A)
    {m : ℝ} (hm : 0 < m) :
    ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (success ν A) m, 0 < success ν A t := by
  have hd : Measurable (fun t => ENNReal.ofReal (success ν A t / m)) :=
    ((measurable_success ν hA).div_const m).ennreal_ofReal
  apply (ae_withDensity_iff hd).2
  apply Eventually.of_forall
  intro t ht
  have hdiv : 0 < success ν A t / m := ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr ht)
  have h := mul_pos hdiv hm
  rwa [div_mul_cancel₀ _ hm.ne'] at h

/-- A property of every original successful reading holds at every positive
selected atom, for almost every parameter under its selected law. -/
lemma selected_reading_property (ν : Measure X) [IsProbabilityMeasure ν]
    (π : Measure T) {A : Set (X × T)} (hA : MeasurableSet A)
    (R : X × T → α) (hR : Measurable R) {m : ℝ} (hm : 0 < m)
    (P : T → α → Prop) (hP : ∀ x t, (x, t) ∈ A → P t (R (x, t))) :
    ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (success ν A) m,
      ∀ a, 0 < selectedRow ν A R hR t a → P t a := by
  filter_upwards [success_positive_ae_selected_time ν π hA hm] with t ht
  intro a ha
  obtain ⟨x, hx, hxa⟩ := positive_selected_reading_witness ν A R hR t ht a ha
  exact hxa ▸ hP x t hx

end

end Submission.Lib.K4CoreTools.FiniteReadingSelection



/-! Merging finite reading records commutes with conditioning on the original
tested event, with the same original trajectory prior and selected-time law. -/

namespace Submission.Lib.K4CoreTools.FiniteReadingSelection

open MeasureTheory Finset
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {L T : Type*} [MeasurableSpace L] [MeasurableSpace T]
variable {Ω α γ : Type} [Fintype Ω] [Fintype α] [Fintype γ]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

lemma jointMass_merge (ν : Measure L) [IsProbabilityMeasure ν]
    (A : Set (L × T)) (R : L × T → Ω) (hR : Measurable R)
    (F : Ω → α) (t : T) (a : α) :
    (∑ ω, if F ω = a then jointMass ν A R t ω else 0) =
      jointMass ν A (F ∘ R) t a := by
  classical
  have hF : Measurable F := measurable_of_countable F
  have hRt : Measurable (fun l : L => R (l, t)) :=
    hR.comp (measurable_id.prodMk measurable_const)
  rw [← sum_filter]
  simp_rw [jointMass_eq_restrict ν hR]
  rw [jointMass_eq_restrict ν (hF.comp hR)]
  have hsum := sum_measureReal_preimage_singleton (μ := ν.restrict (fiber A t))
    (univ.filter fun ω => F ω = a) (fun ω _ => hRt (measurableSet_singleton ω))
  have hs : (↑(univ.filter fun ω => F ω = a) : Set Ω) = F ⁻¹' {a} := by
    ext ω
    simp
  rw [hs] at hsum
  exact hsum

/-- All finite coarsenings of a reading use the same actual conditional law,
including the original-law convention on null parameter fibers. -/
lemma selectedRow_push (ν : Measure L) [IsProbabilityMeasure ν]
    (A : Set (L × T)) (R : L × T → Ω) (hR : Measurable R)
    (F : Ω → α) (t : T) :
    push (selectedRow ν A R hR t) F =
      selectedRow ν A (F ∘ R) ((measurable_of_countable F).comp hR) t := by
  classical
  have hF : Measurable F := measurable_of_countable F
  by_cases hs : 0 < success ν A t
  · apply Subtype.ext
    funext a
    simp only [push_apply, selectedRow, dite_eq_left hs]
    change (∑ ω, if F ω = a then jointMass ν A R t ω / success ν A t else 0) =
      jointMass ν A (F ∘ R) t a / success ν A t
    calc
      _ = (∑ ω, if F ω = a then jointMass ν A R t ω else 0) / success ν A t := by
        rw [sum_div]
        apply sum_congr rfl
        intro ω _
        split_ifs <;> simp
      _ = _ := by rw [jointMass_merge ν A R hR F t a]
  · simp only [selectedRow, dite_eq_right hs]
    have hRt : Measurable (fun l : L => R (l, t)) :=
      hR.comp (measurable_id.prodMk measurable_const)
    simpa only [originalRow, Function.comp_def] using
      MeasureEntropy.push_law ν (fun l => R (l, t)) hRt F hF

/-- The conditional entropy of finite readings can be evaluated by first
merging the original record to the displayed scalar/vector pair. -/
lemma conditionalEntropy_selectedRow [DecidableEq γ]
    (ν : Measure L) [IsProbabilityMeasure ν] (A : Set (L × T))
    (R : L × T → Ω) (hR : Measurable R) (X : Ω → α) (C : Ω → γ) (t : T) :
    conditionalEntropy (selectedRow ν A R hR t) X C =
      condEntropy (selectedRow ν A ((fun ω => (C ω, X ω)) ∘ R)
        ((measurable_of_countable (fun ω => (C ω, X ω))).comp hR) t) := by
  rw [conditionalEntropy_eq_library, selectedRow_push]

end

end Submission.Lib.K4CoreTools.FiniteReadingSelection



/-! Ordinary spatial cube caps can be used for scalar/vector bins: a bounded
scalar row creates only linearly many ordinary scalar-bin possibilities. -/

namespace Submission.Lib.K4CoreTools.ScalarShearCover

open Set

noncomputable section

/-- A sheared scalar coordinate. -/
def scalar (F : Fin 2 → ℝ) (z : Fin 3 → ℝ) : ℝ :=
  z 0 - F 0 * z 1 - F 1 * z 2

/-- One scalar/vector cube meets at most `4 K + 4` ordinary scalar bins when
the two entries of the scalar row are bounded by `K`. Pairwise diameter
hypotheses allow arbitrary grid origins and boundary conventions. -/
theorem ordinary_scalar_bins (s : Set (Fin 3 → ℝ)) (F : Fin 2 → ℝ)
    {q K : ℝ} (hq : 0 < q) (hK : 0 ≤ K) (hF : ∀ i, |F i| ≤ K)
    (hs : ∀ z ∈ s, ∀ z' ∈ s,
      |scalar F z - scalar F z'| ≤ q ∧ |z 1 - z' 1| ≤ q ∧ |z 2 - z' 2| ≤ q) :
    ((fun z : Fin 3 → ℝ => ⌊z 0 / q⌋) '' s).Finite ∧
      (((fun z : Fin 3 → ℝ => ⌊z 0 / q⌋) '' s).ncard : ℝ) ≤ 4 * K + 4 := by
  have hdiam : ∀ a ∈ (fun z : Fin 3 → ℝ => z 0) '' s,
      ∀ b ∈ (fun z : Fin 3 → ℝ => z 0) '' s, dist a b ≤ q + 2 * K * q := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩
    obtain ⟨hS, h1, h2⟩ := hs z hz z' hz'
    have hF1 : |F 0 * (z 1 - z' 1)| ≤ K * q := by
      rw [abs_mul]
      exact mul_le_mul (hF 0) h1 (abs_nonneg _) hK
    have hF2 : |F 1 * (z 2 - z' 2)| ≤ K * q := by
      rw [abs_mul]
      exact mul_le_mul (hF 1) h2 (abs_nonneg _) hK
    rw [Real.dist_eq]
    calc
      _ = |(scalar F z - scalar F z') + F 0 * (z 1 - z' 1) + F 1 * (z 2 - z' 2)| := by
        unfold scalar
        congr 1
        ring
      _ ≤ |scalar F z - scalar F z'| + |F 0 * (z 1 - z' 1)| + |F 1 * (z 2 - z' 2)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ q + 2 * K * q := by linarith
  have h := Submission.Lib.K4QuadraticSublevel.grid_bins_of_pairwise_dist_le
    ((fun z : Fin 3 → ℝ => z 0) '' s) (show 0 ≤ q + 2 * K * q by positivity) hq 0 hdiam
  have heq : (fun x : ℝ => ⌊(x - 0) / q⌋) '' ((fun z : Fin 3 → ℝ => z 0) '' s) =
      (fun z : Fin 3 → ℝ => ⌊z 0 / q⌋) '' s := by
    simp only [Set.image_image, sub_zero]
  rw [heq] at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp [hq.ne']
  ring

end

end Submission.Lib.K4CoreTools.ScalarShearCover



/-! Physical values representing positive finite readings of a selected event. -/

namespace Submission.Lib.K4CoreTools.FiniteReadingSelection

open MeasureTheory

noncomputable section

variable {L T V : Type*} [MeasurableSpace L] [MeasurableSpace T] [Nonempty V]
variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Every property of original successful physical values has representatives
for the positive selected reading atoms. The representatives are functions of
parameter and reading only; their measurability is not needed or asserted. -/
lemma exists_selected_reading_realization (ν : Measure L) [IsProbabilityMeasure ν]
    (π : Measure T) {A : Set (L × T)} (hA : MeasurableSet A)
    (R : L × T → Ω) (hR : Measurable R) {m : ℝ} (hm : 0 < m)
    (P : T → Ω → V → Prop) (original : L × T → V)
    (hP : ∀ l t, (l, t) ∈ A → P t (R (l, t)) (original (l, t))) :
    ∃ v : T → Ω → V,
      ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (success ν A) m,
        ∀ ω, 0 < selectedRow ν A R hR t ω → P t ω (v t ω) := by
  classical
  have h := selected_reading_property ν π hA R hR hm
    (fun t ω => ∃ v, P t ω v) (fun l t hl => ⟨original (l, t), hP l t hl⟩)
  let v (t : T) (ω : Ω) : V := if h : ∃ z, P t ω z then Classical.choose h else Classical.arbitrary V
  refine ⟨v, ?_⟩
  filter_upwards [h] with t ht
  intro ω hω
  have hex := ht ω hω
  dsimp only [v]
  rw [dite_eq_left hex]
  exact Classical.choose_spec hex

end

end Submission.Lib.K4CoreTools.FiniteReadingSelection



/-! Conditional entropy from absolute joint caps relative to an original bin
prior. Small individual prior-bin masses cause no additional entropy loss. -/

namespace Submission.Lib.K4CoreTools.ConditionalCapEntropy

open Finset
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy
open Submission.Lib.K4CoreTools.EntropyDistortion

noncomputable section

variable {α γ : Type} [Fintype α] [Fintype γ]

/-- A joint probability ceiling relative to an arbitrary original marginal
prior gives a conditional entropy lower bound. The posterior marginal may
be completely different from that original prior. -/
theorem conditional_entropy_lower_of_prior_cap (q : ProbDist (γ × α)) (prior : ProbDist γ)
    {c : ℝ} (hc : 0 < c) (hcap : ∀ z, q z ≤ c * prior z.1) :
    -Real.log c ≤ condEntropy q := by
  have hdom : ∀ b, marginalFst q b ≤ ((Fintype.card α : ℝ) * c) * prior b := by
    intro b
    change (∑ a, q (b, a)) ≤ _
    calc
      _ ≤ ∑ _a : α, c * prior b := sum_le_sum fun a _ => hcap (b, a)
      _ = _ := by simp; ring
  have hMarg := relativeEntropy_nonneg (marginalFst q) prior
    (support_of_domination (marginalFst q) prior hdom)
  rw [relativeEntropy_eq_cross_sub_entropy _ _
    (support_of_domination (marginalFst q) prior hdom)] at hMarg
  have hpoint (z : γ × α) :
      q z * Real.log (q z) ≤ q z * Real.log c + q z * Real.log (prior z.1) := by
    by_cases hz : q z = 0
    · simp [hz]
    · have hq : 0 < q z := lt_of_le_of_ne (prob_nonneg q z) (Ne.symm hz)
      have hp : 0 < prior z.1 := by
        by_contra h
        have hp0 : prior z.1 = 0 := le_antisymm (le_of_not_gt h) (prob_nonneg prior z.1)
        have hle := hcap z
        rw [hp0, mul_zero] at hle
        exact hq.not_ge hle
      have hlog := Real.log_le_log hq (hcap z)
      rw [Real.log_mul hc.ne' hp.ne'] at hlog
      nlinarith [mul_le_mul_of_nonneg_left hlog hq.le]
  have hmarginal : (∑ z : γ × α, q z * Real.log (prior z.1)) =
      ∑ b, marginalFst q b * Real.log (prior b) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro b _
    change (∑ a, q (b, a) * Real.log (prior b)) = (∑ a, q (b, a)) * Real.log (prior b)
    exact (sum_mul _ _ _).symm
  have hsum := sum_le_sum (fun z (_ : z ∈ (univ : Finset (γ × α))) => hpoint z)
  rw [sum_add_distrib, ← sum_mul, prob_sum_eq_one q, one_mul, hmarginal] at hsum
  have hchain := chain_rule q
  unfold crossEntropy entropyNat at hMarg
  unfold entropyNat at hchain
  linarith

end

end Submission.Lib.K4CoreTools.ConditionalCapEntropy



/-! Original coefficient-bin caps give conditional entropy on a dense tested
event, with only the logarithm of its total mass as normalization loss. -/

namespace Submission.Lib.K4CoreTools.ConditionalCapEntropy

open MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {L T : Type*} [MeasurableSpace L] [MeasurableSpace T]
variable {α γ : Type} [Fintype α] [Fintype γ]
  [MeasurableSpace α] [MeasurableSingletonClass α] [DecidableEq α]
  [MeasurableSpace γ] [MeasurableSingletonClass γ] [DecidableEq γ]
  [Nonempty α] [Nonempty γ]

/-- The cap is relative to an original bin prior, while conditional entropy
uses the posterior bin law. No individual bin mass or success floor is needed. -/
theorem conditional_entropy_after_event_lower
    (ν : Measure L) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (L × T)} (hA : MeasurableSet A) (R : L × T → γ × α) (hR : Measurable R)
    (prior : T → ProbDist γ) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hmass : (ν.prod π).real A = m)
    (hcap : ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m,
      ∀ z, FiniteReadingSelection.jointMass ν A R t z ≤ c * prior t z.1) :
    -Real.log c - Real.log (m⁻¹) ≤
      ∫ t, condEntropy (FiniteReadingSelection.selectedRow ν A R hR t)
        ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m := by
  let s := FiniteReadingSelection.success ν A
  let Q := DenseSelectionEntropy.selectedLaw π s m
  let q : T → ProbDist (γ × α) := FiniteReadingSelection.selectedRow ν A R hR
  have hs : Measurable s := FiniteReadingSelection.measurable_success ν hA
  have hs01 : ∀ᵐ t ∂π, 0 ≤ s t ∧ s t ≤ 1 :=
    Filter.Eventually.of_forall (FiniteReadingSelection.success_mem_Icc ν A)
  have hmass' : (∫ t, s t ∂π) = m := (FiniteReadingSelection.integral_success ν π hA).trans hmass
  have := DenseSelectionEntropy.selectedLaw_probability π s hs hs01 hm hmass'
  have hlog := DenseSelectionEntropy.selectedLaw_log_reciprocal π s hs hs01 hm hmass'
  have hq (z : γ × α) : Measurable (fun t => q t z) :=
    FiniteReadingSelection.measurable_selectedRow ν hA hR z
  have hcond (t : T) : conditionalEntropy (q t) Prod.snd Prod.fst = condEntropy (q t) := by
    rw [conditionalEntropy_eq_library]
    change condEntropy (push (q t) id) = _
    rw [push_id]
  have hHi : Integrable (fun t => condEntropy (q t)) Q :=
    (EntropyInformation.conditional_entropy_integrable Q q hq Prod.snd Prod.fst).congr
      (Filter.Eventually.of_forall hcond)
  have hpoint : ∀ᵐ t ∂Q, -Real.log c - Real.log ((s t)⁻¹) ≤ condEntropy (q t) := by
    filter_upwards [hcap, FiniteReadingSelection.success_positive_ae_selected_time ν π hA hm]
      with t ht hst
    have hqcap : ∀ z, q t z ≤ (c / s t) * prior t z.1 := by
      intro z
      change FiniteReadingSelection.selectedRow ν A R hR t z ≤ _
      simp only [FiniteReadingSelection.selectedRow, dite_eq_left hst]
      calc
        _ ≤ (c * prior t z.1) / s t := div_le_div_of_nonneg_right (ht z) hst.le
        _ = _ := by ring
    have h := conditional_entropy_lower_of_prior_cap (q t) (prior t) (div_pos hc hst) hqcap
    rw [Real.log_div hc.ne' hst.ne'] at h
    have heq : -Real.log c - Real.log ((s t)⁻¹) = -(Real.log c - Real.log (s t)) := by
      rw [Real.log_inv]
      ring
    rw [heq]
    exact h
  have hloi : Integrable (fun t => -Real.log c - Real.log ((s t)⁻¹)) Q :=
    (integrable_const (-Real.log c)).sub hlog.1
  have hmean := integral_mono_ae hloi hHi hpoint
  have heq := integral_sub (integrable_const (-Real.log c) : Integrable (fun _ : T => -Real.log c) Q) hlog.1
  have hconst : (∫ _ : T, -Real.log c ∂Q) = -Real.log c := by simp
  rw [hconst] at heq
  change (∫ t, -Real.log c - Real.log ((s t)⁻¹) ∂Q) = -Real.log c - ∫ t, Real.log ((s t)⁻¹) ∂Q at heq
  rw [heq] at hmean
  linarith [hlog.2]

/-- The same estimate for named readings of a larger finite original record. -/
theorem conditional_reading_entropy_after_event_lower
    {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (ν : Measure L) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (L × T)} (hA : MeasurableSet A) (R : L × T → Ω) (hR : Measurable R)
    (X : Ω → α) (B : Ω → γ) (prior : T → ProbDist γ) {c m : ℝ}
    (hc : 0 < c) (hm : 0 < m) (hmass : (ν.prod π).real A = m)
    (hcap : ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m,
      ∀ z, FiniteReadingSelection.jointMass ν A ((fun ω => (B ω, X ω)) ∘ R) t z ≤ c * prior t z.1) :
    -Real.log c - Real.log (m⁻¹) ≤
      ∫ t, conditionalEntropy (FiniteReadingSelection.selectedRow ν A R hR t) X B
        ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m := by
  have h := conditional_entropy_after_event_lower ν π hA ((fun ω => (B ω, X ω)) ∘ R)
    ((measurable_of_countable (fun ω => (B ω, X ω))).comp hR) prior hc hm hmass hcap
  have heq : (∫ t, conditionalEntropy (FiniteReadingSelection.selectedRow ν A R hR t) X B
      ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m) =
      ∫ t, condEntropy (FiniteReadingSelection.selectedRow ν A ((fun ω => (B ω, X ω)) ∘ R)
        ((measurable_of_countable (fun ω => (B ω, X ω))).comp hR) t)
        ∂DenseSelectionEntropy.selectedLaw π (FiniteReadingSelection.success ν A) m := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t =>
      FiniteReadingSelection.conditionalEntropy_selectedRow ν A R hR X B t
  rw [heq]
  exact h

end

end Submission.Lib.K4CoreTools.ConditionalCapEntropy



/-! Scalar refinement entropy and coefficient-bin information from the
original conditional bin cap, on an arbitrary dense tested event. -/

namespace Submission.Lib.K4CoreTools.ScalarBinEntropy

open MeasureTheory
open LeanPool.Shannon1948Formalization
open Submission.Lib.K4CoreTools.FiniteEntropy

noncomputable section

variable {L T : Type*} [MeasurableSpace L] [MeasurableSpace T]
variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [Nonempty α] [Nonempty β] [Nonempty γ]

private lemma timeLaw_probability (ν : Measure L) [IsProbabilityMeasure ν]
    (π : Measure T) [IsProbabilityMeasure π] {A : Set (L × T)} (hA : MeasurableSet A)
    {m : ℝ} (hm : 0 < m) (hmass : (ν.prod π).real A = m) :
    IsProbabilityMeasure (ScalarEntropy.timeLaw ν π A m) :=
  DenseSelectionEntropy.selectedLaw_probability π _
    (FiniteReadingSelection.measurable_success ν hA)
    (Filter.Eventually.of_forall (FiniteReadingSelection.success_mem_Icc ν A)) hm
    ((FiniteReadingSelection.integral_success ν π hA).trans hmass)

/-- Subtracting the tangential fiber count from the conditional joint entropy
retains the scalar entropy, with only the total tested-event mass loss. -/
theorem scalar_entropy_given_bin_lower
    (ν : Measure L) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (L × T)} (hA : MeasurableSet A) (R : L × T → Ω) (hR : Measurable R)
    (F : Ω → α) (Y : Ω → β) (B : Ω → γ) (prior : T → ProbDist γ)
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (hmass : (ν.prod π).real A = m)
    (hcap : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ z,
      FiniteReadingSelection.jointMass ν A ((fun ω => (B ω, (F ω, Y ω))) ∘ R) t z ≤ c * prior t z.1)
    {M : ℕ} (hM : 0 < M)
    (hcard : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ b,
      (EntropyFiberCodes.fiberReadings (FiniteReadingSelection.selectedRow ν A R hR t)
        Y (fun ω => (B ω, F ω)) b).card ≤ M) :
    -Real.log c - Real.log (m⁻¹) - Real.log (M : ℝ) ≤
      ∫ t, conditionalEntropy (FiniteReadingSelection.selectedRow ν A R hR t) F B
        ∂ScalarEntropy.timeLaw ν π A m := by
  let Q := ScalarEntropy.timeLaw ν π A m
  let p : T → ProbDist Ω := FiniteReadingSelection.selectedRow ν A R hR
  have := timeLaw_probability ν π hA hm hmass
  have hp (ω : Ω) : Measurable (fun t => p t ω) :=
    FiniteReadingSelection.measurable_selectedRow ν hA hR ω
  have hjoint := ConditionalCapEntropy.conditional_reading_entropy_after_event_lower ν π hA R hR
    (fun ω => (F ω, Y ω)) B prior hc hm hmass hcap
  have hy := EntropyFiberCodes.mean_conditional_entropy_upper_from_fiber_card Q p hp Y
    (fun ω => (B ω, F ω)) hM hcard
  have hFi := EntropyInformation.conditional_entropy_integrable Q p hp F B
  have hYi := EntropyInformation.conditional_entropy_integrable Q p hp Y (fun ω => (B ω, F ω))
  have hchain : (∫ t, conditionalEntropy (p t) (fun ω => (F ω, Y ω)) B ∂Q) =
      (∫ t, conditionalEntropy (p t) F B ∂Q) +
        ∫ t, conditionalEntropy (p t) Y (fun ω => (B ω, F ω)) ∂Q := by
    calc
      _ = ∫ t, conditionalEntropy (p t) F B +
          conditionalEntropy (p t) Y (fun ω => (B ω, F ω)) ∂Q :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => conditional_chain_rule (p t) F Y B)
      _ = _ := integral_add hFi hYi
  linarith

/-- The power-cap version used for a fine scalar reading inside a coefficient bin. -/
theorem scalar_entropy_given_bin_from_power_cap
    (ν : Measure L) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (L × T)} (hA : MeasurableSet A) (R : L × T → Ω) (hR : Measurable R)
    (F : Ω → α) (Y : Ω → β) (B : Ω → γ) (prior : T → ProbDist γ)
    {K q r m : ℝ} (hK : 1 ≤ K) (hq : 0 < q) (hr : 0 < r)
    (hm : 0 < m) (hmass : (ν.prod π).real A = m) (j d : ℝ)
    (hcap : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ z,
      FiniteReadingSelection.jointMass ν A ((fun ω => (B ω, (F ω, Y ω))) ∘ R) t z ≤
        (K * (q / r) ^ (j + d)) * prior t z.1)
    {M : ℕ} (hM : 0 < M) (hMcap : (M : ℝ) ≤ K * (r / q) ^ j)
    (hcard : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ b,
      (EntropyFiberCodes.fiberReadings (FiniteReadingSelection.selectedRow ν A R hR t)
        Y (fun ω => (B ω, F ω)) b).card ≤ M) :
    d * Real.log (r / q) - 2 * Real.log K - Real.log (m⁻¹) ≤
      ∫ t, conditionalEntropy (FiniteReadingSelection.selectedRow ν A R hR t) F B
        ∂ScalarEntropy.timeLaw ν π A m := by
  have hKpos := zero_lt_one.trans_le hK
  have hc : 0 < K * (q / r) ^ (j + d) := mul_pos hKpos (Real.rpow_pos_of_pos (div_pos hq hr) _)
  have h := scalar_entropy_given_bin_lower ν π hA R hR F Y B prior hc hm hmass hcap hM hcard
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMlog := Real.log_le_log hMpos hMcap
  rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos (div_pos hr hq) _).ne',
    Real.log_rpow (div_pos hr hq)] at hMlog
  have hclog : Real.log (K * (q / r) ^ (j + d)) =
      Real.log K - (j + d) * Real.log (r / q) := by
    rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos (div_pos hq hr) _).ne',
      Real.log_rpow (div_pos hq hr), show q / r = (r / q)⁻¹ by simp [inv_div], Real.log_inv]
    ring
  rw [hclog] at h
  nlinarith

/-- The original coefficient-bin cap, scalar refinement count and coarse
coefficient-bin count force negligible bin/scalar conditional information. -/
theorem coefficient_information_from_power_caps
    {δ : Type} [Fintype δ] [DecidableEq δ] [Nonempty δ]
    (ν : Measure L) [IsProbabilityMeasure ν] (π : Measure T) [IsProbabilityMeasure π]
    {A : Set (L × T)} (hA : MeasurableSet A) (R : L × T → Ω) (hR : Measurable R)
    (F : Ω → α) (Y : Ω → β) (B : Ω → γ) (C : Ω → δ) (prior : T → ProbDist γ)
    {K q r m : ℝ} (hK : 1 ≤ K) (hq : 0 < q) (hr : 0 < r)
    (hm : 0 < m) (hmass : (ν.prod π).real A = m) (j d : ℝ)
    (hcap : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ z,
      FiniteReadingSelection.jointMass ν A ((fun ω => (B ω, (F ω, Y ω))) ∘ R) t z ≤
        (K * (q / r) ^ (j + d)) * prior t z.1)
    {MY MB MF : ℕ} (hMY : 0 < MY) (hMB : 0 < MB) (hMF : 0 < MF)
    (hMYcap : (MY : ℝ) ≤ K * (r / q) ^ j)
    (hMBcap : (MB : ℝ) ≤ K) (hMFcap : (MF : ℝ) ≤ K * (r / q) ^ d)
    (hYcard : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ b,
      (EntropyFiberCodes.fiberReadings (FiniteReadingSelection.selectedRow ν A R hR t)
        Y (fun ω => (B ω, F ω)) b).card ≤ MY)
    (hBcard : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ b,
      (EntropyFiberCodes.fiberReadings (FiniteReadingSelection.selectedRow ν A R hR t) C B b).card ≤ MB)
    (hFcard : ∀ᵐ t ∂ScalarEntropy.timeLaw ν π A m, ∀ c,
      (EntropyFiberCodes.fiberReadings (FiniteReadingSelection.selectedRow ν A R hR t) F C c).card ≤ MF) :
    0 ≤ (∫ t, conditionalMutualInformation (FiniteReadingSelection.selectedRow ν A R hR t) B F C
      ∂ScalarEntropy.timeLaw ν π A m) ∧
    (∫ t, conditionalMutualInformation (FiniteReadingSelection.selectedRow ν A R hR t) B F C
      ∂ScalarEntropy.timeLaw ν π A m) ≤ 4 * Real.log K + Real.log (m⁻¹) := by
  let Q := ScalarEntropy.timeLaw ν π A m
  let p : T → ProbDist Ω := FiniteReadingSelection.selectedRow ν A R hR
  have := timeLaw_probability ν π hA hm hmass
  have hp (ω : Ω) : Measurable (fun t => p t ω) :=
    FiniteReadingSelection.measurable_selectedRow ν hA hR ω
  have hKpos := zero_lt_one.trans_le hK
  have hFineBin := scalar_entropy_given_bin_from_power_cap ν π hA R hR F Y B prior
    hK hq hr hm hmass j d hcap hMY hMYcap hYcard
  have hCB := EntropyFiberCodes.mean_conditional_entropy_upper_from_fiber_card Q p hp C B hMB hBcard
  have hFC := EntropyFiberCodes.mean_conditional_entropy_upper_from_fiber_card Q p hp F C hMF hFcard
  have hMBpos : (0 : ℝ) < MB := by exact_mod_cast hMB
  have hMFpos : (0 : ℝ) < MF := by exact_mod_cast hMF
  have hMBlog := Real.log_le_log hMBpos hMBcap
  have hMFlog := Real.log_le_log hMFpos hMFcap
  rw [Real.log_mul hKpos.ne' (Real.rpow_pos_of_pos (div_pos hr hq) _).ne',
    Real.log_rpow (div_pos hr hq)] at hMFlog
  have hFineCoarse : (∫ t, conditionalEntropy (p t) F C ∂Q) ≤
      d * Real.log (r / q) + Real.log K := by linarith
  have hCoarseBin : (∫ t, conditionalEntropy (p t) C B ∂Q) ≤ Real.log K := hCB.trans hMBlog
  have hi := ScalarEntropyProtocol.coefficient_information_bound Q p hp B F C
    (d * Real.log (r / q)) (2 * Real.log K + Real.log (m⁻¹)) (Real.log K)
    (by linarith) hCoarseBin hFineCoarse
  exact ⟨hi.1, by linarith [hi.2]⟩

end

end Submission.Lib.K4CoreTools.ScalarBinEntropy



/-! Exact scalar-normal jet algebra for quadratic/affine trajectories.
The rows may depend on the full presampled time subtree. -/

namespace Submission.Lib.K4CoreTools.ScalarJets

open Polynomial

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The tangential trajectory, which is affine in time. -/
def tangent (y₀ v : E) (t : ℝ) : E := y₀ + t • v

/-- The scalar-normal observation. -/
def scalar (x : Polynomial ℝ) (F : ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E) (t : ℝ) : ℝ :=
  x.eval t - F t (tangent y₀ v t)

/-- All scalar jets, including `J₀ = S` when the zeroth row is `F`. -/
def jet (x : Polynomial ℝ) (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E)
    (i : ℕ) (t : ℝ) : ℝ :=
  (Polynomial.derivative^[i] x).eval t - F i t (tangent y₀ v t) -
    (i : ℝ) * F (i - 1) t v

/-- Every positive-order derivative of a quadratic has exact affine evolution. -/
lemma derivative_increment (x : Polynomial ℝ) (hx : x.natDegree ≤ 2)
    {i : ℕ} (hi : 1 ≤ i) (t w : ℝ) :
    (Polynomial.derivative^[i] x).eval w - (Polynomial.derivative^[i] x).eval t =
      (w - t) * (Polynomial.derivative^[i + 1] x).eval t := by
  by_cases hi1 : i = 1
  · subst i
    have hdeg : x.derivative.natDegree ≤ 2 := by
      have h := Polynomial.natDegree_derivative_le x
      omega
    have hzero : x.derivative.derivative.derivative = 0 := by
      have h := Polynomial.iterate_derivative_eq_zero (p := x) (x := 3) (by omega)
      simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using h
    have h := Submission.Lib.K4HiddenQuadratic.eval_add_of_natDegree_le_two
      x.derivative hdeg t (w - t)
    rw [hzero] at h
    simp only [Polynomial.eval_zero, mul_zero, add_zero] at h
    simp only [Function.iterate_one, Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [show t + (w - t) = w by ring] at h
    linarith
  · have hi2 : 2 ≤ i := by omega
    have hdeg : (Polynomial.derivative^[i] x).natDegree = 0 := by
      have h := Polynomial.natDegree_iterate_derivative x i
      omega
    have heq := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hzero : Polynomial.derivative^[i + 1] x = 0 :=
      Polynomial.iterate_derivative_eq_zero (by omega)
    rw [heq, hzero]
    simp

/-- The jet difference identity is exact. Quadraticity is used only through
`derivative_increment`; the remaining terms are affine product differences. -/
theorem jet_difference (x : Polynomial ℝ) (hx : x.natDegree ≤ 2)
    (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E) {i : ℕ} (hi : 1 ≤ i)
    {t w : ℝ} (htw : w ≠ t) :
    (jet x F y₀ v i w - jet x F y₀ v i t) / (w - t) =
      (Polynomial.derivative^[i + 1] x).eval t -
        ((F i w - F i t) (tangent y₀ v t)) / (w - t) -
        (F i w v + (i : ℝ) * ((F (i - 1) w - F (i - 1) t) v) / (w - t)) := by
  have hgap : w - t ≠ 0 := sub_ne_zero.mpr htw
  have hxinc := derivative_increment x hx hi t w
  simp only [jet, tangent, map_add, map_smul, LinearMap.sub_apply, smul_eq_mul] at *
  field_simp [hgap]
  linear_combination hxinc

/-- Difference quotient of a row, kept as a linear functional. -/
def rowDifference (F : ℝ → E →ₗ[ℝ] ℝ) (t w : ℝ) : E →ₗ[ℝ] ℝ :=
  (w - t)⁻¹ • (F w - F t)

/-- The candidate next jet at a pair of times. -/
def nextJet (x : Polynomial ℝ) (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E)
    (i : ℕ) (t w : ℝ) : ℝ :=
  (Polynomial.derivative^[i + 1] x).eval t -
    rowDifference (F i) t w (tangent y₀ v t) - ((i : ℝ) + 1) * F i t v

/-- The error in the next-jet reading consists of a row increment and the
previous row-compatibility error, both acting only on tangential velocity. -/
theorem next_jet_error (x : Polynomial ℝ) (hx : x.natDegree ≤ 2)
    (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E) {i : ℕ} (hi : 1 ≤ i)
    {t w : ℝ} (htw : w ≠ t) :
    nextJet x F y₀ v i t w - (jet x F y₀ v i w - jet x F y₀ v i t) / (w - t) =
      (F i w - F i t) v + (i : ℝ) * (rowDifference (F (i - 1)) t w - F i t) v := by
  rw [jet_difference x hx F y₀ v hi htw]
  simp only [nextJet, rowDifference, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Comparing a candidate jet to the known next jet reads exactly the
new row-compatibility discrepancy on tangential position. -/
theorem next_jet_sub_known (x : Polynomial ℝ) (F : ℕ → ℝ → E →ₗ[ℝ] ℝ)
    (y₀ v : E) (i : ℕ) (t w : ℝ) :
    nextJet x F y₀ v i t w - jet x F y₀ v (i + 1) t =
      (F (i + 1) t - rowDifference (F i) t w) (tangent y₀ v t) := by
  simp only [nextJet, jet, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, LinearMap.sub_apply]
  ring

/-- Exact first-order scalar expansion, recording both explicit error terms. -/
theorem first_scalar_expansion (x : Polynomial ℝ) (hx : x.natDegree ≤ 2)
    (F A : ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E) (t w : ℝ) :
    scalar x F y₀ v w - scalar x F y₀ v t -
      (w - t) * (x.derivative.eval t - F t v - A t (tangent y₀ v t)) =
      (w - t) ^ 2 / 2 * x.derivative.derivative.eval t -
        (F w - F t - (w - t) • A t) (tangent y₀ v t) -
        (w - t) * (F w - F t) v := by
  have h := Submission.Lib.K4HiddenQuadratic.eval_add_of_natDegree_le_two x hx t (w - t)
  rw [show t + (w - t) = w by ring] at h
  simp only [scalar, tangent, map_add, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at *
  linear_combination h

end

end Submission.Lib.K4CoreTools.ScalarJets



/-! Exact final polynomial test for scalar-normal jets. -/

namespace Submission.Lib.K4CoreTools.ScalarJets

open Finset Polynomial

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The row polynomial formed from the rows stored at the root time. -/
def rowPolynomial (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (M : ℕ) (u t : ℝ) : E →ₗ[ℝ] ℝ :=
  ∑ i ∈ range (M + 1), ((t - u) ^ i / (i.factorial : ℝ)) • F i u

lemma rowPolynomial_apply (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (M : ℕ) (u t : ℝ) (y : E) :
    rowPolynomial F M u t y = ∑ i ∈ range (M + 1), F i u y * (t - u) ^ i / (i.factorial : ℝ) := by
  simp [rowPolynomial]
  apply sum_congr rfl
  intro i hi
  ring

/-- Exact quadratic evolution, padded to any larger finite Taylor order. -/
lemma quadratic_taylor_sum (x : Polynomial ℝ) (hx : x.natDegree ≤ 2)
    {M : ℕ} (hM : 2 ≤ M) (u t : ℝ) :
    x.eval t = ∑ i ∈ range (M + 1),
      (Polynomial.derivative^[i] x).eval u * (t - u) ^ i / (i.factorial : ℝ) := by
  have htrunc : (∑ i ∈ range 3,
      (Polynomial.derivative^[i] x).eval u * (t - u) ^ i / (i.factorial : ℝ)) =
      ∑ i ∈ range (M + 1),
        (Polynomial.derivative^[i] x).eval u * (t - u) ^ i / (i.factorial : ℝ) := by
    apply sum_subset (range_mono (by omega))
    intro i hi hnot
    have hi3 : 3 ≤ i := by simpa using hnot
    rw [Polynomial.iterate_derivative_eq_zero (show x.natDegree < i by omega)]
    simp
  rw [← htrunc]
  have h := Submission.Lib.K4HiddenQuadratic.eval_add_of_natDegree_le_two x hx u (t - u)
  rw [show u + (t - u) = t by ring] at h
  norm_num [sum_range_succ, Function.iterate_succ_apply']
  linear_combination h

private lemma shifted_taylor_sum (f : ℕ → ℝ) (h : ℝ) (M : ℕ) :
    (∑ i ∈ range (M + 1), (i : ℝ) * f (i - 1) * h ^ i / (i.factorial : ℝ)) =
      h * ∑ i ∈ range M, f i * h ^ i / (i.factorial : ℝ) := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
  calc
    _ = ∑ i ∈ range M, h * (f i * h ^ i / (i.factorial : ℝ)) := by
      apply sum_congr rfl
      intro i hi
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      have hfact : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
      have hi0 : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfact, hi0]
    _ = _ := (mul_sum _ _ _).symm

/-- The final jet expansion has exactly one extra product term, of degree
`M+1`. There is no unspecified scalar Taylor remainder. -/
theorem final_jet_expansion (x : Polynomial ℝ) (hx : x.natDegree ≤ 2)
    (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E) {M : ℕ} (hM : 2 ≤ M) (u t : ℝ) :
    scalar x (F 0) y₀ v t =
      (∑ i ∈ range (M + 1), jet x F y₀ v i u * (t - u) ^ i / (i.factorial : ℝ)) -
        (F 0 t - rowPolynomial F M u t) (tangent y₀ v t) -
        F M u v * (t - u) ^ (M + 1) / (M.factorial : ℝ) := by
  have hsum : (∑ i ∈ range (M + 1), jet x F y₀ v i u * (t - u) ^ i / (i.factorial : ℝ)) =
      x.eval t - rowPolynomial F M u t (tangent y₀ v u) -
        (t - u) * ∑ i ∈ range M, F i u v * (t - u) ^ i / (i.factorial : ℝ) := by
    calc
      _ = (∑ i ∈ range (M + 1), (Polynomial.derivative^[i] x).eval u * (t - u) ^ i / (i.factorial : ℝ)) -
          (∑ i ∈ range (M + 1), F i u (tangent y₀ v u) * (t - u) ^ i / (i.factorial : ℝ)) -
          ∑ i ∈ range (M + 1), (i : ℝ) * F (i - 1) u v * (t - u) ^ i / (i.factorial : ℝ) := by
        simp only [jet, sub_mul, sub_div, sum_sub_distrib]
      _ = _ := by
        rw [← quadratic_taylor_sum x hx hM u t, ← rowPolynomial_apply F M u t (tangent y₀ v u),
          shifted_taylor_sum (fun i => F i u v)]
  have hvelocity : rowPolynomial F M u t v =
      (∑ i ∈ range M, F i u v * (t - u) ^ i / (i.factorial : ℝ)) +
        F M u v * (t - u) ^ M / (M.factorial : ℝ) := by
    rw [rowPolynomial_apply, sum_range_succ]
  have htangent : tangent y₀ v t = tangent y₀ v u + (t - u) • v := by
    simp only [tangent, sub_smul]
    abel
  have hposition : rowPolynomial F M u t (tangent y₀ v t) =
      rowPolynomial F M u t (tangent y₀ v u) + (t - u) * rowPolynomial F M u t v := by
    rw [htangent, map_add, map_smul, smul_eq_mul]
  rw [hsum]
  simp only [scalar, LinearMap.sub_apply]
  rw [hposition, hvelocity, pow_succ]
  ring

end

end Submission.Lib.K4CoreTools.ScalarJets



/-! The time-row fit is represented by genuine real polynomials of bounded degree. -/

namespace Submission.Lib.K4CoreTools.ScalarJets

open Finset Polynomial

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The scalar polynomial obtained by applying the fitted row to one vector. -/
def polynomialAt (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (M : ℕ) (u : ℝ) (y : E) : Polynomial ℝ :=
  ∑ i ∈ range (M + 1), C (F i u y / (i.factorial : ℝ)) * (X - C u) ^ i

lemma polynomialAt_eval (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (M : ℕ) (u t : ℝ) (y : E) :
    (polynomialAt F M u y).eval t = rowPolynomial F M u t y := by
  simp only [polynomialAt, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_X]
  rw [rowPolynomial_apply]
  apply sum_congr rfl
  intro i hi
  ring

lemma polynomialAt_natDegree_le (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (M : ℕ) (u : ℝ) (y : E) :
    (polynomialAt F M u y).natDegree ≤ M := by
  unfold polynomialAt
  apply natDegree_sum_le_of_forall_le
  intro i hi
  calc
    _ ≤ ((X - C u : Polynomial ℝ) ^ i).natDegree := natDegree_C_mul_le _ _
    _ ≤ i * (X - C u : Polynomial ℝ).natDegree := natDegree_pow_le
    _ = i := by rw [natDegree_X_sub_C, mul_one]
    _ ≤ M := by have h := mem_range.mp hi; omega


/-- A bound on the single highest-order product coefficient gives the
`h^(M+1)` remainder needed in the separate-time polynomial test. -/
theorem final_jet_error_bound (x : Polynomial ℝ) (hx : x.natDegree ≤ 2)
    (F : ℕ → ℝ → E →ₗ[ℝ] ℝ) (y₀ v : E) {M : ℕ} (hM : 2 ≤ M) (u t : ℝ)
    {h K : ℝ} (hh : 0 ≤ h) (hK : 0 ≤ K) (hgap : |t - u| ≤ h)
    (hcoeff : |F M u v| ≤ K) :
    |scalar x (F 0) y₀ v t -
      ((∑ i ∈ range (M + 1), jet x F y₀ v i u * (t - u) ^ i / (i.factorial : ℝ)) -
        (F 0 t - rowPolynomial F M u t) (tangent y₀ v t))| ≤ K * h ^ (M + 1) := by
  have heq : scalar x (F 0) y₀ v t -
      ((∑ i ∈ range (M + 1), jet x F y₀ v i u * (t - u) ^ i / (i.factorial : ℝ)) -
        (F 0 t - rowPolynomial F M u t) (tangent y₀ v t)) =
      -F M u v * (t - u) ^ (M + 1) / (M.factorial : ℝ) := by
    rw [final_jet_expansion x hx F y₀ v hM u t]
    ring
  have hf : (0 : ℝ) < (M.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos M
  rw [heq, abs_div, abs_mul, abs_neg, abs_pow, abs_of_nonneg hf.le]
  have hf1 : (1 : ℝ) ≤ (M.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos M)
  calc
    _ ≤ K * h ^ (M + 1) / (M.factorial : ℝ) := by gcongr
    _ ≤ _ := div_le_self (mul_nonneg hK (pow_nonneg hh _)) hf1

end

end Submission.Lib.K4CoreTools.ScalarJets



/-! Original one-time caps on arbitrary presampled tuples. The tested time
marginal needs absolute continuity, with no density ceiling. -/

namespace Submission.Lib.K4CoreTools.PresampledReadingCaps

open MeasureTheory
open Submission.Lib.K4CoreTools.FiniteReadingSelection

variable {L S T : Type*} [MeasurableSpace L] [MeasurableSpace S] [MeasurableSpace T]
variable {Ω : Type}

/-- An original time-null exceptional set remains null after presampling and
any success-weighted restriction of the tuple law. -/
lemma selected_time_ae_pullback (π : Measure T) (ρ : Measure S) (τ : T → S)
    (hτ : AEMeasurable τ π) (hmarginal : π.map τ ≪ ρ)
    (s : T → ℝ) (m : ℝ) {P : S → Prop} (hP : ∀ᵐ u ∂ρ, P u) :
    ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π s m, P (τ t) := by
  have h := ae_of_ae_map hτ (hmarginal.ae_le hP)
  have hac : DenseSelectionEntropy.selectedLaw π s m ≪ π :=
    withDensity_absolutelyContinuous _ _
  exact hac.ae_le h

/-- An arbitrary later tested event may only reduce the original joint mass
at the named test time. The trajectory law is the unchanged original prior. -/
lemma jointMass_le_original_test (ν : Measure L) [IsFiniteMeasure ν]
    (A : Set (L × T)) (B : Set (L × S)) (τ : T → S) (R : L × S → Ω)
    (hlabels : ∀ l t, (l, t) ∈ A → (l, τ t) ∈ B) (t : T) (a : Ω) :
    jointMass ν A (fun p => R (p.1, τ p.2)) t a ≤ jointMass ν B R (τ t) a := by
  refine measureReal_mono ?_ (measure_ne_top ν _)
  intro l hl
  exact ⟨hlabels l t hl.1, hl.2⟩

/-- Every original one-time cap pulls back to the actual later-event joint
mass under a tuple law with absolutely continuous tested time marginal. -/
lemma jointMass_cap_presampled (ν : Measure L) [IsFiniteMeasure ν]
    (π : Measure T) (ρ : Measure S) (τ : T → S)
    (hτ : AEMeasurable τ π) (hmarginal : π.map τ ≪ ρ)
    (A : Set (L × T)) (B : Set (L × S)) (R : L × S → Ω)
    (hlabels : ∀ l t, (l, t) ∈ A → (l, τ t) ∈ B)
    (cap : S → Ω → ℝ) (hcap : ∀ᵐ u ∂ρ, ∀ a, jointMass ν B R u a ≤ cap u a) (m : ℝ) :
    ∀ᵐ t ∂DenseSelectionEntropy.selectedLaw π (success ν A) m,
      ∀ a, jointMass ν A (fun p => R (p.1, τ p.2)) t a ≤ cap (τ t) a := by
  filter_upwards [selected_time_ae_pullback π ρ τ hτ hmarginal (success ν A) m hcap] with t ht
  intro a
  exact (jointMass_le_original_test ν A B τ R hlabels t a).trans (ht a)

end Submission.Lib.K4CoreTools.PresampledReadingCaps



/-! A finite family of original world priors can be represented by one product
prior. The chosen world reads only its coordinate, so there is no world-mass
normalization loss. -/

namespace Submission.Lib.K4CoreTools.WorldPriorLift

open MeasureTheory
open Submission.Lib.K4CoreTools.FiniteReadingSelection

noncomputable section

variable {W L S T : Type*} [Fintype W] [MeasurableSpace L]
  [MeasurableSpace S] [MeasurableSpace T]
variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The event in the sampled world, read from that world's product coordinate. -/
def liftedEvent (world : T → W) (τ : T → S) (B : W → Set (L × S)) :
    Set ((W → L) × T) := {p | (p.1 (world p.2), τ p.2) ∈ B (world p.2)}

/-- A reading of the sampled world's original trajectory. -/
def liftedReading (world : T → W) (τ : T → S) (R : W → L × S → Ω) :
    (W → L) × T → Ω := fun p => R (world p.2) (p.1 (world p.2), τ p.2)

lemma measurable_liftedReading [MeasurableSpace W] [MeasurableSingletonClass W]
    (world : T → W) (hworld : Measurable world) (τ : T → S) (hτ : Measurable τ)
    (R : W → L × S → Ω) (hR : ∀ w, Measurable (R w)) :
    Measurable (liftedReading world τ R) := by
  have heval : Measurable (fun p : W × (W → L) => p.2 p.1) :=
    measurable_from_prod_countable_right fun w => measurable_pi_apply w
  have hstate : Measurable (fun p : (W → L) × T => p.1 (world p.2)) :=
    heval.comp ((hworld.comp measurable_snd).prodMk measurable_fst)
  have hr : Measurable (fun p : W × (L × S) => R p.1 p.2) :=
    measurable_from_prod_countable_right hR
  exact hr.comp ((hworld.comp measurable_snd).prodMk (hstate.prodMk (hτ.comp measurable_snd)))

lemma measurableSet_liftedEvent [MeasurableSpace W] [MeasurableSingletonClass W]
    (world : T → W) (hworld : Measurable world) (τ : T → S) (hτ : Measurable τ)
    (B : W → Set (L × S)) (hB : ∀ w, MeasurableSet (B w)) :
    MeasurableSet (liftedEvent world τ B) := by
  have heq : liftedEvent world τ B = ⋃ w : W,
      {p : (W → L) × T | world p.2 = w} ∩
        (fun p : (W → L) × T => (p.1 w, τ p.2)) ⁻¹' B w := by
    ext p
    simp [liftedEvent]
  rw [heq]
  apply MeasurableSet.iUnion
  intro w
  exact ((hworld.comp measurable_snd) (measurableSet_singleton w)).inter
    ((hB w).preimage (((measurable_pi_apply w).comp measurable_fst).prodMk (hτ.comp measurable_snd)))

/-- The exact instantaneous success mass is the original within-world mass. -/
lemma success_lift (ν : W → Measure L) [∀ w, IsProbabilityMeasure (ν w)]
    (world : T → W) (τ : T → S) (B : W → Set (L × S))
    (hB : ∀ w, MeasurableSet (B w)) (t : T) :
    success (Measure.pi ν) (liftedEvent world τ B) t =
      success (ν (world t)) (B (world t)) (τ t) := by
  let C : Set L := (fun l => (l, τ t)) ⁻¹' B (world t)
  have hC : MeasurableSet C := (hB _).preimage (measurable_id.prodMk measurable_const)
  change (Measure.pi ν).real ((Function.eval (world t)) ⁻¹' C) = (ν (world t)).real C
  exact (measurePreserving_eval ν (world t)).measureReal_preimage hC.nullMeasurableSet

/-- The exact original joint reading mass is preserved, with no factor
involving the probability of the sampled world. -/
lemma jointMass_lift (ν : W → Measure L) [∀ w, IsProbabilityMeasure (ν w)]
    (world : T → W) (τ : T → S) (B : W → Set (L × S))
    (hB : ∀ w, MeasurableSet (B w)) (R : W → L × S → Ω)
    (hR : ∀ w, Measurable (R w)) (t : T) (a : Ω) :
    jointMass (Measure.pi ν) (liftedEvent world τ B) (liftedReading world τ R) t a =
      jointMass (ν (world t)) (B (world t)) (R (world t)) (τ t) a := by
  let C : Set L := (fun l => (l, τ t)) ⁻¹' (B (world t) ∩ (R (world t)) ⁻¹' {a})
  have hC : MeasurableSet C :=
    ((hB _).inter ((hR _) (measurableSet_singleton a))).preimage
      (measurable_id.prodMk measurable_const)
  change (Measure.pi ν).real ((Function.eval (world t)) ⁻¹' C) = (ν (world t)).real C
  exact (measurePreserving_eval ν (world t)).measureReal_preimage hC.nullMeasurableSet

/-- Any later event implies the same upper caps from the unchanged original
world prior, even if that event depends on the full tuple. -/
lemma jointMass_later_event_le (ν : W → Measure L) [∀ w, IsProbabilityMeasure (ν w)]
    (world : T → W) (τ : T → S) (B : W → Set (L × S))
    (hB : ∀ w, MeasurableSet (B w)) (R : W → L × S → Ω)
    (hR : ∀ w, Measurable (R w)) (A : Set ((W → L) × T))
    (hA : A ⊆ liftedEvent world τ B) (t : T) (a : Ω) :
    jointMass (Measure.pi ν) A (liftedReading world τ R) t a ≤
      jointMass (ν (world t)) (B (world t)) (R (world t)) (τ t) a := by
  calc
    _ ≤ jointMass (Measure.pi ν) (liftedEvent world τ B) (liftedReading world τ R) t a :=
      measureReal_mono (Set.preimage_mono (Set.inter_subset_inter_left _ hA))
    _ = _ := jointMass_lift ν world τ B hB R hR t a

variable [Fintype Ω]

/-- The finite unconditioned reading law agrees with that of the original
sampled world. -/
lemma originalRow_lift (ν : W → Measure L) [∀ w, IsProbabilityMeasure (ν w)]
    (world : T → W) (τ : T → S) (R : W → L × S → Ω)
    (hR : ∀ w, Measurable (R w)) (t : T) :
    originalRow (Measure.pi ν) (liftedReading world τ R) t =
      originalRow (ν (world t)) (R (world t)) (τ t) := by
  have hRt : Measurable (fun l : L => R (world t) (l, τ t)) :=
    (hR _).comp (measurable_id.prodMk measurable_const)
  have hmap : (Measure.pi ν).map (fun l : W → L => R (world t) (l (world t), τ t)) =
      (ν (world t)).map (fun l => R (world t) (l, τ t)) := by
    calc
      _ = ((Measure.pi ν).map (Function.eval (world t))).map (fun l => R (world t) (l, τ t)) :=
        (Measure.map_map hRt (measurable_pi_apply (world t))).symm
      _ = _ := by rw [(measurePreserving_eval ν (world t)).map_eq]
  apply Subtype.ext
  funext a
  change ((Measure.pi ν).map (fun l : W → L => R (world t) (l (world t), τ t))).real {a} =
    ((ν (world t)).map (fun l => R (world t) (l, τ t))).real {a}
  exact congrArg (fun ρ : Measure Ω => ρ.real {a}) hmap

/-- Posterior reading laws, including the zero-success fallback, agree with
the original world's laws. This makes the fixed-prior entropy APIs applicable. -/
lemma selectedRow_lift [MeasurableSpace W] [MeasurableSingletonClass W]
    (ν : W → Measure L) [∀ w, IsProbabilityMeasure (ν w)]
    (world : T → W) (hworld : Measurable world) (τ : T → S) (hτ : Measurable τ)
    (B : W → Set (L × S)) (hB : ∀ w, MeasurableSet (B w))
    (R : W → L × S → Ω) (hR : ∀ w, Measurable (R w)) (t : T) :
    selectedRow (Measure.pi ν) (liftedEvent world τ B) (liftedReading world τ R)
      (measurable_liftedReading world hworld τ hτ R hR) t =
        selectedRow (ν (world t)) (B (world t)) (R (world t)) (hR _) (τ t) := by
  classical
  have hs := success_lift ν world τ B hB t
  by_cases h : 0 < success (ν (world t)) (B (world t)) (τ t)
  · ext a
    have hl := selectedRow_weight (Measure.pi ν) (liftedEvent world τ B)
      (liftedReading world τ R) (measurable_liftedReading world hworld τ hτ R hR) t a
    have hr := selectedRow_weight (ν (world t)) (B (world t)) (R (world t)) (hR _) (τ t) a
    rw [hs, jointMass_lift ν world τ B hB R hR t a] at hl
    exact mul_left_cancel₀ h.ne' (hl.trans hr.symm)
  · have hleft : ¬0 < success (Measure.pi ν) (liftedEvent world τ B) t := by
      rw [hs]
      exact h
    simp only [selectedRow, dite_eq_right hleft, dite_eq_right h]
    exact originalRow_lift ν world τ R hR t

/-- Total tested-event mass is the original world-averaged success mass. -/
lemma original_mass_lift [MeasurableSpace W] [MeasurableSingletonClass W]
    (ν : W → Measure L) [∀ w, IsProbabilityMeasure (ν w)]
    (π : Measure T) [IsProbabilityMeasure π]
    (world : T → W) (hworld : Measurable world) (τ : T → S) (hτ : Measurable τ)
    (B : W → Set (L × S)) (hB : ∀ w, MeasurableSet (B w)) :
    ((Measure.pi ν).prod π).real (liftedEvent world τ B) =
      ∫ t, success (ν (world t)) (B (world t)) (τ t) ∂π := by
  rw [← integral_success (Measure.pi ν) π (measurableSet_liftedEvent world hworld τ hτ B hB)]
  exact integral_congr_ae (Filter.Eventually.of_forall (success_lift ν world τ B hB))

end

end Submission.Lib.K4CoreTools.WorldPriorLift
