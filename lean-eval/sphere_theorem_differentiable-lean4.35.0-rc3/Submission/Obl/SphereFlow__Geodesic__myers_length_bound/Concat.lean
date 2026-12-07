import Mathlib

open Set Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__Geodesic__myers_length_bound

/-- A smooth monotone step, `0` on `(-∞, 1/4]` and `1` on `[3/4, ∞)`. -/
noncomputable def flatStep (u : ℝ) : ℝ := Real.smoothTransition (2 * u - 1 / 2)

theorem flatStep_contDiff : ContDiff ℝ ∞ flatStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem flatStep_of_le {u : ℝ} (hu : u ≤ 1 / 4) : flatStep u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem flatStep_of_ge {u : ℝ} (hu : 3 / 4 ≤ u) : flatStep u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem flatStep_mono : Monotone flatStep := fun a b hab ↦
  Real.smoothTransition.monotone (by linarith)

theorem flatStep_nonneg (u : ℝ) : 0 ≤ flatStep u := Real.smoothTransition.nonneg _

theorem flatStep_le_one (u : ℝ) : flatStep u ≤ 1 := Real.smoothTransition.le_one _

theorem deriv_flatStep_nonneg (u : ℝ) : 0 ≤ deriv flatStep u := flatStep_mono.deriv_nonneg

/-- The reparametrisation of `[a,b]` used for the `j`-th piece of a concatenation. -/
noncomputable def reparam (a b : ℝ) (j : ℕ) (u : ℝ) : ℝ := a + (b - a) * flatStep (u - j)

theorem reparam_hasDerivAt (a b : ℝ) (j : ℕ) (u : ℝ) :
    HasDerivAt (reparam a b j) ((b - a) * deriv flatStep (u - j)) u := by
  have hf : HasDerivAt flatStep (deriv flatStep (u - j)) (u - j) :=
    ((flatStep_contDiff.differentiable (by simp)) (u - j)).hasDerivAt
  exact ((hf.comp_sub_const u (j : ℝ)).const_mul (b - a)).const_add a

theorem reparam_contDiff (a b : ℝ) (j : ℕ) : ContDiff ℝ ∞ (reparam a b j) :=
  contDiff_const.add (contDiff_const.mul (flatStep_contDiff.comp (contDiff_id.sub contDiff_const)))

theorem continuous_deriv_reparam (a b : ℝ) (j : ℕ) :
    Continuous (fun u ↦ (b - a) * deriv flatStep (u - j)) :=
  continuous_const.mul ((flatStep_contDiff.continuous_deriv (by simp)).comp
    (continuous_id.sub continuous_const))

theorem reparam_mem {a b : ℝ} (hab : a ≤ b) (j : ℕ) (u : ℝ) : reparam a b j u ∈ Icc a b := by
  have h0 := flatStep_nonneg (u - j)
  have h1 := flatStep_le_one (u - j)
  constructor <;> simp only [reparam] <;> nlinarith

theorem reparam_of_le {a b : ℝ} {j : ℕ} {u : ℝ} (hu : u ≤ j + 1 / 4) : reparam a b j u = a := by
  simp [reparam, flatStep_of_le (show u - j ≤ 1 / 4 by linarith)]

theorem reparam_of_ge {a b : ℝ} {j : ℕ} {u : ℝ} (hu : (j : ℝ) + 3 / 4 ≤ u) :
    reparam a b j u = b := by
  simp [reparam, flatStep_of_ge (show 3 / 4 ≤ u - j by linarith)]

section Concat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The concatenation of the curves `c j` on `[a j, b j]`, `j < n`, parametrised by `[0, n]`
with a reparametrisation that is constant near the junctions. -/
noncomputable def concatCurve (n : ℕ) (c : ℕ → ℝ → M) (a b : ℕ → ℝ) (u : ℝ) : M :=
  c (min ⌊u⌋₊ (n - 1))
    (reparam (a (min ⌊u⌋₊ (n - 1))) (b (min ⌊u⌋₊ (n - 1))) (min ⌊u⌋₊ (n - 1)) u)

theorem concatCurve_eq {n : ℕ} {c : ℕ → ℝ → M} {a b : ℕ → ℝ}
    (hmatch : ∀ j, j + 1 < n → c j (b j) = c (j + 1) (a (j + 1)))
    {j : ℕ} (hj : j < n) {u : ℝ} (hu1 : (j : ℝ) - 1 / 4 < u) (hu2 : u < j + 5 / 4) :
    concatCurve n c a b u = c j (reparam (a j) (b j) j u) := by
  unfold concatCurve
  rcases lt_or_ge u j with h | h
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have : ⌊u⌋₊ = 0 := Nat.floor_of_nonpos (by simpa using h.le)
      simp [this]
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
      have hfl : ⌊u⌋₊ = j - 1 := by
        rw [Nat.floor_eq_iff (by linarith)]
        push_cast [Nat.cast_sub h0]
        constructor <;> linarith
      have hmin : min (j - 1) (n - 1) = j - 1 := min_eq_left (by omega)
      rw [hfl, hmin, reparam_of_ge (show ((j - 1 : ℕ) : ℝ) + 3 / 4 ≤ u by
          push_cast [Nat.cast_sub h0]; linarith),
        reparam_of_le (show u ≤ (j : ℝ) + 1 / 4 by linarith)]
      have := hmatch (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
  · rcases lt_or_ge u (j + 1) with h' | h'
    · have hfl : ⌊u⌋₊ = j :=
        (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])).mpr ⟨h, h'⟩
      have hmin : min j (n - 1) = j := min_eq_left (by omega)
      rw [hfl, hmin]
    · have hfl : ⌊u⌋₊ = j + 1 :=
        (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])).mpr
          ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [hfl]
      rcases lt_or_ge (j + 1) n with hjn | hjn
      · have hmin : min (j + 1) (n - 1) = j + 1 := min_eq_left (by omega)
        rw [hmin, reparam_of_le (show u ≤ ((j + 1 : ℕ) : ℝ) + 1 / 4 by push_cast; linarith),
          reparam_of_ge (show (j : ℝ) + 3 / 4 ≤ u by linarith)]
        exact (hmatch j hjn).symm
      · have hmin : min (j + 1) (n - 1) = j := by omega
        rw [hmin]

theorem concatCurve_eventuallyEq {n : ℕ} {c : ℕ → ℝ → M} {a b : ℕ → ℝ}
    (hmatch : ∀ j, j + 1 < n → c j (b j) = c (j + 1) (a (j + 1)))
    {j : ℕ} (hj : j < n) {u : ℝ} (hu : u ∈ Icc (j : ℝ) (j + 1)) :
    concatCurve n c a b =ᶠ[𝓝 u] (c j ∘ reparam (a j) (b j) j) := by
  have hmem : Ioo ((j : ℝ) - 1 / 4) (j + 5 / 4) ∈ 𝓝 u :=
    isOpen_Ioo.mem_nhds ⟨by linarith [hu.1], by linarith [hu.2]⟩
  filter_upwards [hmem] with v hv
  exact concatCurve_eq hmatch hj hv.1 hv.2

theorem exists_piece {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) n) :
    ∃ j < n, u ∈ Icc (j : ℝ) (j + 1) := by
  rcases lt_or_ge u n with h | h
  · refine ⟨⌊u⌋₊, ?_, Nat.floor_le hu.1, (Nat.lt_floor_add_one u).le⟩
    exact (Nat.floor_lt hu.1).mpr h
  · refine ⟨n - 1, by omega, ?_, ?_⟩
    · push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]; linarith [hu.2]
    · push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]; linarith [hu.2]

variable [IsManifold I 1 M]

/-- The metric speed of a curve. -/
noncomputable def speed (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (c : ℝ → M)
    (t : ℝ) : ℝ :=
  Real.sqrt (h.inner (c t) (mfderiv 𝓘(ℝ) I c t 1) (mfderiv 𝓘(ℝ) I c t 1))

theorem speed_concat (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {n : ℕ} {c : ℕ → ℝ → M} {a b : ℕ → ℝ} (hab : ∀ j < n, a j ≤ b j)
    (hc : ∀ j < n, ∀ t ∈ Icc (a j) (b j), ContMDiffAt 𝓘(ℝ) I 1 (c j) t)
    (hmatch : ∀ j, j + 1 < n → c j (b j) = c (j + 1) (a (j + 1)))
    {j : ℕ} (hj : j < n) {u : ℝ} (hu : u ∈ Icc (j : ℝ) (j + 1)) :
    speed h (concatCurve n c a b) u =
      (speed h (c j) ∘ reparam (a j) (b j) j) u * ((b j - a j) * deriv flatStep (u - j)) := by
  have heq := concatCurve_eventuallyEq hmatch hj hu
  set g := reparam (a j) (b j) j with hg
  set lam := (b j - a j) * deriv flatStep (u - j) with hlam
  have hlam0 : 0 ≤ lam := mul_nonneg (sub_nonneg.mpr (hab j hj)) (deriv_flatStep_nonneg _)
  have hgu : g u ∈ Icc (a j) (b j) := reparam_mem (hab j hj) j u
  have hcd : MDifferentiableAt 𝓘(ℝ) I (c j) (g u) :=
    (hc j hj (g u) hgu).mdifferentiableAt (by simp)
  have hgd : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) g u (ContinuousLinearMap.toSpanSingleton ℝ lam) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr (reparam_hasDerivAt _ _ _ _).hasFDerivAt
  have hcomp := (hcd.hasMFDerivAt.comp u hgd).congr_of_eventuallyEq heq
  have hval : concatCurve n c a b u = c j (g u) := heq.self_of_nhds
  have hder : mfderiv 𝓘(ℝ) I (concatCurve n c a b) u 1 = lam • mfderiv 𝓘(ℝ) I (c j) (g u) 1 := by
    rw [hcomp.mfderiv]
    change mfderiv 𝓘(ℝ) I (c j) (g u) (ContinuousLinearMap.toSpanSingleton ℝ lam 1) = _
    rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have h1 := (mfderiv 𝓘(ℝ) I (c j) (g u)).map_smul lam (1 : TangentSpace 𝓘(ℝ) (g u))
    rw [← h1]
    congr 1
    change lam = lam * 1
    ring
  unfold speed
  rw [hder, hval]
  simp only [map_smul, smul_apply, smul_eq_mul, Function.comp_apply]
  rw [show lam * (lam * (h.inner (c j (g u))) (mfderiv 𝓘(ℝ) I (c j) (g u) 1)
      (mfderiv 𝓘(ℝ) I (c j) (g u) 1)) = (lam * lam) * (h.inner (c j (g u)))
      (mfderiv 𝓘(ℝ) I (c j) (g u) 1) (mfderiv 𝓘(ℝ) I (c j) (g u) 1) by ring,
    Real.sqrt_mul (mul_self_nonneg lam), Real.sqrt_mul_self hlam0]
  ring

/-- Concatenation of finitely many `C¹` curves: the concatenated curve is `C¹` on `[0, n]`,
has the right endpoints, and its length is the sum of the lengths of the pieces. -/
theorem concat_length (h : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    {n : ℕ} (hn : 0 < n) (c : ℕ → ℝ → M) (a b : ℕ → ℝ) (hab : ∀ j < n, a j ≤ b j)
    (hc : ∀ j < n, ∀ t ∈ Icc (a j) (b j), ContMDiffAt 𝓘(ℝ) I 1 (c j) t)
    (hmatch : ∀ j, j + 1 < n → c j (b j) = c (j + 1) (a (j + 1)))
    (hS : ∀ j < n, ContinuousOn (speed h (c j)) (Icc (a j) (b j))) :
    ContMDiffOn 𝓘(ℝ) I 1 (concatCurve n c a b) (Icc 0 n) ∧
    concatCurve n c a b 0 = c 0 (a 0) ∧ concatCurve n c a b n = c (n - 1) (b (n - 1)) ∧
    (∫ u in (0 : ℝ)..n, speed h (concatCurve n c a b) u) =
      ∑ j ∈ Finset.range n, ∫ t in a j..b j, speed h (c j) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨j, hj, hju⟩ := exists_piece hn hu
    apply ContMDiffAt.contMDiffWithinAt
    have hgu := reparam_mem (hab j hj) j u
    have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (reparam (a j) (b j) j) u :=
      contMDiffAt_iff_contDiffAt.mpr ((reparam_contDiff _ _ _).contDiffAt.of_le (by simp))
    exact ((hc j hj _ hgu).comp u h1).congr_of_eventuallyEq
      (concatCurve_eventuallyEq hmatch hj hju)
  · rw [concatCurve_eq hmatch hn (by norm_num) (by norm_num),
      reparam_of_le (by norm_num)]
  · have hn1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]; simp
    rw [concatCurve_eq hmatch (show n - 1 < n by omega) (by rw [hn1]; linarith)
      (by rw [hn1]; linarith), reparam_of_ge (by rw [hn1]; linarith)]
  · have hpiece : ∀ j < n, (∫ u in (j : ℝ)..(j + 1 : ℕ), speed h (concatCurve n c a b) u) =
        ∫ t in a j..b j, speed h (c j) t := by
      intro j hj
      have hcongr : EqOn (speed h (concatCurve n c a b))
          (fun u ↦ (speed h (c j) ∘ reparam (a j) (b j) j) u *
            ((b j - a j) * deriv flatStep (u - j))) (uIcc (j : ℝ) (j + 1 : ℕ)) := by
        intro u hu
        rw [uIcc_of_le (by push_cast; linarith)] at hu
        push_cast at hu
        exact speed_concat h hab hc hmatch hj hu
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_comp_mul_deriv' (fun u _ ↦ reparam_hasDerivAt _ _ _ u)
          (continuous_deriv_reparam _ _ _).continuousOn
          ((hS j hj).mono (by rintro _ ⟨v, -, rfl⟩; exact reparam_mem (hab j hj) j v)),
        reparam_of_le (by simp), reparam_of_ge (by push_cast; linarith)]
    have hint : ∀ k < n, IntervalIntegrable (speed h (concatCurve n c a b)) MeasureTheory.volume
        ((k : ℕ) : ℝ) ((k + 1 : ℕ) : ℝ) := by
      intro k hk
      have hcongr : EqOn (fun u ↦ (speed h (c k) ∘ reparam (a k) (b k) k) u *
            ((b k - a k) * deriv flatStep (u - k))) (speed h (concatCurve n c a b))
            (uIcc (k : ℝ) (k + 1 : ℕ)) := by
        intro u hu
        rw [uIcc_of_le (by push_cast; linarith)] at hu
        push_cast at hu
        exact (speed_concat h hab hc hmatch hk hu).symm
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.congr ?_ hcongr.symm
      apply ContinuousOn.mul
      · apply (hS k hk).comp (reparam_contDiff _ _ _).continuous.continuousOn
        intro v _; exact reparam_mem (hab k hk) k v
      · exact (continuous_deriv_reparam _ _ _).continuousOn
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
      (f := speed h (concatCurve n c a b)) (μ := MeasureTheory.volume) hint
    simp only [Nat.cast_zero] at hsum
    rw [← hsum]
    exact Finset.sum_congr rfl (fun j hj ↦ hpiece j (Finset.mem_range.mp hj))

end Concat

end Submission.Obl.SphereFlow__Geodesic__myers_length_bound
