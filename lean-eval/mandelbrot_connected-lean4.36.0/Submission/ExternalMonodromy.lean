import Submission.ExternalEscape
import Submission.Winding

namespace Submission.ExternalMonodromy

open Function Set
open scoped unitInterval

open LeanEval.ComplexAnalysis.MandelbrotProblem
open Helpers ExternalEscape Winding

noncomputable section

/-- Iteration of the quadratic map from an arbitrary dynamical starting
point. -/
def orbitFrom (c z : ℂ) : ℕ → ℂ
  | 0 => z
  | n + 1 => orbitFrom c z n ^ 2 + c

@[simp]
theorem orbitFrom_zero (c z : ℂ) : orbitFrom c z 0 = z := rfl

theorem orbitFrom_succ (c z : ℂ) (n : ℕ) :
    orbitFrom c z (n + 1) = orbitFrom c z n ^ 2 + c := rfl

theorem orbit_eq_orbitFrom_zero (c : ℂ) :
    ∀ n : ℕ, orbit c n = orbitFrom c 0 n := by
  intro n
  induction n with
  | zero => simp [orbit, orbitFrom]
  | succ n ih =>
      rw [orbit_succ, orbitFrom_succ, ih]

theorem orbitFrom_parameter (c : ℂ) :
    ∀ n : ℕ, orbitFrom c c n = orbit c (n + 1) := by
  intro n
  induction n with
  | zero => simp [orbitFrom, orbit_succ]
  | succ n ih =>
      rw [orbitFrom_succ, ih]
      exact (orbit_succ c (n + 1)).symm

theorem orbitFrom_zero_parameter (z : ℂ) :
    ∀ n : ℕ, orbitFrom 0 z n = z ^ (2 ^ n) := by
  intro n
  induction n with
  | zero => simp [orbitFrom]
  | succ n ih =>
      rw [orbitFrom_succ, ih]
      simp only [add_zero, pow_succ]
      ring

theorem continuous_orbitFrom (n : ℕ) :
    Continuous fun x : ℂ × ℂ ↦ orbitFrom x.1 x.2 n := by
  induction n with
  | zero =>
      simpa [orbitFrom] using
        (continuous_snd : Continuous fun x : ℂ × ℂ ↦ x.2)
  | succ n ih =>
      change Continuous
        ((fun x : ℂ × ℂ ↦ orbitFrom x.1 x.2 n ^ 2) +
          fun x : ℂ × ℂ ↦ x.1)
      exact (ih.pow 2).add continuous_fst

/-- A slice of a homotopy at a specified time. -/
def slice (H : C(I × Circle, ℂ)) (s : I) : C(Circle, ℂ) :=
  H.comp (ContinuousMap.const Circle s |>.prodMk
    (ContinuousMap.id Circle))

@[simp]
theorem slice_apply (H : C(I × Circle, ℂ)) (s : I) (t : Circle) :
    slice H s t = H (s, t) := rfl

/-- The critical orbit, bundled as a loop when the parameter is a loop. -/
def orbitLoop (c : C(Circle, ℂ)) (n : ℕ) : C(Circle, ℂ) :=
  ⟨fun t ↦ orbit (c t) n,
    (continuous_orbit n).comp c.continuous⟩

@[simp]
theorem orbitLoop_apply (c : C(Circle, ℂ)) (n : ℕ) (t : Circle) :
    orbitLoop c n t = orbit (c t) n := rfl

/-- An orbit loop beyond the escape radius avoids the origin. -/
theorem orbitLoop_ne_zero_of_escape {c : C(Circle, ℂ)} {n : ℕ}
    (hescape : ∀ t, 2 < ‖orbit (c t) n‖) :
    ∀ t, orbitLoop c n t ≠ 0 :=
  fun t ↦ norm_pos_iff.mp
    ((by norm_num : (0 : ℝ) < 2).trans (hescape t))

/-- Before an escaping orbit value, every earlier critical-orbit value has
strictly smaller norm. -/
theorem norm_orbit_lt_of_lt_of_escape {c : ℂ} {q n : ℕ}
    (hqn : q < n) (hescape : 2 < ‖orbit c n‖) :
    ‖orbit c q‖ < ‖orbit c n‖ := by
  by_cases hq : 2 < ‖orbit c q‖
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hqn.le
    have hj : 0 < j := by omega
    obtain ⟨δ, hδ, hgrow⟩ := orbit_linear_escape hq
    have hmul : 0 < (j : ℝ) * δ :=
      mul_pos (by exact_mod_cast hj) hδ
    have := hgrow j
    linarith
  · exact (le_of_not_gt hq).trans_lt hescape

/-- The standard squaring covering on the punctured complex plane. -/
private def squareCover :
    {z : ℂ // z ≠ 0} → {z : ℂ // z ≠ 0} :=
  fun z ↦ ⟨(z : ℂ) ^ 2, pow_ne_zero 2 z.2⟩

private theorem isCoveringMap_squareCover :
    IsCoveringMap squareCover := by
  unfold squareCover
  exact isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)

/-- Lift a nonvanishing square homotopy from a prescribed square root at
time zero. -/
theorem exists_squareRoot_homotopy
    (H : C(I × Circle, ℂ)) (hH : ∀ x, H x ≠ 0)
    (f : C(Circle, ℂ)) (hf : ∀ t, f t ≠ 0)
    (hzero : ∀ t, H (0, t) = (f t) ^ 2) :
    ∃ L : C(I × Circle, ℂ),
      (∀ x, L x ≠ 0) ∧
      (∀ x, (L x) ^ 2 = H x) ∧
      (∀ t, L (0, t) = f t) := by
  let H' : C(I × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun x ↦ ⟨H x, hH x⟩,
      Continuous.subtype_mk H.continuous _⟩
  let f' : C(Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun t ↦ ⟨f t, hf t⟩,
      Continuous.subtype_mk f.continuous _⟩
  have hzero' (t : Circle) :
      H' (0, t) = squareCover (f' t) := by
    apply Subtype.ext
    exact hzero t
  let lift : C(I × Circle, {z : ℂ // z ≠ 0}) :=
    isCoveringMap_squareCover.liftHomotopy H' f' hzero'
  refine ⟨⟨fun x ↦ (lift x : ℂ),
      continuous_subtype_val.comp lift.continuous⟩, ?_, ?_, ?_⟩
  · exact fun x ↦ (lift x).2
  · intro x
    have h :=
      congrArg Subtype.val
        (congrFun
          (isCoveringMap_squareCover.liftHomotopy_lifts H' f' hzero') x)
    exact h
  · intro t
    have h :=
      isCoveringMap_squareCover.liftHomotopy_zero H' f' hzero' t
    exact congrArg Subtype.val h

/-- Successively lift an outward homotopy of the `N`th critical-orbit value
through all `N - 1` squaring steps. The avoidance condition is precisely
what prevents a lifted square from meeting the branch point. -/
theorem exists_backward_critical_lift :
    ∀ N : ℕ, 0 < N →
      ∀ (c : C(Circle, ℂ)) (top : C(I × Circle, ℂ)),
      (∀ t, top (0, t) = orbit (c t) N) →
      (∀ s t q, 0 < q → q < N →
        top (s, t) ≠ orbit (c t) q) →
      ∃ bottom : C(I × Circle, ℂ),
        (∀ t, bottom (0, t) = c t) ∧
        (∀ s t, orbitFrom (c t) (bottom (s, t)) (N - 1) =
          top (s, t)) := by
  intro N hN
  induction N using Nat.strong_induction_on with
  | ind N ih =>
      intro c top htop0 havoid
      by_cases hN1 : N = 1
      · subst N
        refine ⟨top, ?_, ?_⟩
        · intro t
          simpa [orbit_succ] using htop0 t
        · intro s t
          simp
      · have htwo : 2 ≤ N := by omega
        let m := N - 1
        have hm : 0 < m := by omega
        have hmN : m < N := by omega
        let parameter : C(I × Circle, ℂ) :=
          ⟨fun x ↦ c x.2, c.continuous.comp continuous_snd⟩
        let target : C(I × Circle, ℂ) := top - parameter
        have htarget_apply (x : I × Circle) :
            target x = top x - c x.2 := by
          rfl
        have htarget_ne (x : I × Circle) : target x ≠ 0 := by
          rw [htarget_apply]
          intro hz
          have heq : top x = c x.2 := sub_eq_zero.mp hz
          exact havoid x.1 x.2 1 (by omega) (by omega)
            (by simpa [orbit_succ] using heq)
        let previous : C(Circle, ℂ) := orbitLoop c m
        have hprevious_ne (t : Circle) : previous t ≠ 0 := by
          intro hz
          have hsquare : target (0, t) = 0 := by
            rw [htarget_apply, htop0]
            have hNm : N = m + 1 := by omega
            rw [hNm, orbit_succ, add_sub_cancel_right]
            have hz' : orbit (c t) m = 0 := by
              simpa only [previous, orbitLoop_apply] using hz
            rw [hz', zero_pow (by norm_num)]
          exact htarget_ne (0, t) hsquare
        have htarget_zero (t : Circle) :
            target (0, t) = (previous t) ^ 2 := by
          rw [htarget_apply, htop0]
          simp only [previous, orbitLoop_apply]
          have hNm : N = m + 1 := by omega
          rw [hNm, orbit_succ]
          ring
        obtain ⟨prev, hprev_ne, hprev_sq, hprev_zero⟩ :=
          exists_squareRoot_homotopy target htarget_ne previous
            hprevious_ne htarget_zero
        have htop_prev (s : I) (t : Circle) :
            prev (s, t) ^ 2 + c t = top (s, t) := by
          rw [hprev_sq]
          rw [htarget_apply]
          ring
        have hprev_avoid :
            ∀ s t q, 0 < q → q < m →
              prev (s, t) ≠ orbit (c t) q := by
          intro s t q hq hqm heq
          have heqtop : top (s, t) = orbit (c t) (q + 1) := by
            rw [← htop_prev, heq, orbit_succ]
          exact havoid s t (q + 1) (by omega) (by omega) heqtop
        obtain ⟨bottom, hbottom_zero, hbottom_iter⟩ :=
          ih m hmN hm c prev
            (by
              intro t
              simpa only [previous, orbitLoop_apply] using hprev_zero t)
            hprev_avoid
        refine ⟨bottom, hbottom_zero, ?_⟩
        intro s t
        have hNm : N - 1 = m := by omega
        rw [hNm, show m = (m - 1) + 1 by omega, orbitFrom_succ,
          hbottom_iter, htop_prev]

/-- A crude recursive upper bound for a finite orbit from a bounded starting
point and with a bounded parameter. -/
def orbitUpper (C R : ℝ) : ℕ → ℝ
  | 0 => R
  | n + 1 => orbitUpper C R n ^ 2 + C

theorem orbitFrom_norm_le_orbitUpper {c z : ℂ} {C R : ℝ}
    (hC : ‖c‖ ≤ C) (hz : ‖z‖ ≤ R) :
    ∀ n : ℕ, ‖orbitFrom c z n‖ ≤ orbitUpper C R n := by
  intro n
  induction n with
  | zero => simpa [orbitUpper] using hz
  | succ n ih =>
      rw [orbitFrom_succ, orbitUpper]
      calc
        ‖orbitFrom c z n ^ 2 + c‖ ≤
            ‖orbitFrom c z n ^ 2‖ + ‖c‖ :=
          norm_add_le _ _
        _ = ‖orbitFrom c z n‖ ^ 2 + ‖c‖ := by rw [norm_pow]
        _ ≤ orbitUpper C R n ^ 2 + C := by gcongr

/-- If the starting dynamical point is larger than `C + 1`, every orbit
with parameter norm at most `C` moves strictly outward. -/
theorem orbitFrom_ne_zero_of_parameter_norm_le {c z : ℂ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ‖c‖ ≤ C) (hz : C + 1 < ‖z‖) :
    ∀ n : ℕ, orbitFrom c z n ≠ 0 := by
  have hgrow :
      ∀ n : ℕ, C + 1 < ‖orbitFrom c z n‖ := by
    intro n
    induction n with
    | zero => simpa using hz
    | succ n ih =>
        rw [orbitFrom_succ]
        have hlower :
            ‖orbitFrom c z n‖ ^ 2 - ‖c‖ ≤
              ‖orbitFrom c z n ^ 2 + c‖ :=
          by
            simpa [Tc] using
              norm_sq_sub_norm_le_norm_Tc c (orbitFrom c z n)
        have hsq :
            C + 1 < ‖orbitFrom c z n‖ ^ 2 - ‖c‖ := by
          have hnorm0 := norm_nonneg (orbitFrom c z n)
          nlinarith [sq_nonneg (‖orbitFrom c z n‖ - (C + 1))]
        exact hsq.trans_le hlower
  exact fun n hzero ↦ by
    have := hgrow n
    rw [hzero, norm_zero] at this
    linarith

/-- At any uniformly escaping stage, the orbit-polynomial winding of a
parameter loop is divisible by the full polynomial degree. This is the
finite monodromy form of the Douady--Hubbard external coordinate. -/
theorem orbitLoop_winding_full_degree_of_escape
    (c : C(Circle, ℂ)) (N : ℕ) (hN : 0 < N)
    (hescape : ∀ t, 2 < ‖orbit (c t) N‖) :
    ∃ w : ℤ,
      winding (orbitLoop c N)
        (orbitLoop_ne_zero_of_escape hescape) =
        ((2 ^ (N - 1) : ℕ) : ℤ) * w := by
  let K : Set ℂ := Set.range c
  have hKcompact : IsCompact K := isCompact_range c.continuous
  have hbounded : Bornology.IsBounded K := hKcompact.isBounded
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hbounded
  have hCbound (t : Circle) : ‖c t‖ ≤ C := by
    have := hC ⟨t, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using this
  have hC0 : 0 ≤ C :=
    (norm_nonneg (c (1 : Circle))).trans (hCbound 1)
  let R : ℝ := C + 2
  have hR : C + 1 < R := by dsimp [R]; linarith
  let B : ℝ := orbitUpper C R (N - 1)
  let A : ℝ := B + 1
  have hB0 : 0 ≤ B := by
    have hupper_nonneg :
        ∀ n : ℕ, 0 ≤ orbitUpper C R n := by
      intro n
      induction n with
      | zero =>
          dsimp [orbitUpper, R]
          linarith
      | succ n ih =>
          rw [orbitUpper]
          positivity
    exact hupper_nonneg (N - 1)
  have hA : 1 ≤ A := by dsimp [A]; linarith
  let scale : I → ℝ := fun s ↦ 1 + (s : ℝ) * (A - 1)
  have hscale (s : I) : 1 ≤ scale s := by
    dsimp [scale]
    have hs0 : 0 ≤ (s : ℝ) := s.2.1
    have hA1 : 0 ≤ A - 1 := sub_nonneg.mpr hA
    nlinarith [mul_nonneg hs0 hA1]
  let top : C(I × Circle, ℂ) :=
    ⟨fun x ↦ (scale x.1 : ℂ) * orbit (c x.2) N, by
      apply Continuous.mul
      · exact Complex.continuous_ofReal.comp
          (continuous_const.add
            ((continuous_subtype_val.comp continuous_fst).mul
              continuous_const))
      · exact (continuous_orbit N).comp (c.continuous.comp continuous_snd)⟩
  have htop_zero (t : Circle) : top (0, t) = orbit (c t) N := by
    simp [top, scale]
  have htop_norm (s : I) (t : Circle) :
      ‖orbit (c t) N‖ ≤ ‖top (s, t)‖ := by
    change ‖orbit (c t) N‖ ≤
      ‖(scale s : ℂ) * orbit (c t) N‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (le_trans (by norm_num) (hscale s))]
    nth_rewrite 1 [← one_mul ‖orbit (c t) N‖]
    exact mul_le_mul_of_nonneg_right (hscale s)
      (norm_nonneg (orbit (c t) N))
  have htop_avoid :
      ∀ s t q, 0 < q → q < N →
        top (s, t) ≠ orbit (c t) q := by
    intro s t q _ hq heq
    have hlt :=
      norm_orbit_lt_of_lt_of_escape hq (hescape t)
    have hge := htop_norm s t
    rw [heq] at hge
    exact (not_lt_of_ge hge) hlt
  obtain ⟨bottom, _, hbottom_iter⟩ :=
    exists_backward_critical_lift N hN c top htop_zero htop_avoid
  have hbottom_ne (s : I) (t : Circle) : bottom (s, t) ≠ 0 := by
    intro hz
    have hiter := hbottom_iter s t
    rw [hz, ← orbit_eq_orbitFrom_zero] at hiter
    have hNm : N - 1 < N := by omega
    have hlt :=
      norm_orbit_lt_of_lt_of_escape hNm (hescape t)
    have hge := htop_norm s t
    rw [← hiter] at hge
    exact (not_lt_of_ge hge) hlt
  have hbottom_large (t : Circle) : R < ‖bottom (1, t)‖ := by
    by_contra h
    have hsmall : ‖bottom (1, t)‖ ≤ R := le_of_not_gt h
    have hupper :=
      orbitFrom_norm_le_orbitUpper (hCbound t) hsmall (N - 1)
    have hiter := hbottom_iter (1 : I) t
    have htop_one :
        top (1, t) = (A : ℂ) * orbit (c t) N := by
      change (scale 1 : ℂ) * orbit (c t) N =
        (A : ℂ) * orbit (c t) N
      congr 1
      simp [scale]
    rw [hiter, htop_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ A)] at hupper
    have hAlower : B < A * ‖orbit (c t) N‖ := by
      have htwo := hescape t
      dsimp [A]
      nlinarith
    exact (not_lt_of_ge hupper) hAlower
  let dynamicHomotopy : C(I × Circle, ℂ) :=
    ⟨fun x ↦
        orbitFrom ((x.1 : ℝ) • c x.2) (bottom (1, x.2)) (N - 1), by
      exact (continuous_orbitFrom (N - 1)).comp
        ((Complex.continuous_ofReal.comp
            (continuous_subtype_val.comp continuous_fst) |>.smul
              (c.continuous.comp continuous_snd)).prodMk
          (bottom.continuous.comp
            (continuous_const.prodMk continuous_snd)))⟩
  have hdynamic_ne (x : I × Circle) : dynamicHomotopy x ≠ 0 := by
    apply orbitFrom_ne_zero_of_parameter_norm_le hC0
        (C := C) (z := bottom (1, x.2))
    · rw [norm_smul]
      have hs : ‖(x.1 : ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg x.1.2.1]
        exact x.1.2.2
      calc
        ‖(x.1 : ℝ)‖ * ‖c x.2‖ ≤ 1 * ‖c x.2‖ :=
          mul_le_mul_of_nonneg_right hs (norm_nonneg (c x.2))
        _ ≤ 1 * C :=
          mul_le_mul_of_nonneg_left (hCbound x.2) (by norm_num)
        _ = C := one_mul C
    · exact hR.trans (hbottom_large x.2)
  have htop_ne (x : I × Circle) : top x ≠ 0 := by
    exact norm_pos_iff.mp
      ((by norm_num : (0 : ℝ) < 2).trans
        ((hescape x.2).trans_le (htop_norm x.1 x.2)))
  let horbit_ne : ∀ t, orbitLoop c N t ≠ 0 :=
    orbitLoop_ne_zero_of_escape hescape
  have htop_winding :
      winding (slice top 0) (fun t ↦ htop_ne (0, t)) =
        winding (slice top 1) (fun t ↦ htop_ne (1, t)) :=
    winding_homotopy top htop_ne
  have hdynamic_winding :
      winding (slice dynamicHomotopy 0) (fun t ↦ hdynamic_ne (0, t)) =
        winding (slice dynamicHomotopy 1) (fun t ↦ hdynamic_ne (1, t)) :=
    winding_homotopy dynamicHomotopy hdynamic_ne
  let last : C(Circle, ℂ) := slice bottom 1
  let d : ℕ := 2 ^ (N - 1)
  have hlast_ne : ∀ t, last t ≠ 0 := fun t ↦ hbottom_ne 1 t
  let pure : C(Circle, ℂ) :=
    ⟨fun t ↦ last t ^ d, last.continuous.pow d⟩
  have hpure_ne : ∀ t, pure t ≠ 0 :=
    fun t ↦ pow_ne_zero d (hlast_ne t)
  have hpure_eq : pure =
      zpowMap last hlast_ne (d : ℤ) := by
    ext t
    change last t ^ d = last t ^ (d : ℤ)
    rw [zpow_natCast]
  have hdynamic_zero : slice dynamicHomotopy 0 = pure := by
    ext t
    simpa [slice_apply, dynamicHomotopy, pure, last, d] using
      orbitFrom_zero_parameter (bottom (1, t)) (N - 1)
  have hdynamic_one : slice dynamicHomotopy 1 = slice top 1 := by
    ext t
    simpa [slice_apply, dynamicHomotopy] using hbottom_iter 1 t
  have htop_zero_loop : slice top 0 = orbitLoop c N := by
    ext t
    exact htop_zero t
  refine ⟨winding last hlast_ne, ?_⟩
  calc
    winding (orbitLoop c N) horbit_ne =
        winding (slice top 0) (fun t ↦ htop_ne (0, t)) := by
      apply winding_congr htop_zero_loop.symm
    _ = winding (slice top 1) (fun t ↦ htop_ne (1, t)) :=
      htop_winding
    _ = winding (slice dynamicHomotopy 1)
          (fun t ↦ hdynamic_ne (1, t)) := by
      apply winding_congr hdynamic_one.symm
    _ = winding (slice dynamicHomotopy 0)
          (fun t ↦ hdynamic_ne (0, t)) :=
      hdynamic_winding.symm
    _ = winding pure hpure_ne := by
      apply winding_congr hdynamic_zero
    _ = winding (zpowMap last hlast_ne (d : ℤ))
          (zpowMap_ne_zero last hlast_ne (d : ℤ)) := by
      apply winding_congr hpure_eq
    _ = (d : ℤ) * winding last hlast_ne :=
      winding_zpow last hlast_ne (d : ℤ)

/-- Every loop in the escape locus has a uniformly escaping stage whose
orbit-polynomial winding is divisible by that stage's full degree. -/
theorem orbitLoop_winding_full_degree
    (c : C(Circle, ℂ))
    (hc : ∀ t, c t ∉ Mandelbrot) :
    ∃ N : ℕ, 0 < N ∧
      ∃ hescape : ∀ t, 2 < ‖orbit (c t) N‖,
        ∃ w : ℤ,
          winding (orbitLoop c N)
            (orbitLoop_ne_zero_of_escape hescape) =
            ((2 ^ (N - 1) : ℕ) : ℤ) * w := by
  let K : Set ℂ := Set.range c
  have hKcompact : IsCompact K := isCompact_range c.continuous
  have hKcompl : K ⊆ Mandelbrotᶜ := by
    rintro _ ⟨t, rfl⟩
    exact hc t
  obtain ⟨N, hescape⟩ :=
    exists_uniform_escape_iterate_of_isCompact hKcompact hKcompl
  have hescape' (t : Circle) :
      2 < ‖orbit (c t) N‖ :=
    by
      simpa only [escapeLocus, mem_setOf_eq] using hescape ⟨t, rfl⟩
  have hN : 0 < N := by
    by_contra h
    have hzero : N = 0 := by omega
    have hbad := hescape' (1 : Circle)
    rw [hzero, orbit_zero, norm_zero] at hbad
    norm_num at hbad
  exact ⟨N, hN, hescape',
    orbitLoop_winding_full_degree_of_escape c N hN hescape'⟩

end

end Submission.ExternalMonodromy
