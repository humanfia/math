import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B2Lim
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFBase

/-!
# The integral equation for the limit (systems, dimension `d`)

Vector version of o071's `An/CoreB2Int.lean`. Along the sequence `Wn n = W (εs n)`, with
`Jn n s = J_{εs n} (Wn n s)` (componentwise):

* `Jn_jetBd`: the chart derivatives of order `≤ 2` of `Jn n s` are bounded uniformly in `n, s`;
* `Gr_bound`: the integrands `Gr (εs n) (Wn n s) = J (P (Jn n s))` are bounded uniformly;
* `Gr_tendsto`: they converge pointwise to `P (w s)` (the chart derivatives of `Jn n s - w s`
  tend to `0` uniformly, by interpolation; then `op_sub_le` and `J_tendsto`);
* `Gr_continuousOn`: for fixed `n` they are continuous in time (`op_sub_le` and `J_deriv_le`);
* `w_integral_eq`: dominated convergence passes to the limit in the integral equation.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

namespace CoreB2

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.CoreB2
  (εs εs_pos εs_le_one εs_mem tendsto_εs tendsto_εs_within tendsto_sqrt_sqrt)

lemma tendsto_of_lip {α : Type*} {l : Filter α} {G : α → ℝ} {g L : ℝ}
    (h : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ s in l, |G s - g| ≤ L * η) : Tendsto G l (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro e he
  set η := min 1 (e / (2 * (|L| + 1))) with hηdef
  have hL : 0 < 2 * (|L| + 1) := by positivity
  have hη : 0 < η := lt_min one_pos (div_pos he hL)
  have hη1 : η ≤ 1 := min_le_left _ _
  filter_upwards [h η hη hη1] with s hs
  rw [Real.dist_eq]
  calc |G s - g| ≤ L * η := hs
    _ ≤ |L| * η := mul_le_mul_of_nonneg_right (le_abs_self _) hη.le
    _ ≤ |L| * (e / (2 * (|L| + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)
    _ < e := by
        rw [mul_div_assoc', div_lt_iff₀ hL]
        nlinarith [abs_nonneg L]

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas d M}
  {N : ℕ}

namespace RegData

variable {P : QOp A N} {φ : Fin N → M → ℝ} (D : RegData A P φ)

/-- The mollified regularized solutions. -/
noncomputable def Jn (n : ℕ) (s : ℝ) : Fin N → M → ℝ := fun β => A.J (εs n) (D.Wn n s β)

lemma Jn_smooth (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T₀) (β : Fin N) : A.Smooth (D.Jn n s β) :=
  J_smooth A (εs_pos n) _ (D.Wn_cont n hs β)

lemma Jn_cont (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T₀) (β : Fin N) : Continuous (D.Jn n s β) :=
  J_continuous A (εs_pos n) _ (D.Wn_cont n hs β)

omit [CompactSpace M] [T2Space M] in
lemma Gr_eq (n : ℕ) (s : ℝ) (α : Fin N) :
    A.Gr P (εs n) (D.Wn n s) α = A.J (εs n) (P.op (D.Jn n s) α) := rfl

lemma J_energy_bound (q : ℕ) : ∃ E, ∀ n, ∀ s ∈ Icc 0 D.T₀, ∀ β,
    A.energy q (D.Jn n s β) ≤ E := by
  obtain ⟨CJ, hCJ⟩ := J_energy_le A q
  obtain ⟨B, hB⟩ := D.Wen q
  refine ⟨|CJ| * |B|, fun n s hs β => ?_⟩
  have h1 := hCJ (εs_pos n) (εs_le_one n) _ (D.Wn_smooth n hs β)
  have h2 : A.energy q (D.Wn n s β) ≤ B :=
    (energy_le_venergy A q (D.Wn n s) β).trans (hB _ (εs_mem n) s hs)
  have h3 := energy_nonneg A q (D.Wn n s β)
  calc A.energy q (D.Jn n s β) ≤ CJ * A.energy q (D.Wn n s β) := h1
    _ ≤ |CJ| * A.energy q (D.Wn n s β) := mul_le_mul_of_nonneg_right (le_abs_self _) h3
    _ ≤ |CJ| * |B| := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) (abs_nonneg _)

/-- Uniform bounds for the chart derivatives of order `≤ 2` of `Jn n s`. -/
lemma Jn_jetBd : ∃ L, ∀ n, ∀ s ∈ Icc 0 D.T₀, JetBd A (D.Jn n s) L := by
  obtain ⟨C, hC0, hC⟩ := jetBd_venergy (N := N) A D.hd
  obtain ⟨E, hE⟩ := D.J_energy_bound (2 + d)
  refine ⟨C * Real.sqrt (N * E), fun n s hs => (hC _ (D.Jn_smooth n hs)).mono ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC0
  calc A.venergy (2 + d) (D.Jn n s) = ∑ β, A.energy (2 + d) (D.Jn n s β) := rfl
    _ ≤ ∑ _β : Fin N, E := Finset.sum_le_sum fun β _ => hE n s hs β
    _ = N * E := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniform bound for the integrands. -/
lemma Gr_bound : ∃ Cb, ∀ n, ∀ s ∈ Icc 0 D.T₀, ∀ α x,
    |A.Gr P (εs n) (D.Wn n s) α x| ≤ Cb := by
  obtain ⟨L, hL⟩ := D.Jn_jetBd
  obtain ⟨Cop, hCop0, hCop⟩ := op_bound P D.hP L
  obtain ⟨CJ, hCJ⟩ := J_sup_le A
  refine ⟨CJ * Cop, fun n s hs α x => ?_⟩
  rw [Gr_eq]
  exact hCJ (εs_pos n) (εs_le_one n) _ (B1.op_cont A P D.hP (D.Jn_smooth n hs) α) Cop
    (fun y => hCop _ (D.Jn_smooth n hs) (hL n s hs) α y) x

/-- Pointwise convergence of the integrands. -/
lemma Gr_tendsto {s : ℝ} (hs : s ∈ Icc 0 D.T₀) (α : Fin N) (x : M) :
    Tendsto (fun n => A.Gr P (εs n) (D.Wn n s) α x) atTop (𝓝 (P.op (D.w s) α x)) := by
  set h := D.w s with hhdef
  have hhs : ∀ β, A.Smooth (h β) := fun β => D.w_smooth hs β
  have hhc : ∀ β, Continuous (h β) := fun β => D.w_cont hs β
  obtain ⟨L1, hL1⟩ := D.Jn_jetBd
  obtain ⟨Ch, hCh0, hCh⟩ := jetBd_venergy (N := N) A D.hd
  set L := max L1 (Ch * Real.sqrt (A.venergy (2 + d) h)) with hLdef
  obtain ⟨Cop, hCop0, hCop⟩ := op_sub_le P D.hP L
  obtain ⟨CJ, hCJ⟩ := J_sup_le A
  obtain ⟨CS, hCS⟩ := J_sub_sq_le A
  obtain ⟨CI, hCI0, hCI⟩ := integral_abs_le A
  obtain ⟨Be1, hBe1⟩ := D.Wen 1
  obtain ⟨cw, hcw, -⟩ := D.w_spec
  -- the `L²` smallness
  set a : ℕ → ℝ := fun n => 2 * (|CS| * εs n ^ 2 * |Be1|) +
    2 * (CI * (|cw| * Real.sqrt (Real.sqrt (εs n))) ^ 2) with hadef
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := tendsto_εs
    have h2 := tendsto_sqrt_sqrt tendsto_εs
    simp only [Real.sqrt_zero] at h2
    have := ((((h1.pow 2).const_mul |CS|).mul_const |Be1|).const_mul 2).add
      ((((h2.const_mul |cw|).pow 2).const_mul CI).const_mul 2)
    simpa [hadef] using this
  have hsmall : ∀ q : ℕ, ∃ E, ∀ n, ∀ i, ∀ y ∈ tsupport (A.σ i), ∀ β,
      ‖iteratedFDeriv ℝ q (A.hat i (D.Jn n s β - h β)) (A.ch i y)‖ ≤
        E * Real.sqrt (Real.sqrt (a n)) := by
    intro q
    obtain ⟨C, hC0, hC⟩ := deriv_le_interp A D.hd q
    obtain ⟨EJ, hEJ⟩ := D.J_energy_bound (2 * (q + d))
    refine ⟨C * Real.sqrt (Real.sqrt (2 * |EJ| + 2 * A.venergy (2 * (q + d)) h)),
      fun n i y hy β => ?_⟩
    set g := D.Jn n s β with hgdef
    have hgs : A.Smooth g := D.Jn_smooth n hs β
    have hgc : Continuous g := D.Jn_cont n hs β
    refine (hC _ (smooth_sub A hgs (hhs β)) (hgc.sub (hhc β)) i y hy).trans ?_
    have hI : A.integral ((g - h β) ^ 2) ≤ a n := by
      have e : g - h β = (g - D.Wn n s β) + (D.Wn n s β - h β) := by abel
      rw [e]
      refine (integral_sq_add_le A (hgc.sub (D.Wn_cont n hs β))
        ((D.Wn_cont n hs β).sub (hhc β))).trans ?_
      have i1 : A.integral ((g - D.Wn n s β) ^ 2) ≤ |CS| * εs n ^ 2 * |Be1| := by
        refine (hCS (εs_pos n) (εs_le_one n) _ (D.Wn_smooth n hs β)).trans ?_
        have hB : A.energy 1 (D.Wn n s β) ≤ Be1 :=
          (energy_le_venergy A 1 (D.Wn n s) β).trans (hBe1 _ (εs_mem n) s hs)
        have hE1 := energy_nonneg A 1 (D.Wn n s β)
        have hε2 : 0 ≤ εs n ^ 2 := sq_nonneg _
        calc CS * εs n ^ 2 * A.energy 1 (D.Wn n s β)
            ≤ |CS| * εs n ^ 2 * A.energy 1 (D.Wn n s β) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hε2) hE1
          _ ≤ |CS| * εs n ^ 2 * |Be1| :=
              mul_le_mul_of_nonneg_left (hB.trans (le_abs_self _)) (by positivity)
      have i2 : A.integral ((D.Wn n s β - h β) ^ 2) ≤
          CI * (|cw| * Real.sqrt (Real.sqrt (εs n))) ^ 2 := by
        refine (le_abs_self _).trans
          (hCI _ (((D.Wn_cont n hs β).sub (hhc β)).pow 2) _ (fun y => ?_))
        simp only [Pi.pow_apply, Pi.sub_apply]
        rw [abs_of_nonneg (sq_nonneg _)]
        have h' : |D.Wn n s β y - h β y| ≤ |cw| * Real.sqrt (Real.sqrt (εs n)) :=
          (hcw n s hs β y).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
        calc (D.Wn n s β y - h β y) ^ 2 = |D.Wn n s β y - h β y| ^ 2 := (sq_abs _).symm
          _ ≤ _ := by gcongr
      simp only [hadef]
      linarith
    have hE : A.energy (2 * (q + d)) (g - h β) ≤
        2 * |EJ| + 2 * A.venergy (2 * (q + d)) h := by
      have := energy_sub_le A (2 * (q + d)) hgs (hhs β)
      have := hEJ n s hs β
      have := le_abs_self EJ
      have := energy_le_venergy A (2 * (q + d)) h β
      linarith
    have hI0 : 0 ≤ A.integral ((g - h β) ^ 2) := integral_nonneg A _ (fun y => sq_nonneg _)
    calc C * Real.sqrt (Real.sqrt (A.integral ((g - h β) ^ 2))) *
          Real.sqrt (Real.sqrt (A.energy (2 * (q + d)) (g - h β)))
        ≤ C * Real.sqrt (Real.sqrt (a n)) *
          Real.sqrt (Real.sqrt (2 * |EJ| + 2 * A.venergy (2 * (q + d)) h)) := by gcongr
      _ = _ := by ring
  obtain ⟨E0, hE0⟩ := hsmall 0
  obtain ⟨E1, hE1⟩ := hsmall 1
  obtain ⟨E2, hE2⟩ := hsmall 2
  set b : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (a n)) with hbdef
  have hbt : Tendsto b atTop (𝓝 0) := by
    have := tendsto_sqrt_sqrt ha
    simpa using this
  set E := |E0| + |E1| + |E2| with hEdef
  have hjet : ∀ n, JetBd A (fun β => D.Jn n s β - h β) (E * b n) := by
    intro n i y hy β j hj
    have hbn : 0 ≤ b n := Real.sqrt_nonneg _
    have k0 := abs_nonneg E0
    have k1 := abs_nonneg E1
    have k2 := abs_nonneg E2
    interval_cases j
    · exact (hE0 n i y hy β).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self E0]) hbn)
    · exact (hE1 n i y hy β).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self E1]) hbn)
    · exact (hE2 n i y hy β).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self E2]) hbn)
  have hop : ∀ n y, |P.op (D.Jn n s) α y - P.op h α y| ≤ Cop * (E * b n) := fun n y =>
    hCop _ _ (D.Jn_smooth n hs) hhs ((hL1 n s hs).mono (le_max_left _ _))
      ((hCh h hhs).mono (le_max_right _ _)) _ (hjet n) α y
  have hJd : ∀ n, |A.Gr P (εs n) (D.Wn n s) α x - A.J (εs n) (P.op h α) x| ≤
      CJ * (Cop * (E * b n)) := by
    intro n
    have e : A.Gr P (εs n) (D.Wn n s) α x - A.J (εs n) (P.op h α) x =
        A.J (εs n) (P.op (D.Jn n s) α - P.op h α) x := by
      rw [RF.J_sub' A, Gr_eq]
      rfl
    rw [e]
    exact hCJ (εs_pos n) (εs_le_one n) _ ((B1.op_cont A P D.hP (D.Jn_smooth n hs) α).sub
      (B1.op_cont A P D.hP hhs α)) _ (fun y => hop n y) x
  have hJt : Tendsto (fun n => A.J (εs n) (P.op h α) x) atTop (𝓝 (P.op h α x)) :=
    ((J_tendsto A _ (B1.op_cont A P D.hP hhs α)).tendsto_at x).comp tendsto_εs_within
  have h1 : Tendsto (fun n => A.Gr P (εs n) (D.Wn n s) α x -
      A.J (εs n) (P.op h α) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using ((hbt.const_mul E).const_mul Cop).const_mul CJ)
    rw [Real.norm_eq_abs]
    exact hJd n
  have := h1.add hJt
  simpa using this

/-- Continuity in time of the integrands. -/
lemma Gr_continuousOn (n : ℕ) (α : Fin N) (x : M) :
    ContinuousOn (fun s => A.Gr P (εs n) (D.Wn n s) α x) (Icc 0 D.T₀) := by
  obtain ⟨L, hL⟩ := D.Jn_jetBd
  obtain ⟨Cop, hCop0, hCop⟩ := op_sub_le P D.hP L
  obtain ⟨CJ, hCJ⟩ := J_sup_le A
  obtain ⟨Cd0, hCd0⟩ := J_deriv_le A (εs_pos n) 0
  obtain ⟨Cd1, hCd1⟩ := J_deriv_le A (εs_pos n) 1
  obtain ⟨Cd2, hCd2⟩ := J_deriv_le A (εs_pos n) 2
  set Cd := |Cd0| + |Cd1| + |Cd2| with hCddef
  have hCd0' : 0 ≤ Cd := by positivity
  intro t ht
  refine tendsto_of_lip (L := |CJ| * (Cop * Cd)) (fun η hη hη1 => ?_)
  have hev : ∀ᶠ s in 𝓝[Icc 0 D.T₀] t, ∀ β, ∀ y, dist (D.Wn n t β y) (D.Wn n s β y) < η := by
    rw [eventually_all]
    intro β
    exact Metric.tendstoUniformly_iff.1 (D.Wcont (εs n) (εs_mem n) t ht β) η hη
  filter_upwards [hev, self_mem_nhdsWithin] with s hs hsI
  have hu : ∀ β, ∀ y, |(D.Wn n s β - D.Wn n t β) y| ≤ η := fun β y => by
    have := hs β y
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have huc : ∀ β, Continuous (D.Wn n s β - D.Wn n t β) := fun β =>
    (D.Wn_cont n hsI β).sub (D.Wn_cont n ht β)
  have hJu : ∀ β, A.J (εs n) (D.Wn n s β - D.Wn n t β) = D.Jn n s β - D.Jn n t β :=
    fun β => RF.J_sub' A _ _ _
  have hjet : JetBd A (fun β => D.Jn n s β - D.Jn n t β) (Cd * η) := by
    intro i y hy β j hj
    show ‖iteratedFDeriv ℝ j (A.hat i (D.Jn n s β - D.Jn n t β)) (A.ch i y)‖ ≤ Cd * η
    rw [← hJu β]
    have k0 := abs_nonneg Cd0
    have k1 := abs_nonneg Cd1
    have k2 := abs_nonneg Cd2
    interval_cases j
    · exact (hCd0 _ (huc β) η (hu β) i y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cd0]) hη.le)
    · exact (hCd1 _ (huc β) η (hu β) i y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cd1]) hη.le)
    · exact (hCd2 _ (huc β) η (hu β) i y hy).trans
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cd2]) hη.le)
  have hop : ∀ y, |P.op (D.Jn n s) α y - P.op (D.Jn n t) α y| ≤ Cop * (Cd * η) := fun y =>
    hCop _ _ (D.Jn_smooth n hsI) (D.Jn_smooth n ht) (hL n s hsI) (hL n t ht) _ hjet α y
  have e : A.Gr P (εs n) (D.Wn n s) α x - A.Gr P (εs n) (D.Wn n t) α x =
      A.J (εs n) (P.op (D.Jn n s) α - P.op (D.Jn n t) α) x := by
    rw [RF.J_sub' A, Gr_eq, Gr_eq]
    rfl
  show |A.Gr P (εs n) (D.Wn n s) α x - A.Gr P (εs n) (D.Wn n t) α x| ≤ |CJ| * (Cop * Cd) * η
  rw [e]
  refine (hCJ (εs_pos n) (εs_le_one n) _ ((B1.op_cont A P D.hP (D.Jn_smooth n hsI) α).sub
    (B1.op_cont A P D.hP (D.Jn_smooth n ht) α)) _ hop x).trans ?_
  have hX : 0 ≤ Cop * (Cd * η) := by positivity
  calc CJ * (Cop * (Cd * η)) ≤ |CJ| * (Cop * (Cd * η)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hX
    _ = |CJ| * (Cop * Cd) * η := by ring

/-- Step 4: the integral equation of the limit. -/
lemma w_integral_eq {t : ℝ} (ht : t ∈ Icc 0 D.T₀) (α : Fin N) (x : M) :
    D.w t α x = φ α x + ∫ s in (0 : ℝ)..t, P.op (D.w s) α x := by
  obtain ⟨cw, -, hw⟩ := D.w_spec
  obtain ⟨Cb, hCb⟩ := D.Gr_bound
  have hsub : Set.uIoc 0 t ⊆ Icc 0 D.T₀ := by
    rw [uIoc_of_le ht.1]
    exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, A.Gr P (εs n) (D.Wn n s) α x) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, P.op (D.w s) α x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Cb) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n =>
        ((D.Gr_continuousOn n α x).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun n => ae_of_all _ fun s hs => by
        rw [Real.norm_eq_abs]
        exact hCb n s (hsub hs) α x
    · exact ae_of_all _ fun s hs => D.Gr_tendsto (hsub hs) α x
  have h2 : Tendsto (fun n => D.Wn n t α x) atTop
      (𝓝 (φ α x + ∫ s in (0 : ℝ)..t, P.op (D.w s) α x)) := by
    have : (fun n => D.Wn n t α x) =
        fun n => φ α x + ∫ s in (0 : ℝ)..t, A.Gr P (εs n) (D.Wn n s) α x := by
      funext n
      exact D.Wint _ (εs_mem n) t ht α x
    rw [this]
    exact hlim.const_add _
  exact tendsto_nhds_unique (hw t ht α x) h2

end RegData

end CoreB2

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
