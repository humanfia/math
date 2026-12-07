import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Basic
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.Integral
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreA
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamily
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Gen
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Man
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB2Lim

/-!
# The integral equation for the limit

`Gr ε_n (W_n s) → F (w s)` pointwise, with a uniform bound, and `s ↦ Gr ε (W ε s) x` is
continuous; dominated convergence passes to the limit in the integral equation of `W_n`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace CoreB2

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

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}

namespace RegData

variable {P : EllOp A} {K : M → ℝ} {k : ℝ} {φ : M → ℝ} (D : RegData A P K k φ)

lemma J_energy_bound (q : ℕ) : ∃ E, ∀ n, ∀ s ∈ Icc 0 D.T₀,
    A.energy q (A.J (εs n) (D.Wn n s)) ≤ E := by
  obtain ⟨CJ, hCJ⟩ := J_energy_le A q
  obtain ⟨B, hB⟩ := D.Wen q
  refine ⟨|CJ| * |B|, fun n s hs => ?_⟩
  have h1 := hCJ (εs_pos n) (εs_le_one n) _ (D.Wn_smooth n hs)
  have h2 : A.energy q (D.Wn n s) ≤ B := hB _ (εs_mem n) s hs
  have h3 := energy_nonneg A q (D.Wn n s)
  calc _ ≤ CJ * A.energy q (D.Wn n s) := h1
    _ ≤ |CJ| * A.energy q (D.Wn n s) := mul_le_mul_of_nonneg_right (le_abs_self _) h3
    _ ≤ |CJ| * |B| := mul_le_mul_of_nonneg_left (h2.trans (le_abs_self _)) (abs_nonneg _)

lemma Jn_smooth (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T₀) : A.Smooth (A.J (εs n) (D.Wn n s)) :=
  J_smooth A (εs_pos n) _ (D.Wn_cont n hs)

lemma Jn_cont (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 D.T₀) : Continuous (A.J (εs n) (D.Wn n s)) :=
  J_continuous A (εs_pos n) _ (D.Wn_cont n hs)

/-- Uniform bounds for `J_n W_n` and its first two chart derivatives. -/
lemma Jn_bounds : ∃ R β, 0 ≤ R ∧ 0 ≤ β ∧ ∀ n, ∀ s ∈ Icc 0 D.T₀,
    (∀ y, |A.J (εs n) (D.Wn n s) y| ≤ R) ∧
    ∀ i, ∀ y ∈ tsupport (A.σ i),
      ‖iteratedFDeriv ℝ 1 (A.hat i (A.J (εs n) (D.Wn n s))) (A.ch i y)‖ ≤ β ∧
      ‖iteratedFDeriv ℝ 2 (A.hat i (A.J (εs n) (D.Wn n s))) (A.ch i y)‖ ≤ β := by
  obtain ⟨C0, hC00, hC0⟩ := sup_le_energy A
  obtain ⟨C1, hC10, hC1⟩ := deriv_le_energy A 1
  obtain ⟨C2, hC20, hC2⟩ := deriv_le_energy A 2
  obtain ⟨E2, hE2⟩ := D.J_energy_bound 2
  obtain ⟨E3, hE3⟩ := D.J_energy_bound 3
  obtain ⟨E4, hE4⟩ := D.J_energy_bound 4
  have hb1 : 0 ≤ C1 * Real.sqrt E3 := mul_nonneg hC10 (Real.sqrt_nonneg _)
  have hb2 : 0 ≤ C2 * Real.sqrt E4 := mul_nonneg hC20 (Real.sqrt_nonneg _)
  refine ⟨C0 * Real.sqrt E2, C1 * Real.sqrt E3 + C2 * Real.sqrt E4,
    mul_nonneg hC00 (Real.sqrt_nonneg _), add_nonneg hb1 hb2, fun n s hs => ?_⟩
  have hJs := D.Jn_smooth n hs
  refine ⟨fun y => (hC0 _ hJs y).trans ?_, fun i y hy => ⟨?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE2 n s hs)) hC00
  · refine (hC1 _ hJs i y hy).trans ?_
    have : C1 * Real.sqrt (A.energy (1 + 2) (A.J (εs n) (D.Wn n s))) ≤ C1 * Real.sqrt E3 :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE3 n s hs)) hC10
    linarith
  · refine (hC2 _ hJs i y hy).trans ?_
    have : C2 * Real.sqrt (A.energy (2 + 2) (A.J (εs n) (D.Wn n s))) ≤ C2 * Real.sqrt E4 :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hE4 n s hs)) hC20
    linarith

/-- Uniform bound for the integrands. -/
lemma Gr_bound (hK : A.Smooth K) : ∃ Cb, ∀ n, ∀ s ∈ Icc 0 D.T₀, ∀ x,
    |A.Gr P K k (εs n) (D.Wn n s) x| ≤ Cb := by
  obtain ⟨R, β, hR, hβ, hb⟩ := D.Jn_bounds
  obtain ⟨Cop, hCop0, hCop⟩ := op_bound A P
  obtain ⟨RK, hRK0, hRK⟩ := bound_of_continuous (smooth_continuous A hK)
  obtain ⟨CJ, hCJ⟩ := J_sup_le A
  refine ⟨CJ * (|k| + Real.exp (2 * R) * (Cop * β + RK)), fun n s hs x => ?_⟩
  set g := A.J (εs n) (D.Wn n s) with hgdef
  have hgs : A.Smooth g := D.Jn_smooth n hs
  obtain ⟨hg0, hg12⟩ := hb n s hs
  have hF : ∀ y, |A.Fop P K k g y| ≤ |k| + Real.exp (2 * R) * (Cop * β + RK) := by
    intro y
    unfold Atlas.Fop
    have hop := hCop g hgs β hg12 y
    have hKy := hRK y
    have he : Real.exp (-2 * g y) ≤ Real.exp (2 * R) :=
      Real.exp_le_exp.2 (by linarith [neg_abs_le (g y), hg0 y])
    have hPK : |P.op g y - K y| ≤ Cop * β + RK := (abs_sub _ _).trans (add_le_add hop hKy)
    calc |k + Real.exp (-2 * g y) * (P.op g y - K y)|
        ≤ |k| + Real.exp (-2 * g y) * |P.op g y - K y| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |k| + Real.exp (2 * R) * (Cop * β + RK) :=
          add_le_add le_rfl (mul_le_mul he hPK (abs_nonneg _) (Real.exp_pos _).le)
  exact hCJ (εs_pos n) (εs_le_one n) _ (Fop_continuous A P hK k hgs) _ hF x

/-- Pointwise convergence of the integrands. -/
lemma Gr_tendsto (hK : A.Smooth K) {s : ℝ} (hs : s ∈ Icc 0 D.T₀) (x : M) :
    Tendsto (fun n => A.Gr P K k (εs n) (D.Wn n s) x) atTop (𝓝 (A.Fop P K k (D.w s) x)) := by
  set h := D.w s with hhdef
  have hhs : A.Smooth h := D.w_smooth hs
  have hhc : Continuous h := D.w_cont hs
  obtain ⟨R, β, hR, hβ, hb⟩ := D.Jn_bounds
  obtain ⟨Cop, hCop0, hCop⟩ := op_bound A P
  obtain ⟨CJ, hCJ⟩ := J_sup_le A
  obtain ⟨CS, hCS⟩ := J_sub_sq_le A
  obtain ⟨CI, hCI0, hCI⟩ := integral_abs_le A
  obtain ⟨B1, hB1⟩ := D.Wen 1
  obtain ⟨cw, hcw, -⟩ := D.w_spec
  obtain ⟨Rh, hRh0, hRh⟩ := bound_of_continuous hhc
  obtain ⟨Q, hQ0, hQ⟩ := bound_of_continuous
    ((op_continuous A P hhs).sub (smooth_continuous A hK))
  -- the `L²` smallness
  set a : ℕ → ℝ := fun n => 2 * (|CS| * εs n ^ 2 * |B1|) +
    2 * (CI * (|cw| * Real.sqrt (Real.sqrt (εs n))) ^ 2) with hadef
  have ha : Tendsto a atTop (𝓝 0) := by
    have h1 := tendsto_εs
    have h2 := tendsto_sqrt_sqrt tendsto_εs
    simp only [Real.sqrt_zero] at h2
    have := ((((h1.pow 2).const_mul |CS|).mul_const |B1|).const_mul 2).add
      ((((h2.const_mul |cw|).pow 2).const_mul CI).const_mul 2)
    simpa [hadef] using this
  have hsmall : ∀ q : ℕ, ∃ E, ∀ n, ∀ i, ∀ y ∈ tsupport (A.σ i),
      ‖iteratedFDeriv ℝ q (A.hat i (A.J (εs n) (D.Wn n s) - h)) (A.ch i y)‖ ≤
        E * Real.sqrt (Real.sqrt (a n)) := by
    intro q
    obtain ⟨C, hC0, hC⟩ := deriv_le_interp A q
    obtain ⟨EJ, hEJ⟩ := D.J_energy_bound (2 * (q + 2))
    refine ⟨C * Real.sqrt (Real.sqrt (2 * |EJ| + 2 * A.energy (2 * (q + 2)) h)),
      fun n i y hy => ?_⟩
    set g := A.J (εs n) (D.Wn n s) with hgdef
    have hgs : A.Smooth g := D.Jn_smooth n hs
    have hgc : Continuous g := D.Jn_cont n hs
    refine (hC _ (smooth_sub A hgs hhs) (hgc.sub hhc) i y hy).trans ?_
    have hI : A.integral ((g - h) ^ 2) ≤ a n := by
      have e : g - h = (g - D.Wn n s) + (D.Wn n s - h) := by abel
      rw [e]
      refine (integral_sq_add_le A (hgc.sub (D.Wn_cont n hs)) ((D.Wn_cont n hs).sub hhc)).trans ?_
      have i1 : A.integral ((g - D.Wn n s) ^ 2) ≤ |CS| * εs n ^ 2 * |B1| := by
        refine (hCS (εs_pos n) (εs_le_one n) _ (D.Wn_smooth n hs)).trans ?_
        have hB := hB1 _ (εs_mem n) s hs
        have hE1 := energy_nonneg A 1 (D.Wn n s)
        have hε2 : 0 ≤ εs n ^ 2 := sq_nonneg _
        calc CS * εs n ^ 2 * A.energy 1 (D.Wn n s)
            ≤ |CS| * εs n ^ 2 * A.energy 1 (D.Wn n s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hε2) hE1
          _ ≤ |CS| * εs n ^ 2 * |B1| :=
              mul_le_mul_of_nonneg_left (hB.trans (le_abs_self _)) (by positivity)
      have i2 : A.integral ((D.Wn n s - h) ^ 2) ≤
          CI * (|cw| * Real.sqrt (Real.sqrt (εs n))) ^ 2 := by
        refine (le_abs_self _).trans (hCI _ (((D.Wn_cont n hs).sub hhc).pow 2) _ (fun y => ?_))
        simp only [Pi.pow_apply, Pi.sub_apply]
        rw [abs_of_nonneg (sq_nonneg _)]
        have h' : |D.Wn n s y - h y| ≤ |cw| * Real.sqrt (Real.sqrt (εs n)) :=
          (hcw n s hs y).trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _))
        calc (D.Wn n s y - h y) ^ 2 = |D.Wn n s y - h y| ^ 2 := (sq_abs _).symm
          _ ≤ _ := by gcongr
      simp only [hadef]
      linarith
    have hE : A.energy (2 * (q + 2)) (g - h) ≤ 2 * |EJ| + 2 * A.energy (2 * (q + 2)) h := by
      have := energy_sub_le A (2 * (q + 2)) hgs hhs
      have := hEJ n s hs
      have := le_abs_self EJ
      linarith
    have hI0 : 0 ≤ A.integral ((g - h) ^ 2) := integral_nonneg A _ (fun y => sq_nonneg _)
    calc C * Real.sqrt (Real.sqrt (A.integral ((g - h) ^ 2))) *
          Real.sqrt (Real.sqrt (A.energy (2 * (q + 2)) (g - h)))
        ≤ C * Real.sqrt (Real.sqrt (a n)) *
          Real.sqrt (Real.sqrt (2 * |EJ| + 2 * A.energy (2 * (q + 2)) h)) := by gcongr
      _ = _ := by ring
  obtain ⟨E0, hE0⟩ := hsmall 0
  obtain ⟨E1, hE1⟩ := hsmall 1
  obtain ⟨E2, hE2⟩ := hsmall 2
  set b : ℕ → ℝ := fun n => Real.sqrt (Real.sqrt (a n)) with hbdef
  have hbt : Tendsto b atTop (𝓝 0) := by
    have := tendsto_sqrt_sqrt ha
    simpa using this
  set R' := max R Rh with hR'def
  set γ : ℕ → ℝ := fun n => Real.exp (2 * R') * (2 * (|E0| * b n) *
    (Q + Cop * ((|E1| + |E2|) * b n)) + Cop * ((|E1| + |E2|) * b n)) with hγdef
  have hγ : Tendsto γ atTop (𝓝 0) := by
    have hb1 := hbt.const_mul |E0|
    have hb2 := hbt.const_mul (|E1| + |E2|)
    have := (((hb1.const_mul 2).mul ((hb2.const_mul Cop).const_add Q)).add
      (hb2.const_mul Cop)).const_mul (Real.exp (2 * R'))
    simpa [hγdef] using this
  have hFop : ∀ n, ∀ y, |A.Fop P K k (A.J (εs n) (D.Wn n s)) y - A.Fop P K k h y| ≤ γ n := by
    intro n y
    set g := A.J (εs n) (D.Wn n s) with hgdef
    have hgs : A.Smooth g := D.Jn_smooth n hs
    obtain ⟨hg0, -⟩ := hb n s hs
    have hbn : 0 ≤ b n := Real.sqrt_nonneg _
    have d0 : |g y - h y| ≤ |E0| * b n := by
      obtain ⟨i, hi⟩ := exists_sigma_ne A y
      have hy := mem_tsupport_of_ne A hi
      have := hE0 n i y hy
      rw [norm_iteratedFDeriv_zero, hat_apply_ch A _ (mem_source_of_tsupport A hy),
        Real.norm_eq_abs] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hbn)
    have d1 : |P.op g y - P.op h y| ≤ Cop * ((|E1| + |E2|) * b n) := by
      rw [← op_sub A P hgs hhs]
      refine hCop _ (smooth_sub A hgs hhs) _ (fun i z hz => ⟨?_, ?_⟩) y
      · refine (hE1 n i z hz).trans ?_
        have := le_abs_self E1
        have := abs_nonneg E2
        nlinarith
      · refine (hE2 n i z hz).trans ?_
        have := le_abs_self E2
        have := abs_nonneg E1
        nlinarith
    exact Fop_sub_le A P K k y ((hg0 y).trans (le_max_left _ _))
      ((hRh y).trans (le_max_right _ _)) (hQ y) d0 d1
  have hJd : ∀ n, |A.Gr P K k (εs n) (D.Wn n s) x - A.J (εs n) (A.Fop P K k h) x| ≤
      CJ * γ n := by
    intro n
    set g := A.J (εs n) (D.Wn n s) with hgdef
    have hgs : A.Smooth g := D.Jn_smooth n hs
    have hlin := J_linear A (εs n) (A.Fop P K k g) (A.Fop P K k h) (-1)
    have e : A.Gr P K k (εs n) (D.Wn n s) x - A.J (εs n) (A.Fop P K k h) x =
        A.J (εs n) (A.Fop P K k g + (-1 : ℝ) • A.Fop P K k h) x := by
      rw [hlin]
      simp only [Atlas.Gr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hgdef]
      ring
    rw [e]
    refine hCJ (εs_pos n) (εs_le_one n) _ ((Fop_continuous A P hK k hgs).add
      ((Fop_continuous A P hK k hhs).const_smul _)) (γ n) (fun y => ?_) x
    have := hFop n y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [show A.Fop P K k g y + -1 * A.Fop P K k h y = A.Fop P K k g y - A.Fop P K k h y by ring]
    exact this
  have hJt : Tendsto (fun n => A.J (εs n) (A.Fop P K k h) x) atTop (𝓝 (A.Fop P K k h x)) :=
    ((J_tendsto A _ (Fop_continuous A P hK k hhs)).tendsto_at x).comp tendsto_εs_within
  have h1 : Tendsto (fun n => A.Gr P K k (εs n) (D.Wn n s) x -
      A.J (εs n) (A.Fop P K k h) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hγ.const_mul CJ)
    rw [Real.norm_eq_abs]
    exact hJd n
  have := h1.add hJt
  simpa using this

/-- Continuity in time of the integrands. -/
lemma Gr_continuousOn (hK : A.Smooth K) (n : ℕ) (x : M) :
    ContinuousOn (fun s => A.Gr P K k (εs n) (D.Wn n s) x) (Icc 0 D.T₀) := by
  obtain ⟨R, β, hR, hβ, hb⟩ := D.Jn_bounds
  obtain ⟨Cop, hCop0, hCop⟩ := op_bound A P
  obtain ⟨CJ, hCJ⟩ := J_sup_le A
  obtain ⟨Cd1, hCd1⟩ := J_deriv_le A (εs_pos n) 1
  obtain ⟨Cd2, hCd2⟩ := J_deriv_le A (εs_pos n) 2
  obtain ⟨RK, hRK0, hRK⟩ := bound_of_continuous (smooth_continuous A hK)
  set Q := Cop * β + RK with hQdef
  set Cd := |Cd1| + |Cd2| with hCddef
  have hCd0 : 0 ≤ Cd := by positivity
  set L := |CJ| * (Real.exp (2 * R) * (2 * |CJ| * (Q + Cop * Cd) + Cop * Cd)) with hLdef
  intro t ht
  have hWt := D.Wcont (εs n) (εs_mem n) t ht
  refine tendsto_of_lip (L := L) (fun η hη hη1 => ?_)
  rw [Metric.tendstoUniformly_iff] at hWt
  filter_upwards [hWt η hη, self_mem_nhdsWithin] with s hs hsI
  set gs := A.J (εs n) (D.Wn n s) with hgsdef
  set gt := A.J (εs n) (D.Wn n t) with hgtdef
  set u := D.Wn n s - D.Wn n t with hudef
  have hu : Continuous u := (D.Wn_cont n hsI).sub (D.Wn_cont n ht)
  have huη : ∀ y, |u y| ≤ η := fun y => by
    have := hs y
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  have hJu : A.J (εs n) u = gs - gt := by
    have := J_linear A (εs n) (D.Wn n s) (D.Wn n t) (-1)
    have e : u = D.Wn n s + (-1 : ℝ) • D.Wn n t := by
      simp only [hudef, neg_one_smul, sub_eq_add_neg]
    rw [e, this]
    simp only [hgsdef, hgtdef, neg_one_smul, sub_eq_add_neg]
  have hgss : A.Smooth gs := D.Jn_smooth n hsI
  have hgts : A.Smooth gt := D.Jn_smooth n ht
  have d0 : ∀ y, |gs y - gt y| ≤ |CJ| * η := fun y => by
    have := hCJ (εs_pos n) (εs_le_one n) u hu η huη y
    rw [hJu] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hη.le)
  have d12 : ∀ i, ∀ z ∈ tsupport (A.σ i),
      ‖iteratedFDeriv ℝ 1 (A.hat i (gs - gt)) (A.ch i z)‖ ≤ Cd * η ∧
      ‖iteratedFDeriv ℝ 2 (A.hat i (gs - gt)) (A.ch i z)‖ ≤ Cd * η := by
    intro i z hz
    rw [← hJu]
    refine ⟨(hCd1 u hu η huη i z hz).trans ?_, (hCd2 u hu η huη i z hz).trans ?_⟩
    · have := le_abs_self Cd1
      have := abs_nonneg Cd2
      nlinarith
    · have := le_abs_self Cd2
      have := abs_nonneg Cd1
      nlinarith
  have d1 : ∀ y, |P.op gs y - P.op gt y| ≤ Cop * (Cd * η) := fun y => by
    rw [← op_sub A P hgss hgts]
    exact hCop _ (smooth_sub A hgss hgts) _ d12 y
  have hQt : ∀ y, |P.op gt y - K y| ≤ Q := fun y =>
    (abs_sub _ _).trans (add_le_add (hCop gt hgts β (hb n t ht).2 y) (hRK y))
  have hQ0 : 0 ≤ Q := add_nonneg (mul_nonneg hCop0 hβ) hRK0
  have hF : ∀ y, |A.Fop P K k gs y - A.Fop P K k gt y| ≤
      Real.exp (2 * R) * (2 * |CJ| * (Q + Cop * Cd) + Cop * Cd) * η := fun y => by
    refine (Fop_sub_le A P K k y ((hb n s hsI).1 y) ((hb n t ht).1 y) (hQt y) (d0 y)
      (d1 y)).trans ?_
    have hCJa := abs_nonneg CJ
    have he := (Real.exp_pos (2 * R)).le
    have h1 : 2 * (|CJ| * η) * (Q + Cop * (Cd * η)) ≤ 2 * |CJ| * (Q + Cop * Cd) * η := by
      have : Cop * (Cd * η) ≤ Cop * Cd := by
        have := mul_le_mul_of_nonneg_left hη1 (mul_nonneg hCop0 hCd0)
        nlinarith
      have h2 : 0 ≤ 2 * (|CJ| * η) := by positivity
      nlinarith
    have h3 : Cop * (Cd * η) = Cop * Cd * η := by ring
    rw [h3]
    have := mul_le_mul_of_nonneg_left (add_le_add_right h1 (Cop * Cd * η)) he
    nlinarith
  have hcont : ∀ v : ℝ, Continuous (A.Fop P K k gs + v • A.Fop P K k gt) := fun v =>
    (Fop_continuous A P hK k hgss).add ((Fop_continuous A P hK k hgts).const_smul _)
  have := hCJ (εs_pos n) (εs_le_one n) _ (hcont (-1))
    (Real.exp (2 * R) * (2 * |CJ| * (Q + Cop * Cd) + Cop * Cd) * η) (fun y => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [show A.Fop P K k gs y + -1 * A.Fop P K k gt y =
        A.Fop P K k gs y - A.Fop P K k gt y by ring]
      exact hF y) x
  rw [J_linear] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  show |A.J (εs n) (A.Fop P K k gs) x - A.J (εs n) (A.Fop P K k gt) x| ≤ L * η
  rw [show A.J (εs n) (A.Fop P K k gs) x - A.J (εs n) (A.Fop P K k gt) x =
    A.J (εs n) (A.Fop P K k gs) x + -1 * A.J (εs n) (A.Fop P K k gt) x by ring]
  refine this.trans ?_
  rw [hLdef]
  have hX : 0 ≤ Real.exp (2 * R) * (2 * |CJ| * (Q + Cop * Cd) + Cop * Cd) := by positivity
  have := mul_le_mul_of_nonneg_right (le_abs_self CJ) (mul_nonneg hX hη.le)
  linarith

/-- Step 4: the integral equation of the limit. -/
lemma w_integral_eq (hK : A.Smooth K) {t : ℝ} (ht : t ∈ Icc 0 D.T₀) (x : M) :
    D.w t x = φ x + ∫ s in (0 : ℝ)..t, A.Fop P K k (D.w s) x := by
  obtain ⟨cw, -, hw⟩ := D.w_spec
  obtain ⟨Cb, hCb⟩ := D.Gr_bound hK
  have hsub : Set.uIoc 0 t ⊆ Icc 0 D.T₀ := by
    rw [uIoc_of_le ht.1]
    exact fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩
  have hlim : Tendsto (fun n => ∫ s in (0 : ℝ)..t, A.Gr P K k (εs n) (D.Wn n s) x) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, A.Fop P K k (D.w s) x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Cb) ?_ ?_
      intervalIntegrable_const ?_
    · exact Eventually.of_forall fun n =>
        ((D.Gr_continuousOn hK n x).mono hsub).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun n => ae_of_all _ fun s hs => by
        rw [Real.norm_eq_abs]
        exact hCb n s (hsub hs) x
    · exact ae_of_all _ fun s hs => D.Gr_tendsto hK (hsub hs) x
  have h2 : Tendsto (fun n => D.Wn n t x) atTop
      (𝓝 (φ x + ∫ s in (0 : ℝ)..t, A.Fop P K k (D.w s) x)) := by
    have : (fun n => D.Wn n t x) =
        fun n => φ x + ∫ s in (0 : ℝ)..t, A.Gr P K k (εs n) (D.Wn n s) x := by
      funext n
      exact D.Wint _ (εs_mem n) t ht x
    rw [this]
    exact hlim.const_add _
  exact tendsto_nhds_unique (hw t ht x) h2

end RegData

end CoreB2

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
