import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Defs
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1M

/-!
# The `L²` difference estimate in a chart (helpers for `l2_diff`, part a)

Vector version of o071's `An/CoreB1L2.lean` (namespace `Sys.B1L2`).

* `absorb`, `sum_absorb`: the absorption (AM-GM and Cauchy–Schwarz) inequalities, summed over
  the components;
* `l2_chart P L`: for `V W : Fin N → Rn d → ℝ` smooth on the target of chart `i` with
  `∑ β, Sd 2 (V β) z ≤ L`, `∑ β, Sd 2 (W β) z ≤ L` on `Kc A i`,
  `∑ α, ∫ wgt_i (V α - W α) (Ff V α - Ff W α) ≤ C ∑ α, ∫_{Kc A i} (V α - W α)²`
  (integration by parts of the principal part `a(z, V) ∂∂ (V α - W α)`, uniform ellipticity,
  absorption of the first-order terms).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1L2

open B1

/-- AM-GM in the form used for the absorption of the first-order terms. -/
theorem absorb {m K X S G Q P : ℝ} (hm : 0 < m) (hG : 0 ≤ G) (hQ : 0 ≤ Q) (hP : 0 ≤ P)
    (hGQ : G ^ 2 ≤ P * Q) :
    K * X * S * G ≤ m * X ^ 2 * Q + K ^ 2 * P / (4 * m) * S ^ 2 := by
  rcases hP.lt_or_eq with hP' | hP'
  · have h1 : 4 * m * P * (K * X * S * G) ≤
        4 * m ^ 2 * X ^ 2 * G ^ 2 + K ^ 2 * P ^ 2 * S ^ 2 := by
      nlinarith [sq_nonneg (2 * m * X * G - K * P * S)]
    have h2 : 4 * m ^ 2 * X ^ 2 * G ^ 2 ≤ 4 * m ^ 2 * X ^ 2 * (P * Q) :=
      mul_le_mul_of_nonneg_left hGQ (by positivity)
    have h3 : 4 * m * P * (m * X ^ 2 * Q + K ^ 2 * P / (4 * m) * S ^ 2) =
        4 * m ^ 2 * X ^ 2 * (P * Q) + K ^ 2 * P ^ 2 * S ^ 2 := by
      field_simp
    have h4 : 0 < 4 * m * P := by positivity
    exact le_of_mul_le_mul_left (by linarith) h4
  · subst hP'
    have hG0 : G = 0 := by nlinarith
    subst hG0
    have : 0 ≤ m * X ^ 2 * Q := by positivity
    simp only [mul_zero, zero_div, zero_mul, add_zero]
    exact this

theorem sum_sq_abs_le {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ β, |f β|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ β, f β ^ 2 := by
  have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun β => |f β|)
  simpa [sq_abs] using this

/-- The absorption inequality, summed over the components. -/
theorem sum_absorb {N d : ℕ} (x : Fin N → ℝ) (ξ : Fin N → Fin d → ℝ) (T : Fin N → ℝ)
    {X m K K4 : ℝ} (hm : 0 < m) (hK4 : 0 ≤ K4)
    (hT : ∀ α, T α ≤ -(m * X ^ 2 * ∑ c, ξ α c ^ 2) + K * X * |x α| * ∑ β, ∑ c, |ξ β c| +
      K4 * |x α| * ∑ β, |x β|) :
    ∑ α, T α ≤ (K ^ 2 * ((N : ℝ) * d) / (4 * m) * N + K4 * N) * ∑ α, x α ^ 2 := by
  set S := ∑ β, |x β| with hS
  set G := ∑ β, ∑ c, |ξ β c| with hG
  set Q := ∑ β, ∑ c, ξ β c ^ 2 with hQ
  set Y := ∑ α, x α ^ 2 with hY
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hSY : S ^ 2 ≤ N * Y := by
    have := sum_sq_abs_le x
    simpa using this
  have hGQ : G ^ 2 ≤ ((N : ℝ) * d) * Q := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun β => ∑ c, |ξ β c|)
    have h2 : ∀ β, (∑ c, |ξ β c|) ^ 2 ≤ d * ∑ c, ξ β c ^ 2 := fun β => by
      have := sum_sq_abs_le (ξ β)
      simpa using this
    have h3 : ∑ β, (∑ c, |ξ β c|) ^ 2 ≤ ∑ β, (d : ℝ) * ∑ c, ξ β c ^ 2 :=
      Finset.sum_le_sum fun β _ => h2 β
    rw [← Finset.mul_sum] at h3
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    calc G ^ 2 ≤ N * ∑ β, (∑ c, |ξ β c|) ^ 2 := h1
      _ ≤ N * (d * Q) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg N)
      _ = (N * d) * Q := by ring
  have hsum : ∑ α, T α ≤ -(m * X ^ 2 * Q) + K * X * S * G + K4 * S ^ 2 := by
    refine (Finset.sum_le_sum fun α _ => hT α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have e1 : ∑ α, m * X ^ 2 * ∑ c, ξ α c ^ 2 = m * X ^ 2 * Q := by rw [Finset.mul_sum]
    have e2 : ∑ α, K * X * |x α| * G = K * X * S * G := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have e3 : ∑ α, K4 * |x α| * S = K4 * S ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ← hS]; ring
    rw [e1, e2, e3]
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hab := absorb (K := K) (X := X) (S := S) hm hG0 hQ0 (by positivity) hGQ
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h5 : K ^ 2 * ((N : ℝ) * d) / (4 * m) * S ^ 2 ≤ K ^ 2 * ((N : ℝ) * d) / (4 * m) * (N * Y) :=
    mul_le_mul_of_nonneg_left hSY (by positivity)
  have h6 : K4 * S ^ 2 ≤ K4 * (N * Y) := mul_le_mul_of_nonneg_left hSY hK4
  calc ∑ α, T α ≤ -(m * X ^ 2 * Q) + K * X * S * G + K4 * S ^ 2 := hsum
    _ ≤ K ^ 2 * ((N : ℝ) * d) / (4 * m) * (N * Y) + K4 * (N * Y) := by linarith
    _ = (K ^ 2 * ((N : ℝ) * d) / (4 * m) * N + K4 * N) * Y := by ring

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

/-- The `L²` difference estimate in a chart: integration by parts of the principal part of the
difference and absorption of the first-order terms (summed over the components). -/
theorem l2_chart (P : QOp A N) (L : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ i, ∀ V W : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) (A.ch i).target) →
      (∀ β, ContDiffOn ℝ ∞ (W β) (A.ch i).target) →
      (∀ z ∈ Kc A i, ∑ β, Sd 2 (V β) z ≤ L) → (∀ z ∈ Kc A i, ∑ β, Sd 2 (W β) z ≤ L) →
      ∑ α, ∫ z, wgt A i (fun _ => 1) z * ((V α z - W α z) *
        (Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z)) ≤
      C * ∑ α, ∫ z, (Kc A i).indicator (fun z => (V α z - W α z) ^ 2) z := by
  obtain ⟨Bs, hBs0, hBs⟩ := fin_bound (fun i B => ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (sh A i) z ≤ B)
    (fun i B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
    (fun i => by
      obtain ⟨B, _, h⟩ := bound_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
        (sh_smooth A i) 1
      exact ⟨B, h⟩)
  obtain ⟨lam, hlam, hell⟩ := ellip A P L
  obtain ⟨B0, hB00, hB0⟩ := coef_bd_chart A P L
  obtain ⟨CT, hCT0, hCT⟩ := coef_tame_chart A P 2 L
  obtain ⟨C1, hC10, hC1⟩ := Fdiff_pt_chart A P L
  have hL'0 : 0 ≤ |L| := abs_nonneg L
  have hB10 : 0 ≤ CT * (1 + |L|) := by positivity
  have hC20 : 0 ≤ 2 * Bs * B0 + CT * (1 + |L|) := by positivity
  have hK0 : 0 ≤ (d : ℝ) * (2 * Bs * B0 + CT * (1 + |L|)) + C1 := by positivity
  refine ⟨((d : ℝ) * (2 * Bs * B0 + CT * (1 + |L|)) + C1) ^ 2 * ((N : ℝ) * d) / (4 * lam) * N +
    C1 * N, by positivity, ?_⟩
  intro i V W hV hW hVl hWl
  have hT : IsOpen (A.ch i).target := (A.ch i).open_target
  have hom : ContDiff ℝ ∞ (wgt A i (fun _ => 1)) := wgt_smooth A contDiffOn_const
  have hom0 : ∀ z, z ∉ Kc A i → wgt A i (fun _ => 1) z = 0 := fun z hz => wgt_zero A _ hz
  have ha : ∀ c e, ContDiffOn ℝ ∞ (Aco (P.a i) V c e) (A.ch i).target :=
    fun c e => Aco_smooth (coef_ok A P i) hV c e
  have hD : ∀ α, ContDiffOn ℝ ∞ (fun y => V α y - W α y) (A.ch i).target :=
    fun α => (hV α).sub (hW α)
  have hD1 : ∀ α c, ContDiffOn ℝ ∞ (pd (eb c) (fun y => V α y - W α y)) (A.ch i).target :=
    fun α c => pd_contDiffOn hT (hD α) _
  have hint : ∀ h : Rn d → ℝ, ContinuousOn h (A.ch i).target → (∀ z, z ∉ Kc A i → h z = 0) →
      Integrable h :=
    fun h hc h0 => integrable_of_on hT (Kc_compact A i) (Kc_sub A i) hc h0
  -- the remainder of the difference
  set Rm : Fin N → Rn d → ℝ := fun α z =>
    Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z -
      ∑ c, ∑ e, Aco (P.a i) V c e z * pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z
    with hRm
  have hRms : ∀ α, ContDiffOn ℝ ∞ (Rm α) (A.ch i).target := fun α =>
    ((Ff_contDiffOn hT (coef_ok A P i) hV α).sub (Ff_contDiffOn hT (coef_ok A P i) hW α)).sub
      (ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ =>
        (ha c e).mul (pd_contDiffOn hT (hD1 α e) _))
  set X1 : Fin N → Rn d → ℝ := fun α z => wgt A i (fun _ => 1) z * (V α z - W α z) *
    ∑ c, ∑ e, Aco (P.a i) V c e z * pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z with hX1
  set X2 : Fin N → Rn d → ℝ := fun α z => wgt A i (fun _ => 1) z * ((V α z - W α z) * Rm α z)
    with hX2
  set Y1 : Fin N → Rn d → ℝ := fun α z =>
    -(wgt A i (fun _ => 1) z * ∑ c, ∑ e, Aco (P.a i) V c e z *
        pd (eb c) (fun y => V α y - W α y) z * pd (eb e) (fun y => V α y - W α y) z) -
      ∑ c, ∑ e, pd (eb c) (fun y => wgt A i (fun _ => 1) y * Aco (P.a i) V c e y) z *
        (V α z - W α z) * pd (eb e) (fun y => V α y - W α y) z with hY1
  have hc0 : ∀ c e z, z ∉ Kc A i → wgt A i (fun _ => 1) z * Aco (P.a i) V c e z = 0 :=
    fun c e z hz => by rw [hom0 z hz, zero_mul]
  have iX1 : ∀ α, Integrable (X1 α) := by
    intro α
    apply hint
    · exact ((hom.contDiffOn.mul (hD α)).mul (ContDiffOn.sum fun c _ => ContDiffOn.sum
        fun e _ => (ha c e).mul (pd_contDiffOn hT (hD1 α e) _))).continuousOn
    · intro z hz; simp only [X1, hom0 z hz, zero_mul]
  have iX2 : ∀ α, Integrable (X2 α) := by
    intro α
    apply hint
    · exact (hom.contDiffOn.mul ((hD α).mul (hRms α))).continuousOn
    · intro z hz; simp only [X2, hom0 z hz, zero_mul]
  have hY10 : ∀ α z, z ∉ Kc A i → Y1 α z = 0 := by
    intro α z hz
    simp only [Y1, hom0 z hz, zero_mul, neg_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun e _ => ?_
    rw [pd_zero_of_not_mem (Kc_compact A i).isClosed (hc0 c e) hz]
    ring
  have iY1 : ∀ α, Integrable (Y1 α) := by
    intro α
    apply hint _ _ (hY10 α)
    have hcs : ∀ c e, ContDiffOn ℝ ∞ (fun y => wgt A i (fun _ => 1) y * Aco (P.a i) V c e y)
        (A.ch i).target := fun c e => hom.contDiffOn.mul (ha c e)
    exact ((hom.contDiffOn.mul (ContDiffOn.sum fun c _ => ContDiffOn.sum
      fun e _ => ((ha c e).mul (hD1 α c)).mul (hD1 α e))).neg.sub
      (ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ =>
        ((pd_contDiffOn hT (hcs c e) _).mul (hD α)).mul (hD1 α e))).continuousOn
  have hibp : ∀ α, ∫ z, X1 α z = ∫ z, Y1 α z := fun α =>
    ell_ibp hT (Kc_compact A i) (Kc_sub A i) hom hom0 ha (hD α)
  have hsplit : ∀ α, ∫ z, wgt A i (fun _ => 1) z * ((V α z - W α z) *
      (Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z)) = ∫ z, (Y1 α z + X2 α z) := by
    intro α
    calc ∫ z, wgt A i (fun _ => 1) z * ((V α z - W α z) *
          (Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z))
        = ∫ z, (X1 α z + X2 α z) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          simp only [X1, X2, Rm]
          ring
      _ = (∫ z, X1 α z) + ∫ z, X2 α z := MeasureTheory.integral_add (iX1 α) (iX2 α)
      _ = (∫ z, Y1 α z) + ∫ z, X2 α z := by rw [hibp α]
      _ = ∫ z, (Y1 α z + X2 α z) := (MeasureTheory.integral_add (iY1 α) (iX2 α)).symm
  have iI : ∀ α, Integrable (fun z => (Kc A i).indicator (fun z => (V α z - W α z) ^ 2) z) := by
    intro α
    apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
    exact ContinuousOn.integrableOn_compact (Kc_compact A i)
      (((hD α).continuousOn.pow 2).mono (Kc_sub A i))
  -- the pointwise bound
  have hpt : ∀ z, ∑ α, (Y1 α z + X2 α z) ≤
      (((d : ℝ) * (2 * Bs * B0 + CT * (1 + |L|)) + C1) ^ 2 * ((N : ℝ) * d) / (4 * lam) * N +
        C1 * N) * ∑ α, (Kc A i).indicator (fun z => (V α z - W α z) ^ 2) z := by
    intro z
    by_cases hzK : z ∈ Kc A i
    swap
    · have h0 : ∀ α, Y1 α z + X2 α z = 0 := fun α => by
        rw [hY10 α z hzK]; simp only [X2, hom0 z hzK, zero_mul, add_zero]
      simp only [h0, Finset.sum_const_zero, Set.indicator_of_notMem hzK, mul_zero, le_refl]
    have hzT : z ∈ (A.ch i).target := Kc_sub A i hzK
    simp only [Set.indicator_of_mem hzK]
    have hVz : ∀ β, |V β z| ≤ L := fun β => (abs_le_SdV 2 V z β).trans (hVl z hzK)
    have hom_z : wgt A i (fun _ => 1) z = |sh A i z| ^ 2 := by rw [wgt_eq A _ hzT, sq_abs, mul_one]
    have hX0 : 0 ≤ |sh A i z| := abs_nonneg _
    have hX1 : |sh A i z| ≤ 1 := sh_abs_le_one A i z
    have hXX : |sh A i z| ^ 2 ≤ |sh A i z| := by nlinarith
    have hXX1 : |sh A i z| ^ 2 ≤ 1 := by nlinarith
    refine sum_absorb (X := |sh A i z|) (fun α => V α z - W α z)
      (fun α c => pd (eb c) (fun y => V α y - W α y) z) (fun α => Y1 α z + X2 α z) hlam hC10
      (fun α => ?_)
    -- notation
    have hGa : ∑ c, |pd (eb c) (fun y => V α y - W α y) z| ≤
        ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z| :=
      Finset.single_le_sum (f := fun β => ∑ c, |pd (eb c) (fun y => V β y - W β y) z|)
        (fun β _ => Finset.sum_nonneg fun c _ => abs_nonneg _) (Finset.mem_univ α)
    have hG0 : 0 ≤ ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z| :=
      Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun c _ => abs_nonneg _
    have hS0 : 0 ≤ ∑ β, |V β z - W β z| := Finset.sum_nonneg fun β _ => abs_nonneg _
    -- the dissipative term
    have hq : lam * ∑ c, pd (eb c) (fun y => V α y - W α y) z ^ 2 ≤
        ∑ c, ∑ e, Aco (P.a i) V c e z * pd (eb c) (fun y => V α y - W α y) z *
          pd (eb e) (fun y => V α y - W α y) z :=
      hell i z hzK (fun β => V β z) hVz (fun c => pd (eb c) (fun y => V α y - W α y) z)
    have h1 : -(wgt A i (fun _ => 1) z * ∑ c, ∑ e, Aco (P.a i) V c e z *
        pd (eb c) (fun y => V α y - W α y) z * pd (eb e) (fun y => V α y - W α y) z) ≤
        -(lam * |sh A i z| ^ 2 * ∑ c, pd (eb c) (fun y => V α y - W α y) z ^ 2) := by
      rw [hom_z]
      have := mul_le_mul_of_nonneg_left hq (sq_nonneg |sh A i z|)
      linarith
    -- the derivative of the weighted coefficient
    have hp : ∀ c e, |pd (eb c) (fun y => wgt A i (fun _ => 1) y * Aco (P.a i) V c e y) z| ≤
        |sh A i z| * (2 * Bs * B0 + CT * (1 + |L|)) := by
      intro c e
      have h0' : |(fun _ => (1 : ℝ)) z * Aco (P.a i) V c e z| ≤ B0 := by
        rw [one_mul]; exact hB0 i z hzK (fun β => V β z) hVz c e
      have e1 : (fun y => (fun _ => (1 : ℝ)) y * Aco (P.a i) V c e y) = Aco (P.a i) V c e := by
        funext y; exact one_mul _
      have h1' : nD 1 (fun y => (fun _ => (1 : ℝ)) y * Aco (P.a i) V c e y) z ≤
          CT * (1 + |L|) := by
        rw [e1]
        refine (hCT i V hV z hzK (hVl z hzK) 1 (by norm_num) c e).trans ?_
        have : ∑ β, Sd 1 (V β) z ≤ |L| :=
          ((SdV_mono (by norm_num) V z).trans (hVl z hzK)).trans (le_abs_self L)
        gcongr
      exact cut_bound A i (ρ := fun _ => 1) (V := Aco (P.a i) V c e) contDiffOn_const (ha c e)
        hzK c (hBs i z hzK 1 le_rfl) h0' h1' hBs0 hB00
    have h2 : |∑ c, ∑ e, pd (eb c) (fun y => wgt A i (fun _ => 1) y * Aco (P.a i) V c e y) z *
        (V α z - W α z) * pd (eb e) (fun y => V α y - W α y) z| ≤
        d * (2 * Bs * B0 + CT * (1 + |L|)) * |sh A i z| * |V α z - W α z| *
          ∑ e, |pd (eb e) (fun y => V α y - W α y) z| :=
      sum_abs_bound hp
    have h2' : d * (2 * Bs * B0 + CT * (1 + |L|)) * |sh A i z| * |V α z - W α z| *
          ∑ e, |pd (eb e) (fun y => V α y - W α y) z| ≤
        d * (2 * Bs * B0 + CT * (1 + |L|)) * |sh A i z| * |V α z - W α z| *
          ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z| :=
      mul_le_mul_of_nonneg_left hGa (by positivity)
    -- the remainder
    have hR : |Rm α z| ≤ C1 * ∑ β, (|V β z - W β z| +
        ∑ c, |pd (eb c) (fun y => V β y - W β y) z|) :=
      hC1 i V W hV hW z hzK (hVl z hzK) (hWl z hzK) α
    rw [Finset.sum_add_distrib] at hR
    have h3 : X2 α z ≤ C1 * |sh A i z| * |V α z - W α z| *
          ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z| +
        C1 * |V α z - W α z| * ∑ β, |V β z - W β z| := by
      have e : X2 α z = |sh A i z| ^ 2 * ((V α z - W α z) * Rm α z) := by
        simp only [X2]; rw [hom_z]
      rw [e]
      have h4 : (V α z - W α z) * Rm α z ≤ |V α z - W α z| * (C1 *
          (∑ β, |V β z - W β z| + ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z|)) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg |sh A i z|)
      have h6 : |sh A i z| ^ 2 * (C1 * |V α z - W α z| *
          ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z|) ≤
          |sh A i z| * (C1 * |V α z - W α z| *
          ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z|) :=
        mul_le_mul_of_nonneg_right hXX (by positivity)
      have h7 : |sh A i z| ^ 2 * (C1 * |V α z - W α z| * ∑ β, |V β z - W β z|) ≤
          1 * (C1 * |V α z - W α z| * ∑ β, |V β z - W β z|) :=
        mul_le_mul_of_nonneg_right hXX1 (by positivity)
      nlinarith
    have hY : Y1 α z ≤ -(lam * |sh A i z| ^ 2 * ∑ c, pd (eb c) (fun y => V α y - W α y) z ^ 2) +
        d * (2 * Bs * B0 + CT * (1 + |L|)) * |sh A i z| * |V α z - W α z| *
          ∑ β, ∑ c, |pd (eb c) (fun y => V β y - W β y) z| := by
      simp only [Y1]
      have := neg_abs_le (∑ c, ∑ e, pd (eb c) (fun y => wgt A i (fun _ => 1) y *
        Aco (P.a i) V c e y) z * (V α z - W α z) * pd (eb e) (fun y => V α y - W α y) z)
      linarith
    nlinarith
  calc ∑ α, ∫ z, wgt A i (fun _ => 1) z * ((V α z - W α z) *
        (Ff (P.a i) (P.b i) V α z - Ff (P.a i) (P.b i) W α z))
      = ∑ α, ∫ z, (Y1 α z + X2 α z) := Finset.sum_congr rfl fun α _ => hsplit α
    _ = ∫ z, ∑ α, (Y1 α z + X2 α z) :=
        (MeasureTheory.integral_finsetSum _ fun α _ => (iY1 α).add (iX2 α)).symm
    _ ≤ ∫ z, (((d : ℝ) * (2 * Bs * B0 + CT * (1 + |L|)) + C1) ^ 2 * ((N : ℝ) * d) / (4 * lam) *
          N + C1 * N) * ∑ α, (Kc A i).indicator (fun z => (V α z - W α z) ^ 2) z :=
        MeasureTheory.integral_mono
          (MeasureTheory.integrable_finsetSum _ fun α _ => (iY1 α).add (iX2 α))
          ((MeasureTheory.integrable_finsetSum _ fun α _ => iI α).const_mul _) hpt
    _ = _ := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ fun α _ => iI α]

end B1L2
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
