import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1L2a

/-!
# The `L²` difference inequality: assembly (helpers for `l2_diff`, part b)

Vector version of o071's `An/CoreB1L2b.lean` (namespace `Sys.B1L2`).

* `energy_le_const`, `F_energy1`: `energy 1 (P.op w α) ≤ C` when `∑ β, energy (n₀ d) (w β) ≤ R`;
* `Fdiff_l2`: `∫ (P.op v α - P.op w α)² ≤ C ∑ β, energy 2 (v β - w β)`;
* `J_sub_fun`, `energy_J_le'`, `J_piece` (`∫ (J_ε h - h)² = O(ε)`), `J_two_piece`
  (`energy 2 (J_ε g - J_δ g) = O(ε + δ)`, by interpolation);
* `int_chart_form`: the integrand of the main term read in a chart;
* `l2_main R`: the `L²` difference inequality with a constant depending on a bound `R` of the
  low energies (`venergy (n₀ d)`) of the two tuples.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1L2

open B1

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

theorem energy_le_const {h : M → ℝ} {k : ℕ} {D : ℝ}
    (hD : ∀ i, ∀ z ∈ Kc A i, ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤ D) :
    A.energy k h ≤ D * ∑ i, ∫ z, A.wt i z := by
  unfold Atlas.energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
    ((wt_integrable A i).const_mul D) (Filter.Eventually.of_forall fun z => ?_)
  · exact mul_nonneg (wt_nonneg' A i z) (Finset.sum_nonneg fun j _ => hs2_nonneg _ _ _)
  · show A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤ D * A.wt i z
    by_cases hz : z ∈ Kc A i
    · rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD i z hz) (wt_nonneg' A i z)
    · simp [wt_zero' A i hz]

/-- The first energy of the operator is bounded in terms of the low energy. -/
theorem F_energy1 (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : Fin N → M → ℝ, (∀ β, A.Smooth (w β)) →
      ∑ β, A.energy (n₀ d) (w β) ≤ R → ∀ α, A.energy 1 (P.op w α) ≤ C := by
  obtain ⟨L, hL0, hL⟩ := vlow_bound A hd 3 (n₀ d) (by unfold n₀; omega) R
  obtain ⟨CF, hCF, hF⟩ := F_bound_chart A P 3 L
  have hD1 : 0 ≤ CF * (1 + L) := by positivity
  have hW : 0 ≤ ∑ i, ∫ z, A.wt i z :=
    Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg fun z => wt_nonneg' A i z
  refine ⟨(1 + d) * (CF * (1 + L)) ^ 2 * ∑ i, ∫ z, A.wt i z, by positivity, ?_⟩
  intro w hw hR α
  refine energy_le_const A fun i z hz => ?_
  have hzT := Kc_sub A i hz
  have hlow := hL w hw hR i z hz
  have hm : ∀ m ≤ 1, hs2 m (A.hat i (P.op w α)) z ≤ (d : ℝ) ^ m * (CF * (1 + L)) ^ 2 := by
    intro m hm
    rw [hs2_congr (op_chart_ev A P hP hw i α hzT)]
    have h1 := hF i (fun β => A.hat i (w β)) (fun β => hw β i) z hz hlow α m (by omega)
    have h2 : ∑ β, Sd (m + 2) (A.hat i (w β)) z ≤ L :=
      (SdV_mono (by omega) (fun β => A.hat i (w β)) z).trans hlow
    have h3 : nD m (Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α) z ≤ CF * (1 + L) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hCF)
    have h4 : hs2 m (Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α) z ≤
        (d : ℝ) ^ m * nD m (Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α) z ^ 2 :=
      hs2_le_norm m _ z
    have h6 : nD m (Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α) z ^ 2 ≤ (CF * (1 + L)) ^ 2 :=
      pow_le_pow_left₀ (nD_nonneg _ _ _) h3 2
    exact h4.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have h0 := hm 0 (by norm_num)
  have h1 := hm 1 le_rfl
  simp only [pow_zero, pow_one, one_mul] at h0 h1
  nlinarith

theorem ind_integrable (i : A.ι) {g : Rn d → ℝ} (hg : ContDiffOn ℝ ∞ g (A.ch i).target) (j : ℕ) :
    Integrable (fun z => (Kc A i).indicator (fun z => hs2 j g z) z) := by
  apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
  refine ContinuousOn.integrableOn_compact (Kc_compact A i) ?_
  have : ContinuousOn (fun z => hs2 j g z) (A.ch i).target := by
    unfold hs2
    exact continuousOn_finsetSum _ fun wd _ =>
      ((dw_contDiffOn (A.ch i).open_target hg wd).continuousOn.pow 2)
  exact this.mono (Kc_sub A i)

/-- The `L²` distance of the operator at two tuples is controlled by the second energy of the
difference. -/
theorem Fdiff_l2 (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ v w : Fin N → M → ℝ, (∀ β, A.Smooth (v β)) → (∀ β, A.Smooth (w β)) →
      ∑ β, A.energy (n₀ d) (v β) ≤ R → ∑ β, A.energy (n₀ d) (w β) ≤ R → ∀ α,
      A.integral (fun x => (P.op v α x - P.op w α x) ^ 2) ≤
        C * ∑ β, A.energy 2 (v β - w β) := by
  obtain ⟨L, hL0, hL⟩ := vlow_bound A hd 2 (n₀ d) (by unfold n₀; omega) R
  obtain ⟨C1, hC10, hC1⟩ := Fdiff_full_chart A P L
  obtain ⟨C0, hC0⟩ := chart_sq_le_energy A 0
  obtain ⟨Cc1, hCc1⟩ := chart_sq_le_energy A 1
  obtain ⟨C2, hC2⟩ := chart_sq_le_energy A 2
  set K := C1 ^ 2 * N * (3 * ((d : ℝ) + 1) ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Fintype.card A.ι * (K * (|C0| + |Cc1| + |C2|)), by positivity, ?_⟩
  intro v w hv hw hRv hRw α
  have hvw : ∀ β, A.Smooth (v β - w β) := fun β => smooth_sub A (hv β) (hw β)
  rw [integral_eq_wgt]
  have hper : ∀ i, ∫ z, wgt A i (fun _ => 1) z *
      A.hat i (fun x => (P.op v α x - P.op w α x) ^ 2) z ≤
      K * (|C0| + |Cc1| + |C2|) * ∑ β, A.energy 2 (v β - w β) := by
    intro i
    have hT := (A.ch i).open_target
    have hd' : ∀ β, ContDiffOn ℝ ∞ (A.hat i (v β - w β)) (A.ch i).target := fun β => hvw β i
    have i0 := fun β => ind_integrable A i (hd' β) 0
    have i1 := fun β => ind_integrable A i (hd' β) 1
    have i2 := fun β => ind_integrable A i (hd' β) 2
    have i012 : ∀ β, Integrable (fun z =>
        (Kc A i).indicator (fun z => hs2 0 (A.hat i (v β - w β)) z) z +
        (Kc A i).indicator (fun z => hs2 1 (A.hat i (v β - w β)) z) z +
        (Kc A i).indicator (fun z => hs2 2 (A.hat i (v β - w β)) z) z) :=
      fun β => ((i0 β).add (i1 β)).add (i2 β)
    have hpt : ∀ z, wgt A i (fun _ => 1) z * A.hat i (fun x => (P.op v α x - P.op w α x) ^ 2) z ≤
        K * ∑ β, ((Kc A i).indicator (fun z => hs2 0 (A.hat i (v β - w β)) z) z +
          (Kc A i).indicator (fun z => hs2 1 (A.hat i (v β - w β)) z) z +
          (Kc A i).indicator (fun z => hs2 2 (A.hat i (v β - w β)) z) z) := by
      intro z
      by_cases hzK : z ∈ Kc A i
      swap
      · rw [wgt_zero A _ hzK, zero_mul]
        simp only [Set.indicator_of_notMem hzK, add_zero, Finset.sum_const_zero, mul_zero,
          le_refl]
      have hzT := Kc_sub A i hzK
      simp only [Set.indicator_of_mem hzK]
      have e1 : A.hat i (fun x => (P.op v α x - P.op w α x) ^ 2) z =
          (Ff (P.a i) (P.b i) (fun β => A.hat i (v β)) α z -
            Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α z) ^ 2 := by
        rw [← op_chart A P hP hv i α hzT, ← op_chart A P hP hw i α hzT]; rfl
      rw [e1]
      have hpt := hC1 i (fun β => A.hat i (v β)) (fun β => A.hat i (w β)) (fun β => hv β i)
        (fun β => hw β i) z hzK (hL v hv hRv i z hzK) (hL w hw hRw i z hzK) α
      have hS0 : 0 ≤ ∑ β, Sd 2 (A.hat i (v β - w β)) z := SdV_nonneg _ _ z
      have hsq : (Ff (P.a i) (P.b i) (fun β => A.hat i (v β)) α z -
            Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α z) ^ 2 ≤
          C1 ^ 2 * (∑ β, Sd 2 (A.hat i (v β - w β)) z) ^ 2 := by
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
      have hcs : (∑ β, Sd 2 (A.hat i (v β - w β)) z) ^ 2 ≤
          N * ∑ β, Sd 2 (A.hat i (v β - w β)) z ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
          (f := fun β => Sd 2 (A.hat i (v β - w β)) z)
        simpa using this
      have hS2 : ∑ β, Sd 2 (A.hat i (v β - w β)) z ^ 2 ≤
          ∑ β, 3 * ((d : ℝ) + 1) ^ 2 * (hs2 0 (A.hat i (v β - w β)) z +
            hs2 1 (A.hat i (v β - w β)) z + hs2 2 (A.hat i (v β - w β)) z) :=
        Finset.sum_le_sum fun β _ => Sd2_sq_le _ z
      have hw1 : wgt A i (fun _ => 1) z ≤ 1 := by
        rw [wgt_eq A _ hzT, mul_one]; exact sh_sq_le_one A i z
      have hw0 : 0 ≤ wgt A i (fun _ => 1) z := wgt_nonneg A (fun _ _ => zero_le_one) z
      have hs0 := sq_nonneg (Ff (P.a i) (P.b i) (fun β => A.hat i (v β)) α z -
        Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α z)
      rw [← Finset.mul_sum] at hS2
      calc wgt A i (fun _ => 1) z * (Ff (P.a i) (P.b i) (fun β => A.hat i (v β)) α z -
            Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α z) ^ 2
          ≤ 1 * (Ff (P.a i) (P.b i) (fun β => A.hat i (v β)) α z -
            Ff (P.a i) (P.b i) (fun β => A.hat i (w β)) α z) ^ 2 :=
            mul_le_mul_of_nonneg_right hw1 hs0
        _ ≤ C1 ^ 2 * (N * (3 * ((d : ℝ) + 1) ^ 2 * ∑ β, (hs2 0 (A.hat i (v β - w β)) z +
            hs2 1 (A.hat i (v β - w β)) z + hs2 2 (A.hat i (v β - w β)) z))) := by
            rw [one_mul]
            refine hsq.trans (mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg _))
            exact mul_le_mul_of_nonneg_left hS2 (Nat.cast_nonneg N)
        _ = _ := by rw [hK]; ring
    have hE : ∀ β, ∫ z, ((Kc A i).indicator (fun z => hs2 0 (A.hat i (v β - w β)) z) z +
        (Kc A i).indicator (fun z => hs2 1 (A.hat i (v β - w β)) z) z +
        (Kc A i).indicator (fun z => hs2 2 (A.hat i (v β - w β)) z) z) ≤
        (|C0| + |Cc1| + |C2|) * A.energy 2 (v β - w β) := by
      intro β
      have i01 : Integrable (fun z =>
          (Kc A i).indicator (fun z => hs2 0 (A.hat i (v β - w β)) z) z +
          (Kc A i).indicator (fun z => hs2 1 (A.hat i (v β - w β)) z) z) := (i0 β).add (i1 β)
      rw [MeasureTheory.integral_add i01 (i2 β), MeasureTheory.integral_add (i0 β) (i1 β)]
      have hE0 := energy_nonneg A 0 (v β - w β)
      have hE1 := energy_nonneg A 1 (v β - w β)
      have hE2 := energy_nonneg A 2 (v β - w β)
      have hE01 := energy_mono A (show 0 ≤ 2 by norm_num) (v β - w β) (hvw β)
      have hE11 := energy_mono A (show 1 ≤ 2 by norm_num) (v β - w β) (hvw β)
      have b0 : ∫ z, (Kc A i).indicator (fun z => hs2 0 (A.hat i (v β - w β)) z) z ≤
          |C0| * A.energy 2 (v β - w β) :=
        (hC0 _ (hvw β) i).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hE0).trans
          (mul_le_mul_of_nonneg_left hE01 (abs_nonneg _)))
      have b1 : ∫ z, (Kc A i).indicator (fun z => hs2 1 (A.hat i (v β - w β)) z) z ≤
          |Cc1| * A.energy 2 (v β - w β) :=
        (hCc1 _ (hvw β) i).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hE1).trans
          (mul_le_mul_of_nonneg_left hE11 (abs_nonneg _)))
      have b2 : ∫ z, (Kc A i).indicator (fun z => hs2 2 (A.hat i (v β - w β)) z) z ≤
          |C2| * A.energy 2 (v β - w β) :=
        (hC2 _ (hvw β) i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE2)
      linarith
    calc ∫ z, wgt A i (fun _ => 1) z * A.hat i (fun x => (P.op v α x - P.op w α x) ^ 2) z
        ≤ ∫ z, K * ∑ β, ((Kc A i).indicator (fun z => hs2 0 (A.hat i (v β - w β)) z) z +
          (Kc A i).indicator (fun z => hs2 1 (A.hat i (v β - w β)) z) z +
          (Kc A i).indicator (fun z => hs2 2 (A.hat i (v β - w β)) z) z) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
            ((MeasureTheory.integrable_finsetSum _ fun β _ => i012 β).const_mul _)
            (Filter.Eventually.of_forall hpt)
          exact mul_nonneg (wgt_nonneg A (fun _ _ => zero_le_one) z) (sq_nonneg _)
      _ = K * ∑ β, ∫ z, ((Kc A i).indicator (fun z => hs2 0 (A.hat i (v β - w β)) z) z +
          (Kc A i).indicator (fun z => hs2 1 (A.hat i (v β - w β)) z) z +
          (Kc A i).indicator (fun z => hs2 2 (A.hat i (v β - w β)) z) z) := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_finsetSum _ fun β _ => i012 β]
      _ ≤ K * ∑ β, (|C0| + |Cc1| + |C2|) * A.energy 2 (v β - w β) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ => hE β) hK0
      _ = K * (|C0| + |Cc1| + |C2|) * ∑ β, A.energy 2 (v β - w β) := by
          rw [← Finset.mul_sum]; ring
  calc ∑ i, ∫ z, wgt A i (fun _ => 1) z * A.hat i (fun x => (P.op v α x - P.op w α x) ^ 2) z
      ≤ ∑ _i : A.ι, K * (|C0| + |Cc1| + |C2|) * ∑ β, A.energy 2 (v β - w β) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


theorem J_sub_fun (ε : ℝ) (f g : M → ℝ) :
    A.J ε (fun x => f x - g x) = fun x => A.J ε f x - A.J ε g x := by
  have h := J_linear A ε f g (-1)
  have e1 : (f + (-1 : ℝ) • g) = fun x => f x - g x := by funext x; simp; ring
  rw [e1] at h
  rw [h]
  funext x; simp; ring

theorem energy_J_le' {k : ℕ} {C : ℝ}
    (hC : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), A.Smooth f →
      A.energy k (A.J ε f) ≤ C * A.energy k f)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {f : M → ℝ} (hf : A.Smooth f) :
    A.energy k (A.J ε f) ≤ |C| * A.energy k f :=
  (hC hε hε1 f hf).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (energy_nonneg A k f))

/-- The `J`-approximation piece. -/
theorem J_piece {Cs : ℝ}
    (hCs : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), A.Smooth f →
      A.integral ((A.J ε f - f) ^ 2) ≤ Cs * ε ^ 2 * A.energy 1 f)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {h : M → ℝ} (hh : A.Smooth h) {CE : ℝ}
    (hE : A.energy 1 h ≤ CE) :
    A.integral ((A.J ε h - h) ^ 2) ≤ |Cs| * CE * ε := by
  have h1 := hCs hε hε1 h hh
  have h0 := energy_nonneg A 1 h
  have h4 : ε ^ 2 ≤ ε := by nlinarith
  have hCE : 0 ≤ CE := h0.trans hE
  calc A.integral ((A.J ε h - h) ^ 2) ≤ Cs * ε ^ 2 * A.energy 1 h := h1
    _ ≤ |Cs| * ε ^ 2 * A.energy 1 h := by gcongr; exact le_abs_self _
    _ ≤ |Cs| * ε * CE := by gcongr
    _ = |Cs| * CE * ε := by ring

/-- The `H²` distance between two mollifications. -/
theorem J_two_piece {Cs Ci CJ4 : ℝ}
    (hCs : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), A.Smooth f →
      A.integral ((A.J ε f - f) ^ 2) ≤ Cs * ε ^ 2 * A.energy 1 f)
    (hCi : ∀ (f : M → ℝ), A.Smooth f →
      A.energy 2 f ≤ Ci * Real.sqrt (A.energy 0 f) * Real.sqrt (A.energy (2 * 2) f))
    (hCJ4 : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (f : M → ℝ), A.Smooth f →
      A.energy 4 (A.J ε f) ≤ CJ4 * A.energy 4 f)
    {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {g : M → ℝ}
    (hg : A.Smooth g) {Rp : ℝ} (hRg : A.energy (n₀ d) g ≤ Rp) :
    A.energy 2 (A.J ε g - A.J δ g) ≤
      |Ci| * Real.sqrt (2 * |Cs| * Rp) * Real.sqrt (4 * |CJ4| * Rp) * (ε + δ) := by
  have hgc := smooth_cont A hg
  have hv := J_smooth A hε g hgc
  have hw := J_smooth A hδ g hgc
  have hvw := smooth_sub A hv hw
  have hRp : 0 ≤ Rp := (energy_nonneg A (n₀ d) g).trans hRg
  have hint := hCi _ hvw
  have e4 : A.energy (2 * 2) (A.J ε g - A.J δ g) = A.energy 4 (A.J ε g - A.J δ g) := rfl
  rw [e4] at hint
  have hE1g : A.energy 1 g ≤ Rp :=
    (energy_mono A (show 1 ≤ n₀ d by unfold n₀; omega) g hg).trans hRg
  have hE1g0 := energy_nonneg A 1 g
  have hE0 : A.energy 0 (A.J ε g - A.J δ g) ≤ 2 * |Cs| * Rp * (ε ^ 2 + δ ^ 2) := by
    rw [energy_zero A _ (smooth_cont A hvw)]
    have e5 : (A.J ε g - A.J δ g) ^ 2 =
        fun x => ((A.J ε g x - g x) - (A.J δ g x - g x)) ^ 2 := by
      funext x; simp
    rw [e5]
    have hs := int_sq_sub_le A (fun x => A.J ε g x - g x) (fun x => A.J δ g x - g x)
      ((smooth_cont A hv).sub hgc) ((smooth_cont A hw).sub hgc)
    refine hs.trans ?_
    have c1' : A.integral ((A.J ε g - g) ^ 2) ≤ |Cs| * ε ^ 2 * Rp := by
      refine (hCs hε hε1 g hg).trans ?_
      calc Cs * ε ^ 2 * A.energy 1 g ≤ |Cs| * ε ^ 2 * A.energy 1 g := by
            gcongr; exact le_abs_self _
        _ ≤ |Cs| * ε ^ 2 * Rp := by gcongr
    have c2' : A.integral ((A.J δ g - g) ^ 2) ≤ |Cs| * δ ^ 2 * Rp := by
      refine (hCs hδ hδ1 g hg).trans ?_
      calc Cs * δ ^ 2 * A.energy 1 g ≤ |Cs| * δ ^ 2 * A.energy 1 g := by
            gcongr; exact le_abs_self _
        _ ≤ |Cs| * δ ^ 2 * Rp := by gcongr
    have e6 : A.integral (fun x => (A.J ε g x - g x) ^ 2) = A.integral ((A.J ε g - g) ^ 2) := rfl
    have e7 : A.integral (fun x => (A.J δ g x - g x) ^ 2) = A.integral ((A.J δ g - g) ^ 2) := rfl
    rw [e6, e7]
    linarith
  have hE4 : A.energy 4 (A.J ε g - A.J δ g) ≤ 4 * |CJ4| * Rp := by
    refine (energy_sub_le A 4 hv hw).trans ?_
    have hE4g : A.energy 4 g ≤ Rp :=
      (energy_mono A (show 4 ≤ n₀ d by unfold n₀; omega) g hg).trans hRg
    have h1 := energy_J_le' A hCJ4 hε hε1 hg
    have h2 := energy_J_le' A hCJ4 hδ hδ1 hg
    have h3 : |CJ4| * A.energy 4 g ≤ |CJ4| * Rp :=
      mul_le_mul_of_nonneg_left hE4g (abs_nonneg _)
    linarith
  have hs1 : Real.sqrt (A.energy 0 (A.J ε g - A.J δ g)) ≤
      Real.sqrt (2 * |Cs| * Rp) * (ε + δ) := by
    calc Real.sqrt (A.energy 0 (A.J ε g - A.J δ g)) ≤
          Real.sqrt (2 * |Cs| * Rp * (ε ^ 2 + δ ^ 2)) := Real.sqrt_le_sqrt hE0
      _ = Real.sqrt (2 * |Cs| * Rp) * Real.sqrt (ε ^ 2 + δ ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ ≤ Real.sqrt (2 * |Cs| * Rp) * (ε + δ) := by
          gcongr
          rw [Real.sqrt_le_left (by positivity)]
          nlinarith
  have hs2' : Real.sqrt (A.energy 4 (A.J ε g - A.J δ g)) ≤ Real.sqrt (4 * |CJ4| * Rp) :=
    Real.sqrt_le_sqrt hE4
  calc A.energy 2 (A.J ε g - A.J δ g) ≤ Ci * Real.sqrt (A.energy 0 (A.J ε g - A.J δ g)) *
        Real.sqrt (A.energy 4 (A.J ε g - A.J δ g)) := hint
    _ ≤ |Ci| * Real.sqrt (A.energy 0 (A.J ε g - A.J δ g)) *
        Real.sqrt (A.energy 4 (A.J ε g - A.J δ g)) := by
        gcongr; exact le_abs_self _
    _ ≤ |Ci| * (Real.sqrt (2 * |Cs| * Rp) * (ε + δ)) * Real.sqrt (4 * |CJ4| * Rp) := by
        gcongr
    _ = |Ci| * Real.sqrt (2 * |Cs| * Rp) * Real.sqrt (4 * |CJ4| * Rp) * (ε + δ) := by ring


/-- The chart form of the integrand of the main term. -/
theorem int_chart_form (P : QOp A N) (hP : P.Compatible) {U V : Fin N → M → ℝ}
    (hU : ∀ β, A.Smooth (U β)) (hV : ∀ β, A.Smooth (V β)) (i : A.ι) (α : Fin N) :
    ∫ z, wgt A i (fun _ => 1) z * A.hat i ((U α - V α) * (P.op U α - P.op V α)) z =
      ∫ z, wgt A i (fun _ => 1) z * ((A.hat i (U α) z - A.hat i (V α) z) *
        (Ff (P.a i) (P.b i) (fun β => A.hat i (U β)) α z -
          Ff (P.a i) (P.b i) (fun β => A.hat i (V β)) α z)) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hzT : z ∈ (A.ch i).target
  · show wgt A i (fun _ => 1) z * ((A.hat i (U α) z - A.hat i (V α) z) *
        (A.hat i (P.op U α) z - A.hat i (P.op V α) z)) = _
    rw [op_chart A P hP hU i α hzT, op_chart A P hP hV i α hzT]
  · have h0 : wgt A i (fun _ => 1) z = 0 := by
      simp [wgt, Set.indicator_of_notMem hzT]
    simp only [h0, zero_mul]

/-- The `L²` difference inequality for energies bounded by `R`. -/
theorem l2_main (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (R : ℝ) :
    ∃ C, ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 → ∀ u v : Fin N → M → ℝ,
      (∀ α, A.Smooth (u α)) → (∀ α, A.Smooth (v α)) →
      A.venergy (n₀ d) u ≤ R → A.venergy (n₀ d) v ≤ R →
      2 * ∑ α, A.integral ((u α - v α) * (A.Gr P ε u α - A.Gr P δ v α)) ≤
        C * (∑ α, A.integral ((u α - v α) ^ 2) + ε + δ) := by
  obtain ⟨CJn, hCJn⟩ := J_energy_le A (n₀ d)
  obtain ⟨CJ0, hCJ0⟩ := J_energy_le A 0
  obtain ⟨CJ4, hCJ4⟩ := J_energy_le A 4
  obtain ⟨Cs, hCs⟩ := J_sub_sq_le A
  obtain ⟨Ci, hCi⟩ := energy_interp A 2
  obtain ⟨Cc0, hCc0⟩ := chart_sq_le_energy A 0
  obtain ⟨L, hL0, hL⟩ := vlow_bound A hd 2 (n₀ d) (by unfold n₀; omega) (|CJn| * max R 0)
  obtain ⟨Cl, hCl0, hCl⟩ := l2_chart A P L
  obtain ⟨CF, hCF0, hCF⟩ := Fdiff_l2 A hd P hP (|CJn| * max R 0)
  obtain ⟨CE, hCE0, hCE⟩ := F_energy1 A hd P hP (|CJn| * max R 0)
  have hRp0 : 0 ≤ max R 0 := le_max_right _ _
  set D := |Ci| * Real.sqrt (2 * |Cs| * max R 0) * Real.sqrt (4 * |CJ4| * max R 0) with hD
  have hD0 : 0 ≤ D := by positivity
  set KA := (Fintype.card A.ι : ℝ) * (Cl * (|Cc0| * |CJ0|)) with hKA
  have hKA0 : 0 ≤ KA := by positivity
  set c2 := 3 * (|Cs| * CE) + 3 * (CF * (N * D)) + 3 * (|Cs| * CE) with hc2
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨(2 * KA + 1) + N * c2, ?_⟩
  intro ε δ hε hε1 hδ hδ1 u v hu hv hRu hRv
  have huc : ∀ β, Continuous (u β) := fun β => smooth_cont A (hu β)
  have hvc : ∀ β, Continuous (v β) := fun β => smooth_cont A (hv β)
  -- the mollified tuples
  set U : Fin N → M → ℝ := fun β => A.J ε (u β) with hU_def
  set V : Fin N → M → ℝ := fun β => A.J ε (v β) with hV_def
  set W : Fin N → M → ℝ := fun β => A.J δ (v β) with hW_def
  have hUs : ∀ β, A.Smooth (U β) := fun β => J_smooth A hε (u β) (huc β)
  have hVs : ∀ β, A.Smooth (V β) := fun β => J_smooth A hε (v β) (hvc β)
  have hWs : ∀ β, A.Smooth (W β) := fun β => J_smooth A hδ (v β) (hvc β)
  have hRu' : A.venergy (n₀ d) u ≤ max R 0 := hRu.trans (le_max_left _ _)
  have hRv' : A.venergy (n₀ d) v ≤ max R 0 := hRv.trans (le_max_left _ _)
  have hJb : ∀ {η : ℝ}, 0 < η → η ≤ 1 → ∀ w : Fin N → M → ℝ, (∀ β, A.Smooth (w β)) →
      A.venergy (n₀ d) w ≤ max R 0 →
      ∑ β, A.energy (n₀ d) (A.J η (w β)) ≤ |CJn| * max R 0 := by
    intro η hη hη1 w hw hR
    calc ∑ β, A.energy (n₀ d) (A.J η (w β)) ≤ ∑ β, |CJn| * A.energy (n₀ d) (w β) :=
          Finset.sum_le_sum fun β _ => energy_J_le' A hCJn hη hη1 (hw β)
      _ = |CJn| * A.venergy (n₀ d) w := by rw [← Finset.mul_sum]; rfl
      _ ≤ |CJn| * max R 0 := mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  have hRU : ∑ β, A.energy (n₀ d) (U β) ≤ |CJn| * max R 0 := hJb hε hε1 u hu hRu'
  have hRV : ∑ β, A.energy (n₀ d) (V β) ≤ |CJn| * max R 0 := hJb hε hε1 v hv hRv'
  have hRW : ∑ β, A.energy (n₀ d) (W β) ≤ |CJn| * max R 0 := hJb hδ hδ1 v hv hRv'
  -- the operator at the mollified tuples
  have hFUs : ∀ α, A.Smooth (P.op U α) := fun α => op_smooth A P hP hUs α
  have hFVs : ∀ α, A.Smooth (P.op V α) := fun α => op_smooth A P hP hVs α
  have hFWs : ∀ α, A.Smooth (P.op W α) := fun α => op_smooth A P hP hWs α
  have hFUc : ∀ α, Continuous (P.op U α) := fun α => smooth_cont A (hFUs α)
  have hFVc : ∀ α, Continuous (P.op V α) := fun α => smooth_cont A (hFVs α)
  have hFWc : ∀ α, Continuous (P.op W α) := fun α => smooth_cont A (hFWs α)
  have hI0 : ∀ α, 0 ≤ A.integral ((u α - v α) ^ 2) := fun α =>
    int_sq_nonneg A (fun x => u α x - v α x)
  -- splitting
  have hsplit : ∀ α, A.integral ((u α - v α) * (A.Gr P ε u α - A.Gr P δ v α)) =
      A.integral (fun x => (u α x - v α x) * A.J ε (fun x => P.op U α x - P.op V α x) x) +
        A.integral (fun x => (u α x - v α x) * (A.J ε (P.op V α) x - A.J δ (P.op W α) x)) := by
    intro α
    have hJd := J_continuous A hε (fun x => P.op U α x - P.op V α x) ((hFUc α).sub (hFVc α))
    have hJFv := J_continuous A hε (P.op V α) (hFVc α)
    have hJFw := J_continuous A hδ (P.op W α) (hFWc α)
    have h := int_add' A (fun x => (u α x - v α x) * A.J ε (fun x => P.op U α x - P.op V α x) x)
      (fun x => (u α x - v α x) * (A.J ε (P.op V α) x - A.J δ (P.op W α) x))
      (((huc α).sub (hvc α)).mul hJd) (((huc α).sub (hvc α)).mul (hJFv.sub hJFw))
    rw [← h]
    congr 1
    funext x
    rw [J_sub_fun A ε (P.op U α) (P.op V α)]
    show (u α x - v α x) * (A.J ε (P.op U α) x - A.J δ (P.op W α) x) = _
    ring
  -- term A
  have hA : ∑ α, A.integral (fun x => (u α x - v α x) *
      A.J ε (fun x => P.op U α x - P.op V α x) x) ≤ KA * ∑ α, A.integral ((u α - v α) ^ 2) := by
    have e1 : ∀ α, A.integral (fun x => (u α x - v α x) *
        A.J ε (fun x => P.op U α x - P.op V α x) x) =
        A.integral ((U α - V α) * (P.op U α - P.op V α)) := by
      intro α
      have hsymm := J_symm A hε (fun x => u α x - v α x) (fun x => P.op U α x - P.op V α x)
        ((huc α).sub (hvc α)) ((hFUc α).sub (hFVc α))
      have : A.integral (fun x => (u α x - v α x) *
          A.J ε (fun x => P.op U α x - P.op V α x) x) =
          A.integral (A.J ε (fun x => u α x - v α x) * (fun x => P.op U α x - P.op V α x)) :=
        hsymm.symm
      rw [this, J_sub_fun A ε (u α) (v α)]
      rfl
    have hE0 : ∀ α, A.energy 0 (U α - V α) ≤ |CJ0| * A.integral ((u α - v α) ^ 2) := by
      intro α
      have h1 : U α - V α = A.J ε (fun x => u α x - v α x) := by
        rw [J_sub_fun A ε (u α) (v α)]; rfl
      rw [h1]
      refine (energy_J_le' A hCJ0 hε hε1 (smooth_sub A (hu α) (hv α))).trans ?_
      rw [energy_zero A _ ((huc α).sub (hvc α))]
    have hc0 : ∀ i α, ∫ z, (Kc A i).indicator
        (fun z => (A.hat i (U α) z - A.hat i (V α) z) ^ 2) z ≤
        |Cc0| * (|CJ0| * A.integral ((u α - v α) ^ 2)) := by
      intro i α
      have h1 := hCc0 (U α - V α) (smooth_sub A (hUs α) (hVs α)) i
      have e : (fun z => (Kc A i).indicator
          (fun z => (A.hat i (U α) z - A.hat i (V α) z) ^ 2) z) =
          fun z => ((A.ch i) '' tsupport (A.σ i)).indicator
            (fun z => hs2 0 (A.hat i (U α - V α)) z) z := by
        funext z; simp only [hs2_zero]; rfl
      rw [e]
      refine h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
        (energy_nonneg A 0 _)).trans ?_)
      exact mul_le_mul_of_nonneg_left (hE0 α) (abs_nonneg _)
    have hper : ∀ i, ∑ α, ∫ z, wgt A i (fun _ => 1) z *
        A.hat i ((U α - V α) * (P.op U α - P.op V α)) z ≤
        Cl * (|Cc0| * |CJ0|) * ∑ α, A.integral ((u α - v α) ^ 2) := by
      intro i
      rw [Finset.sum_congr rfl fun α _ => int_chart_form A P hP hUs hVs i α]
      refine (hCl i (fun β => A.hat i (U β)) (fun β => A.hat i (V β)) (fun β => hUs β i)
        (fun β => hVs β i) (fun z hz => hL U hUs hRU i z hz)
        (fun z hz => hL V hVs hRV i z hz)).trans ?_
      calc Cl * ∑ α, ∫ z, (Kc A i).indicator
            (fun z => (A.hat i (U α) z - A.hat i (V α) z) ^ 2) z
          ≤ Cl * ∑ α, |Cc0| * (|CJ0| * A.integral ((u α - v α) ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => hc0 i α) hCl0
        _ = Cl * (|Cc0| * |CJ0|) * ∑ α, A.integral ((u α - v α) ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            ring
    calc ∑ α, A.integral (fun x => (u α x - v α x) * A.J ε (fun x => P.op U α x - P.op V α x) x)
        = ∑ α, ∑ i, ∫ z, wgt A i (fun _ => 1) z *
            A.hat i ((U α - V α) * (P.op U α - P.op V α)) z := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [e1 α, integral_eq_wgt]
      _ = ∑ i, ∑ α, ∫ z, wgt A i (fun _ => 1) z *
            A.hat i ((U α - V α) * (P.op U α - P.op V α)) z := Finset.sum_comm
      _ ≤ ∑ _i : A.ι, Cl * (|Cc0| * |CJ0|) * ∑ α, A.integral ((u α - v α) ^ 2) :=
          Finset.sum_le_sum fun i _ => hper i
      _ = KA * ∑ α, A.integral ((u α - v α) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hKA]; ring
  -- term B
  have hB : ∀ α, 2 * A.integral (fun x => (u α x - v α x) *
      (A.J ε (P.op V α) x - A.J δ (P.op W α) x)) ≤
      A.integral ((u α - v α) ^ 2) + c2 * (ε + δ) := by
    intro α
    have hJFv := J_continuous A hε (P.op V α) (hFVc α)
    have hJFw := J_continuous A hδ (P.op W α) (hFWc α)
    have b1 : A.integral (fun x => (A.J ε (P.op V α) x - P.op V α x) ^ 2) ≤ |Cs| * CE * ε :=
      J_piece A hCs hε hε1 (hFVs α) (hCE V hVs hRV α)
    have b3 : A.integral (fun x => (P.op W α x - A.J δ (P.op W α) x) ^ 2) ≤ |Cs| * CE * δ := by
      have e3 : (fun x => (P.op W α x - A.J δ (P.op W α) x) ^ 2) =
          (A.J δ (P.op W α) - P.op W α) ^ 2 := by
        funext x; simp; ring
      rw [e3]
      exact J_piece A hCs hδ hδ1 (hFWs α) (hCE W hWs hRW α)
    have b2 : A.integral (fun x => (P.op V α x - P.op W α x) ^ 2) ≤ CF * (N * D * (ε + δ)) := by
      refine (hCF V W hVs hWs hRV hRW α).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hCF0
      calc ∑ β, A.energy 2 (V β - W β) ≤ ∑ _β : Fin N, D * (ε + δ) := by
            refine Finset.sum_le_sum fun β _ => ?_
            exact J_two_piece A hCs hCi hCJ4 hε hε1 hδ hδ1 (hv β)
              ((energy_le_sum A (n₀ d) v β).trans hRv')
        _ = N * D * (ε + δ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h2 : 2 * A.integral (fun x => (u α x - v α x) *
        (A.J ε (P.op V α) x - A.J δ (P.op W α) x)) ≤
        A.integral (fun x => (u α x - v α x) ^ 2) +
          A.integral (fun x => (A.J ε (P.op V α) x - A.J δ (P.op W α) x) ^ 2) :=
      int_two_mul_le A _ _ ((huc α).sub (hvc α)) (hJFv.sub hJFw)
    refine h2.trans ?_
    have e : (fun x => (A.J ε (P.op V α) x - A.J δ (P.op W α) x) ^ 2) =
        fun x => ((A.J ε (P.op V α) x - P.op V α x) + (P.op V α x - P.op W α x) +
          (P.op W α x - A.J δ (P.op W α) x)) ^ 2 := by
      funext x; ring
    rw [e]
    have h3 := int_sq_add3_le A (fun x => A.J ε (P.op V α) x - P.op V α x)
      (fun x => P.op V α x - P.op W α x) (fun x => P.op W α x - A.J δ (P.op W α) x)
      (hJFv.sub (hFVc α)) ((hFVc α).sub (hFWc α)) ((hFWc α).sub hJFw)
    have e8 : A.integral (fun x => (u α x - v α x) ^ 2) = A.integral ((u α - v α) ^ 2) := rfl
    rw [e8]
    have hε0 : 0 ≤ |Cs| * CE * ε := by positivity
    have hδ0 : 0 ≤ |Cs| * CE * δ := by positivity
    have e9 : c2 * (ε + δ) = 3 * (|Cs| * CE * (ε + δ)) + 3 * (CF * (N * D * (ε + δ))) +
        3 * (|Cs| * CE * (ε + δ)) := by rw [hc2]; ring
    have h6 : |Cs| * CE * ε ≤ |Cs| * CE * (ε + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h7 : |Cs| * CE * δ ≤ |Cs| * CE * (ε + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- assemble
  have hBsum : 2 * ∑ α, A.integral (fun x => (u α x - v α x) *
      (A.J ε (P.op V α) x - A.J δ (P.op W α) x)) ≤
      ∑ α, A.integral ((u α - v α) ^ 2) + N * c2 * (ε + δ) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun α _ => hB α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have hIs : 0 ≤ ∑ α, A.integral ((u α - v α) ^ 2) := Finset.sum_nonneg fun α _ => hI0 α
  have hfin : 2 * ∑ α, A.integral ((u α - v α) * (A.Gr P ε u α - A.Gr P δ v α)) ≤
      (2 * KA + 1) * ∑ α, A.integral ((u α - v α) ^ 2) + N * c2 * (ε + δ) := by
    rw [Finset.sum_congr rfl fun α _ => hsplit α, Finset.sum_add_distrib]
    linarith
  have hεδ : 0 ≤ ε + δ := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc 2 * ∑ α, A.integral ((u α - v α) * (A.Gr P ε u α - A.Gr P δ v α))
      ≤ (2 * KA + 1) * ∑ α, A.integral ((u α - v α) ^ 2) + N * c2 * (ε + δ) := hfin
    _ ≤ ((2 * KA + 1) + N * c2) * (∑ α, A.integral ((u α - v α) ^ 2) + ε + δ) := by
        have h1 : 0 ≤ (2 * KA + 1) * (ε + δ) := by positivity
        have h2 : 0 ≤ N * c2 * ∑ α, A.integral ((u α - v α) ^ 2) := by positivity
        nlinarith

end B1L2
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
