import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1M

/-!
# The `L²` difference inequality: assembly (worker CoreB1)
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

theorem wt_cont (i : A.ι) : Continuous (A.wt i) := by
  rw [wt_eq_wgt]; exact (wgt_smooth A (dens_smooth A i)).continuous

theorem wt_nonneg' (i : A.ι) (z : R2) : 0 ≤ A.wt i z := by
  rw [wt_eq_wgt]; exact wgt_nonneg A (fun z hz => (dens_pos A i z hz).le) z

theorem wt_zero' (i : A.ι) {z : R2} (hz : z ∉ Kc A i) : A.wt i z = 0 := by
  rw [wt_eq_wgt]; exact wgt_zero A _ hz

theorem wt_integrable (i : A.ι) : Integrable (A.wt i) :=
  (wt_cont A i).integrable_of_hasCompactSupport
    (hasCompactSupport_of (Kc_compact A i) (fun z hz => wt_zero' A i hz))

theorem energy_le_const {h : M → ℝ} {k : ℕ} {D : ℝ}
    (hD : ∀ i, ∀ z ∈ Kc A i, ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤ D) :
    A.energy k h ≤ D * ∑ i, ∫ z, A.wt i z := by
  unfold Atlas.energy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
    ((wt_integrable A i).const_mul D) (Filter.Eventually.of_forall fun z => ?_)
  · exact mul_nonneg (wt_nonneg' A i z) (Finset.sum_nonneg fun j _ => hs2_nonneg _ _ _)
  · show A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i h) z ≤ D * A.wt i z
    by_cases hz : z ∈ Kc A i
    · rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (hD i z hz) (wt_nonneg' A i z)
    · simp [wt_zero' A i hz]

theorem F_energy1 (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : M → ℝ, A.Smooth w → A.energy 10 w ≤ R →
      A.energy 1 (Fx A P K k w) ≤ C := by
  obtain ⟨L, hL0, hL⟩ := low_bound A 3 10 (by norm_num) R
  obtain ⟨B, hB0, hB⟩ := coef_bound A P hK 1
  obtain ⟨CF, hCF, hF⟩ := F_bound 3 hL0 hB0 k 1 (by norm_num)
  set D1 := CF * (1 + 4 * L)
  have hD1 : 0 ≤ D1 := by positivity
  have hW : 0 ≤ ∑ i, ∫ z, A.wt i z :=
    Finset.sum_nonneg fun i _ => MeasureTheory.integral_nonneg fun z => wt_nonneg' A i z
  refine ⟨4 * D1 ^ 2 * ∑ i, ∫ z, A.wt i z, by positivity, ?_⟩
  intro w hw hR
  refine energy_le_const A fun i z hz => ?_
  have hzT := Kc_sub A i hz
  have e : A.hat i (Fx A P K k w) =ᶠ[𝓝 z] Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) := by
    filter_upwards [(A.ch i).open_target.mem_nhds hzT] with y hy
    exact Fx_chart A P hP K k hw i hy
  have hlow := hL w hw hR i z hz
  have hm : ∀ m ≤ 1, hs2 m (A.hat i (Fx A P K k w)) z ≤ 2 * D1 ^ 2 := by
    intro m hm
    rw [hs2_congr e]
    have h1 := hF _ (A.ch i).open_target _ _ _ (coef_ok A P hK i) _ (hw i) z hzT (hB i z hz)
      hlow m hm
    have h2 : Sd (m + 2) (A.hat i w) z ≤ 4 * L := by
      have := Sd_le_of_low (s := 3) (N := m + 2) (by omega) (A.hat i w) z hlow
      push_cast at this; linarith
    have h3 : nD m (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z ≤ D1 := by
      refine h1.trans ?_
      show CF * (1 + Sd (m + 2) (A.hat i w) z) ≤ CF * (1 + 4 * L)
      exact mul_le_mul_of_nonneg_left (by linarith) hCF
    have h4 := hs2_le_norm m (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z
    have h5 : (2 : ℝ) ^ m ≤ 2 := by
      calc (2 : ℝ) ^ m ≤ 2 ^ 1 := pow_le_pow_right₀ (by norm_num) hm
        _ = 2 := by norm_num
    have h6 : ‖iteratedFDeriv ℝ m (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z‖ ^ 2
        ≤ D1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
    calc hs2 m (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z
        ≤ 2 ^ m * ‖iteratedFDeriv ℝ m (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w)) z‖ ^ 2
          := h4
      _ ≤ 2 * D1 ^ 2 := by
          have := sq_nonneg D1
          have := norm_nonneg (iteratedFDeriv ℝ m (Ff k (ca A P i) (cb A P i) (A.hat i K)
            (A.hat i w)) z)
          nlinarith
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have := hm 0 (by norm_num)
  have := hm 1 le_rfl
  nlinarith [sq_nonneg D1]

theorem hs2_continuousOn {T : Set R2} (hT : IsOpen T) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g T)
    (j : ℕ) : ContinuousOn (fun z => hs2 j g z) T := by
  unfold hs2
  exact continuousOn_finsetSum _ fun wd _ =>
    ((dw_contDiffOn hT hg wd).continuousOn.pow 2)

theorem ind_integrable (i : A.ι) {g : R2 → ℝ} (hg : ContDiffOn ℝ ∞ g (A.ch i).target) (j : ℕ) :
    Integrable (fun z => (Kc A i).indicator (fun z => hs2 j g z) z) := by
  apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
  exact ContinuousOn.integrableOn_compact (Kc_compact A i)
    ((hs2_continuousOn (A.ch i).open_target hg j).mono (Kc_sub A i))

theorem Sd2_sq_le (g : R2 → ℝ) (z : R2) :
    Sd 2 g z ^ 2 ≤ 12 * (hs2 0 g z + hs2 1 g z + hs2 2 g z) := by
  have e : Sd 2 g z = nD 0 g z + nD 1 g z + nD 2 g z := by
    simp [Sd, Finset.sum_range_succ]
  have h0 := norm_sq_le_hs2 0 g z
  have h1 := norm_sq_le_hs2 1 g z
  have h2 := norm_sq_le_hs2 2 g z
  simp only [pow_zero, pow_one, one_mul] at h0 h1 h2
  rw [e]
  have := hs2_nonneg 0 g z
  have := hs2_nonneg 1 g z
  have := hs2_nonneg 2 g z
  have e0 : nD 0 g z ^ 2 = ‖iteratedFDeriv ℝ 0 g z‖ ^ 2 := rfl
  have e1 : nD 1 g z ^ 2 = ‖iteratedFDeriv ℝ 1 g z‖ ^ 2 := rfl
  have e2 : nD 2 g z ^ 2 = ‖iteratedFDeriv ℝ 2 g z‖ ^ 2 := rfl
  nlinarith [sq_nonneg (nD 0 g z - nD 1 g z), sq_nonneg (nD 1 g z - nD 2 g z),
    sq_nonneg (nD 0 g z - nD 2 g z)]

theorem Fdiff_pt {T : Set R2} (hT : IsOpen T) (k : ℝ) {a : Fin 2 → Fin 2 → R2 → ℝ}
    {b : Fin 2 → R2 → ℝ} {Kf : R2 → ℝ} {v w : R2 → ℝ} (hv : ContDiffOn ℝ ∞ v T)
    (hw : ContDiffOn ℝ ∞ w T) {z : R2} (hz : z ∈ T) {L B CQ : ℝ} (hB0 : 0 ≤ B)
    (hv0 : |v z| ≤ L) (hw0 : |w z| ≤ L) (ha : ∀ j l, |a j l z| ≤ B) (hb : ∀ j, |b j z| ≤ B)
    (hQ : |Qf a b Kf w z| ≤ CQ) :
    |Ff k a b Kf v z - Ff k a b Kf w z| ≤
      (4 * Real.exp (2 * L) * B + 2 * Real.exp (2 * L) * B + 2 * Real.exp (2 * L) * CQ) *
        Sd 2 (fun y => v y - w y) z := by
  set d := fun y => v y - w y with hd
  have hdd : ContDiffOn ℝ ∞ d T := hv.sub hw
  have hn := hT.mem_nhds hz
  have hdz : ContDiffAt ℝ ∞ d z := hdd.contDiffAt hn
  set E := Real.exp (2 * L)
  have hE0 : 0 < E := Real.exp_pos _
  have hCQ : 0 ≤ CQ := (abs_nonneg _).trans hQ
  have hQs := Qf_sub hT a b Kf hv hw hz
  have e : Ff k a b Kf v z - Ff k a b Kf w z =
      Real.exp (-2 * v z) * (Qf a b Kf v z - Qf a b Kf w z) +
        (Real.exp (-2 * v z) - Real.exp (-2 * w z)) * Qf a b Kf w z := by
    simp only [Ff]; ring
  rw [e, hQs]
  have hGv : |Real.exp (-2 * v z)| ≤ E := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by have := neg_abs_le (v z); linarith)
  have hGG : |Real.exp (-2 * v z) - Real.exp (-2 * w z)| ≤ 2 * E * nD 0 d z := by
    rw [nD_zero]; exact abs_exp_sub_exp_le hv0 hw0
  have h2 : ∀ j l, |a j l z * pd (eb j) (pd (eb l) d) z| ≤ B * nD 2 d z := by
    intro j l
    rw [abs_mul]
    refine mul_le_mul (ha j l) ?_ (abs_nonneg _) hB0
    exact (abs_pd_eb_le j _ z).trans (nD_pd_eb_le hdz l 1)
  have h1 : ∀ j, |b j z * pd (eb j) d z| ≤ B * nD 1 d z := by
    intro j
    rw [abs_mul]
    exact mul_le_mul (hb j) (abs_pd_eb_le j _ z) (abs_nonneg _) hB0
  have hsum2 : |∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) d) z| ≤ 4 * (B * nD 2 d z) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |∑ l, a j l z * pd (eb j) (pd (eb l) d) z| ≤ ∑ _j : Fin 2, ∑ _l : Fin 2,
          B * nD 2 d z := Finset.sum_le_sum fun j _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => h2 j l)
      _ = 4 * (B * nD 2 d z) := by simp; ring
  have hsum1 : |∑ j, b j z * pd (eb j) d z| ≤ 2 * (B * nD 1 d z) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |b j z * pd (eb j) d z| ≤ ∑ _j : Fin 2, B * nD 1 d z :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = 2 * (B * nD 1 d z) := by simp
  have hS : Sd 2 d z = nD 0 d z + nD 1 d z + nD 2 d z := by simp [Sd, Finset.sum_range_succ]
  have n0 := nD_nonneg 0 d z
  have n1 := nD_nonneg 1 d z
  have n2 := nD_nonneg 2 d z
  calc |Real.exp (-2 * v z) * (∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) d) z +
        ∑ j, b j z * pd (eb j) d z) +
        (Real.exp (-2 * v z) - Real.exp (-2 * w z)) * Qf a b Kf w z|
      ≤ E * (4 * (B * nD 2 d z) + 2 * (B * nD 1 d z)) + 2 * E * nD 0 d z * CQ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        exact (abs_add_le _ _).trans (add_le_add hsum2 hsum1)
    _ ≤ (4 * E * B + 2 * E * B + 2 * E * CQ) * Sd 2 d z := by
        rw [hS]
        have : 0 ≤ E * B := by positivity
        have : 0 ≤ E * CQ := by positivity
        nlinarith

theorem Fdiff_l2 (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ v w : M → ℝ, A.Smooth v → A.Smooth w → A.energy 10 v ≤ R →
      A.energy 10 w ≤ R →
      A.integral (fun x => (Fx A P K k v x - Fx A P K k w x) ^ 2) ≤ C * A.energy 2 (v - w) := by
  obtain ⟨L, hL0, hL⟩ := low_bound A 2 10 (by norm_num) R
  obtain ⟨B, hB0, hB⟩ := coef_bound A P hK 0
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound 0 hB0
  obtain ⟨C0, hC0⟩ := chart_sq_le_energy A 0
  obtain ⟨C1, hC1⟩ := chart_sq_le_energy A 1
  obtain ⟨C2, hC2⟩ := chart_sq_le_energy A 2
  set α := 4 * Real.exp (2 * L) * B + 2 * Real.exp (2 * L) * B +
    2 * Real.exp (2 * L) * (CQ * (1 + 3 * L)) with hα
  have hα0 : 0 ≤ α := by positivity
  refine ⟨Fintype.card A.ι * (12 * α ^ 2 * (|C0| + |C1| + |C2|)), by positivity, ?_⟩
  intro v w hv hw hRv hRw
  have hvw := smooth_sub A hv hw
  rw [integral_eq_wgt]
  have hE0 := energy_nonneg A 0 (v - w)
  have hE1 := energy_nonneg A 1 (v - w)
  have hE01 := energy_mono A (show 0 ≤ 2 by norm_num) (v - w) hvw
  have hE11 := energy_mono A (show 1 ≤ 2 by norm_num) (v - w) hvw
  have hper : ∀ i, ∫ z, wgt A i (fun _ => 1) z *
      A.hat i (fun x => (Fx A P K k v x - Fx A P K k w x) ^ 2) z ≤
      12 * α ^ 2 * (|C0| + |C1| + |C2|) * A.energy 2 (v - w) := by
    intro i
    have hT := (A.ch i).open_target
    have hd : ContDiffOn ℝ ∞ (A.hat i (v - w)) (A.ch i).target := hvw i
    have i0 := ind_integrable A i hd 0
    have i1 := ind_integrable A i hd 1
    have i2 := ind_integrable A i hd 2
    calc ∫ z, wgt A i (fun _ => 1) z * A.hat i (fun x => (Fx A P K k v x - Fx A P K k w x) ^ 2) z
        ≤ ∫ z, 12 * α ^ 2 * ((Kc A i).indicator (fun z => hs2 0 (A.hat i (v - w)) z) z +
            (Kc A i).indicator (fun z => hs2 1 (A.hat i (v - w)) z) z +
            (Kc A i).indicator (fun z => hs2 2 (A.hat i (v - w)) z) z) := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => ?_)
            (((i0.add i1).add i2).const_mul _) (Filter.Eventually.of_forall fun z => ?_)
          · exact mul_nonneg (wgt_nonneg A (fun _ _ => zero_le_one) z) (sq_nonneg _)
          · show wgt A i (fun _ => 1) z * (Fx A P K k v ((A.ch i).symm z) -
              Fx A P K k w ((A.ch i).symm z)) ^ 2 ≤ _
            beta_reduce
            by_cases hzK : z ∈ Kc A i
            · have hzT := Kc_sub A i hzK
              rw [Set.indicator_of_mem hzK, Set.indicator_of_mem hzK, Set.indicator_of_mem hzK]
              have hlv := hL v hv hRv i z hzK
              have hlw := hL w hw hRw i z hzK
              have hv0 : |A.hat i v z| ≤ L := by
                have := hlv 0 (by norm_num); rwa [nD_zero] at this
              have hw0 : |A.hat i w z| ≤ L := by
                have := hlw 0 (by norm_num); rwa [nD_zero] at this
              have hcb := hB i z hzK
              have ha : ∀ j l, |ca A P i j l z| ≤ B := fun j l => by
                have := (hcb 0 le_rfl).1 j l; rwa [nD_zero] at this
              have hb : ∀ j, |cb A P i j z| ≤ B := fun j => by
                have := (hcb 0 le_rfl).2.1 j; rwa [nD_zero] at this
              have hQz : |Qf (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) z| ≤
                  CQ * (1 + 3 * L) := by
                have := hQ _ hT _ _ _ (coef_ok A P hK i) (A.hat i w) (hw i) z hzT hcb 0 le_rfl
                rw [nD_zero] at this
                refine this.trans ?_
                gcongr
                have := Sd_le_of_low (s := 2) (N := 2) le_rfl (A.hat i w) z hlw
                push_cast at this; linarith
              have hpt := Fdiff_pt hT k (hv i) (hw i) hzT hB0 hv0 hw0 ha hb hQz
              have e1 : Fx A P K k v ((A.ch i).symm z) -
                  Fx A P K k w ((A.ch i).symm z) =
                  Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z -
                    Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) z := by
                rw [← Fx_chart A P hP K k hv i hzT, ← Fx_chart A P hP K k hw i hzT]; rfl
              rw [e1]
              have hsq : (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z -
                    Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) z) ^ 2 ≤
                  α ^ 2 * Sd 2 (A.hat i (v - w)) z ^ 2 := by
                rw [← mul_pow, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
              have h12 := Sd2_sq_le (A.hat i (v - w)) z
              have hw1 : wgt A i (fun _ => 1) z ≤ 1 := by
                rw [wgt_eq A _ hzT, mul_one]; exact sh_sq_le_one A i z
              have hw0' := wgt_nonneg A (fun _ _ => zero_le_one) (i := i) z
              have hs0 := sq_nonneg (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z -
                    Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) z)
              calc wgt A i (fun _ => 1) z * (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z -
                    Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) z) ^ 2
                  ≤ 1 * (Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z -
                    Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i w) z) ^ 2 :=
                    mul_le_mul_of_nonneg_right hw1 hs0
                _ ≤ α ^ 2 * (12 * (hs2 0 (A.hat i (v - w)) z + hs2 1 (A.hat i (v - w)) z +
                    hs2 2 (A.hat i (v - w)) z)) := by
                    rw [one_mul]
                    exact hsq.trans (mul_le_mul_of_nonneg_left h12 (sq_nonneg _))
                _ = _ := by ring
            · rw [wgt_zero A _ hzK, zero_mul, Set.indicator_of_notMem hzK,
                Set.indicator_of_notMem hzK, Set.indicator_of_notMem hzK]
              simp
      _ = 12 * α ^ 2 * ((∫ z, (Kc A i).indicator (fun z => hs2 0 (A.hat i (v - w)) z) z) +
            (∫ z, (Kc A i).indicator (fun z => hs2 1 (A.hat i (v - w)) z) z) +
            ∫ z, (Kc A i).indicator (fun z => hs2 2 (A.hat i (v - w)) z) z) := by
          have i01 : Integrable (fun z => (Kc A i).indicator (fun z => hs2 0 (A.hat i (v - w)) z) z +
              (Kc A i).indicator (fun z => hs2 1 (A.hat i (v - w)) z) z) := i0.add i1
          rw [integral_const_mul, MeasureTheory.integral_add i01 i2,
            MeasureTheory.integral_add i0 i1]
      _ ≤ 12 * α ^ 2 * (|C0| * A.energy 2 (v - w) + |C1| * A.energy 2 (v - w) +
            |C2| * A.energy 2 (v - w)) := by
          have hE2 := energy_nonneg A 2 (v - w)
          have b0 : ∫ z, (Kc A i).indicator (fun z => hs2 0 (A.hat i (v - w)) z) z ≤
              |C0| * A.energy 2 (v - w) :=
            (hC0 _ hvw i).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hE0).trans
              (mul_le_mul_of_nonneg_left hE01 (abs_nonneg _)))
          have b1 : ∫ z, (Kc A i).indicator (fun z => hs2 1 (A.hat i (v - w)) z) z ≤
              |C1| * A.energy 2 (v - w) :=
            (hC1 _ hvw i).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hE1).trans
              (mul_le_mul_of_nonneg_left hE11 (abs_nonneg _)))
          have b2 : ∫ z, (Kc A i).indicator (fun z => hs2 2 (A.hat i (v - w)) z) z ≤
              |C2| * A.energy 2 (v - w) :=
            (hC2 _ hvw i).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hE2)
          gcongr
      _ = 12 * α ^ 2 * (|C0| + |C1| + |C2|) * A.energy 2 (v - w) := by ring
  calc ∑ i, ∫ z, wgt A i (fun _ => 1) z *
        A.hat i (fun x => (Fx A P K k v x - Fx A P K k w x) ^ 2) z
      ≤ ∑ _i : A.ι, 12 * α ^ 2 * (|C0| + |C1| + |C2|) * A.energy 2 (v - w) :=
        Finset.sum_le_sum fun i _ => hper i
    _ = _ := by simp; ring

theorem J_sub' {ε : ℝ} (f g : M → ℝ) :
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
    (hg : A.Smooth g) {Rp : ℝ} (hRg : A.energy 10 g ≤ Rp) :
    A.energy 2 (A.J ε g - A.J δ g) ≤
      |Ci| * Real.sqrt (2 * |Cs| * Rp) * Real.sqrt (4 * |CJ4| * Rp) * (ε + δ) := by
  have hgc := smooth_cont A hg
  have hv := J_smooth A hε g hgc
  have hw := J_smooth A hδ g hgc
  have hvw := smooth_sub A hv hw
  have hRp : 0 ≤ Rp := (energy_nonneg A 10 g).trans hRg
  have hint := hCi _ hvw
  have e4 : A.energy (2 * 2) (A.J ε g - A.J δ g) = A.energy 4 (A.J ε g - A.J δ g) := rfl
  rw [e4] at hint
  have hE1g : A.energy 1 g ≤ Rp := (energy_mono A (by norm_num) g hg).trans hRg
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
    have hE4g : A.energy 4 g ≤ Rp := (energy_mono A (by norm_num) g hg).trans hRg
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

set_option maxHeartbeats 1000000 in
theorem l2_main (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k R : ℝ) :
    ∃ C, ∀ {ε δ : ℝ}, 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 → ∀ f g : M → ℝ, A.Smooth f →
      A.Smooth g → A.energy 10 f ≤ R → A.energy 10 g ≤ R →
      2 * A.integral ((f - g) * (A.J ε (Fx A P K k (A.J ε f)) - A.J δ (Fx A P K k (A.J δ g)))) ≤
        C * (A.integral ((f - g) ^ 2) + ε + δ) := by
  obtain ⟨CJ10, hCJ10⟩ := J_energy_le A 10
  obtain ⟨CJ0, hCJ0⟩ := J_energy_le A 0
  obtain ⟨CJ4, hCJ4⟩ := J_energy_le A 4
  obtain ⟨Cs, hCs⟩ := J_sub_sq_le A
  obtain ⟨Ci, hCi⟩ := energy_interp A 2
  obtain ⟨Cc0, hCc0⟩ := chart_sq_le_energy A 0
  obtain ⟨Cl, hCl0, hCl⟩ := l2_chart A P hP hK k (|CJ10| * max R 0)
  obtain ⟨CF, hCF0, hCF⟩ := Fdiff_l2 A P hP hK k (|CJ10| * max R 0)
  obtain ⟨CE, hCE0, hCE⟩ := F_energy1 A P hP hK k (|CJ10| * max R 0)
  have hRp0 : 0 ≤ max R 0 := le_max_right _ _
  have hN0 : 0 ≤ (Fintype.card A.ι : ℝ) := by positivity
  set D := |Ci| * Real.sqrt (2 * |Cs| * max R 0) * Real.sqrt (4 * |CJ4| * max R 0) with hD
  have hD0 : 0 ≤ D := by positivity
  set c1 := 2 * ((Fintype.card A.ι : ℝ) * (Cl * (|Cc0| * |CJ0|))) + 1 with hc1
  set c2 := 3 * (|Cs| * CE) + 3 * (CF * D) + 3 * (|Cs| * CE) with hc2
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  refine ⟨c1 + c2, ?_⟩
  intro ε δ hε hε1 hδ hδ1 f g hf hg hRf hRg
  have hfc := smooth_cont A hf
  have hgc := smooth_cont A hg
  have hRf' : A.energy 10 f ≤ max R 0 := hRf.trans (le_max_left _ _)
  have hRg' : A.energy 10 g ≤ max R 0 := hRg.trans (le_max_left _ _)
  have hu : A.Smooth (A.J ε f) := J_smooth A hε f hfc
  have hv : A.Smooth (A.J ε g) := J_smooth A hε g hgc
  have hw : A.Smooth (A.J δ g) := J_smooth A hδ g hgc
  have hRu : A.energy 10 (A.J ε f) ≤ |CJ10| * max R 0 :=
    (energy_J_le' A hCJ10 hε hε1 hf).trans (mul_le_mul_of_nonneg_left hRf' (abs_nonneg _))
  have hRv : A.energy 10 (A.J ε g) ≤ |CJ10| * max R 0 :=
    (energy_J_le' A hCJ10 hε hε1 hg).trans (mul_le_mul_of_nonneg_left hRg' (abs_nonneg _))
  have hRw : A.energy 10 (A.J δ g) ≤ |CJ10| * max R 0 :=
    (energy_J_le' A hCJ10 hδ hδ1 hg).trans (mul_le_mul_of_nonneg_left hRg' (abs_nonneg _))
  set Fu := Fx A P K k (A.J ε f) with hFu
  set Fv := Fx A P K k (A.J ε g) with hFv
  set Fw := Fx A P K k (A.J δ g) with hFw
  have hFus := Fx_smooth A P hP hK k hu
  have hFvs := Fx_smooth A P hP hK k hv
  have hFws := Fx_smooth A P hP hK k hw
  have hFuc := smooth_cont A hFus
  have hFvc := smooth_cont A hFvs
  have hFwc := smooth_cont A hFws
  have hJFv := J_continuous A hε Fv hFvc
  have hJFw := J_continuous A hδ Fw hFwc
  have hJd := J_continuous A hε (fun x => Fu x - Fv x) (hFuc.sub hFvc)
  have hI0 : 0 ≤ A.integral ((f - g) ^ 2) := int_sq_nonneg A (fun x => f x - g x)
  -- splitting
  have hsplit : A.integral ((f - g) * (A.J ε Fu - A.J δ Fw)) =
      A.integral (fun x => (f x - g x) * A.J ε (fun x => Fu x - Fv x) x) +
        A.integral (fun x => (f x - g x) * (A.J ε Fv x - A.J δ Fw x)) := by
    have h : A.integral (fun x => (f x - g x) * A.J ε (fun x => Fu x - Fv x) x +
        (f x - g x) * (A.J ε Fv x - A.J δ Fw x)) =
        A.integral (fun x => (f x - g x) * A.J ε (fun x => Fu x - Fv x) x) +
          A.integral (fun x => (f x - g x) * (A.J ε Fv x - A.J δ Fw x)) :=
      int_add' A _ _ ((hfc.sub hgc).mul hJd) ((hfc.sub hgc).mul (hJFv.sub hJFw))
    rw [← h]
    congr 1
    funext x
    rw [J_sub' A Fu Fv]
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  -- term A
  have hA : A.integral (fun x => (f x - g x) * A.J ε (fun x => Fu x - Fv x) x) ≤
      (Fintype.card A.ι : ℝ) * (Cl * (|Cc0| * |CJ0|)) * A.integral ((f - g) ^ 2) := by
    have hsymm := J_symm A hε (fun x => f x - g x) (fun x => Fu x - Fv x) (hfc.sub hgc)
      (hFuc.sub hFvc)
    have e1 : A.integral (fun x => (f x - g x) * A.J ε (fun x => Fu x - Fv x) x) =
        A.integral ((A.J ε f - A.J ε g) * (Fu - Fv)) := by
      have : A.integral (fun x => (f x - g x) * A.J ε (fun x => Fu x - Fv x) x) =
          A.integral (A.J ε (fun x => f x - g x) * (fun x => Fu x - Fv x)) := hsymm.symm
      rw [this, J_sub' A f g]
      rfl
    rw [e1, integral_eq_wgt]
    have huv := smooth_sub A hu hv
    have hE0 : A.energy 0 (A.J ε f - A.J ε g) ≤ |CJ0| * A.integral ((f - g) ^ 2) := by
      have h1 : A.J ε f - A.J ε g = A.J ε (fun x => f x - g x) := by rw [J_sub' A f g]; rfl
      rw [h1]
      refine (energy_J_le' A hCJ0 hε hε1 (smooth_sub A hf hg)).trans ?_
      rw [energy_zero A _ (hfc.sub hgc)]
    calc ∑ i, ∫ z, wgt A i (fun _ => 1) z * A.hat i ((A.J ε f - A.J ε g) * (Fu - Fv)) z
        ≤ ∑ _i : A.ι, Cl * (|Cc0| * (|CJ0| * A.integral ((f - g) ^ 2))) := by
          refine Finset.sum_le_sum fun i _ => (hCl _ _ hu hv hRu hRv i).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ hCl0
          refine (hCc0 _ huv i).trans ?_
          refine (mul_le_mul_of_nonneg_right (le_abs_self _) (energy_nonneg A 0 _)).trans ?_
          exact mul_le_mul_of_nonneg_left hE0 (abs_nonneg _)
      _ = (Fintype.card A.ι : ℝ) * (Cl * (|Cc0| * |CJ0|)) * A.integral ((f - g) ^ 2) := by
          simp; ring
  -- term B
  have b1 : A.integral (fun x => (A.J ε Fv x - Fv x) ^ 2) ≤ |Cs| * CE * ε :=
    J_piece A hCs hε hε1 hFvs (hCE _ hv hRv)
  have b3 : A.integral (fun x => (Fw x - A.J δ Fw x) ^ 2) ≤ |Cs| * CE * δ := by
    have e3 : (fun x => (Fw x - A.J δ Fw x) ^ 2) = (A.J δ Fw - Fw) ^ 2 := by
      funext x; simp; ring
    rw [e3]
    exact J_piece A hCs hδ hδ1 hFws (hCE _ hw hRw)
  have b2 : A.integral (fun x => (Fv x - Fw x) ^ 2) ≤ CF * (D * (ε + δ)) := by
    refine (hCF _ _ hv hw hRv hRw).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hCF0
    exact J_two_piece A hCs hCi hCJ4 hε hε1 hδ hδ1 hg hRg'
  have hB : 2 * A.integral (fun x => (f x - g x) * (A.J ε Fv x - A.J δ Fw x)) ≤
      A.integral ((f - g) ^ 2) + c2 * (ε + δ) := by
    have h2 : 2 * A.integral (fun x => (f x - g x) * (A.J ε Fv x - A.J δ Fw x)) ≤
        A.integral (fun x => (f x - g x) ^ 2) +
          A.integral (fun x => (A.J ε Fv x - A.J δ Fw x) ^ 2) :=
      int_two_mul_le A _ _ (hfc.sub hgc) (hJFv.sub hJFw)
    refine h2.trans ?_
    have e : (fun x => (A.J ε Fv x - A.J δ Fw x) ^ 2) =
        fun x => ((A.J ε Fv x - Fv x) + (Fv x - Fw x) + (Fw x - A.J δ Fw x)) ^ 2 := by
      funext x; ring
    rw [e]
    have h3 : A.integral (fun x => ((A.J ε Fv x - Fv x) + (Fv x - Fw x) +
        (Fw x - A.J δ Fw x)) ^ 2)
        ≤ 3 * A.integral (fun x => (A.J ε Fv x - Fv x) ^ 2) +
          3 * A.integral (fun x => (Fv x - Fw x) ^ 2) +
          3 * A.integral (fun x => (Fw x - A.J δ Fw x) ^ 2) :=
      int_sq_add3_le A _ _ _ (hJFv.sub hFvc) (hFvc.sub hFwc) (hFwc.sub hJFw)
    have e8 : A.integral (fun x => (f x - g x) ^ 2) = A.integral ((f - g) ^ 2) := rfl
    rw [e8]
    have h4 : 3 * A.integral (fun x => (A.J ε Fv x - Fv x) ^ 2) +
          3 * A.integral (fun x => (Fv x - Fw x) ^ 2) +
          3 * A.integral (fun x => (Fw x - A.J δ Fw x) ^ 2) ≤ c2 * (ε + δ) := by
      have hε0 : 0 ≤ |Cs| * CE * ε := by positivity
      have hδ0 : 0 ≤ |Cs| * CE * δ := by positivity
      have e9 : c2 * (ε + δ) = 3 * (|Cs| * CE * (ε + δ)) + 3 * (CF * (D * (ε + δ))) +
          3 * (|Cs| * CE * (ε + δ)) := by rw [hc2]; ring
      rw [e9]
      have : |Cs| * CE * ε ≤ |Cs| * CE * (ε + δ) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have : |Cs| * CE * δ ≤ |Cs| * CE * (ε + δ) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  -- assemble
  have hIA : 0 ≤ (Fintype.card A.ι : ℝ) * (Cl * (|Cc0| * |CJ0|)) * A.integral ((f - g) ^ 2) := by
    positivity
  have hfin : 2 * A.integral ((f - g) * (A.J ε Fu - A.J δ Fw)) ≤
      c1 * A.integral ((f - g) ^ 2) + c2 * (ε + δ) := by
    rw [hsplit, hc1]
    nlinarith
  have hεδ : 0 ≤ ε + δ := by linarith
  calc 2 * A.integral ((f - g) * (A.J ε Fu - A.J δ Fw))
      ≤ c1 * A.integral ((f - g) ^ 2) + c2 * (ε + δ) := hfin
    _ ≤ (c1 + c2) * (A.integral ((f - g) ^ 2) + ε + δ) := by
        have h1 : c1 * (ε + δ) ≥ 0 := by positivity
        have h2 : c2 * A.integral ((f - g) ^ 2) ≥ 0 := by positivity
        nlinarith

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
