import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1E2

/-!
# Energy inequality, part 3: the commutator terms (layer B1E)

`d`-dimensional port of o071's `An/CoreB1E3.lean` (scalar statements, applied componentwise):

* `comm_III`: `∫ ∂^w f · ([∂^w, J] h) ≤ α/2 energy n f + 1/(2α) C energy (n-1) h`;
* `II_chart`, `comm_II`: `-∫ ([∂^w, J] f) · ∂^w h ≤ α/2 Ca energy n f + 1/(2α) Cb energy (n-1) h`
  (one integration by parts, then `J_comm_energy1`);
* `chart_bound_abs`: unweighted chart integrals on `Kc` are bounded by the energies.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1E

open B1

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

theorem int_mul_le_eps (a b : M → ℝ) (ha : Continuous a) (hb : Continuous b) {α : ℝ}
    (hα : 0 < α) :
    A.integral (fun x => a x * b x) ≤
      α / 2 * A.integral (fun x => a x ^ 2) + 1 / (2 * α) * A.integral (fun x => b x ^ 2) := by
  have h1 : α / 2 * A.integral (fun x => a x ^ 2) = A.integral (fun x => α / 2 * a x ^ 2) :=
    (int_const_mul A _ _).symm
  have h2 : 1 / (2 * α) * A.integral (fun x => b x ^ 2) =
      A.integral (fun x => 1 / (2 * α) * b x ^ 2) := (int_const_mul A _ _).symm
  have h3 : A.integral (fun x => α / 2 * a x ^ 2) +
      A.integral (fun x => 1 / (2 * α) * b x ^ 2) =
      A.integral (fun x => α / 2 * a x ^ 2 + 1 / (2 * α) * b x ^ 2) :=
    (int_add' A (fun x => α / 2 * a x ^ 2) (fun x => 1 / (2 * α) * b x ^ 2) (by fun_prop)
      (by fun_prop)).symm
  rw [h1, h2, h3]
  apply int_mono' A _ _ (by fun_prop) (by fun_prop)
  intro x
  have h4 : α / 2 * a x ^ 2 + 1 / (2 * α) * b x ^ 2 - a x * b x =
      (α * a x - b x) ^ 2 / (2 * α) := by
    field_simp; ring
  have h5 : 0 ≤ (α * a x - b x) ^ 2 / (2 * α) := by positivity
  linarith

set_option maxHeartbeats 20000000 in
theorem dpart_sq_le_energy {f : M → ℝ} (hf : A.Smooth f) (n : ℕ) (i : A.ι) {k : ℕ}
    (hk : k ≤ n) (wd : Fin k → Fin d) :
    A.integral (fun x => A.dpart i wd f x ^ 2) ≤ A.energy n f := by
  rw [energy_eq A n f hf]
  have hnn : ∀ i' (j : ℕ) (w : Fin j → Fin d), 0 ≤ A.integral ((A.dpart i' w f) ^ 2) :=
    fun i' j w => integral_nonneg A _ fun x => sq_nonneg _
  calc A.integral (fun x => A.dpart i wd f x ^ 2)
      ≤ ∑ w : Fin k → Fin d, A.integral ((A.dpart i w f) ^ 2) := by
        rw [show (fun x => A.dpart i wd f x ^ 2) = (A.dpart i wd f) ^ 2 by
          funext x; simp only [Pi.pow_apply]]
        exact Finset.single_le_sum (f := fun w : Fin k → Fin d => A.integral ((A.dpart i w f) ^ 2))
          (fun w _ => hnn i k w) (Finset.mem_univ wd)
    _ ≤ ∑ j ∈ Finset.range (n + 1), ∑ w : Fin j → Fin d, A.integral ((A.dpart i w f) ^ 2) :=
        Finset.single_le_sum
          (f := fun j => ∑ w : Fin j → Fin d, A.integral ((A.dpart i w f) ^ 2))
          (fun j _ => Finset.sum_nonneg fun w _ => hnn i j w) (Finset.mem_range.2 (by omega))
    _ ≤ ∑ i', ∑ j ∈ Finset.range (n + 1), ∑ w : Fin j → Fin d,
          A.integral ((A.dpart i' w f) ^ 2) :=
        Finset.single_le_sum (f := fun i' => ∑ j ∈ Finset.range (n + 1),
          ∑ w : Fin j → Fin d, A.integral ((A.dpart i' w f) ^ 2))
          (fun i' _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun w _ => hnn i' j w)
          (Finset.mem_univ i)

theorem comm_III (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ f h : M → ℝ,
    A.Smooth f → A.Smooth h → ∀ α > 0, ∀ i, ∀ k ≤ n, ∀ wd : Fin k → Fin d,
    A.integral (fun x => A.dpart i wd f x *
      (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x)) ≤
      α / 2 * A.energy n f + 1 / (2 * α) * (C * A.energy (n - 1) h) := by
  have hC := fun k : ℕ => J_comm A k
  choose CJ hCJ using hC
  refine ⟨∑ k ∈ Finset.range (n + 1), |CJ k|, Finset.sum_nonneg fun k _ => abs_nonneg _, ?_⟩
  intro ε hε hε1 f h hf hh α hα i k hk wd
  have hhc := smooth_cont A hh
  have cf := dpart_cont A hf i wd
  have cc : Continuous (fun x => A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x) :=
    (dpart_cont A (J_smooth A hε h hhc) i wd).sub (J_continuous A hε _ (dpart_cont A hh i wd))
  refine (int_mul_le_eps A _ _ cf cc hα).trans ?_
  have h1 := dpart_sq_le_energy A hf n i hk wd
  have h2 : A.integral (fun x => (A.dpart i wd (A.J ε h) x - A.J ε (A.dpart i wd h) x) ^ 2) ≤
      (∑ k ∈ Finset.range (n + 1), |CJ k|) * A.energy (n - 1) h := by
    refine (hCJ k hε hε1 h hh i wd).trans ?_
    have hE := energy_nonneg A (k - 1) h
    have hE' := energy_mono A (show k - 1 ≤ n - 1 by omega) h hh
    have hc1 : |CJ k| ≤ ∑ k ∈ Finset.range (n + 1), |CJ k| :=
      Finset.single_le_sum (f := fun k => |CJ k|) (fun k _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    calc CJ k * A.energy (k - 1) h ≤ |CJ k| * A.energy (k - 1) h :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hE
      _ ≤ (∑ k ∈ Finset.range (n + 1), |CJ k|) * A.energy (n - 1) h :=
          mul_le_mul hc1 hE' hE (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hα2 : 0 ≤ α / 2 := by positivity
  have hα3 : 0 ≤ 1 / (2 * α) := by positivity
  have := mul_le_mul_of_nonneg_left h1 hα2
  have := mul_le_mul_of_nonneg_left h2 hα3
  linarith

/-- The commutator term with the derivative on `h`, integrated by parts once. -/
theorem II_chart {c h : M → ℝ} (hc : A.Smooth c) (hh : A.Smooth h) (i : A.ι) {k' : ℕ}
    (wd : Fin (k' + 1) → Fin d) {α : ℝ} (hα : 0 < α) {D₀ Bs : ℝ}
    (hD : ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (A.dens i) z ≤ D₀)
    (hBs : ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (sh A i) z ≤ Bs) (hD0 : 0 ≤ D₀) (hBs0 : 0 ≤ Bs) :
    -A.integral (fun x => c x * A.dpart i wd h x) ≤
      α / 2 * (2 * ((d : ℝ) + 1) * D₀ ^ 2 * (1 + Bs) ^ 2 * ∫ z, (Kc A i).indicator
        (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z) +
      1 / (2 * α) * ∫ z, (Kc A i).indicator (fun z => hs2 k' (A.hat i h) z) z := by
  have hT := (A.ch i).open_target
  have hcT : ContDiffOn ℝ ∞ (A.hat i c) (A.ch i).target := hc i
  have hhT : ContDiffOn ℝ ∞ (A.hat i h) (A.ch i).target := hh i
  have hsd : ContDiffOn ℝ ∞ (fun z => sh A i z * A.dens i z) (A.ch i).target :=
    (sh_smooth A i).mul (dens_smooth A i)
  set K₁ := 2 * ((d : ℝ) + 1) * D₀ ^ 2 * (1 + Bs) ^ 2 with hK₁
  set Φ := (A.ch i).target.indicator
    (fun z => c ((A.ch i).symm z) * sh A i z * A.dens i z) with hΦ
  have hΦT : ∀ z ∈ (A.ch i).target, Φ z = A.hat i c z * (sh A i z * A.dens i z) := by
    intro z hz; rw [hΦ, Set.indicator_of_mem hz]; simp only [Atlas.hat, Function.comp]; ring
  have hΦs : ContDiffOn ℝ ∞ Φ (A.ch i).target :=
    (hcT.mul hsd).congr fun z hz => hΦT z hz
  have hΦ0 : ∀ z, z ∉ Kc A i → Φ z = 0 := by
    intro z hz
    by_cases hzT : z ∈ (A.ch i).target
    · rw [hΦT z hzT, sh_zero A hzT hz]; ring
    · rw [hΦ, Set.indicator_of_notMem hzT]
  set a := wd 0
  set w' := Fin.tail wd
  have hwd : wd = Fin.cons a w' := (Fin.cons_self_tail wd).symm
  set X := dw w' (A.hat i h) with hX
  have hXs : ContDiffOn ℝ ∞ X (A.ch i).target := dw_contDiffOn hT hhT w'
  -- step 1: chart representation and integration by parts
  have e1 : A.integral (fun x => c x * A.dpart i wd h x) =
      -∫ z, pd (eb a) Φ z * X z := by
    rw [integral_c_dpart A (smooth_cont A hc) hh i wd]
    have e2 : (fun z => Φ z * dw wd (A.hat i h) z) = fun z => Φ z * fderiv ℝ X z (eb a) := by
      funext z
      by_cases hzT : z ∈ (A.ch i).target
      · rw [hwd, dw_cons (hhT.contDiffAt (hT.mem_nhds hzT))]; rfl
      · simp [hΦ, Set.indicator_of_notMem hzT]
    rw [show (fun z => (A.ch i).target.indicator
      (fun z => c ((A.ch i).symm z) * sh A i z * A.dens i z) z * dw wd (A.hat i h) z) =
      fun z => Φ z * dw wd (A.hat i h) z from rfl, e2]
    rw [ibp hT (Kc_compact A i) (Kc_sub A i) (hΦs.of_le (by exact_mod_cast le_top)) hΦ0
      (hXs.of_le (by exact_mod_cast le_top)) (eb a)]
    rfl
  rw [e1, neg_neg]
  -- step 2: pointwise bound
  have hpdΦ0 : ∀ z, z ∉ Kc A i → pd (eb a) Φ z = 0 := fun z hz =>
    pd_zero_of_not_mem (Kc_compact A i).isClosed hΦ0 hz _
  have hpt : ∀ z, pd (eb a) Φ z * X z ≤
      α / 2 * (K₁ * (Kc A i).indicator
        (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z) +
      1 / (2 * α) * (Kc A i).indicator (fun z => hs2 k' (A.hat i h) z) z := by
    intro z
    by_cases hzK : z ∉ Kc A i
    · rw [hpdΦ0 z hzK, Set.indicator_of_notMem hzK, Set.indicator_of_notMem hzK]; simp
    push Not at hzK
    have hzT := Kc_sub A i hzK
    have hn := hT.mem_nhds hzT
    rw [Set.indicator_of_mem hzK, Set.indicator_of_mem hzK]
    have eΦ : Φ =ᶠ[𝓝 z] fun y => A.hat i c y * (sh A i y * A.dens i y) := by
      filter_upwards [hn] with y hy using hΦT y hy
    have hd1 : DifferentiableAt ℝ (A.hat i c) z :=
      (hcT.contDiffAt hn).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun y => sh A i y * A.dens i y) z :=
      (hsd.contDiffAt hn).differentiableAt (by simp)
    rw [pd_congr eΦ, pd_mul hd1 hd2]
    have hsh : |sh A i z| ≤ 1 := sh_abs_le_one A i z
    have hdz : |A.dens i z| ≤ D₀ := by
      have := hD z hzK 0 (by norm_num); rwa [nD_zero] at this
    have b1 : |sh A i z * A.dens i z| ≤ D₀ := by
      rw [abs_mul]; nlinarith [abs_nonneg (A.dens i z), abs_nonneg (sh A i z)]
    have b2 : |pd (eb a) (fun y => sh A i y * A.dens i y) z| ≤ D₀ * (1 + Bs) := by
      refine (abs_pd_eb_le a _ z).trans ?_
      refine (nD1_mul_le hT (sh_smooth A i) (dens_smooth A i) hzT).trans ?_
      have h0 : nD 0 (sh A i) z ≤ 1 := by rw [nD_zero]; exact hsh
      have h1 := hBs z hzK 1 le_rfl
      have h2 := hD z hzK 1 le_rfl
      have h3 : nD 0 (A.dens i) z ≤ D₀ := hD z hzK 0 (by norm_num)
      have := mul_le_mul h0 h2 (nD_nonneg _ _ _) zero_le_one
      have := mul_le_mul h1 h3 (nD_nonneg _ _ _) hBs0
      nlinarith
    have b3 : |pd (eb a) (A.hat i c) z| ≤ nD 1 (A.hat i c) z := abs_pd_eb_le a _ z
    have b4 : |A.hat i c z| = nD 0 (A.hat i c) z := (nD_zero _ _).symm
    have hP : |pd (eb a) (A.hat i c) z * (sh A i z * A.dens i z) +
        A.hat i c z * pd (eb a) (fun y => sh A i y * A.dens i y) z| ≤
        D₀ * (1 + Bs) * (nD 0 (A.hat i c) z + nD 1 (A.hat i c) z) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (pd (eb a) (A.hat i c) z), abs_mul (A.hat i c z), b4]
      have n0 := nD_nonneg 0 (A.hat i c) z
      have n1 := nD_nonneg 1 (A.hat i c) z
      have ha' := mul_le_mul b3 b1 (abs_nonneg _) n1
      have hb' := mul_le_mul_of_nonneg_left b2 n0
      have h5 : 0 ≤ D₀ * Bs * nD 1 (A.hat i c) z := by positivity
      linarith only [ha', hb', h5]
    have hsq0 : nD 0 (A.hat i c) z ^ 2 ≤ hs2 0 (A.hat i c) z := by
      have := norm_sq_le_hs2 0 (A.hat i c) z
      rw [pow_zero, one_mul] at this
      exact this
    have hsq1 : nD 1 (A.hat i c) z ^ 2 ≤ (d : ℝ) * hs2 1 (A.hat i c) z := by
      have := norm_sq_le_hs2 1 (A.hat i c) z
      rw [pow_one] at this
      exact this
    have hPsq : (pd (eb a) (A.hat i c) z * (sh A i z * A.dens i z) +
        A.hat i c z * pd (eb a) (fun y => sh A i y * A.dens i y) z) ^ 2 ≤
        K₁ * (hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) := by
      rw [← sq_abs]
      have hq := pow_le_pow_left₀ (abs_nonneg _) hP 2
      refine hq.trans ?_
      have n0 := nD_nonneg 0 (A.hat i c) z
      have n1 := nD_nonneg 1 (A.hat i c) z
      have h00 := hs2_nonneg 0 (A.hat i c) z
      have h11 := hs2_nonneg 1 (A.hat i c) z
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have h2 : (nD 0 (A.hat i c) z + nD 1 (A.hat i c) z) ^ 2 ≤
          2 * ((d : ℝ) + 1) * (hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) := by
        nlinarith [sq_nonneg (nD 0 (A.hat i c) z - nD 1 (A.hat i c) z), mul_nonneg hd0 h00]
      calc (D₀ * (1 + Bs) * (nD 0 (A.hat i c) z + nD 1 (A.hat i c) z)) ^ 2
          = D₀ ^ 2 * (1 + Bs) ^ 2 * (nD 0 (A.hat i c) z + nD 1 (A.hat i c) z) ^ 2 := by ring
        _ ≤ D₀ ^ 2 * (1 + Bs) ^ 2 *
            (2 * ((d : ℝ) + 1) * (hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = K₁ * (hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) := by rw [hK₁]; ring
    have hXsq : X z ^ 2 ≤ hs2 k' (A.hat i h) z := dw_sq_le_hs2 w' (A.hat i h) z
    set Y := pd (eb a) (A.hat i c) z * (sh A i z * A.dens i z) +
        A.hat i c z * pd (eb a) (fun y => sh A i y * A.dens i y) z
    have hAM : Y * X z ≤ α / 2 * Y ^ 2 + 1 / (2 * α) * X z ^ 2 := by
      have h4 : α / 2 * Y ^ 2 + 1 / (2 * α) * X z ^ 2 - Y * X z =
          (α * Y - X z) ^ 2 / (2 * α) := by field_simp; ring
      have h5 : 0 ≤ (α * Y - X z) ^ 2 / (2 * α) := by positivity
      linarith
    have hα2 : 0 ≤ α / 2 := by positivity
    have hα3 : 0 ≤ 1 / (2 * α) := by positivity
    have := mul_le_mul_of_nonneg_left hPsq hα2
    have := mul_le_mul_of_nonneg_left hXsq hα3
    linarith
  -- step 3: integrate
  have i1 : Integrable (fun z => pd (eb a) Φ z * X z) := by
    apply integrable_of_on hT (Kc_compact A i) (Kc_sub A i)
    · exact ((pd_contDiffOn hT hΦs _).mul hXs).continuousOn
    · intro z hz; rw [hpdΦ0 z hz, zero_mul]
  have i2 : Integrable (fun z => (Kc A i).indicator
      (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z) := by
    apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
    exact ContinuousOn.integrableOn_compact (Kc_compact A i)
      (((hs2_continuousOn hT hcT 0).add (hs2_continuousOn hT hcT 1)).mono (Kc_sub A i))
  have i3 := ind_integrable A i hhT k'
  have j2 : Integrable (fun z => α / 2 * (K₁ * (Kc A i).indicator
      (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z)) :=
    (i2.const_mul _).const_mul _
  have j3 : Integrable (fun z => 1 / (2 * α) *
      (Kc A i).indicator (fun z => hs2 k' (A.hat i h) z) z) := i3.const_mul _
  calc ∫ z, pd (eb a) Φ z * X z
      ≤ ∫ z, (α / 2 * (K₁ * (Kc A i).indicator
          (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z) +
        1 / (2 * α) * (Kc A i).indicator (fun z => hs2 k' (A.hat i h) z) z) :=
        MeasureTheory.integral_mono i1 (j2.add j3) hpt
    _ = _ := by
        rw [MeasureTheory.integral_add j2 j3, integral_const_mul, integral_const_mul,
          integral_const_mul]

theorem abs_le_sum_abs {c : ℕ → ℝ} {n k : ℕ} (hk : k ≤ n) :
    |c k| ≤ ∑ j ∈ Finset.range (n + 1), |c j| :=
  Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (by omega))

theorem chart_bound_abs {C : ℝ} {j : ℕ}
    (hC : ∀ (f : M → ℝ), A.Smooth f → ∀ i,
      ∫ z, Set.indicator ((A.ch i) '' tsupport (A.σ i)) (fun z => hs2 j (A.hat i f) z) z ≤
        C * A.energy j f)
    {f : M → ℝ} (hf : A.Smooth f) (i : A.ι) {k : ℕ} (hk : j ≤ k) :
    ∫ z, (Kc A i).indicator (fun z => hs2 j (A.hat i f) z) z ≤ |C| * A.energy k f :=
  (hC f hf i).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (energy_nonneg A j f)).trans
    (mul_le_mul_of_nonneg_left (energy_mono A hk f hf) (abs_nonneg _)))

theorem comm_II (n : ℕ) : ∃ Ca Cb : ℝ, 0 ≤ Ca ∧ 0 ≤ Cb ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
    ∀ f h : M → ℝ, A.Smooth f → A.Smooth h → ∀ α > 0, ∀ i, ∀ k ≤ n, ∀ wd : Fin k → Fin d,
    -A.integral (fun x => (A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x) *
      A.dpart i wd h x) ≤
      α / 2 * (Ca * A.energy n f) + 1 / (2 * α) * (Cb * A.energy (n - 1) h) := by
  obtain ⟨Bs, hBs0, hBs⟩ := fin_bound (fun i B => ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (sh A i) z ≤ B)
    (fun i B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
    (fun i => by
      obtain ⟨B, _, h⟩ := bound_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
        (sh_smooth A i) 1
      exact ⟨B, h⟩)
  obtain ⟨D₀, hD00, hD0⟩ := fin_bound (fun i B => ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (A.dens i) z ≤ B)
    (fun i B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
    (fun i => by
      obtain ⟨B, _, h⟩ := bound_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
        (dens_smooth A i) 1
      exact ⟨B, h⟩)
  have hch := fun j : ℕ => chart_sq_le_energy A j
  choose Cch hCch using hch
  have hje := fun k : ℕ => J_comm_energy1 A k
  choose CJE hCJE using hje
  obtain ⟨CJ0, hCJ0⟩ := J_comm A 0
  set SJE := ∑ k ∈ Finset.range (n + 1), |CJE k| with hSJE
  have hSJE0 : 0 ≤ SJE := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Sch := ∑ j ∈ Finset.range (n + 1), |Cch j| with hSch
  have hSch0 : 0 ≤ Sch := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set K₁ := 2 * ((d : ℝ) + 1) * D₀ ^ 2 * (1 + Bs) ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ * (|Cch 0| + |Cch 1|) * SJE + |CJ0|, Sch + 1, by positivity, by positivity, ?_⟩
  intro ε hε hε1 f h hf hh α hα i k hk wd
  have hfc := smooth_cont A hf
  set c := fun x => A.dpart i wd (A.J ε f) x - A.J ε (A.dpart i wd f) x with hc_def
  have hcc : Continuous c :=
    (dpart_cont A (J_smooth A hε f hfc) i wd).sub (J_continuous A hε _ (dpart_cont A hf i wd))
  have hcs : A.Smooth c :=
    smooth_sub A (dpart_smooth A (J_smooth A hε f hfc) i wd)
      (J_smooth A hε _ (dpart_cont A hf i wd))
  have hEf := energy_nonneg A n f
  have hEh := energy_nonneg A (n - 1) h
  have hα2 : 0 ≤ α / 2 := by positivity
  have hα3 : 0 ≤ 1 / (2 * α) := by positivity
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · -- order zero: no integration by parts
    subst hk0
    have e : -A.integral (fun x => c x * A.dpart i wd h x) =
        A.integral (fun x => (-c x) * A.dpart i wd h x) := by
      have h1 : A.integral (fun x => -1 * (c x * A.dpart i wd h x)) =
          -1 * A.integral (fun x => c x * A.dpart i wd h x) := int_const_mul A (-1) _
      have h2 : (fun x => (-c x) * A.dpart i wd h x) =
          fun x => -1 * (c x * A.dpart i wd h x) := by funext x; ring
      rw [h2, h1]; ring
    rw [e]
    have hm : A.integral (fun x => (-c x) * A.dpart i wd h x) ≤
        α / 2 * A.integral (fun x => (-c x) ^ 2) +
          1 / (2 * α) * A.integral (fun x => A.dpart i wd h x ^ 2) :=
      int_mul_le_eps A _ _ hcc.neg (dpart_cont A hh i wd) hα
    refine hm.trans ?_
    have h1 : A.integral (fun x => (-c x) ^ 2) ≤ |CJ0| * A.energy n f := by
      have e2 : (fun x => (-c x) ^ 2) =
          (A.dpart i wd (A.J ε f) - A.J ε (A.dpart i wd f)) ^ 2 := by
        funext x; simp [c]; ring
      rw [e2]
      refine (hCJ0 hε hε1 f hf i wd).trans ?_
      have hE0 := energy_nonneg A (0 - 1) f
      calc CJ0 * A.energy (0 - 1) f ≤ |CJ0| * A.energy (0 - 1) f :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hE0
        _ ≤ |CJ0| * A.energy n f :=
            mul_le_mul_of_nonneg_left (energy_mono A (by omega) f hf) (abs_nonneg _)
    have h2 : A.integral (fun x => A.dpart i wd h x ^ 2) ≤ A.energy (n - 1) h :=
      dpart_sq_le_energy A hh (n - 1) i (Nat.zero_le _) wd
    have h3 : |CJ0| * A.energy n f ≤ (K₁ * (|Cch 0| + |Cch 1|) * SJE + |CJ0|) * A.energy n f := by
      apply mul_le_mul_of_nonneg_right _ hEf
      have : 0 ≤ K₁ * (|Cch 0| + |Cch 1|) * SJE := by positivity
      linarith
    have h4 : A.energy (n - 1) h ≤ (Sch + 1) * A.energy (n - 1) h := by nlinarith
    have := mul_le_mul_of_nonneg_left (h1.trans h3) hα2
    have := mul_le_mul_of_nonneg_left (h2.trans h4) hα3
    linarith
  · -- positive order: integrate by parts once
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hII := II_chart A hcs hh i wd hα (hD0 i) (hBs i) hD00 hBs0
    refine hII.trans ?_
    have hsplit : ∫ z, (Kc A i).indicator
        (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z =
        (∫ z, (Kc A i).indicator (fun z => hs2 0 (A.hat i c) z) z) +
        ∫ z, (Kc A i).indicator (fun z => hs2 1 (A.hat i c) z) z := by
      rw [← MeasureTheory.integral_add (ind_integrable A i (g := A.hat i c) (hcs i) 0)
        (ind_integrable A i (g := A.hat i c) (hcs i) 1)]
      congr 1
      funext z
      by_cases hz : z ∈ Kc A i
      · simp [Set.indicator_of_mem hz]
      · simp [Set.indicator_of_notMem hz]
    have hE1c : A.energy 1 c ≤ |CJE (k' + 1)| * A.energy n f := by
      refine (hCJE (k' + 1) hε hε1 f hf i wd).trans ?_
      have hE := energy_nonneg A (k' + 1) f
      calc CJE (k' + 1) * A.energy (k' + 1) f ≤ |CJE (k' + 1)| * A.energy (k' + 1) f :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hE
        _ ≤ |CJE (k' + 1)| * A.energy n f :=
            mul_le_mul_of_nonneg_left (energy_mono A hk f hf) (abs_nonneg _)
    have b0 := chart_bound_abs A (hCch 0) hcs i (show 0 ≤ 1 by norm_num)
    have b1 := chart_bound_abs A (hCch 1) hcs i (le_refl 1)
    have bh := chart_bound_abs A (hCch k') hh i (show k' ≤ n - 1 by omega)
    have hE1c0 := energy_nonneg A 1 c
    have hS1 : |CJE (k' + 1)| ≤ SJE := abs_le_sum_abs (c := CJE) hk
    have k1 : (∫ z, (Kc A i).indicator
        (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z) ≤
        (|Cch 0| + |Cch 1|) * SJE * A.energy n f := by
      rw [hsplit]
      have h5 : (|Cch 0| + |Cch 1|) * A.energy 1 c ≤
          (|Cch 0| + |Cch 1|) * (SJE * A.energy n f) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hE1c.trans (mul_le_mul_of_nonneg_right hS1 hEf)
      nlinarith
    have k2 : (∫ z, (Kc A i).indicator (fun z => hs2 k' (A.hat i h) z) z) ≤
        (Sch + 1) * A.energy (n - 1) h := by
      refine bh.trans ?_
      apply mul_le_mul_of_nonneg_right _ hEh
      have hS2 : |Cch k'| ≤ Sch := abs_le_sum_abs (c := Cch) (show k' ≤ n by omega)
      linarith
    have k3 : K₁ * (∫ z, (Kc A i).indicator
        (fun z => hs2 0 (A.hat i c) z + hs2 1 (A.hat i c) z) z) ≤
        (K₁ * (|Cch 0| + |Cch 1|) * SJE + |CJ0|) * A.energy n f := by
      have := mul_le_mul_of_nonneg_left k1 hK₁0
      have h6 : 0 ≤ |CJ0| * A.energy n f := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left k3 hα2
    have := mul_le_mul_of_nonneg_left k2 hα3
    rw [← hK₁]
    linarith

end B1E
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
