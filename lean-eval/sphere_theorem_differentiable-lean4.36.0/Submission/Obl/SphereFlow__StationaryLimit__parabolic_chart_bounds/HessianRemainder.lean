import Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds.JetDamping

/-! The second-order nonlinear commutator with only first derivatives bounded. -/

open Set Filter Topology
open scoped ContDiff

namespace Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.B1

/-- The first coefficient derivative is bounded; the second is linear in the
Hessian of the conformal factor. -/
theorem conformal_coefficient_bounds {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set R2), IsOpen Ω → ∀ f c : R2 → ℝ,
      ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ c Ω → ∀ z ∈ Ω,
      (∀ j ≤ 1, nD j f z ≤ L) → (∀ j ≤ 2, nD j c z ≤ B) →
      nD 0 (fun y => Real.exp (-2 * f y) * c y) z ≤ C ∧
      nD 1 (fun y => Real.exp (-2 * f y) * c y) z ≤ C ∧
      nD 2 (fun y => Real.exp (-2 * f y) * c y) z ≤ C * (1 + nD 2 f z) := by
  obtain ⟨A, hA, ha⟩ := exp_tame 1 hL 2 (by omega)
  let D := A * (1 + 2 * L)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨4 * B * D, by positivity, ?_⟩
  intro Ω hΩ f c hf hc z hz hlow hcoef
  let G := fun y => Real.exp (-2 * f y)
  have hG : ContDiffOn ℝ ∞ G Ω := exp_contDiffOn hf
  have hSd : Sd 1 f z ≤ 2 * L := by
    convert! Sd_le_of_low (s := 1) le_rfl f z hlow using 1 <;> norm_num
  have hb0 : nD 0 G z ≤ D := by
    have h := ha Ω hΩ f hf z hz hlow 0 (by omega)
    have hs := Sd_mono (show 0 ≤ 1 by omega) f z
    dsimp [D]
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) hA)
  have hb1 : nD 1 G z ≤ D := by
    exact (ha Ω hΩ f hf z hz hlow 1 (by omega)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hA)
  have hb2 : nD 2 G z ≤ D * (1 + nD 2 f z) := by
    have h := ha Ω hΩ f hf z hz hlow 2 (by omega)
    rw [Sd_succ 1] at h
    have hb : A * (1 + Sd 1 f z + nD 2 f z) ≤
        A * (1 + 2 * L + nD 2 f z) := mul_le_mul_of_nonneg_left (by linarith) hA
    have hA0 : A ≤ D := by dsimp [D]; nlinarith
    have hn := nD_nonneg 2 f z
    have hAn := mul_le_mul_of_nonneg_right hA0 hn
    have hbd : nD 2 G z ≤ A * (1 + 2 * L + nD 2 f z) := by nlinarith
    dsimp [D] at *
    nlinarith
  have h0 := nD_mul_le hΩ hG hc hz 0
  have h1 := nD_mul_le hΩ hG hc hz 1
  have h2 := nD_mul_le hΩ hG hc hz 2
  norm_num [Finset.sum_range_succ] at h0 h1 h2
  have hc0 := hcoef 0 (by omega)
  have hc1 := hcoef 1 (by omega)
  have hc2 := hcoef 2 (by omega)
  have hg0 := nD_nonneg 0 G z
  have hg1 := nD_nonneg 1 G z
  have hg2 := nD_nonneg 2 G z
  have hc0' := nD_nonneg 0 c z
  have hc1' := nD_nonneg 1 c z
  have hc2' := nD_nonneg 2 c z
  have hf2 := nD_nonneg 2 f z
  have hp00 := mul_le_mul hb0 hc0 hc0' hD
  have hp01 := mul_le_mul hb0 hc1 hc1' hD
  have hp10 := mul_le_mul hb1 hc0 hc0' hD
  have hp02 := mul_le_mul hb0 hc2 hc2' hD
  have hp11 := mul_le_mul hb1 hc1 hc1' hD
  have hp20 := mul_le_mul hb2 hc0 hc0' (mul_nonneg hD (by positivity))
  have hBD := mul_nonneg hB hD
  have hBD2 := mul_nonneg hBD hf2
  refine ⟨?_, ?_, ?_⟩ <;> dsimp [G] at * <;> nlinarith

/-- Removing the principal term from two derivatives of a coefficient times
a second derivative only uses first and second derivatives of the coefficient. -/
theorem second_principal_remainder {Ω : Set R2} (hΩ : IsOpen Ω) {f c : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hc : ContDiffOn ℝ ∞ c Ω) {z : R2} (hz : z ∈ Ω)
    {C : ℝ} (hC : 0 ≤ C) (hc1 : nD 1 c z ≤ C)
    (hc2 : nD 2 c z ≤ C * (1 + nD 2 f z)) (i j : Fin 2) (wd : Fin 2 → Fin 2) :
    |dw wd (fun y => c y * pd (eb i) (pd (eb j) f) y) z -
      c z * pd (eb i) (pd (eb j) (dw wd f)) z| ≤
      3 * C * (1 + nD 2 f z ^ 2 + nD 3 f z) := by
  have hfs := hf.contDiffAt (hΩ.mem_nhds hz)
  have hpj := pd_contDiffOn hΩ hf (eb j)
  have hpij := pd_contDiffOn hΩ hpj (eb i)
  rw [← dw_pd_pd hΩ hf (eb i) (eb j) wd hz]
  have h := dw_mul_sub_le hΩ hc hpij hz wd
  norm_num [Finset.sum_range_succ] at h
  have hg0 : nD 0 (pd (eb i) (pd (eb j) f)) z ≤ nD 2 f z :=
    (nD_pd_eb_le (pd_contDiffAt hfs (eb j)) i 0).trans (nD_pd_eb_le hfs j 1)
  have hg1 : nD 1 (pd (eb i) (pd (eb j) f)) z ≤ nD 3 f z :=
    (nD_pd_eb_le (pd_contDiffAt hfs (eb j)) i 1).trans (nD_pd_eb_le hfs j 2)
  have hp1 := mul_le_mul hc1 hg1 (nD_nonneg _ _ _) hC
  have hp2 := mul_le_mul hc2 hg0 (nD_nonneg _ _ _)
    (mul_nonneg hC (by have := nD_nonneg 2 f z; positivity))
  have hf2 := nD_nonneg 2 f z
  have hf3 := nD_nonneg 3 f z
  have hsmall : nD 2 f z ≤ 1 + nD 2 f z ^ 2 := by nlinarith [sq_nonneg (nD 2 f z - 1)]
  have hscale := mul_le_mul_of_nonneg_left hsmall hC
  have hC0 := mul_nonneg hC hf3
  nlinarith

/-- The drift has a third derivative as its highest unbounded term. -/
theorem second_drift_bound {Ω : Set R2} (hΩ : IsOpen Ω) {f c : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hc : ContDiffOn ℝ ∞ c Ω) {z : R2} (hz : z ∈ Ω)
    {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hf1 : nD 1 f z ≤ L)
    (hc0 : nD 0 c z ≤ C) (hc1 : nD 1 c z ≤ C)
    (hc2 : nD 2 c z ≤ C * (1 + nD 2 f z)) (i : Fin 2) (wd : Fin 2 → Fin 2) :
    |dw wd (fun y => c y * pd (eb i) f y) z| ≤
      4 * C * (1 + L) * (1 + nD 2 f z ^ 2 + nD 3 f z) := by
  have hfs := hf.contDiffAt (hΩ.mem_nhds hz)
  have h := (abs_dw_le_nD wd _ z).trans (nD_mul_le hΩ hc (pd_contDiffOn hΩ hf (eb i)) hz 2)
  norm_num [Finset.sum_range_succ] at h
  have hp0 : nD 0 (pd (eb i) f) z ≤ L := (nD_pd_eb_le hfs i 0).trans hf1
  have hp1 := nD_pd_eb_le hfs i 1
  have hp2 := nD_pd_eb_le hfs i 2
  have h0 := mul_le_mul hc0 hp2 (nD_nonneg _ _ _) hC
  have h1 := mul_le_mul hc1 hp1 (nD_nonneg _ _ _) hC
  have h2 := mul_le_mul hc2 hp0 (nD_nonneg _ _ _)
    (mul_nonneg hC (by have := nD_nonneg 2 f z; positivity))
  have hq0 := nD_nonneg 2 f z
  have hr0 := nD_nonneg 3 f z
  have hsmall : nD 2 f z ≤ 1 + nD 2 f z ^ 2 := by nlinarith [sq_nonneg (nD 2 f z - 1)]
  have hscaled := mul_le_mul_of_nonneg_left hsmall hC
  have hscaledL := mul_le_mul_of_nonneg_left hsmall (mul_nonneg hC hL)
  have hprod := mul_nonneg (mul_nonneg hC hL) hr0
  have hCq := mul_nonneg hC (sq_nonneg (nD 2 f z))
  have hCLq := mul_nonneg (mul_nonneg hC hL) (sq_nonneg (nD 2 f z))
  nlinarith

/-- The Hessian equation has a remainder quadratic in the Hessian and linear
in the third derivative, with constants depending only on first jets. -/
theorem second_remainder_bound {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (k : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Set R2), IsOpen Ω → ∀ a b K,
      CoefOK Ω a b K → ∀ f, ContDiffOn ℝ ∞ f Ω → ∀ z ∈ Ω,
      CoefBd a b K z 2 B → (∀ j ≤ 1, nD j f z ≤ L) →
      ∀ wd : Fin 2 → Fin 2,
      |dw wd (Ff k a b K f) z - Real.exp (-2 * f z) * principalL a (dw wd f) z| ≤
        C * (1 + nD 2 f z ^ 2 + nD 3 f z) := by
  obtain ⟨C, hC, hc⟩ := conformal_coefficient_bounds hL hB
  refine ⟨|k| + 14 * C + 8 * C * (1 + L), by positivity, ?_⟩
  intro Ω hΩ a b K hcoef f hf z hz hbd hlow wd
  obtain ⟨ha, hb, hK⟩ := hcoef
  let ca := fun i j y => Real.exp (-2 * f y) * a i j y
  let cb := fun i y => Real.exp (-2 * f y) * b i y
  let cK := fun y => Real.exp (-2 * f y) * K y
  let D := 1 + nD 2 f z ^ 2 + nD 3 f z
  have hf2 := nD_nonneg 2 f z
  have hf3 := nD_nonneg 3 f z
  have hD : 1 ≤ D := by dsimp [D]; nlinarith [sq_nonneg (nD 2 f z)]
  have hcA (i j : Fin 2) := hc Ω hΩ f (a i j) hf (ha i j) z hz hlow
    (fun m hm => (hbd m hm).1 i j)
  have hcB (i : Fin 2) := hc Ω hΩ f (b i) hf (hb i) z hz hlow
    (fun m hm => (hbd m hm).2.1 i)
  have hcK := hc Ω hΩ f K hf hK z hz hlow (fun m hm => (hbd m hm).2.2)
  have hsA (i j : Fin 2) : ContDiffOn ℝ ∞ (ca i j) Ω := (exp_contDiffOn hf).mul (ha i j)
  have hsB (i : Fin 2) : ContDiffOn ℝ ∞ (cb i) Ω := (exp_contDiffOn hf).mul (hb i)
  have hsK : ContDiffOn ℝ ∞ cK Ω := (exp_contDiffOn hf).mul hK
  have hAterm (i j : Fin 2) : ContDiffOn ℝ ∞
      (fun y => ca i j y * pd (eb i) (pd (eb j) f) y) Ω :=
    (hsA i j).mul (pd_contDiffOn hΩ (pd_contDiffOn hΩ hf (eb j)) (eb i))
  have hBterm (i : Fin 2) : ContDiffOn ℝ ∞ (fun y => cb i y * pd (eb i) f y) Ω :=
    (hsB i).mul (pd_contDiffOn hΩ hf (eb i))
  have hAs : ContDiffOn ℝ ∞ (fun y => ∑ i, ∑ j, ca i j y * pd (eb i) (pd (eb j) f) y) Ω :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => hAterm i j
  have hBs : ContDiffOn ℝ ∞ (fun y => ∑ i, cb i y * pd (eb i) f y) Ω :=
    ContDiffOn.sum fun i _ => hBterm i
  have hexpand : Ff k a b K f = fun y => k +
      (∑ i, ∑ j, ca i j y * pd (eb i) (pd (eb j) f) y) +
      (∑ i, cb i y * pd (eb i) f y) - cK y := by
    funext y
    simp only [Ff, Qf, ca, cb, cK, mul_sub, mul_add, Finset.mul_sum, mul_assoc]
    ring
  have hdexpand : dw wd (Ff k a b K f) z = dw wd (fun _ => k) z +
      (∑ i, ∑ j, dw wd (fun y => ca i j y * pd (eb i) (pd (eb j) f) y) z) +
      (∑ i, dw wd (fun y => cb i y * pd (eb i) f y) z) - dw wd cK z := by
    rw [hexpand, dw_sub (((contDiffOn_const.add hAs).add hBs).contDiffAt (hΩ.mem_nhds hz))
      (hsK.contDiffAt (hΩ.mem_nhds hz)),
      dw_add ((contDiffOn_const.add hAs).contDiffAt (hΩ.mem_nhds hz))
        (hBs.contDiffAt (hΩ.mem_nhds hz)),
      dw_add contDiffAt_const (hAs.contDiffAt (hΩ.mem_nhds hz)),
      dw_sum _ (fun i _ => (ContDiffOn.sum fun j _ => hAterm i j).contDiffAt (hΩ.mem_nhds hz)),
      dw_sum _ (fun i _ => (hBterm i).contDiffAt (hΩ.mem_nhds hz))]
    congr 2
    congr 1
    exact Finset.sum_congr rfl fun i _ =>
      dw_sum _ (fun j _ => (hAterm i j).contDiffAt (hΩ.mem_nhds hz)) wd
  let RA := fun i j => dw wd (fun y => ca i j y * pd (eb i) (pd (eb j) f) y) z -
    ca i j z * pd (eb i) (pd (eb j) (dw wd f)) z
  let RB := fun i => dw wd (fun y => cb i y * pd (eb i) f y) z
  have hRA (i j : Fin 2) : |RA i j| ≤ 3 * C * D :=
    second_principal_remainder hΩ hf (hsA i j) hz hC (hcA i j).2.1 (hcA i j).2.2 i j wd
  have hRB (i : Fin 2) : |RB i| ≤ 4 * C * (1 + L) * D :=
    second_drift_bound hΩ hf (hsB i) hz hC hL (hlow 1 le_rfl)
      (hcB i).1 (hcB i).2.1 (hcB i).2.2 i wd
  have hAabs : |∑ i, ∑ j, RA i j| ≤ 12 * C * D := by
    calc
      _ ≤ ∑ i, ∑ j, |RA i j| := (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, 3 * C * D :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hRA i j
      _ = _ := by simp; ring
  have hBabs : |∑ i, RB i| ≤ 8 * C * (1 + L) * D := by
    calc
      _ ≤ ∑ i, |RB i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 2, 4 * C * (1 + L) * D := Finset.sum_le_sum fun i _ => hRB i
      _ = _ := by simp; ring
  have hKabs : |dw wd cK z| ≤ 2 * C * D := by
    have h := (abs_dw_le_nD wd cK z).trans hcK.2.2
    have hs : 1 + nD 2 f z ≤ 2 * D := by dsimp [D]; nlinarith [sq_nonneg (nD 2 f z - 1)]
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hs hC])
  have he : dw wd (Ff k a b K f) z - Real.exp (-2 * f z) * principalL a (dw wd f) z =
      dw wd (fun _ => k) z + (∑ i, ∑ j, RA i j) + (∑ i, RB i) - dw wd cK z := by
    rw [hdexpand]
    simp only [RA, RB, principalL, ca, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    ring
  rw [he]
  have htri : |dw wd (fun _ => k) z + (∑ i, ∑ j, RA i j) + (∑ i, RB i) - dw wd cK z| ≤
      |dw wd (fun _ => k) z| + |∑ i, ∑ j, RA i j| + |∑ i, RB i| + |dw wd cK z| := by
    have h1 := abs_add_le (dw wd (fun _ => k) z) (∑ i, ∑ j, RA i j)
    have h2 := abs_add_le (dw wd (fun _ => k) z + ∑ i, ∑ j, RA i j) (∑ i, RB i)
    have h3 := abs_sub (dw wd (fun _ => k) z + (∑ i, ∑ j, RA i j) + ∑ i, RB i) (dw wd cK z)
    linarith
  have hk := dw_const wd k z
  have hkD := mul_le_mul_of_nonneg_left hD (abs_nonneg k)
  change _ ≤ (|k| + 14 * C + 8 * C * (1 + L)) * D
  nlinarith

end Submission.Obl.SphereFlow__StationaryLimit__parabolic_chart_bounds
