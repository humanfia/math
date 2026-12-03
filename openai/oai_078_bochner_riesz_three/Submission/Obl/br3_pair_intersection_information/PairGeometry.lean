/-
Adapted from: here:o071

Finite pair cap helpers written by session x0270 on o071;
PairInformation was written by session x0303 (commit d13489b).
The library form has no dependency on any obligation module.
-/

import Submission.Obl.br3_pair_intersection_information.Enlargement
import Submission.Obl.br3_pair_intersection_information.Data

namespace Submission.Obl.br3_pair_intersection_information

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RateModel
open scoped Classical

lemma finite_row_nonneg {γ ρ a : ℝ} (F : PairCapData γ ρ a) (i : Fin F.n) :
    0 ≤ F.μ i := by
  rw [F.row]
  exact sum_nonneg fun j _ => F.nonneg i j

/-- Each original column determines doubled root rectangles for both
particle coordinates. -/
lemma root_rectangles {γ ρ a : ℝ} (F : PairCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (i : Fin F.n) (j : Fin F.m) (hij : 0 < F.p i j) :
    InRectangle (F.V i) (F.z j) (F.r j) 2 (2 * ρ ^ a) ∧
      InRectangle (F.A₀ i) (F.w j - F.c j • F.z j) (F.r j) 2 (2 * ρ ^ a) := by
  obtain ⟨hvR, hvI, hxR, hxI⟩ := F.compat i j hij
  have hp : InRectangle (F.A₀ i + F.c j • F.V i) (F.w j) (F.r j)
      (1 * ρ) (ρ ^ a * ρ) := by
    constructor
    · simpa only [one_mul] using hxR
    · simpa only [Real.rpow_add hρ, Real.rpow_one] using hxI
  have hi := transport_rectangle_to_root (F.time j).1 hρ1 ⟨hvR, hvI⟩ hp
  have hpow := (Real.rpow_pos_of_pos hρ a).le
  exact ⟨⟨by linarith, by linarith⟩, by simpa only [mul_one] using hi⟩

lemma unit_div_eq_mul_star {r s : ℂ} (hs : ‖s‖ = 1) : r / s = r * star s := by
  rw [div_eq_mul_inv, Complex.inv_eq_conj hs]
  rfl

/-- Intersection of two original column supports has the predicted
anisotropic cap mass, including the endpoint of parallel directions. -/
theorem pair_support_intersection_mass {γ ρ a : ℝ} (F : PairCapData γ ρ a)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (ha : 0 ≤ a)
    (j k : Fin F.m) (v : ℝ) (hv0 : 0 ≤ v) (hva : v ≤ a)
    (hdepth : ρ ^ v = max (ρ ^ a) |(F.r k * star (F.r j)).im|) :
    (∑ i ∈ univ.filter (fun i => 0 < F.p i j ∧ 0 < F.p i k), F.μ i) ≤
      4096 * ρ ^ (2 * a - (1 + γ) * v - F.h) := by
  let S := univ.filter fun i => 0 < F.p i j ∧ 0 < F.p i k
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    have hj₀ := (mem_filter.mp hi₀).2.1
    have hk₀ := (mem_filter.mp hi₀).2.2
    have hrootj₀ := root_rectangles F hρ hρ1.le i₀ j hj₀
    have hrootk₀ := root_rectangles F hρ hρ1.le i₀ k hk₀
    have hshape (i : Fin F.n) (hi : i ∈ S) :
        InRectangle (F.V i) (F.V i₀) (F.r j)
            ((2 : ℝ) ^ 3 * ρ ^ (a - v)) ((2 : ℝ) ^ 3 * ρ ^ a) ∧
          InRectangle (F.A₀ i) (F.A₀ i₀) (F.r j)
            ((2 : ℝ) ^ 3 * ρ ^ (a - v)) ((2 : ℝ) ^ 3 * ρ ^ a) := by
      have hj := (mem_filter.mp hi).2.1
      have hk := (mem_filter.mp hi).2.2
      have hrootj := root_rectangles F hρ hρ1.le i j hj
      have hrootk := root_rectangles F hρ hρ1.le i k hk
      norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
      have hpow := (Real.rpow_pos_of_pos hρ a).le
      rcases hva.eq_or_lt with heq | hlt
      · rw [heq, sub_self, Real.rpow_zero, mul_one]
        have hV := rectangle_difference hrootj.1 hrootj₀.1
        have hA := rectangle_difference hrootj.2 hrootj₀.2
        exact ⟨⟨hV.1.trans (by norm_num), hV.2.trans (by nlinarith)⟩,
          ⟨hA.1.trans (by norm_num), hA.2.trans (by nlinarith)⟩⟩
      · have hpowlt : ρ ^ a < ρ ^ v :=
          Real.rpow_lt_rpow_of_exponent_gt hρ hρ1 hlt
        have hsin : ρ ^ a < |(F.r k * star (F.r j)).im| :=
          (lt_max_iff.mp (hpowlt.trans_eq hdepth)).resolve_left (lt_irrefl _)
        have hsin_eq : ρ ^ v = |(F.r k * star (F.r j)).im| := by
          simpa only [max_eq_right hsin.le] using hdepth
        have hangle : 0 < |(F.r k / F.r j).im| := by
          rw [unit_div_eq_mul_star (F.time j).2, ← hsin_eq]
          exact Real.rpow_pos_of_pos hρ v
        have htan : 4 * (2 * ρ ^ a) / |(F.r k / F.r j).im| = 8 * ρ ^ (a - v) := by
          rw [unit_div_eq_mul_star (F.time j).2, ← hsin_eq, Real.rpow_sub hρ]
          ring
        have hV := rectangle_intersection_cover (F.time j).2 (F.time k).2 hangle
          hrootj.1 hrootj₀.1 hrootk.1 hrootk₀.1
        have hA := rectangle_intersection_cover (F.time j).2 (F.time k).2 hangle
          hrootj.2 hrootj₀.2 hrootk.2 hrootk₀.2
        rw [htan] at hV hA
        exact ⟨⟨hV.1, hV.2.trans (by nlinarith)⟩,
          ⟨hA.1, hA.2.trans (by nlinarith)⟩⟩
    have hh := capMassBound_enlarged hρ.le (finite_row_nonneg F) F.cap
      (sub_nonneg.mpr hva) (by linarith : a - v ≤ a) (by linarith : a ≤ 1 + a)
      (F.r j) (F.V i₀) (F.A₀ i₀) (F.time j).2 3 S hshape
    have heq : (1 + γ) * (a - v) + (1 - γ) * a - F.h =
        2 * a - (1 + γ) * v - F.h := by ring
    simpa only [heq, show (16 : ℝ) ^ 3 = 4096 by norm_num] using hh
  · have hempty : S = ∅ := not_nonempty_iff_eq_empty.mp hS
    change (∑ i ∈ S, F.μ i) ≤ _
    rw [hempty, sum_empty]
    positivity

end Submission.Obl.br3_pair_intersection_information
