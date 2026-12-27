/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem angular_inner_integral :
    (∀ w ∈ Set.Ioo (-2 : ℝ) 2,
      MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun ρ : ℝ => 2 / (ρ ^ 2 + w * ρ + 1)) =
        4 / Real.sqrt (4 - w ^ 2) *
          (Real.pi / 2 - Real.arctan (w / Real.sqrt (4 - w ^ 2)))) ∧
    (∀ lam ∈ Set.Ioo (0 : ℝ) 4,
      MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun ρ : ℝ => 2 / (ρ ^ 2 + Real.sqrt (4 - lam) * ρ + 1)) +
        MeasureTheory.integral
          (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
          (fun ρ : ℝ => 2 / (ρ ^ 2 + (-Real.sqrt (4 - lam)) * ρ + 1)) =
        4 * Real.pi / Real.sqrt lam) := by
  have hpart1 :
      ∀ w ∈ Set.Ioo (-2 : ℝ) 2,
        MeasureTheory.integral
            (MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioi (0 : ℝ)))
            (fun ρ : ℝ => 2 / (ρ ^ 2 + w * ρ + 1)) =
          4 / Real.sqrt (4 - w ^ 2) *
            (Real.pi / 2 - Real.arctan (w / Real.sqrt (4 - w ^ 2))) := by
    intro w hw
    rcases hw with ⟨hw1, hw2⟩
    have hlam : (0 : ℝ) < 4 - w ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (4 - w ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hlam
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_sq : s ^ 2 = 4 - w ^ 2 := Real.sq_sqrt hlam.le
    have hden : ∀ ρ : ℝ, 0 < ρ ^ 2 + w * ρ + 1 := fun ρ => by
      nlinarith [sq_nonneg (2 * ρ + w)]
    let G : ℝ → ℝ := fun ρ => 4 / s * Real.arctan ((2 * ρ + w) / s)
    have hG_cont : Continuous G :=
      continuous_const.mul
        (Real.continuous_arctan.comp (f := (fun (ρ : ℝ) ↦ ((2 : ℝ) * ρ + w) / s)) (g := (arctan))
          (((continuous_const.mul (f := (fun (x : ℝ) ↦ { cauchy := ↑(nat_lit 2) : ℝ })) (g := (id)) continuous_id).add (f := ((fun (x : ℝ) ↦ { cauchy := ↑(nat_lit 2) : ℝ }) * id)) (g := (fun (x : ℝ) ↦ w)) continuous_const).div_const (f := ((fun (x : ℝ) ↦ { cauchy := ↑(nat_lit 2) : ℝ }) * id + fun (x : ℝ) ↦ w)) s))
    have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt G (2 / (ρ ^ 2 + w * ρ + 1)) ρ := by
      intro ρ _
      have hinner : HasDerivAt (fun x : ℝ => (2 * x + w) / s) (2 / s) ρ := by
        simpa using (((hasDerivAt_id ρ).const_mul (d := (id)) 2).add_const (f := (fun (y : ℝ) ↦ (2 : ℝ) * id y)) w).div_const (c := (fun (x : ℝ) ↦ (2 : ℝ) * id x + w)) s
      have hraw := ((Real.hasDerivAt_arctan ((2 * ρ + w) / s)).comp (h := (fun (x : ℝ) ↦ ((2 : ℝ) * x + w) / s)) (h₂ := (arctan)) ρ hinner).const_mul (d := (arctan ∘ fun (x : ℝ) ↦ ((2 : ℝ) * x + w) / s)) (4 / s)
      refine hraw.congr_deriv ?_
      have hquad_ne : ρ ^ 2 + w * ρ + 1 ≠ 0 := (hden ρ).ne'
      have hterm : 1 + ((2 * ρ + w) / s) ^ 2 = 4 * (ρ ^ 2 + w * ρ + 1) / s ^ 2 := by
        field_simp
        rw [hs_sq]
        ring
      rw [hterm]
      field_simp
    have hnonneg : ∀ ρ ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 / (ρ ^ 2 + w * ρ + 1) :=
      fun ρ _ => div_nonneg (by norm_num) (hden ρ).le
    have hlin : Filter.Tendsto (fun ρ : ℝ => (2 * ρ + w) / s) Filter.atTop Filter.atTop :=
      ((Filter.tendsto_id.const_mul_atTop (f := (id)) (by norm_num : (0 : ℝ) < 2)).atTop_add (f := (fun (x : ℝ) ↦ (2 : ℝ) * id x)) (g := (fun (x : ℝ) ↦ w))
        tendsto_const_nhds).atTop_div_const (f := (fun (ρ : ℝ) ↦ (2 : ℝ) * ρ + w)) hs_pos
    have hlim : Filter.Tendsto G Filter.atTop (nhds (4 / s * (Real.pi / 2))) :=
      ((Real.tendsto_arctan_atTop.mono_right (f := (arctan)) nhdsWithin_le_nhds).comp (f := (fun (ρ : ℝ) ↦ ((2 : ℝ) * ρ + w) / s)) (g := (arctan)) hlin).const_mul (f := (arctan ∘ fun (ρ : ℝ) ↦ ((2 : ℝ) * ρ + w) / s)) (4 / s)
    have hI := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg (g := (G)) (g' := (fun (x : ℝ) ↦ (2 : ℝ) / (x ^ (2 : ℕ) + w * x + (1 : ℝ))))
      (hG_cont.continuousWithinAt (f := (G))) hderiv hnonneg hlim
    rw [hI]
    simp only [G, mul_zero, zero_add]
    ring
  refine ⟨hpart1, ?_⟩
  intro lam hlam
  rcases hlam with ⟨hlam0, hlam4⟩
  set w : ℝ := Real.sqrt (4 - lam)
  have hw_sq : w ^ 2 = 4 - lam := Real.sq_sqrt (by linarith)
  have hw_mem : w ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by nlinarith, by nlinarith⟩
  have hnw_mem : -w ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hw_mem.2], by linarith [hw_mem.1]⟩
  rw [hpart1 w hw_mem, hpart1 (-w) hnw_mem]
  have h4w : 4 - w ^ 2 = lam := by linarith [hw_sq]
  have h4nw : 4 - (-w) ^ 2 = lam := by rw [neg_sq]; linarith [hw_sq]
  rw [h4w, h4nw, neg_div, Real.arctan_neg]
  ring

end Cl3DhN2Lattice
end
