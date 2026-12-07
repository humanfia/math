import Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut.CoefficientClasses
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.ComplexCoordinates

/-!
# Root caps of straight lines (positive-transport form)

Positive transport tests a finite family of straight lines `(V, A)` (velocity and
position at time `0`, complex coordinates) by root caps: a velocity rectangle and a
position rectangle with the same unit orientation. The local root atoms of a cut sit
at time `1/2`, so `A = X - V/2`. A line cap therefore lies in a root cap of the atoms
of twice the widths (shear by `V/2`), which is covered by `2⁴` root caps of the original
widths. Hence the greedy class cap count of the cut controls every line cap.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open scoped Classical

open Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut
open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

/-- The line of a root atom in complex coordinates: velocity and position at time `0`. -/
noncomputable def lineV {n : ℕ} (V : Fin n → E2) (i : Fin n) : ℂ := planeComplex (V i)

noncomputable def lineA {n : ℕ} (V X : Fin n → E2) (i : Fin n) : ℂ :=
  planeComplex (X i - (1 / 2 : ℝ) • V i)

theorem lineA_add_smul {n : ℕ} (V X : Fin n → E2) (i : Fin n) (c : ℝ) :
    lineA V X i + c • lineV V i = planeComplex (X i + (c - 1 / 2) • V i) := by
  simp only [lineA, lineV, ← map_smul, ← map_add]
  congr 1
  module

/-- A line cap of a subfamily lies in an enlarged root cap of the atoms. -/
theorem lineCap_subset_capAtoms {n : ℕ} (V X : Fin n → E2) (Sub : Finset (Fin n))
    (r : ℂ) (hr : ‖r‖ = 1) (z w : E2) (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    Sub.filter (fun i =>
        Submission.Lib.BR3Transport.InRectangle (lineV V i) (planeComplex z) r B A ∧
        Submission.Lib.BR3Transport.InRectangle (lineA V X i) (planeComplex w) r B A) ⊆
      capAtoms V X Sub (complexRealFrame r hr) z (w + (1 / 2 : ℝ) • z) (2 * B) (2 * A) := by
  intro i hi
  obtain ⟨hiS, hv, hx⟩ := Finset.mem_filter.mp hi
  rw [lineV, ← complexRealFrame_rectangle r hr] at hv
  rw [lineA, ← complexRealFrame_rectangle r hr] at hx
  set U := complexRealFrame r hr
  refine Finset.mem_filter.mpr ⟨hiS, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hv.1.trans (by linarith)
  · exact hv.2.trans (by linarith)
  · have heq : U (X i - (w + (1 / 2 : ℝ) • z)) =
        U (X i - (1 / 2 : ℝ) • V i - w) + (1 / 2 : ℝ) • U (V i - z) := by
      rw [← map_smul, ← map_add]; congr 1; module
    rw [heq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc _ ≤ |(U (X i - (1 / 2 : ℝ) • V i - w)) 0| + |1 / 2 * (U (V i - z)) 0| := abs_add_le _ _
      _ ≤ B + 1 / 2 * B := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact add_le_add hx.1 (mul_le_mul_of_nonneg_left hv.1 (by norm_num))
      _ ≤ 2 * B := by linarith
  · have heq : U (X i - (w + (1 / 2 : ℝ) • z)) =
        U (X i - (1 / 2 : ℝ) • V i - w) + (1 / 2 : ℝ) • U (V i - z) := by
      rw [← map_smul, ← map_add]; congr 1; module
    rw [heq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc _ ≤ |(U (X i - (1 / 2 : ℝ) • V i - w)) 1| + |1 / 2 * (U (V i - z)) 1| := abs_add_le _ _
      _ ≤ A + 1 / 2 * A := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact add_le_add hx.2 (mul_le_mul_of_nonneg_left hv.2 (by norm_num))
      _ ≤ 2 * A := by linarith

/-- **Line cap count.** A subfamily of a class whose root caps (all orientations and
centres, at widths `B, A`) contain at most `K` atoms meets every line cap of widths
`B, A` in at most `16 K` lines. -/
theorem card_lineCap_le {n : ℕ} (V X : Fin n → E2) (cls Sub : Finset (Fin n))
    (hsub : Sub ⊆ cls) {B A K : ℝ} (hB : 0 < B) (hA : 0 < A)
    (hK : ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2), ((capAtoms V X cls U z w B A).card : ℝ) ≤ K)
    (r : ℂ) (hr : ‖r‖ = 1) (z₀ w₀ : ℂ) :
    ((Sub.filter (fun i =>
        Submission.Lib.BR3Transport.InRectangle (lineV V i) z₀ r B A ∧
        Submission.Lib.BR3Transport.InRectangle (lineA V X i) w₀ r B A)).card : ℝ) ≤
      16 * K := by
  obtain ⟨z, rfl⟩ := planeComplex.surjective z₀
  obtain ⟨w, rfl⟩ := planeComplex.surjective w₀
  have h1 := lineCap_subset_capAtoms V X Sub r hr z w B A hB.le hA.le
  have h2 : capAtoms V X Sub (complexRealFrame r hr) z (w + (1 / 2 : ℝ) • z) (2 * B) (2 * A) ⊆
      capAtoms V X cls (complexRealFrame r hr) z (w + (1 / 2 : ℝ) • z) (2 * B) (2 * A) :=
    capAtoms_mono_pop V X hsub _ _ _ _ _
  have h3 := card_capAtoms_enlarged_le V X cls (C₁ := 2) (by norm_num) hB hA
    (complexRealFrame r hr) z (w + (1 / 2 : ℝ) • z) (fun z' w' => hK _ z' w')
  have hceil : (⌈(2 : ℝ)⌉₊ : ℝ) = 2 := by norm_num
  rw [hceil] at h3
  calc _ ≤ ((capAtoms V X cls (complexRealFrame r hr) z (w + (1 / 2 : ℝ) • z)
        (2 * B) (2 * A)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (h1.trans h2)
    _ ≤ (2 : ℝ) ^ 4 * K := h3
    _ = 16 * K := by norm_num

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
