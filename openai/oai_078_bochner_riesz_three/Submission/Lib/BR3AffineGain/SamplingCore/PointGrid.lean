-- Packaged from this workspace: x0114-sampling_lib, commit 537c09190a12, Submission/Lib/BR3Sampling/PointGrid.lean.
import Mathlib
import Submission.Lib.BR3Incidence

/-!
# Bounded planar grid counts

Adapted from: here:o005

The grid lemmas originated in this tree's o030 and were adapted into the o005
sampling package; their original file and declaration provenance is retained.

Promoted from the accepted module
`Submission.Obl.br3_weighted_graph_separation.Grid` (this tree, lib d0d5200eaa),
for the shared sampling and sparse normalization argument.
-/

namespace Submission.Lib.BR3AffineGain.SamplingCore

open Finset

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def scalarCell (ρ x : ℝ) : ℤ := ⌊x / ρ⌋

noncomputable def pointCell (ρ : ℝ) (x : Plane) : Fin 2 → ℤ :=
  fun i => scalarCell ρ (x i)

noncomputable def pointColor (ρ : ℝ) (x : Plane) : Fin 2 → ZMod 2 :=
  fun i => (pointCell ρ x i : ZMod 2)

noncomputable def slopeColor (ρ a : ℝ) : ZMod 2 := (scalarCell ρ a : ZMod 2)

theorem scalarCell_close {ρ : ℝ} (hρ : 0 < ρ) {x y : ℝ}
    (hcell : scalarCell ρ x = scalarCell ρ y) : |x - y| < ρ := by
  have hxlo := Int.floor_le (x / ρ)
  have hxhi := Int.lt_floor_add_one (x / ρ)
  have hylo := Int.floor_le (y / ρ)
  have hyhi := Int.lt_floor_add_one (y / ρ)
  change ⌊x / ρ⌋ = ⌊y / ρ⌋ at hcell
  rw [← hcell] at hylo hyhi
  apply (abs_lt).mpr
  constructor
  · have : -1 < x / ρ - y / ρ := by linarith
    rw [← sub_div] at this
    have := (lt_div_iff₀ hρ).mp this
    linarith
  · have : x / ρ - y / ρ < 1 := by linarith
    rw [← sub_div] at this
    have := (div_lt_iff₀ hρ).mp this
    linarith

-- The parity argument also appears in x0048's unaccepted GridExtensions.lean
-- on the parent o016 branch, at commit 1f70d96. Here the mesh is arbitrary.
theorem scalarCell_separated {ρ : ℝ} (hρ : 0 < ρ) {x y : ℝ}
    (hcolor : slopeColor ρ x = slopeColor ρ y)
    (hne : scalarCell ρ x ≠ scalarCell ρ y) : ρ ≤ |x - y| := by
  by_contra h
  have hxy : |x - y| < ρ := lt_of_not_ge h
  have hmul : |x / ρ - y / ρ| < 1 := by
    rw [← sub_div, abs_div, abs_of_pos hρ]
    exact (div_lt_one hρ).mpr hxy
  have hxlo := Int.floor_le (x / ρ)
  have hxhi := Int.lt_floor_add_one (x / ρ)
  have hylo := Int.floor_le (y / ρ)
  have hyhi := Int.lt_floor_add_one (y / ρ)
  have hreal1 : ((⌊x / ρ⌋ : ℤ) : ℝ) - ((⌊y / ρ⌋ : ℤ) : ℝ) < 2 := by
    linarith [(abs_lt.mp hmul).2]
  have hreal2 : -2 < ((⌊x / ρ⌋ : ℤ) : ℝ) - ((⌊y / ρ⌋ : ℤ) : ℝ) := by
    linarith [(abs_lt.mp hmul).1]
  have hint1 : (⌊x / ρ⌋ : ℤ) - (⌊y / ρ⌋ : ℤ) < 2 := by exact_mod_cast hreal1
  have hint2 : -2 < (⌊x / ρ⌋ : ℤ) - (⌊y / ρ⌋ : ℤ) := by exact_mod_cast hreal2
  have hc : (⌊x / ρ⌋ : ℤ) % 2 = (⌊y / ρ⌋ : ℤ) % 2 :=
    (ZMod.intCast_eq_intCast_iff' _ _ 2).mp hcolor
  change ⌊x / ρ⌋ ≠ ⌊y / ρ⌋ at hne
  omega

theorem pointCell_close {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane}
    (hcell : pointCell ρ x = pointCell ρ y) : dist x y < 2 * ρ := by
  calc
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| :=
      Submission.Lib.BR3Incidence.plane_dist_le x y
    _ < ρ + ρ := add_lt_add (scalarCell_close hρ (congrFun hcell 0))
      (scalarCell_close hρ (congrFun hcell 1))
    _ = 2 * ρ := by ring

theorem pointCell_separated {ρ : ℝ} (hρ : 0 < ρ) {x y : Plane}
    (hcolor : pointColor ρ x = pointColor ρ y)
    (hne : pointCell ρ x ≠ pointCell ρ y) : ρ ≤ dist x y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hc : slopeColor ρ (x i) = slopeColor ρ (y i) := congrFun hcolor i
  refine (scalarCell_separated hρ hc hi).trans ?_
  simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x - y) i)

theorem scalarCell_card {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    {X : Type*} (P : Finset X) (a : X → ℝ)
    (hbox : ∀ x ∈ P, |a x| ≤ 1) :
    ((P.image (fun x => scalarCell ρ (a x))).card : ℝ) ≤ 4 / ρ := by
  classical
  let cells : Finset ℤ := Icc ⌊-1 / ρ⌋ ⌊1 / ρ⌋
  have hsub : P.image (fun x => scalarCell ρ (a x)) ⊆ cells := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    apply mem_Icc.mpr
    exact ⟨Int.floor_mono ((div_le_div_iff_of_pos_right hρ).mpr (abs_le.mp (hbox x hx)).1),
      Int.floor_mono ((div_le_div_iff_of_pos_right hρ).mpr (abs_le.mp (hbox x hx)).2)⟩
  have horder : ⌊-1 / ρ⌋ ≤ ⌊1 / ρ⌋ :=
    Int.floor_mono ((div_le_div_iff_of_pos_right hρ).mpr (by norm_num))
  have hcard : (cells.card : ℝ) ≤ 2 / ρ + 2 := by
    rw [show cells.card = (⌊1 / ρ⌋ + 1 - ⌊-1 / ρ⌋).toNat by
      exact Int.card_Icc _ _]
    have hn : (0 : ℤ) ≤ ⌊1 / ρ⌋ + 1 - ⌊-1 / ρ⌋ := by omega
    have hh := Int.toNat_of_nonneg hn
    have hh' : (((⌊1 / ρ⌋ + 1 - ⌊-1 / ρ⌋).toNat : ℕ) : ℝ) =
        ((⌊1 / ρ⌋ + 1 - ⌊-1 / ρ⌋ : ℤ) : ℝ) := by exact_mod_cast hh
    rw [hh']
    push_cast
    have hhi := Int.floor_le (1 / ρ)
    have hlo := Int.lt_floor_add_one (-1 / ρ)
    simp only [div_eq_mul_inv, neg_mul, one_mul] at hhi hlo ⊢
    linarith
  have hρinv : 1 ≤ 1 / ρ := (one_le_div hρ).mpr hρ1
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hcard.trans (by
    simp only [div_eq_mul_inv] at hρinv ⊢
    norm_num at hρinv
    linarith))

theorem pointCell_card {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (P : Finset Plane) (hbox : ∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) :
    ((P.image (pointCell ρ)).card : ℝ) ≤ 16 / ρ ^ 2 := by
  classical
  let A := P.image (fun x => scalarCell ρ (x 0))
  let B := P.image (fun x => scalarCell ρ (x 1))
  have hsub : P.image (pointCell ρ) ⊆
      Fintype.piFinset (fun i : Fin 2 => if i = 0 then A else B) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hc
    apply Fintype.mem_piFinset.mpr
    intro i
    fin_cases i <;> simp [pointCell, A, B] <;> exact ⟨x, hx, rfl⟩
  have hcard : (P.image (pointCell ρ)).card ≤ A.card * B.card := by
    simpa [Fintype.card_piFinset, Fin.prod_univ_two] using card_le_card hsub
  calc
    ((P.image (pointCell ρ)).card : ℝ) ≤ (A.card : ℝ) * B.card := by exact_mod_cast hcard
    _ ≤ (4 / ρ) * (4 / ρ) := mul_le_mul
      (scalarCell_card hρ hρ1 P (fun x => x 0) fun x hx => (hbox x hx).1)
      (scalarCell_card hρ hρ1 P (fun x => x 1) fun x hx => (hbox x hx).2)
      (Nat.cast_nonneg _) (by positivity)
    _ = 16 / ρ ^ 2 := by ring

end Submission.Lib.BR3AffineGain.SamplingCore
