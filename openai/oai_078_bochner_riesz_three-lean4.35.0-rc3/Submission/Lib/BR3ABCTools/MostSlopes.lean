/- Adapted from: here:o088
 Independent weighted ABC and probability helpers. -/

import Submission.Lib.BR3ABCTools.ABC

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Submission.Lib.BR3ABCTools

/-- A slope is bad if it has one small projection of a sufficiently dense relation. -/
def ABCModel.BadSlope {δ a b g h : ℝ} (M : ABCModel δ a b g h) (e : ℝ) (k : ℕ) : Prop :=
  ∃ H : Finset (ℝ × ℕ), H ⊆ M.A.product M.B ∧
    δ ^ e * M.A.card ≤ ∑ p ∈ H, M.ν p.2 ∧
    ((H.image (fun p => ⌊(p.1 + M.w k * M.v p.2) / δ⌋)).card : ℝ) ≤
      δ ^ (-e) * M.A.card

/-- The original probability mass of all bad slope tags, including repeated positions. -/
noncomputable def ABCModel.badMass {δ a b g h : ℝ} (M : ABCModel δ a b g h) (e : ℝ) : ℝ := by
  classical
  exact ∑ k ∈ M.C.filter (M.BadSlope e), M.ω k

/-- Restricting to a large set of bad slopes and normalizing its mass contradicts
weighted ABC. Thus the exceptional original mass is polynomially small. -/
theorem WeightedABC.most_slopes (hABC : WeightedABC)
    {a b g : ℝ} (hb : 0 < b) (hba : b ≤ a) (ha : a < 1)
    (hbg : a - b < g) (hg : g ≤ 1) :
    ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ D ≤ 1 ∧
      ∀ δ : ℝ, 0 < δ → δ < D → ∀ M : ABCModel δ a b g h,
        M.badMass e < δ ^ h := by
  classical
  obtain ⟨e, h, D, he, hh, hD, hD1, hno⟩ :=
    hABC.no_bad_models hb hba ha hbg hg
  refine ⟨e, h / 2, D, he, by positivity, hD, hD1, ?_⟩
  intro δ hδ hδD M
  by_contra hfail
  have hmass : δ ^ (h / 2) ≤ M.badMass e := le_of_not_gt hfail
  have hmasspos : 0 < M.badMass e := (Real.rpow_pos_of_pos hδ _).trans_le hmass
  have hδ1 : δ ≤ 1 := (hδD.trans_le hD1).le
  let S := M.C.filter (M.BadSlope e)
  let Z := M.badMass e
  have hZ : 0 < Z := hmasspos
  have hZS : Z = ∑ k ∈ S, M.ω k := rfl
  have hsub : S ⊆ M.C := Finset.filter_subset _ _
  have hpow : δ ^ (-(h / 2)) ≤ δ ^ (-h) :=
    Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hratio : δ ^ (-(h / 2)) / Z ≤ δ ^ (-h) := by
    apply (div_le_iff₀ hZ).mpr
    have hhpow : δ ^ (-h) * δ ^ (h / 2) = δ ^ (-(h / 2)) := by
      rw [← Real.rpow_add hδ]
      congr 1
      ring
    rw [← hhpow]
    exact mul_le_mul_of_nonneg_left hmass (Real.rpow_nonneg hδ.le _)
  let M' : ABCModel δ a b g h := {
    A := M.A
    B := M.B
    C := S
    v := M.v
    w := M.w
    ν := M.ν
    ω := fun k => M.ω k / Z
    nonempty := M.nonempty
    unit := M.unit
    sep := M.sep
    size := M.size
    column_unit := M.column_unit
    slope_unit := fun k hk => ⟨div_nonneg (M.slope_unit k (hsub hk)).1 hZ.le,
      (M.slope_unit k (hsub hk)).2⟩
    column_prob := M.column_prob
    slope_prob := by rw [← Finset.sum_div, ← hZS]; exact div_self hZ.ne'
    column_nc := by
      intro z r hδr hr1
      exact (M.column_nc z r hδr hr1).trans
        (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg (hδ.trans_le hδr).le _))
    slope_nc := by
      intro z r hδr hr1
      have hsum : (∑ k ∈ S.filter (fun k => |M.w k - z| ≤ r), M.ω k) ≤
          ∑ k ∈ M.C.filter (fun k => |M.w k - z| ≤ r), M.ω k := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
        intro k hk hnot
        exact (M.slope_unit k (Finset.mem_filter.mp hk).1).1
      calc
        (∑ k ∈ S.filter (fun k => |M.w k - z| ≤ r), M.ω k / Z) =
            (∑ k ∈ S.filter (fun k => |M.w k - z| ≤ r), M.ω k) / Z :=
          (Finset.sum_div _ _ _).symm
        _ ≤ (δ ^ (-(h / 2)) * r ^ g) / Z :=
          div_le_div_of_nonneg_right ((hsum.trans (M.slope_nc z r hδr hr1))) hZ.le
        _ = (δ ^ (-(h / 2)) / Z) * r ^ g := by ring
        _ ≤ δ ^ (-h) * r ^ g :=
          mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg (hδ.trans_le hδr).le _) }
  apply hno δ hδ hδD M'
  intro k hk hkpos
  exact (Finset.mem_filter.mp hk).2

end Submission.Lib.BR3ABCTools
