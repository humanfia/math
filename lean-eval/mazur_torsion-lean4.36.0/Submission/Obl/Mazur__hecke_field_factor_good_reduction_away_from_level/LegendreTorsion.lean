-- Adapted from o093/x0210 and x0211 at 76d217c.
import Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.ModularTorsionCover
import Submission.Lib.LegendreCover.LegendreFibers
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.LegendreEmbedding
namespace Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LegendreTorsion
open Polynomial WeierstrassCurve
open Submission.Lib.ModularCuspChart Submission.Lib.PrimeChartCusps
open Submission.Lib.LegendreCover
open Submission.Obl.Mazur__normalized_finite_j_open_smooth
noncomputable section
variable (R : Type*) [CommRing R]
/-- The equation y²=x(x−1)(x−t) over the ordered two-torsion chart. -/
def curve : WeierstrassCurve (chart R) := ⟨0, -(1+chartT R), 0, chartT R, 0⟩
theorem disc : (curve R).Δ = 16*(v R)^2 := by
  simp only [curve,Δ,b₂,b₄,b₆,b₈, v_eq]
  ring
theorem cFour : (curve R).c₄ = 16*(v R+1) := by
  simp only [curve,c₄,b₂,b₄,v_eq]
  ring
theorem elliptic (h₂ : IsUnit (2:R)) : (curve R).IsElliptic := by
  refine ⟨?_⟩
  rw [disc,show (16:chart R) = 2^4 by norm_num]
  have hu : IsUnit (2:chart R) := by simpa only [map_ofNat] using h₂.map (algebraMap R (chart R))
  exact (hu.pow 4).mul ((isUnit_iff_exists_inv.mpr ⟨_,v_mul_invV R⟩).pow 2)
theorem invariant [(curve R).IsElliptic] : (curve R).j = chartJ R := by
  rw [WeierstrassCurve.j,Units.inv_mul_eq_iff_eq_mul,coe_Δ',cFour,disc,chartJ,← mul_assoc]
  have h := normalizedJ_mul_v_sq R
  linear_combination -4096*h
private theorem trans (a : Algebra ℚ F) : letI := a; Transcendental ℚ j := by
  obtain rfl : a = ratFuncAlgebra := Subsingleton.elim _ _
  exact j_transcendental
universe v
variable [IsDomain R] [IsIntegrallyClosed R] [Algebra R ℚ] [IsFractionRing R ℚ]
/-- This works in residue characteristic three as well, without a short-form change of variables. -/
theorem splitting (p : ℕ) [Fact p.Prime] (hp : IsUnit (p:R)) (h₂ : IsUnit (2:R)) :
    letI := (chartToField R).toAlgebra
    ∃ f : (chart R)[X], f.Monic ∧ f.Separable ∧
      ∀ (L : Type v) [Field L] [Algebra F L] [IsSplittingField F L (f.map (chartToField R))],
        ∃ e : functionField p →+* L, e (sourceParameter p)⁻¹ = algebraMap F L j := by
  let := (chartToField R).toAlgebra
  have := chart_domain R
  have := chart_integrallyClosed R
  have := chart_fractionRing R
  have := elliptic R h₂
  have hj : algebraMap (chart R) F (curve R).j = j := by rw [invariant]; exact chartToField_J R
  have hp' : IsUnit (p : chart R) := by simpa only [map_natCast] using hp.map (algebraMap R (chart R))
  obtain ⟨c⟩ := complex_embedding_of_ratFunc (K := F)
  obtain ⟨f,hm,hs,h⟩ := ModularTorsionCover.modular_embedding.{v} p hp' (curve R) c (hj ▸ trans _)
  refine ⟨f,hm,hs,?_⟩
  intro L _ _ hsplit
  let : IsSplittingField F L (f.map (algebraMap (chart R) F)) := hsplit
  obtain ⟨e,he⟩ := h L
  exact ⟨e,he.trans (congrArg (algebraMap F L) hj)⟩
end
end Submission.Obl.Mazur__hecke_field_factor_good_reduction_away_from_level.LegendreTorsion
