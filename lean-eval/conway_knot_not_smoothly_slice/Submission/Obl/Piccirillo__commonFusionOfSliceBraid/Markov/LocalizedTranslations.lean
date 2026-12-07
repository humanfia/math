import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.AffineCutoff
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.FinitePLCalculus
import Submission.Obl.Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.Displacement

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.PolygonalMoves
open Piccirillo__collarTriangulatedRegion (Formulas)
open Piccirillo__rectangularLinkOfGridReading (finitePL_of_pieces finitePL_trans finitePL_symm)
open scoped Topology NNReal
noncomputable section

/-- A small displacement multiplied by a compactly supported Lipschitz piecewise
linear scalar field has a finite PL homeomorphism as its exact realization. -/
theorem small_weighted_displacements {ρ : R3 → ℝ} {L : ℝ≥0} {K : Set R3} (lρ : LipschitzWith L ρ)
    (pρ : Formulas ρ) (compact : IsCompact K) (off : EqOn ρ 0 Kᶜ) :
    ∃ η > (0 : ℝ), ∀ d : R3, ‖d‖ < η → ∃ k : R3 ≃ₜ R3, FinitePL k ∧ ∀ x, k x = x+ρ x • d := by
  let η := 1/(2*((L:ℝ)+1))
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,fun d small => ?_⟩
  let T := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  have lp : LipschitzWith (1/2 : ℝ≥0) (fun x => ρ x • d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hdL : ‖d‖*(L:ℝ) ≤ 1/2 := by
      have he := (lt_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp small
      nlinarith [norm_nonneg d]
    rw [dist_eq_norm,← sub_smul,norm_smul,← dist_eq_norm]
    calc
      _ ≤ ((L:ℝ)*dist x y)*‖d‖ := mul_le_mul_of_nonneg_right (lρ.dist_le_mul x y) (norm_nonneg d)
      _ = (‖d‖*(L:ℝ))*dist x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hdL dist_nonneg
  obtain ⟨k,eq⟩ := Piccirillo__piecewiseAffineCoordinatesForSmoothGerm.homeomorph_of_displacement _ lp
  have form : Formulas k := by
    rw [show ⇑k = (fun x => x+T (ρ x)) from funext eq]
    exact Formulas.id.add ((Formulas.affine T.toLinearMap.toAffineMap).comp pρ)
  exact ⟨k,finitePL_of_pieces form compact (fun x hx => by simp [eq,off hx]),eq⟩

/-- All small translations of a compact set in an open region can be realized
with one common compact support, by finite PL ambient homeomorphisms. -/
theorem small_relative_translations {C U : Set R3} (hc : IsCompact C) (ho : IsOpen U) (hin : C ⊆ U) :
    ∃ (K : Set R3) (η : ℝ), IsCompact K ∧ K ⊆ U ∧ 0 < η ∧ ∀ d : R3, ‖d‖ < η →
      ∃ k : R3 ≃ₜ R3, FinitePL k ∧ EqOn k id Kᶜ ∧ ∀ x ∈ C, k x = x+d := by
  obtain ⟨β,L,K,lip,pieces,compact,inside,_,onC,offK⟩ := exists_affine_cutoff hc ho hin
  let ρ (x : R3) := min (β x) 1
  have lρ : LipschitzWith L ρ := lip.min_const 1
  have pρ : Formulas ρ := pieces.min (Formulas.const 1)
  have off : EqOn ρ 0 Kᶜ := fun x hx => by simp [ρ,offK hx]
  obtain ⟨η,pos,move⟩ := small_weighted_displacements lρ pρ compact off
  refine ⟨K,η,compact,inside,pos,fun d small => ?_⟩
  obtain ⟨k,pl,eq⟩ := move d small
  exact ⟨k,pl,fun x hx => by simp [eq,off hx],fun x hx => by simp [eq,ρ,min_eq_right (onC x hx)]⟩

/-- Realize the endpoint of a path of translations on a compact set with
support in any open region containing all its positions. -/
theorem relative_translation_path {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (s : T → R3) (cs : Continuous s) {C U : Set R3} (hc : IsCompact C) (ho : IsOpen U)
    (inside : ∀ t x, x ∈ C → x+s t ∈ U) (a b : T) :
    ∃ (k : R3 ≃ₜ R3) (K : Set R3), FinitePL k ∧ IsCompact K ∧ K ⊆ U ∧ EqOn k id Kᶜ ∧
      ∀ x ∈ C, k (x+s a) = x+s b := by
  let R (a b : T) := ∃ (k : R3 ≃ₜ R3) (K : Set R3), FinitePL k ∧ IsCompact K ∧ K ⊆ U ∧
    EqOn k id Kᶜ ∧ ∀ x ∈ C, k (x+s a) = x+s b
  have sym {a b} : R a b → R b a := by
    rintro ⟨k,K,pl,comp,sub,fix,eq⟩
    exact ⟨k.symm,K,finitePL_symm pl,comp,sub,fun x hx => k.injective ((k.apply_symm_apply x).trans (fix hx).symm),
      fun x hx => k.symm_apply_eq.mpr (eq x hx).symm⟩
  apply PreconnectedSpace.induction₂' R _ _ a b
  · intro t
    obtain ⟨K,η,comp,sub,pos,move⟩ := small_relative_translations
      (hc.image (continuous_id.add continuous_const)) ho (image_subset_iff.mpr (inside t))
    filter_upwards [cs.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (s t) pos)] with v hv
    obtain ⟨k,pl,fix,eq⟩ := move (s v-s t) (mem_ball_iff_norm.mp hv)
    have r : R t v := ⟨k,K,pl,comp,sub,fix,fun x hx => by
      rw [eq _ (mem_image_of_mem (fun z => z+s t) hx)]; abel⟩
    exact ⟨r,sym r⟩
  · refine ⟨?_⟩
    rintro t u v ⟨k,K,kpl,kc,kin,kfix,ek⟩ ⟨j,J,jpl,jc,jin,jfix,ej⟩
    refine ⟨k.trans j,K ∪ J,finitePL_trans kpl jpl,kc.union jc,union_subset kin jin,?_,fun x hx => ?_⟩
    · intro x hx
      rw [Homeomorph.trans_apply,kfix (fun h => hx (Or.inl h))]
      exact jfix (fun h => hx (Or.inr h))
    · rw [Homeomorph.trans_apply,ek x hx,ej x hx]

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
