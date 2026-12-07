-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AffineMarks.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.PositivePole
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.MeridianOrientation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.AffinePoleReduction
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.ArcParameter

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology ComplexConjugate
open Submission.Obl.Piccirillo__collarTriangulatedRegion

private theorem meridian_frame (a b : R3) (ne : a ≠ b) :
    ∃ E : (ℂ × ℝ) ≃ᵃ[ℝ] R3, E (0,0) = a ∧ E (0,1) = b ∧
      ∀ t : ℝ, E (0,t) = AffineMap.lineMap a b t := by
  let D := LinearEquiv.ofFinrankEq (R := ℝ) (ℂ × ℝ) R3 (by simp [Module.finrank_prod,R3])
  have nz : ((0,0):ℂ × ℝ) ≠ (0,1) := fun e => zero_ne_one (congrArg Prod.snd e)
  obtain ⟨B,ha,hb⟩ := affine_align_endpoints _ _ a b (D.injective.ne nz) ne
  let E := D.toAffineEquiv.trans B
  have Ea : E (0,0) = a := ha
  have Eb : E (0,1) = b := hb
  refine ⟨E,Ea,Eb,fun t => ?_⟩
  have scalar : AffineMap.lineMap ((0,0):ℂ × ℝ) (0,1) t = (0,t) := by
    ext <;> simp [AffineMap.lineMap_apply_module']
  have h := E.toAffineMap.apply_lineMap (0,0) (0,1) t
  change E _ = AffineMap.lineMap (E (0,0)) (E (0,1)) t at h
  rwa [scalar,Ea,Eb] at h

/-- An actual homeomorphism fixing a segment and equal to the identity near
one endpoint has positive affine linear part at its other endpoint. -/
theorem positive_affine_germ_along_segment (a b : R3) (ne : a ≠ b)
    (k : R3 ≃ₜ R3) (A : R3 ≃ᵃ[ℝ] R3) (fix : EqOn k id (segment ℝ a b))
    (near : ⇑k =ᶠ[𝓝 a] A) (last : ⇑k =ᶠ[𝓝 b] id) : 0 < A.linear.toLinearMap.det := by
  by_contra! h
  have negative := lt_of_le_of_ne h A.linear.isUnit_det'.ne_zero
  obtain ⟨Ea,E₀,E₁,Et⟩ := meridian_frame a b ne
  let H := Ea.toContinuousAffineEquiv.toHomeomorph
  let J := Complex.conjAe.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  let B := (Ea.symm.trans J.toAffineEquiv).trans Ea
  have reflect (x : ℂ × ℝ) : B (Ea x) = Ea (conj x.1,x.2) := by
    change Ea (J (Ea.symm (Ea x))) = _
    rw [Ea.symm_apply_apply]
    rfl
  have Ba : B a = a := by rw [← E₀,reflect,map_zero]
  have Bb : B b = b := by rw [← E₁,reflect,map_zero]
  have inv (x : R3) : B (B x) = x := by
    obtain ⟨y,rfl⟩ := Ea.surjective x
    rw [reflect,reflect]; simp
  have dJ : J.toLinearMap.det = -1 := by
    change (Complex.conjAe.toLinearEquiv.toLinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℝ))).det = -1
    rw [LinearMap.det_prodMap,Complex.det_conjAe,LinearMap.det_id,mul_one]
  have dB : B.linear.toLinearMap.det = -1 := (LinearMap.det_conj J.toLinearMap Ea.linear).trans dJ
  let D := B.trans A
  have pos : 0 < D.linear.toLinearMap.det := by
    change 0 < (A.linear.toLinearMap.comp B.linear.toLinearMap).det
    rw [LinearMap.det_comp,dB,mul_neg_one]
    exact neg_pos.mpr negative
  obtain ⟨Aa,Ab⟩ := affine_germ_fixes_endpoints a b k A fix near
  obtain ⟨G,_,Gfix,Ga,Gb⟩ := positive_pole_extension a b ne D
    ((congrArg A Ba).trans Aa) ((congrArg A Bb).trans Ab) pos
  let g := k.trans G.symm
  have ga : ⇑g =ᶠ[𝓝 a] B := by
    have tb : Tendsto B (𝓝 a) (𝓝 (B a)) := B.toContinuousAffineEquiv.continuous.tendsto a
    rw [Ba] at tb
    filter_upwards [near,Ga.comp_tendsto tb] with x hx gx
    apply G.symm_apply_eq.mpr
    change G (B x) = A (B (B x)) at gx
    exact hx.trans ((congrArg A (inv x)).symm.trans gx.symm)
  have gb : ⇑g =ᶠ[𝓝 b] id := by
    filter_upwards [last,Gb] with x hx gx
    exact G.symm_apply_eq.mpr (hx.trans gx.symm)
  let m := (H.trans g).trans H.symm
  have T₀ : Tendsto H (𝓝 (0,0)) (𝓝 a) := E₀ ▸ H.continuous.tendsto (0,0)
  have T₁ : Tendsto H (𝓝 (0,1)) (𝓝 b) := E₁ ▸ H.continuous.tendsto (0,1)
  apply incompatible_meridian_germs m
  · intro t ht
    have hu : H (0,t) ∈ segment ℝ a b := Et t ▸ lineMap_mem_segment ℝ a b ht
    change H.symm (G.symm (k (H _))) = _
    rw [fix hu,id_eq,show G.symm (H (0,t)) = H (0,t) from G.symm_apply_eq.mpr (Gfix hu).symm,H.symm_apply_apply]
  · filter_upwards [ga.comp_tendsto T₀] with x hx
    exact H.symm_apply_eq.mpr (hx.trans (reflect x))
  · filter_upwards [gb.comp_tendsto T₁] with x hx
    exact H.symm_apply_eq.mpr hx

/-- Extend both finite-affine pole germs of a homeomorphism fixing a segment
by a global PL homeomorphism that still fixes the segment pointwise. -/
theorem extend_both_pole_germs (a b : R3) (ne : a ≠ b) (h : R3 ≃ₜ R3)
    (fix : EqOn h id (segment ℝ a b)) (pa : PLAt h a) (pb : PLAt h b) :
    ∃ P : R3 ≃ₜ R3, AffineCharts P ∧ EqOn P id (segment ℝ a b) ∧
      ⇑P =ᶠ[𝓝 a] h ∧ ⇑P =ᶠ[𝓝 b] h := by
  apply both_poles_of_affine_germs a b ne _ h fix pa pb
  intro k A fixed ka kb
  obtain ⟨Aa,Ab⟩ := affine_germ_fixes_endpoints a b k A fixed ka
  obtain ⟨P,cP,fp,Pa,Pb⟩ := positive_pole_extension a b ne A Aa Ab
    (positive_affine_germ_along_segment a b ne k A fixed ka kb)
  exact ⟨P,cP,fp,Pa.trans ka.symm,Pb.trans kb.symm⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
