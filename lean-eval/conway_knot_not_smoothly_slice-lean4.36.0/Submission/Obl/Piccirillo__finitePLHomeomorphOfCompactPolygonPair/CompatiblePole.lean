import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PoleFactor
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AffineGermSign

-- Adapted from same-tree o154/x0408, CompatiblePole.lean at a5e61e9.
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology

private theorem axial_compatible_sign (t s : ℝ) (ne : t ≠ s) (g : R3 ≃ₜ R3)
    (A : R3 ≃ᵃ[ℝ] R3) (Aa : A (axialPoint t) = axialPoint t) (Ab : A (axialPoint s) = axialPoint s)
    (atA : ⇑g =ᶠ[𝓝 (axialPoint t)] A) (atB : ⇑g =ᶠ[𝓝 (axialPoint s)] id) :
    0 < A.linear.toLinearMap.det := by
  let H := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ R3 (axialPoint t))
  let w : CubicalVolume.E := ![0,s-t,0]
  have ht : H 0 = axialPoint t := by
    ext i
    fin_cases i
    · exact add_zero (0:ℝ)
    · exact add_zero t
    · exact add_zero (0:ℝ)
  have hs : H w = axialPoint s := by
    ext i
    fin_cases i
    · change (0:ℝ)+0=0
      simp
    · change t+(s-t)=s
      abel
    · change (0:ℝ)+0=0
      simp
  have mw : CubicalVolume.reflect w = w := by funext i; fin_cases i <;> simp [CubicalVolume.reflect,w]
  have ab : axialPoint t ≠ axialPoint s := fun e => ne (congrArg (fun x : R3 => x 1) e)
  apply CubicalVolume.positive_of_affine_extension _ _ H ht hs mw _ g A Aa Ab atA atB
  intro D da db positive
  have axD : EqOn D id (range axialPoint) := by
    rintro _ ⟨z,rfl⟩
    let k := (z-t)/(s-t)
    have val : AffineMap.lineMap (axialPoint t) (axialPoint s) k = axialPoint z := by
      ext i
      fin_cases i <;> simp [AffineMap.lineMap_apply_module',axialPoint,k]
      field_simp [sub_ne_zero.mpr ne.symm]
      ring
    rw [← val]
    exact (D.toAffineMap.apply_lineMap _ _ _).trans (by rw [show D.toAffineMap (axialPoint t) = axialPoint t from da,
      show D.toAffineMap (axialPoint s) = axialPoint s from db]; rfl)
  obtain ⟨G,sG,_,eg⟩ := supported_axial_affine D axD positive t (dist_pos.mpr ab.symm)
  exact ⟨G,eg,sG.eq_near (by rw [mem_ball]; exact lt_irrefl _)⟩

/-- A PL germ that fixes the local axis, with compatible orientation
witnessed by the identity germ at a second pole, extends to a homeomorphism
fixing the whole axis with arbitrarily small support at the first pole. -/
theorem supported_compatible_axial_pole (h : R3 ≃ₜ R3) (t s : ℝ) (ne : t ≠ s)
    (pl : Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.HasAffineFormulasAt h (axialPoint t)) (axis : ∀ᶠ d in 𝓝 t, h (axialPoint d) = axialPoint d)
    (other : ⇑h =ᶠ[𝓝 (axialPoint s)] id) {r : ℝ} (hr : 0 < r) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u (ball (axialPoint t) r) ∧
      EqOn u id (range axialPoint) ∧ ⇑u =ᶠ[𝓝 (axialPoint t)] h := by
  let a := axialPoint t
  let b := axialPoint s
  have ab : a ≠ b := fun e => ne (congrArg (fun x : R3 => x 1) e)
  let d := min r (dist b a)
  have hd : 0 < d := lt_min hr (dist_pos.mpr ab.symm)
  obtain ⟨A,W,lA,sW,lW,near⟩ := factor_axial_pole h t pl axis hd
  let k := W.symm.trans h
  have inv : W.symm a = a := W.symm_apply_eq.mpr (lW (mem_range_self t)).symm
  have ct : Tendsto W.symm (𝓝 a) (𝓝 a) := by simpa only [inv] using W.symm.continuous.tendsto a
  have ka : ⇑k =ᶠ[𝓝 a] A := by
    filter_upwards [ct.eventually near] with x hx
    change h (W.symm x) = A x
    exact hx.trans (congrArg A (W.apply_symm_apply x))
  have away : b ∉ ball a d := fun hb => (not_lt_of_ge (min_le_right ..)) (mem_ball.mp hb)
  have kb : ⇑k =ᶠ[𝓝 b] id := by
    filter_upwards [sW.eq_near away,other] with x hx he
    have wx : W.symm x = x := W.symm_apply_eq.mpr hx.symm
    change h (W.symm x) = x
    rwa [wx]
  have positive := axial_compatible_sign t s ne k A (lA (mem_range_self t)) (lA (mem_range_self s)) ka kb
  obtain ⟨V,sV,lV,eq⟩ := supported_axial_affine A lA positive t hr
  have wa : W a = a := lW (mem_range_self t)
  have tw : Tendsto W (𝓝 a) (𝓝 a) := by simpa only [wa] using W.continuous.tendsto a
  refine ⟨W.trans V,(sW.mono (ball_subset_ball (min_le_left ..))).trans sV,?_,?_⟩
  · intro x hx
    exact (congrArg V (lW hx)).trans (lV hx)
  · filter_upwards [near,eq.comp_tendsto tw] with x hx he using he.trans hx.symm

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
