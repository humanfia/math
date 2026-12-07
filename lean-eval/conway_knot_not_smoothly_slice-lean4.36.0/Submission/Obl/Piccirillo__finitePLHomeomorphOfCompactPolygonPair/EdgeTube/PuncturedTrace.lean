-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PuncturedTrace.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.BallPlaneFrame
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.HalfspaceTrace

open Set Metric Filter Function LeanEval.KnotTheory EuclideanGeometry
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open BallPlaneFrame

/-- A single ambient presentation of the punctured unknot, crossing the
bisecting plane in its marked germ, realizes the inside arc with compact
support strictly in the round ball. -/
theorem realize_punctured_unknot (G : R3 ≃ₜ R3) {A : Set R3}
    (cA : IsCompact A) (off : EqOn G id Aᶜ)
    (seam : ⇑G =ᶠ[𝓝 (axialPoint (-1/2))] id)
    (inside : ∀ t : ℝ, -1/2 < t → -1/2 < G (axialPoint t) 1)
    (outside : ∀ t : ℝ, t < -1/2 → G (axialPoint t) 1 < -1/2) :
    ∃ w : R3 ≃ₜ R3, SupportedIn w (ball 0 1) ∧
      ∀ x ∈ closedAxis, x ≠ pole → w x = invertPole (G (invertPole x)) := by
  let U := wall.trans (G.trans wall.symm)
  have offU : EqOn U id (wall ⁻¹' A)ᶜ := by
    intro z hz
    change wall.symm (G (wall z)) = z
    rw [off hz,id_eq,wall.symm_apply_apply]
  have seamU : ⇑U =ᶠ[𝓝 (0,0)] id := by
    have h₀ : wall (0,0) = axialPoint (-1/2) := by rw [wall_axis,sub_zero]
    filter_upwards [wall.continuous.continuousAt (x := (0,0)) (h₀.symm ▸ seam)] with x hx
    change wall.symm (G (wall x)) = x
    rw [hx,id_eq,wall.symm_apply_apply]
  obtain ⟨W,K,cK,below,fix,trace⟩ := TraceStack.separate_compact_trace frame
    (v := axialPoint 1) (by simp [axial_norm]) frame_axis (TraceStack.normed_transverse_shrinks Plane) U
    (wall.isCompact_preimage.mpr cA) offU seamU (fun t ht => by
      change (wall.symm (G (wall (0,t)))).2 < 0
      rw [wall_axis,height]
      linarith [inside (-1/2-t) (by linarith)]) (fun t ht => by
      change 0 < (wall.symm (G (wall (0,t)))).2
      rw [wall_axis,height]
      linarith [outside (-1/2-t) (by linarith)])
  let q := wall.symm.trans (W.trans wall)
  let L := wall '' K
  have cL : IsCompact L := cK.image wall.continuous
  have neg (z : R3) (hz : z ∈ L) : (wall.symm z).2 < 0 := by
    obtain ⟨p,hp,rfl⟩ := hz
    rw [wall.symm_apply_apply]
    exact below hp
  have notP : pole ∉ L := by
    intro hp
    have bad := neg _ hp
    rw [height] at bad
    norm_num [pole,axialPoint] at bad
  have outQ : EqOn q id Lᶜ := by
    intro x hx
    change wall (W (wall.symm x)) = x
    rw [fix (show wall.symm x ∉ K from fun h => hx ⟨_,h,wall.apply_symm_apply x⟩),id_eq,wall.apply_symm_apply]
  obtain ⟨w,_,val⟩ := invert_fixed_germ (R := 1) one_ne_zero q
    (outQ.eventuallyEq_of_mem (cL.isClosed.isOpen_compl.mem_nhds notP))
  have sub : L ⊆ ({pole}:Set R3)ᶜ := fun z hz he => notP ((mem_singleton_iff.mp he) ▸ hz)
  have cf : ContinuousOn invertPole L := (inversionChart pole one_ne_zero).continuousOn.mono sub
  refine ⟨w,⟨invertPole '' L,cL.image_of_continuousOn cf,?_,?_⟩,fun x hx xp => ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact mem_ball_zero_iff.mpr ((invert_sides (fun he => notP (he ▸ hz))).1.mpr (neg _ hz))
  · intro x hx
    have out : invertPole x ∉ L := fun he => hx ⟨invertPole x,he,invert_invert x⟩
    exact (val x).trans ((congrArg invertPole (outQ out)).trans (invert_invert x))
  · let z := invertPole x
    have zp : z ≠ pole := inversion_ne_center one_ne_zero xp
    have hz : (wall.symm z).2 ≤ 0 := le_of_not_gt fun h => by
      have large := (invert_sides zp).2.mpr h
      change 1 < ‖invertPole (invertPole x)‖ at large
      rw [invert_invert] at large
      exact (mem_closedBall_zero_iff.mp hx.1).not_gt large
    have eqMark : wall.symm z = (0,(wall.symm z).2) := by
      obtain ⟨t,ht⟩ := invert_mark hx.2
      change wall.symm (invertPole x) = (0,(wall.symm (invertPole x)).2)
      rw [← ht]
      rfl
    have line : W (wall.symm z) = U (wall.symm z) := by
      calc
        W (wall.symm z) = W (0,(wall.symm z).2) := congrArg W eqMark
        _ = U (0,(wall.symm z).2) := trace _ hz
        _ = U (wall.symm z) := congrArg U eqMark.symm
    have act : q z = G z := by
      change wall (W (wall.symm z)) = _
      rw [line]
      change wall (wall.symm (G (wall (wall.symm z)))) = _
      rw [wall.apply_symm_apply,wall.apply_symm_apply]
    exact (val x).trans (congrArg invertPole act)

/-- An ambiently unknotted complete line only has to stay on the correct
sides of the sphere. Its outside trace may be an arbitrary proper arc. -/
theorem realize_separated_diameter (g : R3 ≃ₜ R3)
    (left : ⇑g =ᶠ[𝓝 pole] id) (right : ⇑g =ᶠ[𝓝 (axialPoint 1)] id)
    (inside : MapsTo g openAxis (ball 0 1))
    (outside : ∀ x ∈ range axialPoint, 1 < ‖x‖ → 1 < ‖g x‖) :
    ∃ w : R3 ≃ₜ R3, SupportedIn w (ball 0 1) ∧ EqOn w g closedAxis := by
  obtain ⟨G,⟨A,cA,_,off⟩,gv⟩ := invert_fixed_germ (R := 1) one_ne_zero g left
  have seam : ⇑G =ᶠ[𝓝 (axialPoint (-1/2))] id := by
    have con : ContinuousAt invertPole (axialPoint (-1/2)) :=
      continuousAt_const.inversion continuousAt_const continuousAt_id seam_ne_pole
    filter_upwards [con.preimage_mem_nhds (invert_seam.symm ▸ right)] with x hx
    exact (gv x).trans ((congrArg invertPole hx).trans (invert_invert x))
  have inner (t : ℝ) (ht : -1/2 < t) : -1/2 < G (axialPoint t) 1 := by
    let z := axialPoint t
    have zt : z 1 = t := rfl
    have zp : z ≠ pole := fun he => by
      have eq : t = -1 := congrArg (fun x : R3 => x 1) he
      linarith
    have fin : ‖invertPole z‖ < 1 := (invert_sides zp).1.mpr (by rw [height,zt]; linarith)
    have gf : ‖g (invertPole z)‖ < 1 := mem_ball_zero_iff.mp (inside ⟨mem_ball_zero_iff.mpr fin,invert_mark ⟨t,rfl⟩⟩)
    have ne : g (invertPole z) ≠ pole := fun he => by
      rw [he,axial_norm] at gf
      norm_num at gf
    have neg := (invert_sides (inversion_ne_center (R := 1) one_ne_zero ne)).1.mp
      (show ‖invertPole (invertPole (g (invertPole z)))‖ < 1 by rwa [invert_invert])
    rw [height] at neg
    change -1/2 < G z 1
    rw [gv]
    linarith
  have outer (t : ℝ) (ht : t < -1/2) : G (axialPoint t) 1 < -1/2 := by
    let z := axialPoint t
    have zt : z 1 = t := rfl
    by_cases zp : z = pole
    · change G z 1 < -1/2
      rw [gv,zp]
      simp only [inversion_self,show g pole = pole from left.self_of_nhds]
      norm_num [pole,axialPoint]
    · have fout : 1 < ‖invertPole z‖ := (invert_sides zp).2.mpr (by rw [height,zt]; linarith)
      have gf := outside _ (invert_mark ⟨t,rfl⟩) fout
      have ne : g (invertPole z) ≠ pole := fun he => by
        rw [he,axial_norm] at gf
        norm_num at gf
      have pos := (invert_sides (inversion_ne_center (R := 1) one_ne_zero ne)).2.mp
        (show 1 < ‖invertPole (invertPole (g (invertPole z)))‖ by rwa [invert_invert])
      rw [height] at pos
      change G z 1 < -1/2
      rw [gv]
      linarith
  obtain ⟨w,sw,trace⟩ := realize_punctured_unknot G cA off seam inner outer
  refine ⟨w,sw,fun x hx => ?_⟩
  by_cases xp : x = pole
  · subst x
    have out : pole ∉ ball 0 1 := by rw [mem_ball_zero_iff,axial_norm]; norm_num
    exact (sw.eq_near out).self_of_nhds.trans left.self_of_nhds.symm
  · rw [trace x hx xp,gv]
    change invertPole (invertPole (g (invertPole (invertPole x)))) = g x
    rw [invert_invert,invert_invert]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
