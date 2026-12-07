-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleReference.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.RectangleProfile
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.PuncturedTrace

open Set Metric Filter Function LeanEval.KnotTheory EuclideanGeometry
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open BallPlaneFrame

/-- Open the planar reference rectangle into a compact perturbation of the
standard axis, supported beyond the marked dividing plane. -/
theorem punctured_rectangle_model :
    ∃ J : R3 ≃ₜ R3, SupportedIn J {x | |x 1+1| < 1/3} ∧
      ∀ t : ℝ, J (axialPoint t) ≠ pole ∧ invertPole (J (axialPoint t)) ∈ modelRectangle ∧
        J (axialPoint t) 1 = t := by
  let H (s : ℝ) (x : R3) : R3 := !₂[x 0+s*rectWidth (x 1+1),x 1,x 2]
  have h₀ (x : R3) : H 0 x = x := by
    ext i
    fin_cases i <;> simp [H]
  have cc : Continuous (uncurry H) := by
    change Continuous (fun p : ℝ × R3 => WithLp.toLp 2 ![p.2 0+p.1*rectWidth (p.2 1+1),p.2 1,p.2 2])
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp
    · exact ((by fun_prop : Continuous (fun p : ℝ × R3 => p.2 0))).add
        (continuous_fst.mul (rectWidth_cont.comp (by fun_prop)))
    all_goals fun_prop
  have inj (s : ℝ) : Injective (H s) := by
    intro x y eq
    have h (i : Fin 3) := congrArg (fun z : R3 => z i) eq
    have h₁ : x 1 = y 1 := h 1
    ext i
    fin_cases i
    · have h₂ : x 0+s*rectWidth (x 1+1) = y 0+s*rectWidth (y 1+1) := h 0
      rwa [h₁,add_left_inj] at h₂
    · exact h₁
    · exact h 2
  let C := axialPoint '' Icc (-4/3:ℝ) (-2/3)
  let U : Set R3 := {x | |x 1+1| < 1/3}
  let S : Set R3 := {x | 1/4 < |x 1+1|}
  have con : Continuous (fun x : R3 => |x 1+1|) := by fun_prop
  have ca : Continuous axialPoint := by
    change Continuous (fun t : ℝ => WithLp.toLp 2 ![0,t,0])
    fun_prop
  obtain ⟨J,sJ,act⟩ := transport_marked_isotopy H (isCompact_Icc.image ca : IsCompact C)
    isOpen_univ (subset_univ _) (isOpen_lt continuous_const con : IsOpen S)
    (isOpen_lt con continuous_const : IsOpen U) cc.continuousOn (fun t _ => (inj t).injOn)
    (fun s _ x hx => by
      have off : rectWidth (x 1+1) = 0 := rectWidth_off (le_of_lt hx.2)
      change !₂[x 0+s*rectWidth (x 1+1),x 1,x 2] = !₂[x 0+0*rectWidth (x 1+1),x 1,x 2]
      rw [off,mul_zero,zero_mul]) (fun s _ x hx => by
      change |x 1+1| < 1/3
      have le : |x 1+1| ≤ 1/4 := le_of_not_gt hx.2
      linarith)
  have model (t : ℝ) : J (axialPoint t) = !₂[rectWidth (t+1),t,0] := by
    by_cases ht : t ∈ Icc (-4/3:ℝ) (-2/3)
    · have eq := act (axialPoint t) ⟨t,ht,rfl⟩
      rw [h₀] at eq
      change J (axialPoint t) = !₂[0+1*rectWidth (t+1),t,0] at eq
      simpa only [one_mul,zero_add] using eq
    · have out : axialPoint t ∉ U := fun h => ht (by
        obtain ⟨lo,hi⟩ := abs_lt.mp (show |t+1| < 1/3 from h)
        exact ⟨by linarith,by linarith⟩)
      have ht' : 1/4 ≤ |t+1| := le_of_not_gt (fun lt => out (by change |t+1| < 1/3; linarith))
      rw [sJ.eq_off out,rectWidth_off ht']
      rfl
  refine ⟨J,sJ,fun t => ?_⟩
  rw [model]
  have geometry := graph_in_rectangle (t+1)
  rw [show (-1:ℝ)+(t+1) = t by ring] at geometry
  exact ⟨geometry.1,geometry.2,rfl⟩

/-- A comparison ambient chart only has to be checked on a fixed finite
planar rectangle. The axial edge runs through both marked poles. -/
theorem realize_rectangle_diameter (g : R3 ≃ₜ R3)
    (left : ⇑g =ᶠ[𝓝 pole] id) (right : ⇑g =ᶠ[𝓝 (axialPoint 1)] id)
    (inside : MapsTo g openAxis (ball 0 1))
    (outside : ∀ x ∈ modelRectangle, 1 < ‖x‖ → 1 < ‖g x‖) :
    ∃ w : R3 ≃ₜ R3, SupportedIn w (ball 0 1) ∧ EqOn w g closedAxis := by
  obtain ⟨J,sJ,jm⟩ := punctured_rectangle_model
  obtain ⟨G,sG,gv⟩ := invert_fixed_germ (R := 1) one_ne_zero g left
  let Q := J.trans G
  obtain ⟨A,cA,_,off⟩ := (sJ.mono (subset_univ _)).trans sG
  have far (x : R3) (hx : -1/2 ≤ x 1) : x ∉ {z : R3 | |z 1+1| < 1/3} := by
    intro h
    have bound := (abs_lt.mp (show |x 1+1| < 1/3 from h)).2
    linarith
  have seamG : ⇑G =ᶠ[𝓝 (axialPoint (-1/2))] id := by
    have con : ContinuousAt invertPole (axialPoint (-1/2)) :=
      continuousAt_const.inversion continuousAt_const continuousAt_id seam_ne_pole
    filter_upwards [con.preimage_mem_nhds (invert_seam.symm ▸ right)] with x hx
    exact (gv x).trans ((congrArg invertPole hx).trans (invert_invert x))
  have seam : ⇑Q =ᶠ[𝓝 (axialPoint (-1/2))] id := by
    filter_upwards [seamG,sJ.eq_near (far (axialPoint (-1/2)) le_rfl)] with x gx jx
    change G (J x) = x
    rw [jx]
    exact gx
  have inner (t : ℝ) (ht : -1/2 < t) : -1/2 < Q (axialPoint t) 1 := by
    let z := axialPoint t
    have zp : z ≠ pole := fun he => by
      have eq : t = -1 := congrArg (fun x : R3 => x 1) he
      linarith
    have fin : ‖invertPole z‖ < 1 := (invert_sides zp).1.mpr (by rw [height]; change -(1/2+t) < 0; linarith)
    have gf : ‖g (invertPole z)‖ < 1 := mem_ball_zero_iff.mp (inside ⟨mem_ball_zero_iff.mpr fin,invert_mark ⟨t,rfl⟩⟩)
    have ne : g (invertPole z) ≠ pole := fun he => by rw [he,axial_norm] at gf; norm_num at gf
    have neg := (invert_sides (inversion_ne_center (R := 1) one_ne_zero ne)).1.mp
      (show ‖invertPole (invertPole (g (invertPole z)))‖ < 1 by rwa [invert_invert])
    rw [height] at neg
    change -1/2 < G (J z) 1
    rw [sJ.eq_off (far z ht.le),gv]
    linarith
  have outer (t : ℝ) (ht : t < -1/2) : Q (axialPoint t) 1 < -1/2 := by
    let z := J (axialPoint t)
    have nz : 1 < ‖invertPole z‖ := (invert_sides (jm t).1).2.mpr (by rw [height,(jm t).2.2]; linarith)
    have gf := outside _ (jm t).2.1 nz
    have ne : g (invertPole z) ≠ pole := fun he => by rw [he,axial_norm] at gf; norm_num at gf
    have pos := (invert_sides (inversion_ne_center (R := 1) one_ne_zero ne)).2.mp
      (show 1 < ‖invertPole (invertPole (g (invertPole z)))‖ by rwa [invert_invert])
    rw [height] at pos
    change G z 1 < -1/2
    rw [gv]
    linarith
  obtain ⟨w,sw,eq⟩ := realize_punctured_unknot Q cA off seam inner outer
  refine ⟨w,sw,fun x hx => ?_⟩
  by_cases xp : x = pole
  · subst x
    have out : pole ∉ ball 0 1 := by rw [mem_ball_zero_iff,axial_norm]; norm_num
    exact (sw.eq_near out).self_of_nhds.trans left.self_of_nhds.symm
  · have le : (wall.symm (invertPole x)).2 ≤ 0 := le_of_not_gt (fun h => by
      have large := (invert_sides (inversion_ne_center (R := 1) one_ne_zero xp)).2.mpr h
      rw [invert_invert] at large
      exact (mem_closedBall_zero_iff.mp hx.1).not_gt large)
    rw [height] at le
    rw [eq x hx xp]
    change invertPole (G (J (invertPole x))) = _
    rw [sJ.eq_off (far _ (by linarith)),gv]
    change invertPole (invertPole (g (invertPole (invertPole x)))) = g x
    rw [invert_invert,invert_invert]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
