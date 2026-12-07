import Submission.Obl.Configuration__poweredAngularComparison.AngularRank
import Submission.Obl.Configuration__poweredAngularComparison.Slices

/-! Tangential restrictions of the graph form to the four sides of the parameter square. -/

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set
open Submission.Lib TetrahedronIntegral AngularPairBoundary CubicalGraphStokes DiskGraphCalculus
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {p : SmoothLoop} {A : ThreeForm (ℝ × PolarChart)} {K : ThreeForm (ℝ × E)}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem side_wedge_zero {b : ℝ → Base} {g : ℝ × E → E}
    (S : SideGeometry p b g) (hSide : Side A K b g)
    {r t : X → ℝ} {v : Fin 4 → X → E} {z : X}
    (hr : ContDiffAt ℝ ∞ r z) (ht : ContDiffAt ℝ ∞ t z)
    (hv : ∀ i, ContDiffAt ℝ ∞ (v i) z) (hclock : r z ∈ Icc 0 1) (hparam : t z ∈ Icc 0 1)
    (hsep : Function.Injective (fun i ↦ v i z)) :
    cylinderGraphForm A (fun e y ↦ (r y,b (t y),v (edgeLeft e) y,v (edgeRight e) y)) z = 0 := by
  let V (i : Fin 4) (y : X) := g (t y,v i y)
  let args (e : Fin 6) (y : X) : ℝ × ℝ × E × E := (r y,t y,v (edgeLeft e) y,v (edgeRight e) y)
  let ins (w : ℝ × ℝ × E × E) : ℝ × PairChart := (w.1,b w.2.1,w.2.2)
  let d (w : ℝ × ℝ × E × E) := g (w.2.1,w.2.2.2) - g (w.2.1,w.2.2.1)
  have hV (i) : ContDiffAt ℝ ∞ (V i) z := S.smooth_map.contDiffAt.comp z (ht.prodMk (hv i))
  have hi : ContDiff ℝ ∞ ins := by dsimp [ins]; have := S.smooth_base; fun_prop
  have hd : ContDiff ℝ ∞ d := by dsimp [d]; have := S.smooth_map; fun_prop
  have hvne (e : Fin 6) : v (edgeLeft e) z ≠ v (edgeRight e) z :=
    hsep.ne (fun h ↦ source_ne_target (Sum.inl e) (congrArg Fin.succ h))
  have hn (e : Fin 6) : V (edgeRight e) z ≠ V (edgeLeft e) z :=
    (S.injective ⟨t z,hparam⟩).ne (hvne e).symm
  have he (e : Fin 6) : pull (fun y ↦ (r y,b (t y),v (edgeLeft e) y,v (edgeRight e) y))
      (ClutchingCylinder.pairForm A) z =
      angular K r (fun y ↦ V (edgeRight e) y - V (edgeLeft e) y) z := by
    have ha : DifferentiableAt ℝ (args e) z :=
      (hr.prodMk (ht.prodMk ((hv _).prodMk (hv _)))).differentiableAt (by simp)
    change pull (ins ∘ args e) _ z = _
    rw [← pull_compose _ ha (hi.differentiable (by simp) _),
      pull_eq_of_value (args e) (hSide (args e z) hclock hparam (hvne e))]
    exact pull_movingAngle K ha contDiffAt_fst hd.contDiffAt (sub_ne_zero.mpr (hn e))
  unfold cylinderGraphForm
  rw [funext he]
  exact angular_chords_zero K hr hV hn

private theorem normal_zero_of_face_pull (D : Field) (i : Fin 19) (c : ℝ) (y : Coords 18)
    (h : (D (faceMap i c y)).compContinuousLinearMap (fderiv ℝ (faceMap i c) y) = 0) :
    GraphCutoffFlux.normalCoefficients D i (faceMap i c y) = 0 := by
  have he := congrArg (fun w : Coords 18 [⋀^Fin 18]→L[ℝ] ℝ ↦ w coordinateFrame) h
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,deriv_faceMap,
    show (faceLinear i) ∘ coordinateFrame = i.removeNth coordinateFrame from funext (faceLinear_frame i)] at he
  exact mul_eq_zero_of_right _ he

private theorem normal_zero_on_side {b : ℝ → Base} {g : ℝ × E → E} (S : SideGeometry p b g)
    (hSide : Side A K b g) {i k : Fin 19} {c : ℝ}
    (hb : ∀ y : Coords 18, (faceMap i c y 1,faceMap i c y 2) = b (faceMap i c y k))
    {x : Coords 19} (hc : x i = c) (ht : x 0 ∈ Icc 0 1)
    (hk : x k ∈ Icc 0 1) (hx : OrderedGapStokes.total x ∈ configurations) :
    GraphCutoffFlux.normalCoefficients (OrderedGapStokes.graph A) i x = 0 := by
  let f := faceMap i c
  let y := i.removeNth x
  have hfy : f y = x := Fin.insertNth_eq_iff.mpr ⟨hc.symm,rfl⟩
  let r (z : Coords 18) := f z 0
  let t (z : Coords 18) := f z k
  let v (j : Fin 4) := point 3 j.succ ∘ f
  have hpar (j : Fin 19) : ContDiff ℝ ∞ (fun z ↦ f z j) := (contDiff_apply ℝ _ j).comp (smooth_faceMap i c)
  have hsep : Function.Injective (fun j ↦ v j y) := by
    change Function.Injective (fun j : Fin 4 ↦ point 3 j.succ (f y))
    rw [hfy]
    intro a b hab
    apply hx.2
    rwa [physicalVertex,physicalVertex]
  have hz := side_wedge_zero S hSide (r := r) (t := t) (v := v) (z := y)
    (hpar 0).contDiffAt (hpar k).contDiffAt (fun j ↦ ((smooth_point 3 j.succ).comp (smooth_faceMap i c)).contDiffAt)
    (show f y 0 ∈ Icc 0 1 by rwa [hfy]) (show f y k ∈ Icc 0 1 by rwa [hfy]) hsep
  have hed : (fun (e : Fin 6) ↦ graphEdge e ∘ f) =
      (fun e z ↦ (r z,b (t z),v (edgeLeft e) z,v (edgeRight e) z)) := by
    funext e z
    change (r z,(faceMap i c z 1,faceMap i c z 2),_,_) = _
    rw [hb]
    rfl
  rw [← hfy,libGraph_eq]
  apply normal_zero_of_face_pull
  rw [← cylinderGraph_comp A ((smooth_faceMap i c).differentiable (by simp) _)
    (fun e ↦ (smooth_graphEdge e).differentiable (by simp) _),hed]
  exact hz

theorem parameter_sides_zero (H : Traces p A K) : OrderedGapStokes.ZeroSides (OrderedGapStokes.graph A) := by
  intro x ht hx i hi hc
  obtain rfl | rfl := hi
  · rcases hc with hc | hc
    · exact normal_zero_on_side (bottomGeometry p) H.bottom (i := 1) (k := 2) (c := 0)
        (fun y ↦ by simp [faceMap]) hc ht hx.1.2 hx
    · exact normal_zero_on_side (topGeometry p) H.top (i := 1) (k := 2) (c := 1)
        (fun y ↦ by simp [faceMap]) hc ht hx.1.2 hx
  · rcases hc with hc | hc
    · exact normal_zero_on_side (basedGeometry p 0 p.path.source) H.left (i := 2) (k := 1) (c := 0)
        (fun y ↦ by simp [faceMap]) hc ht hx.1.1 hx
    · exact normal_zero_on_side (basedGeometry p 1 p.path.target) H.right (i := 2) (k := 1) (c := 1)
        (fun y ↦ by simp [faceMap]) hc ht hx.1.1 hx

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
