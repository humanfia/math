import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.DirectionPencil
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.OpenHeightTies
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.PolygonReadings
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.VertexPerturbation

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame

open LeanEval.KnotTheory Set Function AffineMap Filter Submission.Lib.GridMoveCalculus
open scoped Topology

variable {V : Type*}

private noncomputable def scale (A : SliceFrame V) (c : ℝ) (hc : 0 < c) : SliceFrame V where
  cycle := A.cycle
  pos := A.pos
  embedded := A.embedded
  normal := c • A.normal
  transverse := mul_ne_zero hc.ne' A.transverse
  height j := c*A.height j
  increasing := fun _ _ lt => mul_lt_mul_of_pos_left (A.increasing lt) hc
  at_vertex v := congrArg (c*·) (A.at_vertex v)

private noncomputable def normalize (A : SliceFrame V) (neg : A.normal depthAxis < 0) :=
  scale A (-1/A.normal depthAxis) (div_pos_of_neg_of_neg (by norm_num) neg)

private theorem normal_depth (A : SliceFrame V) (neg : A.normal depthAxis < 0) :
    (normalize A neg).normal depthAxis = -1 := by
  change (-1/A.normal depthAxis)*A.normal depthAxis = -1
  exact div_mul_cancel₀ _ neg.ne

private theorem compatible_normalize [Fintype V] [Nonempty V] (A : SliceFrame V) (neg : A.normal depthAxis < 0) :
    A.Compatible (normalize A neg) :=
  A.moves_in_chamber _ rfl rfl (mul_pos_of_neg_of_neg neg (by rw [normal_depth]; norm_num))

private theorem stable_orders [Finite V] (x : V → ℝ) :
    ∀ᶠ w : V → ℝ in 𝓝 0, ∀ a b, x a < x b → (x+w) a < (x+w) b := by
  simpa only [add_zero] using eventually_preserves_order (fun (w : V → ℝ) => x+w)
    (fun v => continuous_const.add (continuous_apply v)) 0

private theorem normalized_direction {V : Type} [Fintype V] [Nonempty V] (horizontal : HorizontalInvariance)
    (A B : SliceFrame V) (cycle : A.cycle.next=B.cycle.next) (points : A.pos=B.pos)
    (depthA : A.normal depthAxis= -1) (depthB : B.normal depthAxis= -1) : A.Compatible B := by
  let x := A.configuration.score A.normal
  let y := A.configuration.score B.normal
  let d := y-x
  have negA : A.normal depthAxis<0 := by rw [depthA]; norm_num
  have negB : B.normal depthAxis<0 := by rw [depthB]; norm_num
  obtain ⟨ε,ep,safe⟩ := A.perturbation_radius
  let delta (w : V → ℝ) (v : V) := (- w v) • depthAxis
  have small : ∀ᶠ w : V → ℝ in 𝓝 0, ∀ v, ‖delta w v‖ ≤ ε := by
    apply eventually_all.mpr
    intro v
    have c : Continuous (fun w : V → ℝ => ‖delta w v‖) := by unfold delta; fun_prop
    exact (c.continuousAt.eventually_lt continuousAt_const (by simpa [delta] using ep)).mono (fun _ h => h.le)
  have ok := small.and ((stable_orders x).and (stable_orders y))
  obtain ⟨w,gen,bound,ordA,ordB⟩ := (HeightPencil.dense_generic x d).inter_nhds_nonempty ok
  have motion := safe (delta w) bound
  let Q : Configuration V := {
    next := A.cycle.next, long := A.cycle.long, pos := fun v => A.pos v+delta w v
    embedded := by simpa only [show ((1:unitInterval):ℝ)=1 from rfl,one_smul] using motion 1 }
  have scores (h : R3 →L[ℝ] ℝ) (depth : h depthAxis = -1) :
      Q.score h = A.configuration.score h + w := by
    funext v
    change h (A.pos v + (-w v) • depthAxis) = h (A.pos v)+w v
    simp [depth]
  have XA := scores A.normal depthA
  have YB := scores B.normal depthB
  have general : HeightPencil.Generic (Q.score A.normal) (Q.score B.normal - Q.score A.normal) := by
    rw [XA,YB,add_sub_add_right_eq_sub]
    exact gen
  obtain ⟨gi,hi,path⟩ := Q.along_pencil horizontal A.normal B.normal negA negB general
  have emb (t : unitInterval) : let p := fun v => lineMap (A.pos v) (Q.pos v) t.val
      Injective (fun z : V × Ico (0:ℝ) 1 => lineMap (p z.1) (p (Q.next z.1)) z.2.val) := by
    have interp (v : V) : lineMap (A.pos v) (Q.pos v) t.val = A.pos v+t.val • delta w v := by
      change lineMap _ (A.pos v+delta w v) _ = _
      simp [lineMap_apply_module',add_comm]
    dsimp only
    simpa only [interp] using motion t
  have fromA := A.compatible_perturbation Q rfl negA gi (fun v u lt => by
    change Q.score A.normal v < Q.score A.normal u
    rw [XA]
    exact ordA _ _ lt) emb
  have fromB := B.compatible_perturbation Q cycle negB hi (fun v u lt => by
    change Q.score B.normal v < Q.score B.normal u
    rw [YB]
    exact ordB _ _ (by simpa only [y,Configuration.score,configuration,Function.comp_apply,points] using lt))
    (by simpa only [← points] using emb)
  exact fromA.trans (path.trans fromB.symm)

/-- Tilt a finite spatial configuration from either negative height to the
other. A small independent vertical displacement makes the collisions simple,
and a straight interpolation removes the displacement at both ends. -/
theorem direction_of_horizontal (horizontal : HorizontalInvariance) : DirectionInvariant := by
  intro V _ _ A B cycle points na nb
  have h := normalized_direction horizontal (normalize A na) (normalize B nb) cycle points
    (normal_depth A na) (normal_depth B nb)
  exact (compatible_normalize A na).trans (h.trans (compatible_normalize B nb).symm)

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame
