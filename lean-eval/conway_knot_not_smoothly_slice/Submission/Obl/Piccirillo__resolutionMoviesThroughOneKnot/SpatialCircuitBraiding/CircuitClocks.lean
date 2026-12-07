-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/CircuitClocks.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/CircuitClocks.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.AngularPaths
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling
import Submission.Lib.OrientedPolygonMoves

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Submission.Lib.PolygonMotion Submission.Lib.OrientedPolygonMoves
open TubeCoords
open scoped unitInterval

noncomputable section

theorem phase_add (u v : ℝ) : phaseCircle (u+v) = phaseCircle u * phaseCircle v := by
  simp only [phaseCircle,mul_add,Circle.exp_add]

/-- A forward circuit admits an increasing angular coordinate on the whole
real line even when its starting vertex is on an arbitrary page. -/
theorem circuit_clock (g : C(ℝ,Circle)) {m : ℝ} (hm : 0 < m) (per : Periodic g m)
    (edges : ∀ j : ℤ, ∃ θ : C(I,ℝ), StrictMono θ ∧ ∀ u : I, phaseCircle (θ u) = g (j+u)) :
    ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ (∀ t, a (t+1) = a t + k) ∧
      ∀ t, phaseCircle (a t) = g (t*m) := by
  obtain ⟨c,hc⟩ := phaseCircle_surjective (g 0)
  change phaseCircle (c:ℝ) = g 0 at hc
  let h : C(ℝ,Circle) := ⟨fun t => g t / g 0,g.continuous.div' continuous_const⟩
  have start : h 0 = phaseCircle 0 := by simp [h,phaseCircle]
  obtain ⟨k,a,hk,_,shift,lift⟩ := polygon_angular_clock h hm start (fun t => by
    change g (t+m) / g 0 = g t / g 0
    rw [per]) (fun j => by
    obtain ⟨θ,inc,angle⟩ := edges j
    let θ' : C(I,ℝ) := ⟨fun u => θ u-c,θ.continuous.sub continuous_const⟩
    refine ⟨θ',fun _ _ lt => sub_lt_sub_right (inc lt) _,fun u => ?_⟩
    change g (j+u) / g 0 = phaseCircle (θ u-c)
    rw [div_eq_iff_eq_mul,← hc,← phase_add,sub_add_cancel,angle])
  let b := a.trans (OrderIso.addRight (c:ℝ))
  refine ⟨k,b,hk,fun t => ?_,fun t => ?_⟩
  · change a (t+1)+c = _ + k
    rw [shift]
    change a t + k + c = a t + c + k
    ring
  · change phaseCircle (a t+c) = _
    rw [phase_add,lift,hc]
    exact div_mul_cancel (g (t*m)) (g 0)

theorem polygon_edge (P : PLKnot) (j : ℤ) (u : I) :
    plCurve P.vertices (j+u) = lineMap (vertex P j) (vertex P (j+1)) (u:ℝ) := by
  rw [pl_edge P j _ ⟨by linarith [u.property.1],by linarith [u.property.2]⟩,edgeVelocity,lineMap_apply_module']
  rw [add_sub_cancel_left,add_comm]

theorem polygon_continuous (P : PLKnot) : Continuous (plCurve P.vertices) := by
  have c := (Submission.Obl.Piccirillo__inscribedPolygonRoundings.parameter_continuous P).comp
    (continuous_id.mul_const (Submission.Obl.Piccirillo__inscribedPolygonRoundings.period/P.vertices.length))
  exact c.congr (fun t => Submission.Obl.Piccirillo__inscribedPolygonRoundings.parameter_edgeTime P t)

/-- A polygon follows the indicated oriented graph edges in their forward direction. -/
def Follows {ι : Type*} (a b : ι → R3) (P : PLKnot) : Prop :=
  ∀ j : ℤ, ∃ i, a i = vertex P j ∧ b i = vertex P (j+1)

/-- An increasing polar clock on each individual oriented graph edge glues
to a global real order isomorphism along each polygonal circuit. -/
theorem polygon_clock {ι : Type*} (a b : ι → R3) (Φ : TopAmbientIsotopy)
    (clocks : ∀ i, (∀ t : I, planar (movedSegment Φ (a i) (b i) t) ≠ 0) ∧
      ∃ θ : C(I,ℝ), StrictMono θ ∧ ∀ t : I, phaseCircle (θ t) = longitude (planar (movedSegment Φ (a i) (b i) t)))
    (P : PLKnot) (follows : Follows a b P) :
    (∀ t, planar (Φ.H 1 (loop P t)) ≠ 0) ∧
      ∃ (k : ℕ) (e : ℝ ≃o ℝ), 0 < k ∧ (∀ t, e (t+1) = e t+k) ∧
        ∀ t, phaseCircle (e t) = longitude (planar (Φ.H 1 (loop P t))) := by
  let v (t : ℝ) := Φ.H 1 (plCurve P.vertices t)
  have edge (j : ℤ) : ∃ i, ∀ u : I, v (j+u) = movedSegment Φ (a i) (b i) u := by
    obtain ⟨i,ha,hb⟩ := follows j
    exact ⟨i,fun u => by rw [ha,hb]; exact congrArg (Φ.H 1) (polygon_edge P j u)⟩
  have away (t : ℝ) : planar (v t) ≠ 0 := by
    let u : I := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
    obtain ⟨i,eq⟩ := edge ⌊t⌋
    have eval := eq u
    change v (⌊t⌋+Int.fract t) = _ at eval
    rw [Int.floor_add_fract] at eval
    exact eval ▸ (clocks i).1 u
  have cv : Continuous v := (Φ.continuous.uncurry_left 1).comp (polygon_continuous _)
  let g : C(ℝ,Circle) := ⟨fun t => longitude (planar (v t)),continuous_iff_continuousAt.mpr (fun t =>
    (continuousAt_longitude (away t)).comp (f := planar ∘ v) (continuous_planar.comp cv).continuousAt)⟩
  have edges (j : ℤ) : ∃ θ : C(I,ℝ), StrictMono θ ∧ ∀ u : I, phaseCircle (θ u) = g (j+u) := by
    obtain ⟨i,eq⟩ := edge j
    obtain ⟨θ,inc,angle⟩ := (clocks i).2
    exact ⟨θ,inc,fun u => (angle u).trans (congrArg (longitude ∘ planar) (eq u).symm)⟩
  have gp : Periodic g P.vertices.length := (pl_periodic P).comp (longitude ∘ planar ∘ Φ.H 1)
  refine ⟨fun t => away (t*P.vertices.length),?_⟩
  exact circuit_clock g (Submission.Obl.Piccirillo__inscribedPolygonRoundings.vertex_count_pos P) gp edges

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
