-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/ArcFollowing.lean.
-- Adapted from o004/x0003 525c5ea, Submission/Obl/Piccirillo__rankOneOfSliceBraid/ArcFollowing.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.ResolvedCircuits

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function AffineMap LeanEval.KnotTheory
open Lib.RelativeGraphBraiding Lib.PolygonMotion
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open scoped unitInterval

noncomputable section

/-- An oriented finite chain of straight pieces, recording its two ends and
its entire carrier. The parametrization along each piece may be nonlinear. -/
abbrev ArcChain (R : R3 → R3 → Prop) :=
  DirectedPath (fun x y S => R x y ∧ S = segment ℝ x y)

theorem ArcChain.clock {R : R3 → R3 → Prop} (H : TopAmbientIsotopy)
    (edges : ∀ x y, R x y → EdgeClock H x y) {x y : R3} (p : Path x y)
    (simple : Injective p) (follows : ArcChain R x y (range p)) :
    (∀ t : I, planar (H.H 1 (p t)) ≠ 0) ∧ ∃ θ : C(I,ℝ), StrictMono θ ∧
      ∀ t : I, phaseCircle (θ t) = longitude (planar (H.H 1 (p t))) := by
  let f : C(R3,R3) := ⟨H.H 1,H.continuous.uncurry_left 1⟩
  let γ := p.map f.continuous
  have inj : Injective γ := (LeftInverse.injective (H.inv_left 1)).comp simple
  have chain : DirectedPath (fun u v S => Nonempty (AngularPath u v S))
      (f x) (f y) (f '' range p) := by
    refine follows.map f ?_
    rintro a b _ ⟨e,rfl⟩
    obtain ⟨away,θ,strict,angle⟩ := edges a b e
    have car := movedSegment_range H a b
    exact .step ⟨⟨movedSegment H a b,car,fun v hv => by
      obtain ⟨t,rfl⟩ := car.symm ▸ hv
      exact away t,θ,strict,angle⟩⟩
  have car : f '' range p = range γ := (range_comp f p).symm
  rw [car] at chain
  rcases directed_path_angular (fun _ _ _ h => h) chain with ⟨e,_⟩|⟨A⟩
  · exact (zero_ne_one (inj (γ.source.trans (e.trans γ.target.symm)))).elim
  · obtain ⟨A⟩ := A
    exact clock_of_angular_arc γ inj A

/-- One consecutive short arc of an oriented periodic circuit. -/
def unitArc (u : C(ℝ,R3)) (n : ℕ) (j : ℤ) :
    Path (u ((j:ℝ)/n)) (u (((j:ℝ)+1)/n)) where
  toFun t := u (((j:ℝ)+t)/n)
  continuous_toFun := u.continuous.comp ((continuous_const.add continuous_subtype_val).div_const _)
  source' := by simp
  target' := rfl

theorem unitArc_injective {u : C(ℝ,R3)} (per : Periodic u 1) (simple : InjOn u (Ico (0:ℝ) 1))
    {n : ℕ} (hn : 2 ≤ n) (j : ℤ) : Injective (unitArc u n j) := by
  intro s t eq
  obtain ⟨k,h⟩ := equal_mod_period per simple eq
  change ((j:ℝ)+s)/n = ((j:ℝ)+t)/n+k at h
  have htwo : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  field_simp [pos.ne'] at h
  rcases lt_trichotomy k 0 with neg|rfl|posK
  · have le : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have := mul_le_mul_of_nonneg_right le pos.le
    linarith [s.property.1,t.property.2]
  · apply Subtype.ext
    simpa using h
  · have le : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have := mul_le_mul_of_nonneg_right le pos.le
    linarith [t.property.1,s.property.2]

/-- Actual circuits divided into oriented polygonal arcs have positive clocks
after the same ambient isotopy that braids their supporting pieces. -/
theorem clock_of_arc_chains {R : R3 → R3 → Prop} (H : TopAmbientIsotopy)
    (edges : ∀ x y, R x y → EdgeClock H x y) (u : C(ℝ,R3)) (per : Periodic u 1)
    (simple : InjOn u (Ico (0:ℝ) 1)) {n : ℕ} (hn : 2 ≤ n)
    (follows : ∀ j : ℤ, ArcChain R (u ((j:ℝ)/n)) (u (((j:ℝ)+1)/n)) (range (unitArc u n j))) :
    (∀ t, planar (H.H 1 (u t)) ≠ 0) ∧
      ∃ (k : ℕ) (a : ℝ ≃o ℝ), 0 < k ∧ (∀ t, a (t+1) = a t + k) ∧
        ∀ t, phaseCircle (a t) = longitude (planar (H.H 1 (u t))) := by
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let v (t : ℝ) := H.H 1 (u (t/n))
  have cv : Continuous v := (H.continuous.uncurry_left 1).comp (u.continuous.comp (continuous_id.div_const _))
  have arc (j : ℤ) := ArcChain.clock H edges (unitArc u n j) (unitArc_injective per simple hn j) (follows j)
  have away (t : ℝ) : planar (v t) ≠ 0 := by
    let s : I := ⟨Int.fract t,Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
    have hs := (arc ⌊t⌋).1 s
    change planar (v (⌊t⌋ + Int.fract t)) ≠ 0 at hs
    rwa [Int.floor_add_fract] at hs
  let g : C(ℝ,Circle) := ⟨fun t => longitude (planar (v t)),continuous_iff_continuousAt.mpr
    (fun t => (continuousAt_longitude (away t)).comp (f := planar ∘ v) (continuous_planar.comp cv).continuousAt)⟩
  have gp : Periodic g n := by
    intro t
    change longitude (planar (H.H 1 (u ((t+n)/n)))) = _
    rw [add_div,div_self pos.ne',per]
    rfl
  have cancel (t : ℝ) : v (t*n) = H.H 1 (u t) := by simp [v,pos.ne']
  obtain ⟨k,a,hk,shift,lift⟩ := circuit_clock g pos gp (fun j => (arc j).2)
  exact ⟨fun t => cancel t ▸ away (t*n),k,a,hk,shift,fun t =>
    (lift t).trans (congrArg (longitude ∘ planar) (cancel t))⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
