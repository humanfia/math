-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/AngularPaths.lean.
-- Adapted from o004/x0003 525c5ea, Submission/Obl/Piccirillo__rankOneOfSliceBraid/AngularPaths.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.AngularEdges

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Submission.Lib.RelativeGraphBraiding
open LeanEval.KnotTheory Set Function AffineMap
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open TubeCoords
open scoped unitInterval

noncomputable section

private theorem increasing_trans {a b c : ℝ} (p : Path a b) (q : Path b c)
    (hp : StrictMono p) (hq : StrictMono q) : StrictMono (p.trans q) := by
  intro s t st
  simp only [Path.trans_apply]
  split_ifs with hs ht ht
  · exact hp (show (2:ℝ)*s < 2*t from mul_lt_mul_of_pos_left st zero_lt_two)
  · have left (u : I) : p u ≤ b := (hp.monotone (show u ≤ 1 from u.property.2)).trans_eq p.target
    apply (left _).trans_lt
    exact q.source.symm.trans_lt (hq (a := 0) (show (0:ℝ) < 2*t-1 from by linarith))
  · exact (hs (le_trans (le_of_lt st) ht)).elim
  · exact hq (show (2:ℝ)*s-1 < 2*t-1 from sub_lt_sub_right (mul_lt_mul_of_pos_left (show (s:ℝ) < t from st) zero_lt_two) _)

/-- A parametrization of an oriented polygonal path carrying a real lift of
its angular coordinate. The lift is allowed to make several full turns. -/
structure AngularPath (x y : R3) (S : Set R3) where
  path : Path x y
  carrier : range path = S
  away : ∀ v ∈ S, planar v ≠ 0
  clock : C(I,ℝ)
  strict : StrictMono clock
  angle : ∀ t : I, phaseCircle (clock t) = longitude (planar (path t))

namespace AngularPath

theorem segment {x y : R3} (h : ForwardEdge x y) : Nonempty (AngularPath x y (segment ℝ x y)) := by
  obtain ⟨θ,inc,ang⟩ := straight_angular_clock h
  let p : Path x y := {
    toFun := fun s => lineMap x y (s:ℝ)
    continuous_toFun := (lineMap x y : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.comp continuous_subtype_val
    source' := lineMap_apply_zero ..
    target' := lineMap_apply_one .. }
  refine ⟨⟨p,?_,fun _ hv => forward_off_axis h hv,θ,inc,ang⟩⟩
  ext z
  rw [segment_eq_image_lineMap]
  exact ⟨fun ⟨s,e⟩ => ⟨s,s.property,e⟩,fun ⟨u,hu,e⟩ => ⟨⟨u,hu⟩,e⟩⟩

theorem join {x y z : R3} {S T : Set R3} (A : AngularPath x y S) (B : AngularPath y z T) :
    Nonempty (AngularPath x z (S ∪ T)) := by
  have common : phaseCircle (A.clock 1) = phaseCircle (B.clock 0) := by
    rw [A.angle,B.angle,A.path.target,B.path.source]
  obtain ⟨k,hk⟩ := phaseCircle_eq.mp common
  let u : Path (A.clock 0) (A.clock 1) := ⟨A.clock,rfl,rfl⟩
  let v : Path (A.clock 1) (B.clock 1+k) :=
    ⟨⟨fun t => B.clock t + k,B.clock.continuous.add continuous_const⟩,hk.symm,rfl⟩
  refine ⟨⟨A.path.trans B.path,by rw [Path.trans_range,A.carrier,B.carrier],
    fun w hw => hw.elim (A.away w) (B.away w),(u.trans v).toContinuousMap,
    increasing_trans u v A.strict (fun _ _ h => add_lt_add_left (B.strict h) _),?_⟩⟩
  intro t
  change phaseCircle ((u.trans v) t) = longitude (planar ((A.path.trans B.path) t))
  simp only [Path.trans_apply]
  split_ifs
  · exact A.angle _
  · exact (phaseCircle_eq.mpr ⟨k,rfl⟩).trans (B.angle _)

end AngularPath

theorem directed_path_angular {R : R3 → R3 → Set R3 → Prop}
    (edge : ∀ x y S, R x y S → Nonempty (AngularPath x y S))
    {x y : R3} {S : Set R3} (p : DirectedPath R x y S) :
    (x = y ∧ S = {x}) ∨ Nonempty (AngularPath x y S) := by
  induction p with
  | point x => exact Or.inl ⟨rfl,rfl⟩
  | step h => exact Or.inr (edge _ _ _ h)
  | @join x y z S T _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨rfl,rfl⟩ | ⟨A⟩ <;> rcases ih₂ with ⟨rfl,rfl⟩ | ⟨B⟩
    · left
      simp
    · obtain ⟨B⟩ := B
      have hx : x ∈ T := B.carrier ▸ ⟨0,B.path.source⟩
      exact Or.inr ((union_eq_right.mpr (singleton_subset_iff.mpr hx)).symm ▸ ⟨B⟩)
    · obtain ⟨A⟩ := A
      have hy : y ∈ S := A.carrier ▸ ⟨1,A.path.target⟩
      exact Or.inr ((union_eq_left.mpr (singleton_subset_iff.mpr hy)).symm ▸ ⟨A⟩)
    · obtain ⟨A⟩ := A
      obtain ⟨B⟩ := B
      exact Or.inr (A.join B)

theorem PositivePath.angular {x y : R3} {S : Set R3} (p : PositivePath x y S) :
    (x = y ∧ S = {x}) ∨ Nonempty (AngularPath x y S) := by
  refine directed_path_angular ?_ p
  rintro x y _ ⟨h,rfl⟩
  exact AngularPath.segment h

/-- An embedded arc with the same marked endpoints and carrier as an
increasing angular path inherits a strict lift in its own parametrization. -/
theorem clock_of_angular_arc {x y : R3} (γ : Path x y) (simple : Injective γ)
    (A : AngularPath x y (range γ)) :
    (∀ t : I, planar (γ t) ≠ 0) ∧ ∃ θ : C(I,ℝ), StrictMono θ ∧
      ∀ t : I, phaseCircle (θ t) = longitude (planar (γ t)) := by
  have away (t : I) : planar (γ t) ≠ 0 := A.away _ (mem_range_self t)
  let g : C(I,Circle) := ⟨fun t => longitude (planar (γ t)),continuous_iff_continuousAt.mpr (fun t =>
    (continuousAt_longitude (away t)).comp (f := fun t => planar (γ t)) (continuous_planar.comp γ.continuous).continuousAt)⟩
  obtain ⟨c,hc⟩ := phaseCircle_surjective (g 0)
  obtain ⟨θ,lift,_⟩ := covering_phaseCircle.exists_path_lifts g (c:ℝ) hc.symm
  have hθ (t : I) : phaseCircle (θ t) = longitude (planar (γ t)) := congrFun lift t
  let r (t : I) := invFun γ (A.path t)
  have comp (t : I) : γ (r t) = A.path t := invFun_eq (A.carrier.subset (mem_range_self t))
  have cr : Continuous r := (γ.continuous.isClosedEmbedding simple).isEmbedding.continuous_iff.mpr
    (A.path.continuous.congr (fun t => (comp t).symm))
  have r0 : r 0 = 0 := simple ((comp 0).trans (A.path.source.trans γ.source.symm))
  have r1 : r 1 = 1 := simple ((comp 1).trans (A.path.target.trans γ.target.symm))
  let rc : C(I,I) := ⟨r,cr⟩
  obtain ⟨k,hk⟩ := angle_lifts_differ (θ.comp rc) A.clock (fun t => by
    change phaseCircle (θ (r t)) = _
    rw [hθ,comp,A.angle]) 0
  have inc : StrictMono (fun t => θ (r t)) := by
    intro s t st
    exact (hk s).trans_lt ((add_lt_add_left (A.strict st) _).trans_eq (hk t).symm)
  have increasing : StrictMono r := cr.strictMono_of_inj_boundedOrder
    (show r 0 ≤ r 1 from by rw [r0,r1]; exact zero_le_one) (fun s t e => inc.injective (congrArg θ e))
  have sur (s : I) : ∃ u, r u = s := by
    apply intermediate_value_univ (0:I) (1:I) cr
    rw [r0,r1]
    exact ⟨s.property.1,s.property.2⟩
  refine ⟨away,θ,?_,hθ⟩
  intro s t st
  obtain ⟨u,rfl⟩ := sur s
  obtain ⟨v,rfl⟩ := sur t
  exact inc (increasing.lt_iff_lt.mp st)

/-- Any injective parametrization traversing a forward polygonal arc from its
marked start to its marked end has a strictly increasing longitude lift. -/
theorem clock_of_positive_arc {x y : R3} (γ : Path x y) (simple : Injective γ)
    (positive : PositivePath x y (range γ)) :
    (∀ t : I, planar (γ t) ≠ 0) ∧ ∃ θ : C(I,ℝ), StrictMono θ ∧
      ∀ t : I, phaseCircle (θ t) = longitude (planar (γ t)) := by
  rcases PositivePath.angular positive with ⟨e,_⟩ | ⟨A⟩
  · exact (zero_ne_one (simple (γ.source.trans (e.trans γ.target.symm)))).elim
  · obtain ⟨A⟩ := A
    exact clock_of_angular_arc γ simple A

def movedSegment (Φ : TopAmbientIsotopy) (a b : R3) : Path (Φ.H 1 a) (Φ.H 1 b) where
  toFun t := Φ.H 1 (lineMap a b (t:ℝ))
  continuous_toFun := (Φ.continuous.uncurry_left 1).comp
    ((lineMap a b : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional.comp continuous_subtype_val)
  source' := congrArg (Φ.H 1) (lineMap_apply_zero ..)
  target' := congrArg (Φ.H 1) (lineMap_apply_one ..)

theorem movedSegment_range (Φ : TopAmbientIsotopy) (a b : R3) :
    range (movedSegment Φ a b) = Φ.H 1 '' segment ℝ a b := by
  ext x
  rw [segment_eq_image_lineMap,image_image]
  exact ⟨fun ⟨t,h⟩ => ⟨t,t.property,h⟩,fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩⟩

/-- The isotopy from relative graph braiding gives increasing angular clocks
on the actual parametrized images of the original edges. -/
theorem braid_graph_clocks {ι : Type*} [Finite ι] {a b : ι → R3} {F P : Set R3}
    (G : MarkedGraph a b F P) :
    ∃ (Φ : TopAmbientIsotopy) (U : Set R3), IsOpen U ∧ P ⊆ U ∧
      (∀ t : I, EqOn (Φ.H t) id U) ∧ (∀ t : I, EqOn (Φ.H t) id F) ∧
      (∀ t : I, ∀ i, ForwardEdge (a i) (b i) → a i ∈ F → b i ∈ F → EqOn (Φ.H t) id (segment ℝ (a i) (b i))) ∧
      ∀ i, (∀ t : I, planar (movedSegment Φ (a i) (b i) t) ≠ 0) ∧
        ∃ θ : C(I,ℝ), StrictMono θ ∧ ∀ t : I,
          phaseCircle (θ t) = longitude (planar (movedSegment Φ (a i) (b i) t)) := by
  obtain ⟨Φ,U,hU,cover,fixU,fixF,stay,paths⟩ := braid_marked_graph G
  refine ⟨Φ,U,hU,cover,fixU,fixF,stay,fun i => clock_of_positive_arc _ ?_ ?_⟩
  · have inv : LeftInverse (Φ.Hinv 1) (Φ.H 1) := Φ.inv_left 1
    exact inv.injective.comp ((lineMap_injective (k := ℝ) (G.embedded.nondegenerate i)).comp Subtype.val_injective)
  · rw [movedSegment_range]
    exact paths i


end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
