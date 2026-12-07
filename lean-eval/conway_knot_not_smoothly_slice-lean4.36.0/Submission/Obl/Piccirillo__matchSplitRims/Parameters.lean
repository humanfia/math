import Submission.Lib.RibbonBoundary
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Lift
import Submission.Obl.Piccirillo__projectVertexStep.CircleLift
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Sampling
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes

namespace Submission.Obl.Piccirillo__matchSplitRims

open Function Set LeanEval.KnotTheory
open Submission.Lib.RibbonBoundary Submission.Lib.RibbonSurface
open Submission.Lib.OrientedBraidClosure Submission.Lib.BraidLee
open Submission.Obl.Piccirillo__existsCollaredSliceDisk

/-- A period-one parametrization that embeds its parameter circle. -/
structure SimpleLoop {X : Type*} [TopologicalSpace X] (u : ℝ → X) : Prop where
  cont : Continuous u
  per : Periodic u 1
  inj : InjOn u (Ico 0 1)

theorem SimpleLoop.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {u : ℝ → X} (hu : SimpleLoop u) {f : X → Y} {S : Set X}
    (hs : range u ⊆ S) (hc : ContinuousOn f S) (hi : InjOn f S) : SimpleLoop (f ∘ u) :=
  ⟨hc.comp_continuous hu.cont (fun t => hs (mem_range_self t)), hu.per.comp f,
    hi.comp hu.inj (fun t _ => hs (mem_range_self t))⟩

private theorem SimpleLoop.embedding {u : ℝ → R3} (hu : SimpleLoop u) :
    Topology.IsEmbedding hu.per.lift := by
  have hc : Continuous hu.per.lift :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hu.cont
  apply (hc.isClosedEmbedding _).isEmbedding
  intro x y he
  let e := AddCircle.equivIco (1 : ℝ) 0
  have hx : (((e x : ℝ) : AddCircle (1 : ℝ))) = x := AddCircle.coe_equivIco
  have hy : (((e y : ℝ) : AddCircle (1 : ℝ))) = y := AddCircle.coe_equivIco
  rw [← hx, ← hy] at he
  exact e.injective (Subtype.ext (hu.inj (by simpa using (e x).2) (by simpa using (e y).2) he))

private theorem range_lift {u : ℝ → R3} (hp : Periodic u 1) : range hp.lift = range u := by
  exact (QuotientAddGroup.mk_surjective.range_comp hp.lift).symm

/-- The orientation of a parametrized source can be chosen to match a second
parametrization of the same image. Both clocks make exactly one turn. -/
theorem carries_of_range_eq {u v : ℝ → R3} (hu : SimpleLoop u) (hv : SimpleLoop v)
    (he : range u = range v) :
    ∃ rev : Bool, Carries id (fun t => u (if rev then -t else t)) v := by
  let A := hu.embedding.toHomeomorph
  let B := hv.embedding.toHomeomorph
  have hr : range hu.per.lift = range hv.per.lift := by rwa [range_lift, range_lift]
  let e := (A.trans (Homeomorph.setCongr hr)).trans B.symm
  have heq (s : AddCircle (1 : ℝ)) : hv.per.lift (e s) = hu.per.lift s := by
    change ((B (B.symm ((Homeomorph.setCongr hr) (A s)))) : R3) = _
    rw [B.apply_symm_apply]
    rfl
  obtain ⟨g,hc,hm,hp,hg⟩ := Piccirillo__projectVertexStep.oriented_circle_lift e
  let G : CircleDeg1Lift := ⟨⟨g,hm.monotone⟩,hp⟩
  let s := hm.orderIsoOfSurjective _ (G.continuous_iff_surjective.mp hc)
  rcases hg with h | h
  · exact ⟨false, s, hp, fun t => ((congrArg hv.per.lift (h t)).trans (heq t)).symm⟩
  · exact ⟨true, s, hp, fun t => ((congrArg hv.per.lift (h t)).trans (heq (-t : ℝ))).symm⟩

theorem unitCircle_range : range unitCircle = circle1 := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact mem_circle.mpr (radius_unit _)
  · intro hp
    use angleOf p / (2 * Real.pi)
    change unitVec (2 * Real.pi * _) = p
    rw [mul_comm, div_mul_cancel₀ _ (by positivity : 2 * Real.pi ≠ 0)]
    exact unit_of_mem hp

theorem unitCircle_simpleLoop : SimpleLoop unitCircle := by
  have hp : 0 < 2 * Real.pi := by positivity
  refine ⟨by unfold unitCircle; fun_prop, ?_, ?_⟩
  · intro t
    change unitVec (2 * Real.pi * (t + 1)) = unitVec _
    rw [mul_add, mul_one, unit_periodic]
  · intro x hx y hy he
    obtain ⟨k,hk⟩ := (unit_eq_iff _ _).mp he
    have e : x = y + (k : ℝ) := by
      apply mul_left_cancel₀ hp.ne'
      convert hk using 1
      ring
    have h₁ : (-1 : ℝ) < k := by linarith [hx.1, hy.2]
    have h₂ : (k : ℝ) < 1 := by linarith [hx.2, hy.1]
    have hk₁ : -1 < k := by exact_mod_cast h₁
    have hk₂ : k < 1 := by exact_mod_cast h₂
    simpa [show k = 0 by omega] using e

theorem polygon_loop_range (P : PLKnot) :
    range (fun t : ℝ => plCurve P.vertices (t * P.vertices.length)) = P.image := by
  rw [Lib.PolygonPresentations.image_eq_range_curve]
  exact (show Surjective (fun t : ℝ => t * P.vertices.length) from
    fun y => ⟨y / P.vertices.length, div_mul_cancel₀ _
      (Piccirillo__inscribedPolygonRoundings.vertex_count_pos P).ne'⟩).range_comp (plCurve P.vertices)

theorem polygon_simpleLoop (P : PLKnot) (h : P.IsSimple) :
    SimpleLoop (fun t : ℝ => plCurve P.vertices (t * P.vertices.length)) := by
  have hn := Piccirillo__inscribedPolygonRoundings.vertex_count_pos P
  refine ⟨?_, fun t => ?_, fun x hx y hy he => ?_⟩
  · let a := 2 * Real.pi
    have ha : a ≠ 0 := by dsimp [a]; positivity
    have hc := (Piccirillo__inscribedPolygonRoundings.parameter_continuous P).comp
      (continuous_id.mul_const a)
    simpa [Lib.KnotMotion.parameter, comp_def, a, ha] using hc
  · simpa [add_mul] using Lib.PolygonMotion.pl_periodic P (t * P.vertices.length)
  · have hmem {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
        s * P.vertices.length ∈ Ico (0 : ℝ) P.vertices.length :=
      ⟨mul_nonneg hs.1 hn.le, by simpa using mul_lt_mul_of_pos_right hs.2 hn⟩
    exact mul_right_cancel₀ hn.ne' (h _ _ (hmem hx) (hmem hy) he)

theorem outer_match (b : KnotBraid) (d : ℕ) {f : Plane → R3}
    (hc : ContinuousOn f (rim d)) (hi : InjOn f (rim d))
    (H : TopAmbientIsotopy) (he : H.H 1 '' (f '' circle1) = b.toPL.image)
    (hs : b.toPL.IsSimple) :
    ∃ rev, Carries (H.H 1) (rims d f rev none) (splitLink b d none) := by
  have hu := unitCircle_simpleLoop.map (S := rim d)
    (unitCircle_range ▸ subset_union_left) hc hi
  have hu' := hu.map (subset_univ _) (H.continuous.uncurry_left 1).continuousOn
    (LeftInverse.injective (H.inv_left 1)).injOn
  have heq : range (H.H 1 ∘ f ∘ unitCircle) = range (splitLink b d none) := by
    rw [range_comp, range_comp, unitCircle_range, he]
    exact (polygon_loop_range _).symm
  exact carries_of_range_eq hu' (polygon_simpleLoop b.toPL hs) heq

end Submission.Obl.Piccirillo__matchSplitRims
