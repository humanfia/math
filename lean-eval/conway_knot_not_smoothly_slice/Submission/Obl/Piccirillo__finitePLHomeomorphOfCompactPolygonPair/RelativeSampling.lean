import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RelativePolyhedralMotion
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SampleEquivalence

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- A fixed sufficiently fine clock works for the whole curve family, and
the finite PL transport of its two sampled polygons fixes the complement of W. -/
def SampleEquivalenceIn (W : Set R3) (f g : ℝ → R3) : Prop :=
  ∃ r > 0, ∀ (n : ℕ) (hn : 3 ≤ n), meshStep n < r →
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ EqOn h id Wᶜ ∧
      h '' (sampledPolygon n hn f).image = (sampledPolygon n hn g).image

/-- The ambient realization of the inscribed polygons of a projected family
can be supported in any open neighborhood of its swept curves. -/
theorem ProjectedFamily.sampleEquivalenceIn {F : unitInterval → ℝ → R3} (h : ProjectedFamily F)
    {W : Set R3} (ow : IsOpen W) (track : ∀ t s, F t s ∈ W) : SampleEquivalenceIn W (F 0) (F 1) := by
  let B := (univ : Set unitInterval) ×ˢ Icc (0:ℝ) period
  have cB : IsCompact B := isCompact_univ.prod isCompact_Icc
  let C := uncurry F '' B
  have cC : IsCompact C := cB.image h.continuous
  have cw : C ⊆ W := by
    rintro _ ⟨p,_,rfl⟩
    exact track p.1 p.2
  obtain ⟨ε,he,guard⟩ := cC.exists_cthickening_subset_open ow cw
  obtain ⟨d,hd,close⟩ := Metric.uniformContinuousOn_iff.mp
    (cB.uniformContinuousOn_of_continuous h.continuous.continuousOn) ε he
  obtain ⟨b,hb,simple⟩ := simple_samples_of_projected_family h
  refine ⟨min d b,lt_min hd hb,fun n hn small => ?_⟩
  let V (t : unitInterval) := sampledPolygon n hn (F t)
  let step := meshStep n
  have sn : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have pos : 0 < step := meshStep_pos (by omega)
  have width : (n:ℝ)*step = period := by exact mul_div_cancel₀ period sn.ne'
  let a (t : unitInterval) (i : Fin n) := F t (meshPoint step i.val)
  let z (t : unitInterval) (i : Fin n) := F t (meshPoint step (i.val+1))
  have ha (i : Fin n) : Continuous (fun t => a t i) :=
    h.continuous.comp (f := fun t : unitInterval => (t,meshPoint step i.val)) (by fun_prop)
  have hz (i : Fin n) : Continuous (fun t => z t i) :=
    h.continuous.comp (f := fun t : unitInterval => (t,meshPoint step (i.val+1))) (by fun_prop)
  have sa (t) : (V t).IsSimple := simple n hn (small.trans_le (min_le_right ..)) t
  have wa (t) (i : Fin n) : vertex (V t) i.val = a t i := sampled_vertex hn (h.periodic t) _
  have wz (t) (i : Fin n) : vertex (V t) (i.val+1) = z t i := sampled_vertex hn (h.periodic t) _
  have point (t) (i : Fin n) (u : unitInterval) : segmentPoint (a t) (z t) (i,u) =
      plCurve (V t).vertices (i.val+(u:ℝ)) := by
    rw [line_on_edge _ _ u.2,wa,wz]
    rfl
  have identify (t s) (p : Fin n × unitInterval) :
      matchPolygon (V t) (V s) (segmentPoint (a t) (z t) p) = segmentPoint (a s) (z s) p := by
    rcases p with ⟨i,u⟩
    rw [point,point,matchPolygon_on_curve _ _ (sa _) (by simp [V])]
    simp only [V,sampled_length]
    have hi : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    exact ⟨add_nonneg (Nat.cast_nonneg _) u.2.1,by linarith [u.2.2]⟩
  have agree (t s) (p q : Fin n × unitInterval) (eq : segmentPoint (a t) (z t) p = segmentPoint (a t) (z t) q) :
      segmentPoint (a s) (z s) p = segmentPoint (a s) (z s) q :=
    (identify t s p).symm.trans ((congrArg (matchPolygon (V t) (V s)) eq).trans (identify t s q))
  have inGuard (t) (p : Fin n × unitInterval) : segmentPoint (a t) (z t) p ∈ cthickening ε C := by
    rcases p with ⟨i,u⟩
    let j := meshPoint step i.val
    have jv : j = (i.val:ℝ)*step := by simp [j,meshPoint]
    have next : meshPoint step (i.val+1) = j+step := meshPoint_succ ..
    have last : j+step ≤ period := by
      calc
        j+step = (i.val+1:ℝ)*step := by rw [jv]; ring
        _ ≤ (n:ℝ)*step := mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) pos.le
        _ = _ := width
    have nonneg : 0 ≤ j := jv ▸ mul_nonneg (Nat.cast_nonneg _) pos.le
    have h1 : (t,j) ∈ B := ⟨trivial,nonneg,by linarith⟩
    have h2 : (t,j+step) ∈ B := ⟨trivial,by linarith,last⟩
    have gap : dist (t,j+step) (t,j) < d := by
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos pos] using And.intro hd (small.trans_le (min_le_left d b))
    have dz : z t i ∈ closedBall (a t i) ε := by
      simpa only [mem_closedBall,z,a,next,j,uncurry_apply_pair] using (close _ h2 _ h1 gap).le
    have onSegment : segmentPoint (a t) (z t) (i,u) ∈ segment ℝ (a t i) (z t i) := by
      rw [segment_eq_image_lineMap]
      exact ⟨u,u.2,rfl⟩
    have near := (convex_closedBall (a t i) ε).segment_subset (mem_closedBall_self he.le) dz onSegment
    exact mem_cthickening_of_dist_le _ _ _ C (mem_image_of_mem _ h1) (mem_closedBall.mp near)
  obtain ⟨g,hg,off,moves⟩ := finitePL_of_segment_motion_in_open a z ha hz agree cC.cthickening ow guard inGuard 0 1
  have image (t) : range (segmentPoint (a t) (z t)) = (V t).image := by
    rw [image_eq_union_segments]
    ext x
    constructor
    · rintro ⟨⟨i,u⟩,rfl⟩
      let k : Fin (V t).vertices.length := ⟨i.val,by simp [V]⟩
      apply mem_iUnion.mpr ⟨k,?_⟩
      change segmentPoint (a t) (z t) (i,u) ∈ segment ℝ (vertex (V t) i.val) (vertex (V t) (i.val+1))
      rw [wa,wz,segment_eq_image_lineMap]
      exact ⟨u,u.2,rfl⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      let k : Fin n := ⟨i.val,by simpa [V] using i.isLt⟩
      change x ∈ segment ℝ (vertex (V t) k.val) (vertex (V t) (k.val+1)) at hi
      rw [wa,wz,segment_eq_image_lineMap] at hi
      obtain ⟨u,hu,eq⟩ := hi
      exact ⟨(k,⟨u,hu⟩),eq⟩
  exact ⟨g,hg,off,by change g '' (V 0).image = (V 1).image; rw [←image,←image,←range_comp]; exact congrArg range (funext moves)⟩

/-- Transitivity retains the same prescribed relative support. -/
theorem SampleEquivalenceIn.trans {W : Set R3} {f g h : ℝ → R3}
    (a : SampleEquivalenceIn W f g) (b : SampleEquivalenceIn W g h) : SampleEquivalenceIn W f h := by
  obtain ⟨r,hr,h₁⟩ := a
  obtain ⟨s,hs,h₂⟩ := b
  refine ⟨min r s,lt_min hr hs,fun n hn small => ?_⟩
  obtain ⟨u,hu,ou,eu⟩ := h₁ n hn (small.trans_le (min_le_left ..))
  obtain ⟨v,hv,ov,ev⟩ := h₂ n hn (small.trans_le (min_le_right ..))
  exact ⟨u.trans v,finitePL_trans hu hv,fun x hx => (congrArg v (ou hx)).trans (ov hx),
    (image_comp v u _).trans ((congrArg (v '' ·) eu).trans ev)⟩

/-- Recover both original polygons on a fine common mesh while retaining
the ambient support. Either parametrization can run in reverse. -/
theorem finitePL_of_sample_equivalence_in (P Q : PLKnot) {W : Set R3} {f g : ℝ → R3}
    (hf : f = parameter P ∨ f = fun s => parameter P (-s))
    (hg : g = parameter Q ∨ g = fun s => parameter Q (-s))
    (h : SampleEquivalenceIn W f g) :
    ∃ u : R3 ≃ₜ R3, FinitePL u ∧ EqOn u id Wᶜ ∧ u '' P.image = Q.image := by
  obtain ⟨R,hR,hpair⟩ := h
  obtain ⟨n,hn,hd,hP,hQ⟩ := fine_common_mesh P.vertices.length Q.vertices.length
    (by have := P.three_le; omega) (by have := Q.three_le; omega) hR
  obtain ⟨u,hu,off,move⟩ := hpair n hn hd
  refine ⟨u,hu,off,?_⟩
  rwa [image_sampled_parameter P hn hP f hf,image_sampled_parameter Q hn hQ g hg] at move

/-- Match an independently parametrized endpoint in its prescribed open
neighborhood. The source clock is reversed only when the relative
orientation of the two endpoint clocks requires it. -/
theorem ProjectedFamily.match_end_in_open {F : unitInterval → ℝ → R3} (hf : ProjectedFamily F)
    {W : Set R3} (ow : IsOpen W) (inside : ∀ t s, F t s ∈ W) {g : ℝ → R3}
    (cg : Continuous g) (pg : Periodic g period) (ig : InjOn g (Ico 0 period))
    (same : range g = range (F 1)) :
    SampleEquivalenceIn W (F 0) g ∨ SampleEquivalenceIn W (fun s => F 0 (-s)) g := by
  obtain ⟨e,ce,me,pe,orientation⟩ := match_periodic_parameters cg (hf.continuous.uncurry_left 1)
    pg (hf.periodic 1) ig (hf.simple 1) same
  let k (t : unitInterval) (s : ℝ) := changingClock e (unitInterval.symm t) s
  let C (t : unitInterval) (s : ℝ) := F t (k t s)
  have ck : Continuous (uncurry k) := by unfold uncurry k changingClock; fun_prop
  have family : ProjectedFamily C := hf.reparam id continuous_id k ck
    (fun t => changingClock_mono me (unitInterval.symm t)) (fun t => changingClock_period pe (unitInterval.symm t))
  have start (s : ℝ) : C 0 s = F 0 s := by simp [C,k,changingClock]
  have finish (s : ℝ) : C 1 s = F 1 (e s) := by simp [C,k,changingClock]
  obtain along | against := orientation
  · left
    simpa only [funext start,funext fun s => (finish s).trans (along s)] using
      family.sampleEquivalenceIn ow (fun t s => inside t (k t s))
  · right
    have h := family.reverse.sampleEquivalenceIn ow (fun t s => inside t (k t (-s)))
    change SampleEquivalenceIn W (fun s => C 0 (-s)) (fun s => C 1 (-s)) at h
    simpa only [start,finish,against,neg_neg] using h

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
