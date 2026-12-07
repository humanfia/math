import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.PolygonalImage

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function AffineMap LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure
open Piccirillo__mapTriangleMoveThroughFinitePL
open Piccirillo__triangleMovesOfFinitePLLinkMap (WalkMap WalkMap.append WalkMap.closed)
open scoped unitInterval
noncomputable section

/-- A change of speed on a compact interval extends by identity off that interval. -/
theorem extend_unit_clock (e : I ≃o I) : ∃ s : ℝ ≃o ℝ, ∀ t : I, s t = e t := by
  classical
  let p := Equiv.Perm.ofSubtype e.toEquiv
  have on_ {t : ℝ} (ht : t ∈ Icc 0 1) : p t = e ⟨t,ht⟩ := Equiv.Perm.ofSubtype_apply_of_mem _ ht
  have off {t : ℝ} (ht : t ∉ Icc 0 1) : p t = t := Equiv.Perm.ofSubtype_apply_of_not_mem _ ht
  have sm : StrictMono p := by
    intro x y xy
    by_cases hx : x ∈ Icc 0 1
    · rw [on_ hx]
      by_cases hy : y ∈ Icc 0 1
      · rw [on_ hy]
        exact e.strictMono (show (⟨x,hx⟩ : I) < ⟨y,hy⟩ from xy)
      · rw [off hy]
        exact (e ⟨x,hx⟩).2.2.trans_lt (lt_of_not_ge (fun h => hy ⟨hx.1.trans xy.le,h⟩))
    · rw [off hx]
      by_cases hy : y ∈ Icc 0 1
      · rw [on_ hy]
        exact (lt_of_not_ge (fun h => hx ⟨h,xy.le.trans hy.2⟩)).trans_le (e ⟨y,hy⟩).2.1
      · rwa [off hy]
  exact ⟨sm.orderIsoOfSurjective p p.surjective,fun t => on_ t.2⟩

/-- Directed simple paths with the same carrier and marked endpoints admit
a positive change of clock. -/
theorem marked_arc_clock {E : Type*} [TopologicalSpace E] [T2Space E] {p q : I → E}
    (cp : Continuous p) (cq : Continuous q) (ip : Injective p) (iq : Injective q)
    (start : p 0 = q 0) (finish : p 1 = q 1) (car : range p = range q) :
    ∃ s : I ≃o I, ∀ t, p t = q (s t) := by
  let f := invFun q ∘ p
  have eq (t : I) : q (f t) = p t := invFun_eq (car.le (mem_range_self t))
  have cf : Continuous f := (cq.isClosedEmbedding iq).isEmbedding.continuous_iff.mpr
    (cp.congr (fun t => (eq t).symm))
  have f0 : f 0 = 0 := iq ((eq 0).trans start)
  have f1 : f 1 = 1 := iq ((eq 1).trans finish)
  have inj : Injective f := fun a b ab => ip ((eq a).symm.trans ((congrArg q ab).trans (eq b)))
  have mono := cf.strictMono_of_inj_boundedOrder (show f 0 ≤ f 1 by rw [f0,f1]; exact zero_le_one) inj
  have sur : Surjective f := by
    intro u
    obtain ⟨t,ht⟩ := car.symm ▸ mem_range_self u
    exact ⟨t,iq ((eq t).trans ht)⟩
  exact ⟨mono.orderIsoOfSurjective f sur,fun t => (eq t).symm⟩

private theorem walk_cont (v : List R3) (b : R3) : Continuous (walk v b) := by
  induction v with
  | nil => exact continuous_const
  | cons a v ih =>
    have cv := ih.comp (continuous_id.sub (continuous_const (y := (1:ℝ))))
    have ca := (lineMap a (v.headD b) : ℝ →ᵃ[ℝ] R3).continuous_of_finiteDimensional
    have cp := cv.if_le ca (continuous_const (y := (1:ℝ))) continuous_id (by
      rintro x (rfl : 1 = x)
      simp [walk_zero])
    apply cp.congr
    intro t
    by_cases ht : t < 1
    · simp [walk,ht,ht.not_ge]
    · simp [walk,ht,le_of_not_gt ht]

private def normalized_walk (v : List R3) (b : R3) (t : I) := walk v b ((t:ℝ)*v.length)

private theorem normalized_cont (v : List R3) (b : R3) : Continuous (normalized_walk v b) :=
  (walk_cont v b).comp (continuous_subtype_val.mul continuous_const)

private theorem normalized_bounds {n : ℝ} (hn : 0 ≤ n) (t : I) : (t:ℝ)*n ∈ Icc 0 n :=
  ⟨mul_nonneg t.2.1 hn,by simpa using mul_le_mul_of_nonneg_right t.2.2 hn⟩

private theorem normalized_range (v : List R3) (b : R3) (pos : 0 < (v.length:ℝ)) :
    range (normalized_walk v b) = trace v b := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,normalized_bounds pos.le t,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    refine ⟨⟨t/v.length,div_nonneg ht.1 pos.le,(div_le_one pos).mpr ht.2⟩,?_⟩
    simp [normalized_walk,pos.ne']

private theorem normalized_inj {v : List R3} {b : R3} (pos : 0 < (v.length:ℝ))
    (emb : Embedded v b) : Injective (normalized_walk v b) := fun t u eq =>
  Subtype.ext (mul_right_cancel₀ pos.ne' (emb (normalized_bounds pos.le t) (normalized_bounds pos.le u) eq))

/-- Comparing embedded polygonal arcs as marked sets already gives the full
based increasing real clock used in an oriented polygonal walk. -/
theorem walkMap_of_marked_trace {f : R3 ≃ₜ R3} {v w : List R3} {b : R3}
    (pv : 0 < (v.length:ℝ)) (pw : 0 < (w.length:ℝ)) (ev : Embedded v b) (ew : Embedded w (f b))
    (head : f (v.headD b) = w.headD (f b)) (car : f '' trace v b = trace w (f b)) : WalkMap f v b w := by
  let p := normalized_walk v b
  let q := normalized_walk w (f b)
  have eq : range (f ∘ p) = range q := by rw [range_comp]; exact (congrArg (fun S => f '' S) (normalized_range v b pv)).trans (car.trans (normalized_range w (f b) pw).symm)
  obtain ⟨e,ce⟩ := marked_arc_clock (f.continuous.comp (normalized_cont v b)) (normalized_cont w (f b))
    (f.injective.comp (normalized_inj pv ev)) (normalized_inj pw ew)
    (by simpa [normalized_walk,walk_zero] using head) (by simp [normalized_walk,walk_end]) eq
  obtain ⟨s,sval⟩ := extend_unit_clock e
  have s0 : s 0 = 0 := by exact (sval 0).trans (congrArg Subtype.val (e.map_bot))
  have s1 : s 1 = 1 := by exact (sval 1).trans (congrArg Subtype.val (e.map_top))
  let A := OrderIso.mulRight₀ (v.length:ℝ) pv
  let B := OrderIso.mulRight₀ (w.length:ℝ) pw
  refine ⟨A.symm.trans (s.trans B),?_,?_,fun t ht => ?_⟩
  · change s (0 / v.length) * w.length = 0
    simp [s0]
  · change s ((v.length:ℝ) / v.length) * w.length = w.length
    simp [pv.ne',s1]
  · let u : I := ⟨t/v.length,div_nonneg ht.1 pv.le,(div_le_one pv).mpr ht.2⟩
    have z := ce u
    change f (walk v b ((u:ℝ)*v.length)) = walk w (f b) ((e u:ℝ)*w.length) at z
    rw [←sval] at z
    change f (walk v b t) = walk w (f b) (s (t/v.length)*w.length)
    simpa [u,pv.ne'] using z

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
