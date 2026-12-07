import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.OrderedMotion

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter Metric LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.OrientedBraidClosure Lib.PolygonalMoves
open scoped Topology unitInterval
noncomputable section

/-- A continuously varying increasing change of parameter preserves ordered
projection charts, even when an inverse clock has no derivative. -/
theorem LocallyOrdered.reparam {A : Type*} [TopologicalSpace A] {f : A → ℝ → R3}
    (order : LocallyOrdered f) (k : A → ℝ → ℝ) (cont : Continuous (uncurry k))
    (inc : ∀ a, StrictMono (k a)) : LocallyOrdered (fun a => f a ∘ k a) := by
  intro a s
  obtain ⟨U,hU,R,hR,L,proj⟩ := order a (k a s)
  have inside := (cont.tendsto (a,s)) (ball_mem_nhds (k a s) hR)
  obtain ⟨V,hV,W,hW,nested⟩ := mem_nhds_prod_iff.mp inside
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨U ∩ V,inter_mem hU hV,r,hr,L,fun b hb u hu v hv uv => ?_⟩
  exact proj b hb.1 (@nested (b,u) ⟨hb.2,sub hu⟩) (@nested (b,v) ⟨hb.2,sub hv⟩) (inc b uv)

private def mixClocks (p q : ℝ ≃o ℝ) (a : I) (t : ℝ) : ℝ :=
  (1-(a:ℝ))*p t + (a:ℝ)*q t

private theorem mix_cont (p q : ℝ ≃o ℝ) : Continuous (uncurry (mixClocks p q)) := by
  change Continuous (fun z : I × ℝ => (1-(z.1:ℝ))*p z.2 + (z.1:ℝ)*q z.2)
  fun_prop

private theorem mix_mono (p q : ℝ ≃o ℝ) (a : I) : StrictMono (mixClocks p q a) := by
  intro s t h
  dsimp only [mixClocks]
  rcases a.2.1.eq_or_lt with e|pos
  · simp [←e,p.strictMono h]
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (p.monotone h.le) (sub_nonneg.mpr a.2.2))
      (mul_lt_mul_of_pos_left (q.strictMono h) pos)

private theorem inv_shift (p : ℝ ≃o ℝ) (shift : ∀ t, p (t+1) = p t + 1) (t : ℝ) :
    p.symm (t+1) = p.symm t + 1 := p.injective (by simp [shift])

/-- Oriented agreement at the ends suffices for a finite PL comparison of a
link motion through locally ordered arcs. Each component can have its own
arbitrary orientation-preserving clock at each end. -/
theorem sample_related_of_oriented_motion {ι : Type} [Fintype ι] (f : I → ι → ℝ → R3)
    (hc : ∀ i, Continuous (fun p : I × ℝ => f p.1 i p.2))
    (hp : ∀ a i, Periodic (f a i) 1) (hj : ∀ a i, InjOn (f a i) (Ico 0 1))
    (hd : ∀ a i j, i ≠ j → Disjoint (range (f a i)) (range (f a j)))
    (ho : ∀ i, LocallyOrdered (fun a => f a i)) (P Q : ι → ℝ → R3)
    (ha : ∀ i, Carries id (f 0 i) (P i)) (hb : ∀ i, Carries id (f 1 i) (Q i)) :
    SampleRelated P Q := by
  classical
  choose p pp ps using ha
  choose q qp qs using hb
  let k (i : ι) := mixClocks (p i).symm (q i).symm
  have per (i : ι) (a : I) (t : ℝ) : k i a (t+1) = k i a t + 1 := by
    dsimp [k,mixClocks]
    rw [inv_shift _ (pp i),inv_shift _ (qp i)]
    ring
  let g (a : I) (i : ι) := f a i ∘ k i a
  have h0 : g 0 = P := by
    funext i t
    simpa [g,k,mixClocks] using ps i ((p i).symm t)
  have h1 : g 1 = Q := by
    funext i t
    simpa [g,k,mixClocks] using qs i ((q i).symm t)
  rw [←h0,←h1]
  apply sample_related_of_family g _ _ _ _ _ 0 1
  · intro i
    exact (hc i).comp (continuous_fst.prodMk (mix_cont ..))
  · intro a i t
    change f a i (k i a (t+1)) = _
    rw [per,hp a i]
    rfl
  · intro a i s hs t ht eq
    let u := k i a 0
    have interval {x : ℝ} (hx : x ∈ Ico 0 1) : k i a x ∈ Ico u (u+1) := by
      have lo := (mix_mono (p i).symm (q i).symm a).monotone hx.1
      have hi := mix_mono (p i).symm (q i).symm a hx.2
      change k i a x < k i a 1 at hi
      rw [show (1:ℝ)=0+1 by norm_num,per] at hi
      exact ⟨lo,hi⟩
    exact (mix_mono (p i).symm (q i).symm a).injective
      (Lib.PolygonMotion.injOn_shift zero_lt_one (hp a i) (hj a i) u (interval hs) (interval ht) eq)
  · intro a i j ne
    exact (hd a i j ne).mono (by rintro _ ⟨x,rfl⟩; exact mem_range_self (k i a x))
      (by rintro _ ⟨x,rfl⟩; exact mem_range_self (k j a x))
  · exact fun i => (ho i).reparam (k i) (mix_cont ..) (fun a => mix_mono _ _ a)

/-- Oriented agreement at the ends suffices for a finite PL comparison of a
link motion through locally ordered arcs. Each component can have its own
arbitrary orientation-preserving clock at each end. -/
theorem finitePL_of_ordered_motion {ι : Type} [Fintype ι] (f : I → ι → ℝ → R3)
    (hc : ∀ i, Continuous (fun p : I × ℝ => f p.1 i p.2))
    (hp : ∀ a i, Periodic (f a i) 1) (hj : ∀ a i, InjOn (f a i) (Ico 0 1))
    (hd : ∀ a i j, i ≠ j → Disjoint (range (f a i)) (range (f a j)))
    (ho : ∀ i, LocallyOrdered (fun a => f a i)) (P Q : ι → PLKnot)
    (ha : ∀ i, Carries id (f 0 i) (loop (P i))) (hb : ∀ i, Carries id (f 1 i) (loop (Q i))) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ ∀ i t, h (loop (P i) t) = loop (Q i) t :=
  (sample_related_of_oriented_motion f hc hp hj hd ho _ _ ha hb).polygons

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
