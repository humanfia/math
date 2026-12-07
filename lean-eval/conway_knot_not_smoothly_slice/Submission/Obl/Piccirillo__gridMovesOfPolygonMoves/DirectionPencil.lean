import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SortedCollision
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.FiniteCollisions

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.Configuration

open Set LeanEval.KnotTheory Function Submission.Lib.GridMoveCalculus

variable {V : Type} [Fintype V] [Nonempty V] (P : Configuration V)

/-- All vertex collisions along a generic pencil of normals. -/
theorem along_pencil (horizontal : SliceFrame.HorizontalInvariance)
    (g h : R3 →L[ℝ] ℝ) (gn : g depthAxis < 0) (hn : h depthAxis < 0)
    (general : HeightPencil.Generic (P.score g) (P.score h - P.score g)) :
    ∃ (gi : Injective (P.score g)) (hi : Injective (P.score h)), (P.read g gn gi).Compatible (P.read h hn hi) := by
  let d := P.score h - P.score g
  let u (t : ℝ) := (1-t) • g + t • h
  let f (t : ℝ) := P.score (u t)
  have formula (t : ℝ) (v : V) : f t v = P.score g v+t*d v := by
    simp [f,score,u,d]
    ring
  have src : u 0=g := by simp [u]
  have dst : u 1=h := by simp [u]
  have gi := general.start
  have hi : Injective (P.score h) := by simpa [Pi.sub_apply] using general.finish
  refine ⟨gi,hi,?_⟩
  have neg (t : ℝ) (ht : t ∈ Icc 0 1) : u t depthAxis < 0 := by
    change (1-t)*g depthAxis+t*h depthAxis < 0
    rcases ht.1.eq_or_lt with rfl|pos
    · simpa using gn
    · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) gn.le)
        (mul_neg_of_pos_of_neg pos hn)
  let R (a b : ℝ) := ∀ (ha : a∈Icc (0:ℝ) 1) (hb : b∈Icc (0:ℝ) 1)
      (ia : Injective (f a)) (ib : Injective (f b)),
      (P.read (u a) (neg a ha) ia).Compatible (P.read (u b) (neg b hb) ib)
  -- Carry the existence of a regular intermediate frame in the relation,
  -- so two comparisons may be composed without a choice at singular times.
  let S (a b : ℝ) := (a∈Icc (0:ℝ) 1 ∧ Injective (f a)) →
    (b∈Icc (0:ℝ) 1 ∧ Injective (f b)) ∧ R a b
  have go : S 0 1 := by
    apply HeightPencil.connect (f := f) (fun v => by simp only [formula]; fun_prop)
      (by simpa only [show f=(fun t v => P.score g v+t*d v) from funext fun t => funext (formula t)]
          using HeightPencil.finite_events (d := d) gi)
    · intro a b c ab bc ready
      obtain ⟨rb,left⟩ := ab ready
      obtain ⟨rc,right⟩ := bc rb
      exact ⟨rc,fun ha hc ia ic => (left ha rb.1 ia rb.2).trans (right rb.1 hc rb.2 ic)⟩
    · intro a b c ha hb hc ia ib comparisons _
      refine ⟨⟨hb,ib⟩,fun _ _ _ _ => ?_⟩
      apply P.compare_at_collision (u a) (u b) (u c) (neg _ ha) (neg _ hb) (neg _ ⟨ha.1.trans hc.1,hc.2.trans hb.2⟩)
        ia ib (fun v w lt => P.refines _ _ _ (comparisons v w lt).1)
        (fun v w lt => P.refines _ _ _ (comparisons v w lt).2) horizontal
      intro i j ne hit p q pq hpq
      exact general.collision c p q i j pq ne ((formula c p).symm.trans (hpq.trans (formula c q)))
        ((formula c i).symm.trans (hit.trans (formula c j)))
    · simpa only [f,src] using gi
    · simpa only [f,dst] using hi
  have l₀ : (0:ℝ)∈Icc (0:ℝ) 1 := by simp
  have r₁ : (1:ℝ)∈Icc (0:ℝ) 1 := by simp
  have i₀ : Injective (f 0) := by simpa only [f,src] using gi
  have i₁ : Injective (f 1) := by simpa only [f,dst] using hi
  simpa only [src,dst] using (go ⟨l₀,i₀⟩).2 l₀ r₁ i₀ i₁

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.Configuration
