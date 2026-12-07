import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SampledLinks
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Matches
import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.VertexTransport

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.PolygonalMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (loop_periodic)
open Piccirillo__rectangularLinkOfGridReading (edgeTransport_of_vertex_motion EdgeTransport.loop)
open Piccirillo__reducesOfPolygonalPictures (Vtx locations coord)
open scoped Topology
noncomputable section

variable {A : Type*} [TopologicalSpace A] [CompactSpace A]
variable {ι : Type} [Fintype ι]

/-- Each oriented component and every distinct pair stay embedded on all finer
meshes. The component meshes can be chosen independently. -/
theorem common_sample_bound (f : A → ι → ℝ → R3)
    (hc : ∀ i, Continuous (fun p : A × ℝ => f p.1 i p.2))
    (hp : ∀ a i, Periodic (f a i) 1) (hj : ∀ a i, InjOn (f a i) (Ico 0 1))
    (hd : ∀ a i j, i ≠ j → Disjoint (range (f a i)) (range (f a j)))
    (ho : ∀ i, LocallyOrdered (fun a => f a i)) :
    ∃ d > (0:ℝ), ∀ (n : ι → ℕ) (hn : ∀ i, 3 ≤ n i), (∀ i, 1/(n i:ℝ) < d) →
      (∀ a i, (sample (f a i) (n i) (hn i)).IsSimple) ∧
      ∀ a i j, i ≠ j → Disjoint (sample (f a i) (n i) (hn i)).image (sample (f a j) (n j) (hn j)).image := by
  classical
  choose d dp simple using fun i => simple_samples (hc i) (fun a => hp a i) (fun a => hj a i) (ho i)
  let pairs := {p : ι × ι // p.1 ≠ p.2}
  choose e ep apart using fun p : pairs => disjoint_samples (hc p.1.1) (hc p.1.2) (fun a => hp a p.1.1)
    (fun a => hp a p.1.2) (fun a => hd a p.1.1 p.1.2 p.2)
  have one : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, r ∈ Ioo 0 (d i) := eventually_all.mpr fun i => Ioo_mem_nhdsGT (dp i)
  have two : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ p : pairs, r ∈ Ioo 0 (e p) :=
    eventually_all.mpr fun p => Ioo_mem_nhdsGT (ep p)
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,si,di⟩ := (pos.and (one.and two)).exists
  refine ⟨r,hr,fun n hn mesh => ⟨fun a i => simple i _ _ ((mesh i).trans (si i).2) a,?_⟩⟩
  intro a i j ne
  let p : pairs := ⟨(i,j),ne⟩
  exact apart p _ _ _ _ ((mesh i).trans (di p).2) ((mesh j).trans (di p).2) a

/-- Two families have matching polygonal samples for every sufficiently fine
choice of component meshes. Both sides use the same mesh on each named component. -/
def SampleRelated {ι : Type*} (f g : ι → ℝ → R3) : Prop :=
  ∃ d > (0:ℝ), ∀ (n : ι → ℕ) (hn : ∀ i, 3 ≤ n i), (∀ i, 1/(n i:ℝ) < d) →
    Matches (fun i => sample (f i) (n i) (hn i)) (fun i => sample (g i) (n i) (hn i))

theorem SampleRelated.symm {ι : Type*} {f g : ι → ℝ → R3} (h : SampleRelated f g) : SampleRelated g f := by
  obtain ⟨d,dp,m⟩ := h
  exact ⟨d,dp,fun n hn l => (m n hn l).symm⟩

theorem SampleRelated.trans {ι : Type*} {f g j : ι → ℝ → R3}
    (h : SampleRelated f g) (k : SampleRelated g j) : SampleRelated f j := by
  obtain ⟨d,dp,m⟩ := h
  obtain ⟨e,ep,p⟩ := k
  exact ⟨min d e,lt_min dp ep,fun n hn l =>
    (m n hn (fun i => (lt_min_iff.mp (l i)).1)).trans (p n hn (fun i => (lt_min_iff.mp (l i)).2))⟩

theorem sample_related_of_family [PreconnectedSpace A] (f : A → ι → ℝ → R3)
    (hc : ∀ i, Continuous (fun p : A × ℝ => f p.1 i p.2))
    (hp : ∀ a i, Periodic (f a i) 1) (hj : ∀ a i, InjOn (f a i) (Ico 0 1))
    (hd : ∀ a i j, i ≠ j → Disjoint (range (f a i)) (range (f a j)))
    (ho : ∀ i, LocallyOrdered (fun a => f a i)) (a b : A) :
    SampleRelated (f a) (f b) := by
  classical
  obtain ⟨d,dp,usable⟩ := common_sample_bound f hc hp hj hd ho
  refine ⟨d,dp,fun n hn mesh => ?_⟩
  let (i : ι) : NeZero (n i) := ⟨by have := hn i; omega⟩
  let F (v : A) (i : ι) := sample (f v i) (n i) (hn i)
  have len (v i) : (F v i).vertices.length = n i := sample_length ..
  obtain ⟨simple,apart⟩ := usable n hn mesh
  have cont (k : Vtx n) : Continuous (fun v => locations (F v) k) := by
    rcases k with ⟨i,j⟩
    have at_vertex (v : A) : locations (F v) (⟨i,j⟩ : Vtx n) = f v i ((j.val:ℝ)/n i) := by
      simp only [locations,coord,F,sample]
      rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
    simp only [at_vertex]
    exact (hc i).comp (continuous_id.prodMk continuous_const)
  exact (edgeTransport_of_vertex_motion F len simple apart cont a b).loop (len a) (len b)

omit [Fintype ι] in
theorem SampleRelated.polygons {P Q : ι → PLKnot} (rel : SampleRelated (fun i => loop (P i)) (fun i => loop (Q i))) :
    Matches P Q := by
  obtain ⟨d,dp,usable⟩ := rel
  obtain ⟨k,large⟩ := exists_nat_gt (1/d)
  have kr : 0 < (k:ℝ) := (one_div_pos.mpr dp).trans large
  have kp : 0 < k := by exact_mod_cast kr
  let n (i : ι) := (P i).vertices.length * ((Q i).vertices.length * k)
  have pp (i : ι) : 0 < (P i).vertices.length := by have := (P i).three_le; omega
  have qp (i : ι) : 0 < (Q i).vertices.length := by have := (Q i).three_le; omega
  have hn (i : ι) : 3 ≤ n i := (P i).three_le.trans
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (qp i) kp))
  have mesh (i : ι) : 1/(n i:ℝ) < d := by
    have le : k ≤ n i := (Nat.le_mul_of_pos_left k (qp i)).trans (Nat.le_mul_of_pos_left _ (pp i))
    have re : (k:ℝ) ≤ n i := by exact_mod_cast le
    apply (div_lt_iff₀ (kr.trans_le re)).mpr
    exact ((div_lt_iff₀ dp).mp large).trans_le (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left re dp.le)
  obtain ⟨h,pl,carry⟩ := usable n hn mesh
  have first (i : ι) : loop (sample (loop (P i)) (n i) (hn i)) = loop (P i) := by
    exact loop_sample (loop_periodic _) _ ((loop_mesh _).refine (Nat.mul_pos (qp i) kp))
  have last (i : ι) : loop (sample (loop (Q i)) (n i) (hn i)) = loop (Q i) := by
    apply loop_sample (loop_periodic _)
    rw [show n i = (Q i).vertices.length * ((P i).vertices.length*k) by dsimp [n]; ac_rfl]
    exact (loop_mesh _).refine (Nat.mul_pos (pp i) kp)
  exact ⟨h,pl,fun i t => by simpa only [first,last] using carry i t⟩

/-- A connected family of disjoint embedded loops with locally ordered
projections carries its polygonal endpoints by one finite PL homeomorphism,
preserving all the oriented clocks. -/
theorem finitePL_of_ordered_family [PreconnectedSpace A] (f : A → ι → ℝ → R3)
    (hc : ∀ i, Continuous (fun p : A × ℝ => f p.1 i p.2))
    (hp : ∀ a i, Periodic (f a i) 1) (hj : ∀ a i, InjOn (f a i) (Ico 0 1))
    (hd : ∀ a i j, i ≠ j → Disjoint (range (f a i)) (range (f a j)))
    (ho : ∀ i, LocallyOrdered (fun a => f a i)) (a b : A) (P Q : ι → PLKnot)
    (ha : ∀ i, f a i = loop (P i)) (hb : ∀ i, f b i = loop (Q i)) :
    ∃ h : R3 ≃ₜ R3, FinitePL h ∧ ∀ i t, h (loop (P i) t) = loop (Q i) t := by
  have rel := sample_related_of_family f hc hp hj hd ho a b
  rw [funext ha,funext hb] at rel
  exact rel.polygons

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
