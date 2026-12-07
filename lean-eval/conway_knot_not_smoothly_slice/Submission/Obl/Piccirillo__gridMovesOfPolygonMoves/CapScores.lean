import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SectionSplice
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SweepGrids
import Submission.Lib.GridBridgeMovies.Placed

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open scoped Topology
open Set Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams
open Submission.Lib.GridBridgeMovies

/-- Both coordinate rankings of this grid refine the given scores. -/
def RankedAt {C R : Type*} (D : Incidence C R) (x : C → ℝ) (y : R → ℝ) (G : Grid) : Prop :=
  ∃ (n : ℕ+) (c : C ≃ Fin n.val) (r : R ≃ Fin n.val),
    Refines x c ∧ Refines y r ∧ G=D.grid c r

theorem HeightRuler.rankedAt {V : Type*} [Fintype V] [Nonempty V] {M : CycleMovie V}
    (r : HeightRuler M) (N : ℕ+) (t : unitInterval) (b : Bool) :
    RankedAt (r.mesh N).incidence
      (fun p => sliceScore ((r.mesh N).slice p.val) (axis b (r.meshPoint N t p.val)))
      (fun p => sliceScore ((r.mesh N).slice p.val) (axis (!b) (r.meshPoint N t p.val)))
      (r.grid N t b) := r.grid_ranks N t b

/-- Injective coordinate scores determine the resulting grid exactly. -/
theorem RankedAt.unique {C R : Type*} {D : Incidence C R} {x : C → ℝ} {y : R → ℝ} {G H : Grid}
    (g : RankedAt D x y G) (h : RankedAt D x y H) (cx : Function.Injective x) (ry : Function.Injective y) :
    G=H := by
  obtain ⟨_,c,r,hc,hr,rfl⟩ := g
  obtain ⟨_,d,s,hd,hs,rfl⟩ := h
  exact placed_unique (placed_ranked D c r cx ry hc hr) (placed_ranked D d s cx ry hd hs)

private theorem preserve_limit_order {T A : Type*} {l : Filter T} [Finite A]
    (f : T → A → ℝ) (v : A → ℝ) (hf : ∀ i, Filter.Tendsto (fun t => f t i) l (𝓝 (v i))) :
    ∀ᶠ t in l, ∀ i j, v i<v j → f t i<f t j := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases lt : v i<v j
  · exact ((hf i).eventually_lt (hf j) lt).mono (fun _ hit _ => hit)
  · exact .of_forall (fun _ bad => (lt bad).elim)

/-- For finitely many labels, every sufficiently near ranking also refines
the limiting scores, allowing arbitrary ties at the limit. -/
theorem eventually_rankedAt_limit {C R T : Type*} [Finite C] [Finite R] (D : Incidence C R)
    {l : Filter T} (x : T → C → ℝ) (y : T → R → ℝ) (a : C → ℝ) (b : R → ℝ)
    (hx : ∀ i, Filter.Tendsto (fun t => x t i) l (𝓝 (a i)))
    (hy : ∀ i, Filter.Tendsto (fun t => y t i) l (𝓝 (b i))) :
    ∀ᶠ t in l, ∀ G, RankedAt D (x t) (y t) G → RankedAt D a b G := by
  filter_upwards [preserve_limit_order x a hx,preserve_limit_order y b hy] with t tx ty G atG
  obtain ⟨n,c,r,hc,hr,eq⟩ := atG
  exact ⟨n,c,r,fun i j lt => hc _ _ (tx i j lt),fun i j lt => hr _ _ (ty i j lt),eq⟩

/-- A two-element score fiber occupies consecutive ranks for every refinement,
regardless of the ordering of ties elsewhere. -/
theorem consecutiveRanks_of_fiber {A : Type*} {n : ℕ} (f : A → ℝ) (r : A ≃ Fin n)
    (hf : Refines f r) {a b : A} (ne : a≠b) (tie : f a=f b)
    (fiber : ∀ w, f w=f a → w=a ∨ w=b) : consecutiveRanks (r a) (r b) := by
  have mono {i j : A} (le : r i ≤ r j) : f i ≤ f j :=
    le_of_not_gt (fun rev => (hf j i rev).not_ge le)
  have gap (i j : A) (ord : r i<r j) (eq : f i=f j)
      (same : ∀ w, f w=f i → w=i ∨ w=j) : (r i).val+1=(r j).val := by
    by_contra bad
    have lt : (r i).val+1<(r j).val := by change (r i).val<(r j).val at ord; omega
    let k : Fin n := ⟨(r i).val+1,lt.trans (r j).isLt⟩
    let w := r.symm k
    have lo : r i<r w := by change r i<r (r.symm k); rw [r.apply_symm_apply]; exact Nat.lt_succ_self _
    have hi : r w<r j := by change r (r.symm k)<r j; rwa [r.apply_symm_apply]
    have fx : f w=f i := le_antisymm ((mono hi.le).trans_eq eq.symm) (mono lo.le)
    rcases same w fx with e|e
    · exact lo.ne (congrArg r e.symm)
    · exact hi.ne (congrArg r e)
  rcases lt_or_gt_of_ne (r.injective.ne ne) with lt|gt
  · exact .inl (gap a b lt tie fiber)
  · exact .inr (gap b a gt tie.symm (fun w h => (fiber w (h.trans tie.symm)).symm))

/-- A closed interval occupied by just two labels gives consecutive ranks
even when their actual scores are distinct. -/
theorem consecutiveRanks_of_interval {A : Type*} {n : ℕ} (f : A → ℝ) (r : A ≃ Fin n)
    (hf : Refines f r) {a b : A} (ne : a≠b)
    (only : ∀ w, f w∈Set.uIcc (f a) (f b) → w=a ∨ w=b) : consecutiveRanks (r a) (r b) := by
  have mono {i j : A} (le : r i≤r j) : f i≤f j :=
    le_of_not_gt (fun rev => (hf j i rev).not_ge le)
  have gap {i j : A} (lt : r i<r j) (only : ∀ w, f w∈Set.uIcc (f i) (f j) → w=i ∨ w=j) :
      (r i).val+1=(r j).val := by
    by_contra bad
    have next : (r i).val+1<(r j).val := by change (r i).val<(r j).val at lt; omega
    let k : Fin n := ⟨(r i).val+1,next.trans (r j).isLt⟩
    let w := r.symm k
    have lo : r i<r w := by change r i<r (r.symm k); rw [r.apply_symm_apply]; exact Nat.lt_succ_self _
    have hi : r w<r j := by change r (r.symm k)<r j; rwa [r.apply_symm_apply]
    rcases only w (Set.Icc_subset_uIcc ⟨mono lo.le,mono hi.le⟩) with e|e
    · exact lo.ne (congrArg r e.symm)
    · exact hi.ne (congrArg r e)
  rcases lt_or_gt_of_ne (r.injective.ne ne) with h|h
  · exact .inl (gap h only)
  · exact .inr (gap h (fun w hw => (only w (Set.uIcc_comm (f b) (f a) ▸ hw)).symm))

/-- Delete a collection of unused ranks, preserving every strict comparison
between retained labels. -/
private theorem compressed_rank {A : Type*} {n m : ℕ} (base : A ≃ Fin n) (f : A → Fin m)
    (hf : Function.Injective f) : ∃ c : A ≃ Fin n, ∀ i j, c i<c j ↔ f i<f j := by
  let x (i : A) := ((f i).val:ℝ)
  have inj : Function.Injective x := by
    intro i j h
    apply hf
    apply Fin.ext
    dsimp [x] at h
    exact_mod_cast h
  obtain ⟨c,rank⟩ := exists_refinement base x
  exact ⟨c,fun i j => (ranked_lt (a := i) (b := j) inj rank).trans (Nat.cast_lt (α := ℝ))⟩

namespace SectionSplice

variable {V W : Type*} {D : SlicedCycle V} {E : SlicedCycle W} {p : D.Node} (S : SectionSplice D E p)

private theorem extend_corner {A B A' B' : Type*} [DecidableEq A] (D : Incidence A B)
    (K : Incidence A' B') {G : Grid} (b : Bool) (a : A) (e : MarkEquiv (D.split b a) K)
    (x : A' → ℝ) (y : B' → ℝ)
    (old : RankedAt D (fun i => x (e.col (some i))) (fun i => y (e.row (some i))) G)
    (tie : x (e.col none) = x (e.col (some a)) ∨
      y (e.row none) = y (e.row (some (D.markRow b a)))) :
    ∃ H, RankedAt K x y H ∧ Relation.EqvGen Move G H := by
  obtain ⟨n,c,r,cx,ry,rfl⟩ := old
  obtain ⟨k,l,hk,hl,step⟩ := split_on_level D b a cx ry _ _ tie
  let d := e.col.symm.trans k
  let s := e.row.symm.trans l
  have cols (i : A') : (e.col.symm i).elim (x (e.col none)) (fun j => x (e.col (some j)))=x i := by
    obtain ⟨w,rfl⟩ := e.col.surjective i
    rw [e.col.symm_apply_apply]
    cases w <;> rfl
  have rows (i : B') : (e.row.symm i).elim (y (e.row none)) (fun j => y (e.row (some j)))=y i := by
    obtain ⟨w,rfl⟩ := e.row.surjective i
    rw [e.row.symm_apply_apply]
    cases w <;> rfl
  refine ⟨K.grid (n := n+1) d s,⟨n+1,d,s,fun i j lt => hk _ _ (by simpa only [cols] using lt),
    fun i j lt => hl _ _ (by simpa only [rows] using lt),rfl⟩,?_⟩
  have kd : e.col.trans d=k := Equiv.ext (fun i => by simp [d])
  have ls : e.row.trans s=l := Equiv.ext (fun i => by simp [s])
  erw [← e.grid (n := n+1) d s,kd,ls]
  exact step

/-- At a collapsed cap, equality of the duplicated endpoint score is enough
to extend any existing compatible pair of rankings. -/
theorem extend_at_tie (x : E.Columns → ℝ) (y : E.Rows → ℝ) {G : Grid}
    (old : RankedAt D.incidence (fun i => x (S.columns (some i))) (fun i => y (S.rows (some i))) G)
    (cx : ∀ a : D.Columns, a.val=D.perm p → x (S.columns none)=x (S.columns (some a)))
    (ry : ∀ a : D.Rows, a.val=D.perm p → y (S.rows none)=y (S.rows (some a))) :
    ∃ H, RankedAt E.incidence x y H ∧ Relation.EqvGen Move G H := by
  classical
  by_cases hp : D.slice p % 2=1
  · exact extend_corner D.incidence E.incidence true ⟨p,hp⟩ (S.from_column hp) x y old (.inr (ry _ rfl))
  · have hr : D.slice p % 2=0 := by omega
    exact extend_corner D.incidence E.incidence false ⟨D.perm p,by have := D.slice_step p; omega⟩
      (S.from_row hr) x y old (.inl (cx _ rfl))

/-- Contract a corner when the two ranks involved contain no intervening
label. The remaining ranks carry their original relative order. -/
theorem retract_at_interval [Fintype V] [Nonempty D.Columns]
    (x : E.Columns → ℝ) (y : E.Rows → ℝ) {H : Grid} (atH : RankedAt E.incidence x y H)
    (cx : ∀ a : D.Columns, a.val=D.perm p → ∀ i, x i∈Set.uIcc (x (S.columns none)) (x (S.columns (some a))) →
      i=S.columns none ∨ i=S.columns (some a))
    (ry : ∀ a : D.Rows, a.val=D.perm p → ∀ i, y i∈Set.uIcc (y (S.rows none)) (y (S.rows (some a))) →
      i=S.rows none ∨ i=S.rows (some a)) :
    ∃ G, RankedAt D.incidence (fun i => x (S.columns (some i))) (fun i => y (S.rows (some i))) G ∧
      Relation.EqvGen Move G H := by
  classical
  obtain ⟨m,d,s,dx,sy,rfl⟩ := atH
  let n : ℕ+ := ⟨Fintype.card D.Columns,Fintype.card_pos⟩
  let base : D.Columns ≃ Fin n.val := Fintype.equivFin _
  obtain ⟨c,hc⟩ := compressed_rank base (fun a => d (S.columns (some a)))
    (d.injective.comp (S.columns.injective.comp (Option.some_injective _)))
  obtain ⟨r,hr⟩ := compressed_rank (D.incidence.x.symm.trans base) (fun a => s (S.rows (some a)))
    (s.injective.comp (S.rows.injective.comp (Option.some_injective _)))
  refine ⟨D.incidence.grid (n := n) c r,⟨n,c,r,fun i j lt => (hc i j).mpr (dx _ _ lt),
    fun i j lt => (hr i j).mpr (sy _ _ lt),rfl⟩,S.cap_moves c r d s (fun i j => (hc i j).mp)
      (fun i j => (hr i j).mp) ?_ ?_⟩
  · intro a ha
    exact consecutiveRanks_of_interval x d dx (S.columns.injective.ne (Option.some_ne_none a).symm) (cx a ha)
  · intro a ha
    exact consecutiveRanks_of_interval y s sy (S.rows.injective.ne (Option.some_ne_none a).symm) (ry a ha)

/-- Any ranking of the longer cap contracts if its two points form a single
two-element score fiber on the old end plane. -/
theorem retract_at_pair [Fintype V] [Nonempty D.Columns]
    (x : E.Columns → ℝ) (y : E.Rows → ℝ) {H : Grid} (atH : RankedAt E.incidence x y H)
    (cx : ∀ a : D.Columns, a.val=D.perm p → ∀ i, x i=x (S.columns none) ↔
      i=S.columns none ∨ i=S.columns (some a))
    (ry : ∀ a : D.Rows, a.val=D.perm p → ∀ i, y i=y (S.rows none) ↔
      i=S.rows none ∨ i=S.rows (some a)) :
    ∃ G, RankedAt D.incidence (fun i => x (S.columns (some i))) (fun i => y (S.rows (some i))) G ∧
      Relation.EqvGen Move G H := by
  apply S.retract_at_interval x y atH
  · intro a ha i hi
    have tie := (cx a ha (S.columns (some a))).mpr (.inr rfl)
    exact (cx a ha i).mp (by simpa [tie] using hi)
  · intro a ha i hi
    have tie := (ry a ha (S.rows (some a))).mpr (.inr rfl)
    exact (ry a ha i).mp (by simpa [tie] using hi)

end SectionSplice

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
