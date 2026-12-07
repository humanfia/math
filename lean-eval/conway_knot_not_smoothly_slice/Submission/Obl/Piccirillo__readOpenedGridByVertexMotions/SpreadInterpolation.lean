import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.ColumnPlot
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Arcs
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Deformation
import Submission.Lib.GridStrandTracking

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Set LeanEval.KnotTheory Function
open Submission.Lib.RectangularDiagrams Submission.Lib.GridPageTransport Submission.Lib.GridReturnMarks
open Submission.Lib.GridStrandTracking
open scoped unitInterval

noncomputable section

def columnDepth (c : ℕ) (s : ℝ) := 5*(c:ℝ)+s

private theorem depth_blend (c : ℕ) (a b : ℝ) (u : I) :
    columnDepth c (blend a b u) = blend (columnDepth c a) (columnDepth c b) u := by
  unfold columnDepth blend
  ring

theorem clip_at_integer (j k : ℕ) (u : I) : clip (blend j (j+1) u - k) =
    blend (clip ((j:ℝ)-k)) (clip ((j:ℝ)+1-k)) u := by
  have hb : blend (j:ℝ) (j+1) u = j+u := by unfold blend; ring
  rw [hb]
  have zero {s : ℝ} (hs : s ≤ 0) : clip s = 0 := max_eq_left ((min_le_right ..).trans hs)
  have one {s : ℝ} (hs : 1 ≤ s) : clip s = 1 := by simp [clip,min_eq_left hs]
  rcases lt_trichotomy j k with h|rfl|h
  · have le : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    rw [zero (by linarith [u.2.2]),zero (by linarith),zero (by linarith),blend_self]
  · simp [clip,blend,u.2.1,u.2.2]
  · have le : (k:ℝ)+1 ≤ j := by exact_mod_cast h
    rw [one (by linarith [u.2.1]),one (by linarith),one (by linarith),blend_self]

theorem old_graph (G : Grid) (c : G.Slot) : graph (oldPlot G c) (columnDepth c.val) 0 5 = spreadColumn G c := by
  let o : G.active c.val := ⟨G.oRow c,G.oRow_mem_active c⟩
  have linear (i : G.active c.val) (j : ℕ) (u : I) :
      oldPlot G c i (blend j (j+1) u) = planeBlend (oldPlot G c i j) (oldPlot G c i (j+1)) u := by
    unfold oldPlot
    split_ifs
    · have h1 := clip_at_integer j 1 u
      have h2 := clip_at_integer j 2 u
      have h3 := clip_at_integer j 3 u
      norm_num only [Nat.cast_one,Nat.cast_ofNat] at h1 h2 h3
      simp only [planeBlend,h1,h2,h3]
      apply Prod.ext <;> dsimp only <;> unfold blend <;> ring
    · exact (planeBlend_self ..).symm
  have corner (j : ℕ) (hj : j ≤ 5) : atPage (oldPlot G c o j) (columnDepth c.val j) = spreadCorner G c j := by
    interval_cases j <;> norm_num [oldPlot,o,atPage,columnDepth,spreadCorner,clip,blend]
  have moving : arc (oldPlot G c o) (columnDepth c.val) 0 5 =
      ⋃ j : Fin 5, segment ℝ (spreadCorner G c j.val) (spreadCorner G c (j.val+1)) := by
    have cover : Icc (0:ℝ) 5 = ⋃ j : Fin 5, Icc (j.val:ℝ) (j.val+1) := by
      ext s
      simp only [mem_iUnion,Fin.exists_fin_succ,Fin.val_zero,Fin.val_succ,Nat.cast_zero,Nat.cast_add,
        Nat.cast_one,Fin.exists_fin_zero,or_false,mem_Icc]
      norm_num
      grind
    unfold arc
    rw [cover,image_iUnion]
    congr 1
    funext j
    change arc _ _ _ _ = _
    rw [arc_single _ _ (by linarith) (linear o j.val) (depth_blend c.val _ _),corner _ (by omega),
      ← Nat.cast_add_one,corner _ (by omega)]
  have fixed (i : G.active c.val) (hi : i ≠ o) : arc (oldPlot G c i) (columnDepth c.val) 0 5 =
      segment ℝ (xyz i.val.val 0 (5*c.val)) (xyz i.val.val 0 (5*c.val+5)) := by
    have e : i.val ≠ G.oRow c := fun e => hi (Subtype.ext e)
    have ff (s : ℝ) : oldPlot G c i s = ((i.val.val:ℝ),0) := by simp [oldPlot,e]
    rw [arc_single _ _ (by norm_num) (by simp only [ff,planeBlend_self,implies_true]) (depth_blend c.val _ _)]
    simp [ff,columnDepth,atPage]
  rw [graph_arcs, spreadColumn,← moving]
  ext z
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro ⟨i,hi⟩
    by_cases e : i = o
    · exact .inr (e ▸ hi)
    · exact .inl ⟨i,Finset.mem_erase.mpr ⟨fun k => e (Subtype.ext k),i.property⟩,fixed i e ▸ hi⟩
  · rintro (⟨i,hi,hz⟩|hz)
    · let j : G.active c.val := ⟨i,Finset.mem_of_mem_erase hi⟩
      refine ⟨j,?_⟩
      rw [fixed j (fun e => Finset.ne_of_mem_erase hi (congrArg Subtype.val e))]
      exact hz
    · exact ⟨o,hz⟩

def columnFace (G : Grid) (j : ℕ) : Multiset Track :=
  sheets fun i : G.active j => fun t : I => xyz (blend i.val.val (pageRank (G.active j) i) t) 0 (5*j)

def paddedColumn (G : Grid) (c : G.Slot) := graph (newPlot G c) (columnDepth c.val) 0 5

private def Strip.relabel {a b a' b' A B A' B'} (P : Strip a b A B)
    (ha : a = a') (hb : b = b') (hA : A = A') (hB : B = B') : Strip a' b' A' B' where
  edges := P.edges
  balance := hA ▸ hB ▸ P.balance
  cont := P.cont
  inj := P.inj
  weak := ha ▸ hb ▸ P.weak
  bounds := ha ▸ hb ▸ P.bounds
  start := ha ▸ hA ▸ P.start

@[simp] private theorem Strip.relabel_edges {a b a' b' A B A' B'} (P : Strip a b A B)
    (ha : a = a') (hb : b = b') (hA : A = A') (hB : B = B') :
    (P.relabel ha hb hA hB).edges = P.edges := rfl

theorem interpolate_column (G : Grid) (c : G.Slot) :
    ∃ S : Strip (fun _ => 5*(c.val:ℝ)) (fun _ => 5*((c.val:ℝ)+1)) (columnFace G c.val) (columnFace G (c.val+1)),
      edgeUnion S.edges 0 = spreadColumn G c ∧ edgeUnion S.edges 1 = paddedColumn G c := by
  let d := columnDepth c.val
  have pd : PL d := (PL.const _).add PL.id
  have md : StrictMonoOn d (Icc 0 5) := fun _ _ _ _ h => add_lt_add_right h _
  obtain ⟨P,zero,one⟩ := interpolate_graphs (oldPlot G c) (newPlot G c) d d 0 5 (by norm_num)
    (old_pl G c) (new_pl G c) pd pd md md (fun i s _ => (old_height G c i s).trans_lt (by norm_num))
    (fun i s _ => (walk_height _ _ _).2.trans_lt (by norm_num)) (fun s _ => column_safe G c s)
  have old0 (i : G.active c.val) : oldPlot G c i 0 = ((i.val.val:ℝ),0) := by
    apply Prod.ext (old_left G c i (by norm_num))
    simp [oldPlot,clip]; split <;> simp
  have old5 (i : G.active c.val) : oldPlot G c i 5 = (((rowStep G c i).val.val:ℝ),0) := by
    apply Prod.ext (old_right G c i (by norm_num))
    unfold oldPlot; split <;> norm_num [clip]
  have z0 : d 0 = 5*c.val := by simp [d,columnDepth]
  have z5 : d 5 = 5*((c.val:ℝ)+1) := by unfold d columnDepth; ring
  have after : (page (fun i t => planeBlend (((rowStep G c i).val.val:ℝ),0)
      (rowPoint (pageRank (G.active (c.val+1)) (rowStep G c i))) t) (fun _ => 5*((c.val:ℝ)+1))) =
        columnFace G (c.val+1) := by
    simp only [page,columnFace,planeBlend,atPage,rowPoint,blend_self,Nat.cast_add_one]
    exact sheets_reindex (rowStep G c)
      (fun i (t:I) => xyz (blend i.val.val (pageRank (G.active (c.val+1)) i) t) 0 (5*(c.val+1)))
  refine ⟨P.relabel (by funext t; simp [z0]) (by funext t; simp [z5]) ?_ ?_,?_,?_⟩
  · simp [page,columnFace,old0,new_ground_left G c _ (by norm_num : (0:ℝ) ≤ 2),
      z0,atPage,rowPoint,planeBlend]
  · simpa only [old5,new_ground_right G c _ (by norm_num : (3:ℝ) ≤ 5),blend_self,z5] using after
  · change edgeUnion P.edges 0 = spreadColumn G c
    exact zero.trans (old_graph G c)
  · change edgeUnion P.edges 1 = paddedColumn G c
    exact one

private def before {α : Type*} {n : ℕ} (f : Fin n → Set α) (j : ℕ) : Set α :=
  ⋃ k, ⋃ (_ : k.val < j), f k

private theorem before_succ {α : Type*} {n : ℕ} (f : Fin n → Set α) (c : Fin n) :
    before f c.val ∪ f c = before f (c.val+1) := by
  ext x
  simp only [before,mem_union,mem_iUnion,exists_prop]
  constructor
  · rintro (⟨k,lt,h⟩|h)
    exacts [⟨k,by omega,h⟩,⟨c,by omega,h⟩]
  · rintro ⟨k,le,mem⟩
    rcases (Nat.le_of_lt_succ le).lt_or_eq with h|h
    exacts [.inl ⟨k,h,mem⟩,.inr (Fin.ext h ▸ mem)]

def padded (G : Grid) := closedFront (slot (n := G.index)) 0 (5*G.size.val) (⋃ c, paddedColumn G c)

theorem spread_to_padded (G : Grid) : VertexMotion (spread G) (padded G) := by
  have stack (j : ℕ) (hj : j ≤ G.size.val) :
      ∃ S : Strip 0 (fun _ => 5*(j:ℝ)) (columnFace G 0) (columnFace G j),
        edgeUnion S.edges 0 = before (spreadColumn G) j ∧ edgeUnion S.edges 1 = before (paddedColumn G) j := by
    induction j with
    | zero =>
      refine ⟨(Strip.nil 0 (columnFace G 0)).relabel rfl (by funext t; simp) rfl rfl,?_,?_⟩ <;>
        simp [Strip.nil,edgeUnion,before]
    | succ j ih =>
      let c : G.Slot := ⟨j,hj⟩
      obtain ⟨P,hP,kP⟩ := ih (by omega)
      obtain ⟨Q,hQ,kQ⟩ := interpolate_column G c
      refine ⟨(P.append Q).relabel rfl (by funext t; simp [c]) rfl rfl,?_,?_⟩
      · rw [Strip.relabel_edges]
        exact (edgeUnion_add ..).trans ((congrArg₂ (· ∪ ·) hP hQ).trans (before_succ _ c))
      · rw [Strip.relabel_edges]
        exact (edgeUnion_add ..).trans ((congrArg₂ (· ∪ ·) kP kQ).trans (before_succ _ c))
  obtain ⟨S,hS,kS⟩ := stack G.size.val le_rfl
  let x (i : Fin G.index) (t : I) := blend (cutRow G i).val (slot i) t
  let rows (U : Finset G.Slot) (d : ℝ) := sheets (fun i : U => fun t : I =>
      xyz (blend i.val.val (pageRank U i) t) 0 d)
  have cf (j : ℕ) : columnFace G j = rows (G.active j) (5*j) := rfl
  have face (d : ℝ) : rows (G.active 0) d = ports x (fun _ => d) := by
    unfold rows
    let e := (G.active 0).orderIsoOfFin (k := G.index) rfl
    rw [← sheets_reindex e.toEquiv]
    unfold ports
    congr 1
    funext i t
    have rank : pageRank (G.active 0) (e.toEquiv i).val = i.val+1 :=
      rank_enum (G.active 0) (rfl : (G.active 0).card = G.index) i
    simp only [Function.comp_apply,rank,Nat.cast_add_one]
    rfl
  have ix (t : I) : Injective (fun i => x i t) := by
    apply StrictMono.injective
    intro i j ij
    have h : ((cutRow G i).val:ℝ) < (cutRow G j).val := by exact_mod_cast ((G.active 0).orderEmbOfFin rfl).strictMono ij
    have k : slot i < slot j := by unfold slot; exact_mod_cast Nat.add_lt_add_right ij 1
    by_cases he : (t:ℝ) = 1
    · simpa [x,he] using k
    exact blend_lt h k.le ⟨t.2.1,lt_of_le_of_ne t.2.2 he⟩
  have h := stripMotion (x := x) S (by
      rw [cf]
      change rows (G.active 0) (5*(0:ℝ)) = ports x (fun _ => 0)
      simpa only [mul_zero] using face 0)
    (by rw [cf,active_wrap]; exact face _)
    (fun _ => by change 0 < 5*(G.size.val:ℝ); positivity) continuous_const continuous_const
    (fun i => by dsimp [x,blend]; fun_prop) ix
  have he {F : G.Slot → Set R3} : before F G.size.val = ⋃ c, F c := by
    simp [before]
  simpa only [hS,kS,he,x,show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ) = 1 from rfl,blend_zero,blend_one,
    Pi.zero_apply,spread,padded,closedFront,returnSet_eq] using h

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
