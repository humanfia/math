import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Underpass
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spread

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions

open Set Function LeanEval.KnotTheory
open Submission.Lib.RectangularDiagrams Submission.Lib.GridPageTransport Submission.Lib.BraidLee
open scoped unitInterval

noncomputable section

theorem rank_enum {N n : ℕ} (S : Finset (Fin N)) (hn : S.card = n) (i : Fin n) :
    pageRank S (S.orderEmbOfFin hn i) = i.val+1 := by
  unfold pageRank
  congr 1
  let B := S.orderEmbOfFin hn
  change (S.filter (· < B i)).card = i.val
  rw [← show Finset.univ.map B.toEmbedding = S from S.map_orderEmbOfFin_univ hn]
  rw [Finset.filter_map,Finset.card_map]
  change (Finset.univ.filter (fun j => S.orderEmbOfFin hn j < S.orderEmbOfFin hn i)).card = _
  simp only [OrderEmbedding.lt_iff_lt]
  rw [show Finset.univ.filter (· < i) = Finset.Iio i by ext; simp]
  exact Fin.card_Iio i

theorem rank_mono {N} (S : Finset (Fin N)) : StrictMono fun i : S => pageRank S i := by
  let e := S.orderIsoOfFin rfl
  intro i j h
  obtain ⟨u,rfl⟩ := e.surjective i
  obtain ⟨v,rfl⟩ := e.surjective j
  dsimp only
  rw [show (e u).val = S.orderEmbOfFin rfl u from rfl,show (e v).val = S.orderEmbOfFin rfl v from rfl,
    rank_enum,rank_enum]
  exact Nat.add_lt_add_right (e.lt_iff_lt.mp h : u.val < v.val) 1

def changeRow (G : Grid) (c r : G.Slot) := if r = G.oRow c then G.xRow c else r

def rowStep (G : Grid) (c : G.Slot) : (G.active c.val) ≃ (G.active (c.val+1)) where
  toFun r := ⟨changeRow G c r, by
    rw [G.active_succ]
    by_cases h : r.val = G.oRow c <;> simp [changeRow,h,r.property]⟩
  invFun r := ⟨if r.val = G.xRow c then G.oRow c else r.val, by
    have h : r.val ∈ insert (G.xRow c) ((G.active c.val).erase (G.oRow c)) :=
      (G.active_succ c) ▸ r.property
    split
    · exact G.oRow_mem_active c
    · exact Finset.mem_of_mem_erase (Finset.mem_insert.mp h |>.resolve_left (by assumption))⟩
  left_inv r := by
    apply Subtype.ext
    have h : r.val ≠ G.xRow c := fun e => G.xRow_notMem_active c (e ▸ r.property)
    by_cases h' : r.val = G.oRow c <;> simp [changeRow,h,h']
  right_inv r := by
    apply Subtype.ext
    have h : r.val ∈ insert (G.xRow c) ((G.active c.val).erase (G.oRow c)) :=
      (G.active_succ c) ▸ r.property
    by_cases e : r.val = G.xRow c
    · simp [changeRow,e]
    · have f := Finset.ne_of_mem_erase (Finset.mem_insert.mp h |>.resolve_left e)
      simp [changeRow,e,f]

def oldPlot (G : Grid) (c : G.Slot) : Plot (G.active c.val) := fun i s =>
  if i.val = G.oRow c then
    (blend (G.oRow c).val (G.xRow c).val (clip (s-2)), clip (s-3) - clip (s-1))
  else (i.val.val,0)

def newPlot (G : Grid) (c : G.Slot) : Plot (G.active c.val) := fun i s =>
  walk (G.columnWord c) (pageRank (G.active c.val) i) ((G.columnWord c).length * clip (s-2))

theorem clip_mono : Monotone clip := fun _ _ le => max_le_max_left _ (min_le_min_left _ le)

theorem old_pl (G : Grid) (c : G.Slot) : PlotPL (oldPlot G c) := by
  intro i
  unfold oldPlot
  split_ifs
  · have hc (v : ℝ) : PL (fun s => clip (s-v)) := pl_clip.comp (PL.id.sub (PL.const v))
    constructor
    · have pf := (((PL.const 1).sub (hc 2)).scale ((G.oRow c).val:ℝ)).add
        ((hc 2).scale ((G.xRow c).val:ℝ))
      convert pf using 1
      funext s
      dsimp only [blend]
      ring
    · exact (hc 3).sub (hc 1)
  · exact ⟨PL.const _, PL.const _⟩

theorem new_pl (G : Grid) (c : G.Slot) : PlotPL (newPlot G c) := by
  intro i
  let a := ((pl_clip.comp (PL.id.sub (PL.const 2))).scale ((G.columnWord c).length : ℝ))
  exact ⟨(walk_pl _ _).1.comp a,(walk_pl _ _).2.comp a⟩

theorem old_height (G : Grid) (c : G.Slot) (i) (s : ℝ) : (oldPlot G c i s).2 ≤ 0 := by
  unfold oldPlot
  split
  · exact sub_nonpos.mpr (clip_mono (show s-3 ≤ s-1 by linarith))
  · exact le_rfl

theorem new_ground_left (G : Grid) (c : G.Slot) (i) {s : ℝ} (hs : s ≤ 2) :
    newPlot G c i s = rowPoint (pageRank (G.active c.val) i) := by
  have h : clip (s-2) = 0 := max_eq_left ((min_le_right ..).trans (by linarith))
  simp [newPlot,h]

theorem new_ground_right (G : Grid) (c : G.Slot) (i) {s : ℝ} (hs : 3 ≤ s) :
    newPlot G c i s = rowPoint (pageRank (G.active (c.val+1)) (rowStep G c i)) := by
  have h : clip (s-2) = 1 := by simp [clip,min_eq_left (by linarith : 1 ≤ s-2)]
  rw [newPlot,h,mul_one,walk_end,column_slot_transport G c i i.property]
  rfl

theorem old_left (G : Grid) (c : G.Slot) (i) {s : ℝ} (hs : s ≤ 2) :
    (oldPlot G c i s).1 = (i.val.val:ℝ) := by
  have h : clip (s-2) = 0 := max_eq_left ((min_le_right ..).trans (by linarith))
  by_cases k : i.val = G.oRow c <;> simp [oldPlot,h,k]

theorem old_right (G : Grid) (c : G.Slot) (i) {s : ℝ} (hs : 3 ≤ s) :
    (oldPlot G c i s).1 = ((rowStep G c i).val.val:ℝ) := by
  have h : clip (s-2) = 1 := by simp [clip,min_eq_left (by linarith : 1 ≤ s-2)]
  by_cases k : i.val = G.oRow c <;> simp [oldPlot,rowStep,changeRow,h,k]

theorem page_interp_inj {N} (S : Finset (Fin N)) (t : I) :
    Injective fun i : S => blend (i.val.val:ℝ) (pageRank S i) t := by
  apply StrictMono.injective
  intro i j ij
  have h : (i.val.val:ℝ) < j.val.val := by exact_mod_cast (ij : i.val.val < j.val.val)
  have k : (pageRank S i:ℝ) < pageRank S j := by exact_mod_cast rank_mono S ij
  by_cases he : (t:ℝ) = 1
  · simpa [he] using k
  exact blend_lt h k.le ⟨t.2.1,lt_of_le_of_ne t.2.2 he⟩

private def compress (p k : ℕ) := if k < p then k else k-1

private theorem skip_compress {p k : ℕ} (ne : k ≠ p) : skip p (compress p k) = k := by
  unfold skip compress
  split_ifs <;> omega

private theorem compress_lt {p k j : ℕ} (h : k < j) (a : k ≠ p) (b : j ≠ p) :
    compress p k < compress p j := by unfold compress; split_ifs <;> omega

theorem column_safe (G : Grid) (c : G.Slot) (s : ℝ) (t : I) :
    Injective fun i => planeBlend (oldPlot G c i s) (newPlot G c i s) t := by
  intro i j he
  have x := congrArg Prod.fst he
  change blend _ _ _ = blend _ _ _ at x
  by_cases h : s ≤ 2
  · simp only [old_left G c _ h,new_ground_left G c _ h,rowPoint] at x
    exact page_interp_inj _ t x
  by_cases h' : 3 ≤ s
  · simp only [old_right G c _ h',new_ground_right G c _ h',rowPoint] at x
    exact (rowStep G c).injective (page_interp_inj _ t x)
  let S := G.active c.val
  let o : S := ⟨G.oRow c,G.oRow_mem_active c⟩
  let rank (i : S) := pageRank S i
  have ro : rank o = G.rank c (G.oRow c) := by
    change ((S.filter (· < G.oRow c)).card + 1) = _
    unfold Grid.rank
    congr 2
    ext k
    simp [S]
    grind
  let W := G.columnWord c
  have sw : Sweep (rank o) (G.rank c (G.xRow c)) W :=
    ro ▸ underpass_sweep _ _ (G.rank_pos ..) (G.rank_pos ..)
  let time : ℝ := W.length * clip (s-2)
  have tgt (i : S) : newPlot G c i s = walk W (rank i) time := rfl
  by_cases et : (t:ℝ) = 1
  · simp only [et,planeBlend_one,tgt] at he
    exact (rank_mono S).injective (walk_inj W _ he)
  have ht : (t:ℝ) ∈ Ico 0 1 := ⟨t.2.1,lt_of_le_of_ne t.2.2 et⟩
  have yO : (planeBlend (oldPlot G c o s) (newPlot G c o s) t).2 < 0 := by
    have h₃ : clip (s-3) = 0 := max_eq_left ((min_le_right ..).trans (by linarith))
    have h₁ : clip (s-1) = 1 := by simp [clip,min_eq_left (by linarith : 1 ≤ s-1)]
    simp [planeBlend,oldPlot,o,tgt,sw.ground,h₃,h₁,blend]
    exact ht.2
  have rest {k : S} (ne : k ≠ o) : oldPlot G c k s = ((k.val.val:ℝ),0) := by
    simp [oldPlot,show k.val ≠ G.oRow c from fun e => ne (Subtype.ext e)]
  have yRest {k : S} (ne : k ≠ o) : 0 ≤ (planeBlend (oldPlot G c k s) (newPlot G c k s) t).2 := by
    simp [planeBlend,rest ne,tgt,blend,mul_nonneg ht.1 (walk_height W (rank k) time).1]
  by_cases io : i = o
  · by_contra ij
    have jo : j ≠ o := fun e => ij (io.trans e.symm)
    have eq := congrArg Prod.snd he
    rw [io] at eq
    exact yO.not_ge ((yRest jo).trans_eq eq.symm)
  by_cases jo : j = o
  · have eq := congrArg Prod.snd he
    rw [jo] at eq
    exact False.elim (yO.not_ge ((yRest io).trans_eq eq))
  have ordered {i j : S} (hi : i ≠ o) (hj : j ≠ o) (ij : i < j) :
      (planeBlend (oldPlot G c i s) (newPlot G c i s) t).1 <
      (planeBlend (oldPlot G c j s) (newPlot G c j s) t).1 := by
    have ri := (rank_mono S).injective.ne hi
    have rj := (rank_mono S).injective.ne hj
    let k (i : S) := compress (rank o) (rank i)
    have bound (i : S) (ne : rank i ≠ rank o) :
        (walk W (rank i) time).1 ∈ Icc (k i : ℝ) (k i+1) := by
      simpa only [k,skip_compress ne] using sw.spectator (k i) time
    have gap : (k i : ℝ) + 1 ≤ k j := by exact_mod_cast compress_lt (rank_mono S ij) ri rj
    rw [rest hi, rest hj,tgt,tgt]
    exact blend_lt (show (i.val.val:ℝ) < j.val.val by exact_mod_cast (ij : i.val.val < j.val.val))
      ((bound i ri).2.trans (gap.trans (bound j rj).1)) ht
  exact le_antisymm (le_of_not_gt fun h => (ordered jo io h).ne (congrArg Prod.fst he.symm))
    (le_of_not_gt fun h => (ordered io jo h).ne (congrArg Prod.fst he))

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions
