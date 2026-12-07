import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.SpreadBlock
import Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spread

namespace Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading

open LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure Set
open Submission.Lib.RectangularDiagrams Submission.Lib.GridReturnMarks
open Submission.Obl.Piccirillo__openBackwardGridRows (rowX)
open scoped unitInterval

noncomputable section

variable (G : Grid)

def block (c : G.Slot) : Multiset MovingEdge := ((pieces G c).map (edge G c) : List _)

def edges : Multiset MovingEdge := (Finset.univ : Finset G.Slot).val.bind (block G)

theorem mem_edges {e : MovingEdge} :
    e ∈ edges G ↔ ∃ c k, k ∈ pieces G c ∧ edge G c k = e := by
  simp [edges,block,Multiset.mem_bind]

def groundX (c : G.Slot) : Track := fun t => xyz (rowX G c) 0 (level c.val 4 t)

private theorem block_balance (c : G.Slot) :
    (block G c).map Prod.fst + {groundX G (G.next c)} =
      (block G c).map Prod.snd + {groundX G c} := by
  have h : ((pieces G c).map (fun k => (edge G c k).1)) ++ [groundX G (G.next c)] =
      groundX G c :: ((pieces G c).map (fun k => (edge G c k).2)) := by
    cases hc : backward G c <;>
      simp [pieces,hc,railList,edge,point,rail,railSample,connector] <;> exact ⟨rfl,rfl⟩
  simp [block,List.map_map,Function.comp_def,add_comm]
  exact List.perm_append_comm.trans (List.Perm.of_eq h)

theorem balance : (edges G).map Prod.fst = (edges G).map Prod.snd := by
  have h := congrArg (fun f => (Finset.univ : Finset G.Slot).val.bind f) (funext (block_balance G))
  simp only [Multiset.bind_add,Multiset.bind_singleton,← Multiset.map_bind] at h
  have re := sheets_reindex G.next (groundX G)
  unfold sheets at re
  exact add_right_cancel (re ▸ h)

theorem mem_carrier {t : I} {x : R3} : x ∈ edgeUnion (edges G) t ↔
    ∃ c k, k ∈ pieces G c ∧ x ∈ segment ℝ (point G c k t 0) (point G c k t 1) := by
  simp only [edgeUnion,mem_iUnion,exists_prop,mem_edges]
  constructor
  · rintro ⟨e,⟨c,k,hk,rfl⟩,he⟩
    exact ⟨c,k,hk,he⟩
  · rintro ⟨c,k,hk,he⟩
    exact ⟨_,⟨c,k,hk,rfl⟩,he⟩

private theorem block_zero (c : G.Slot) :
    (pieces G c).map (fun k => (point G c k 0 0,point G c k 0 1)) =
      (openedBlock G c).zip (openedBlock G c).tail := by
  by_cases h : G.next c < c <;>
    simp [pieces,backward,h,railList,point,rail,railSample,connector,level,near,far,
      openedBlock,Grid.corners,rowX,xyz]

theorem carrier_zero : edgeUnion (edges G) 0 = (opened G).carrier := by
  ext x
  rw [mem_carrier]
  change _ ↔ x ∈ ⋃ c : G.Slot, ⋃ e ∈ (openedBlock G c).zip (openedBlock G c).tail, _
  simp only [mem_iUnion,exists_prop,← block_zero,List.mem_map]
  constructor
  · rintro ⟨c,k,hk,he⟩
    exact ⟨c,_,⟨k,hk,rfl⟩,he⟩
  · rintro ⟨c,e,⟨k,hk,rfl⟩,he⟩
    exact ⟨c,k,hk,he⟩

theorem cut_backward (i : Fin G.index) : backward G (G.xRow.symm (cutRow G i)) = true := by
  let r := cutRow G i
  have hr : r ∈ G.active 0 := (G.active 0).orderEmbOfFin_mem rfl i
  have hn : (G.xRow.symm r).val ≠ (G.oRow.symm r).val := fun e => G.columns_ne r (Fin.ext e)
  simp only [Grid.active,Finset.mem_filter,Finset.mem_univ,true_and] at hr
  have hb : (G.oRow.symm r).val < (G.xRow.symm r).val := by split at hr <;> omega
  simpa [backward,Grid.next,r] using hb

theorem backward_cut {c : G.Slot} (hb : backward G c = true) :
    ∃ i : Fin G.index, cutRow G i = G.xRow c := by
  have hh : (G.next c).val < c.val := of_decide_eq_true hb
  have hr : G.xRow c ∈ G.active 0 := by
    simp only [Grid.active,Finset.mem_filter,Finset.mem_univ,true_and,Equiv.symm_apply_apply]
    change if c.val < (G.next c).val then _ else _
    split <;> omega
  change G.xRow c ∈ Set.range ((G.active 0).orderEmbOfFin (show (G.active 0).card = G.index from rfl))
  rwa [Finset.range_orderEmbOfFin]

theorem marked_motion (h₁ : edgeUnion (edges G) 1 = (spread G).carrier) :
    VertexMotion (opened G) (spread G) := by
  apply motion_of_edges (edges G) (balance G) _ _ _ _ (carrier_zero G) h₁
  · rintro k
    let c := G.xRow.symm (cutRow G k.1)
    have hc := cut_backward G k.1
    change backward G c = true at hc
    have he : edge G c (.inl .rise) ∈ edges G := (mem_edges G).mpr
      ⟨c,_,by simp [pieces,hc,railList],rfl⟩
    have hq : quarter k.2 ∈ Icc (0:ℝ) 1 := by
      rcases k with ⟨i,j⟩
      fin_cases j <;> norm_num [quarter]
    refine ⟨_,he,⟨quarter k.2,hq⟩,?_⟩
    simp [edge_point,point,rail,railSample,opened,spread,far,blend,rowX,c,xyz,mul_comm]
  · intro e he
    obtain ⟨c,k,_,rfl⟩ := (mem_edges G).mp he
    exact edge_cont G _ _
  · intro t e he f hf u hu v hv h
    obtain ⟨c,k,hk,rfl⟩ := (mem_edges G).mp he
    obtain ⟨d,l,hl,rfl⟩ := (mem_edges G).mp hf
    simp only [edge_point] at h
    obtain ⟨rfl,rfl,rfl⟩ := point_inj G hk hl hu hv h
    exact ⟨rfl,rfl⟩

end
end Submission.Obl.Piccirillo__readOpenedGridByVertexMotions.Spreading
