import Submission.Lib.SpliceCollar
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Polygon

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (half simple_edges carrier_cons)

noncomputable section

/-- Edges of an open polygonal path with prescribed endpoints. -/
def chain {α : Type*} (a : α) : List α → α → List (α × α)
  | [], b => [(a,b)]
  | c :: l, b => (a,c) :: chain c l b

theorem chain_join {α : Type*} (a b c : α) (l m : List α) :
    chain a (l ++ b :: m) c = chain a l b ++ chain b m c := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [chain,ih]

theorem chain_map {α β : Type*} (f : α → β) (a b : α) (l : List α) :
    chain (f a) (l.map f) (f b) = (chain a l b).map (Prod.map f f) := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [chain,ih]

private theorem chain_zip {α : Type*} (a b : α) (l : List α) :
    (a :: l).zip (l ++ [b]) = chain a l b := by
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [chain,ih]

theorem edges_cons (a : Point) (l : Loop) : edges (a::l) = chain a l a := by
  simp [edges,List.rotate_cons_succ,chain_zip]

theorem arc_chain (a b : Point) (l : Loop) : arc a b l = carrier (chain a l b) := by
  unfold arc
  simp only [List.tail_cons]
  congr 1
  induction l generalizing a with
  | nil => rfl
  | cons d l ih => simp [chain,ih]

theorem carrier_append (l m : List Edge) : carrier (l ++ m) = carrier l ∪ carrier m := by
  ext z
  simp [carrier,or_and_right,exists_or]

theorem carrier_single (a b : Point) : carrier [(a,b)] = segment ℚ a b := by
  ext z
  simp [carrier]

theorem carrier_chain_reverse (a b : Point) (l : Loop) :
    carrier (chain b l.reverse a) = carrier (chain a l b) := by
  induction l generalizing a with
  | nil => simp [chain,carrier_single,segment_symm ℚ b a]
  | cons c l ih =>
    rw [List.reverse_cons, chain_join b c a _ [],carrier_append,ih]
    change carrier (chain c l b) ∪ carrier [(c,a)] = carrier ((a,c) :: chain c l b)
    rw [carrier_single,carrier_cons,segment_symm ℚ c a,union_comm]

theorem locus_circuit (a b : Point) (l m : Loop) :
    locus (circuit a b l m) = arc a b l ∪ arc a b m := by
  change carrier (edges (a :: (l ++ b :: m.reverse))) = _
  rw [edges_cons,chain_join,carrier_append,carrier_chain_reverse,arc_chain,arc_chain]

theorem edges_map (f : Point → Point) (p : Loop) :
    edges (p.map f) = (edges p).map (Prod.map f f) := by
  cases p with
  | nil => rfl
  | cons a l => simp [edges_cons,chain_map]

theorem translate_line (w a b : Point) (t : ℚ) :
    AffineMap.lineMap (a+w) (b+w) t = AffineMap.lineMap a b t + w := by
  simp only [AffineMap.lineMap_apply_module]
  module

theorem carrier_translate (w : Point) (es : List Edge) :
    carrier (es.map (Prod.map (·+w) (·+w))) = (·+w) '' carrier es := by
  ext z
  simp only [carrier, mem_ofPred_eq,List.mem_map,segment_eq_image_lineMap]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,t,ht,rfl⟩
    exact ⟨_,⟨e,he,t,ht,rfl⟩,(translate_line ..).symm⟩
  · rintro ⟨_,⟨e,he,t,ht,rfl⟩,rfl⟩
    exact ⟨_,⟨e,he,rfl⟩,t,ht,translate_line ..⟩

theorem locus_translate (p : Loop) (w : Point) :
    locus (p.map (·+w)) = (·+w) '' locus p := by
  rw [locus,edges_map,carrier_translate]
  rfl

theorem simple_translate {p : Loop} (hp : Simple p) (w : Point) : Simple (p.map (·+w)) := by
  refine ⟨by simpa using hp.1,?_⟩
  intro i j u v hu hv he
  let i' : Fin (edges p).length := ⟨i.val,by simpa [edges_map] using i.isLt⟩
  let j' : Fin (edges p).length := ⟨j.val,by simpa [edges_map] using j.isLt⟩
  have H : AffineMap.lineMap ((edges p)[i'].1+w) ((edges p)[i'].2+w) u =
      AffineMap.lineMap ((edges p)[j'].1+w) ((edges p)[j'].2+w) v := by
    simpa only [AffineMap.lineMap_apply_module,Fin.getElem_fin,edges_map,List.getElem_map,Prod.map_fst,
      Prod.map_snd,i',j'] using he
  rw [translate_line,translate_line,add_right_cancel_iff] at H
  obtain ⟨ij,uv⟩ := hp.2 i' j' u v hu hv (by simpa only [AffineMap.lineMap_apply_module] using H)
  exact ⟨Fin.ext (congrArg (fun k : Fin (edges p).length => k.val) ij),uv⟩

/-- Use the final edge of the common return path. It closes both cyclic vertex lists. -/
theorem aligned_return {r k p q : Loop} (D : Site r k p q) :
    ∃ (a : Point) (l m : Loop),
      circuit D.x D.y D.shared D.back = D.x :: (l ++ [a]) ∧
      circuit D.x D.y D.other D.back = D.x :: (m ++ [a]) ∧
      arc D.x D.y D.shared ⊆ carrier (chain D.x l a) := by
  cases hb : D.back with
  | nil =>
    exact ⟨D.y, D.shared, D.other, by simp [circuit], by simp [circuit],
      (arc_chain ..).le⟩
  | cons a t =>
    refine ⟨a, D.shared ++ D.y :: t.reverse, D.other ++ D.y :: t.reverse,
      by simp [circuit], by simp [circuit], ?_⟩
    rw [chain_join,carrier_append,arc_chain]
    exact subset_union_left

theorem base_mem_sweep {p : Loop} (w : Point) {z : Point} (hz : z ∈ locus p) :
    z ∈ sweep w '' cylinder p :=
  ⟨(z,0),⟨hz,le_rfl,zero_le_one⟩,by simp [sweep]⟩

theorem far_mem_sweep {p : Loop} (w : Point) :
    locus (p.map (·+w)) ⊆ sweep w '' cylinder p := by
  rw [locus_translate]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨(z,1),⟨hz,zero_le_one,le_rfl⟩,by simp [sweep]⟩

theorem upper_clear {r k p q : Loop} (D : Site r k p q) {w : Point}
    (emb : InjOn (sweep w) (cylinder p)) (fit : D.Fits (sweep w))
    {h : ℚ} (hh : h ∈ Ioc 0 1) : Disjoint (locus (p.map (·+h • w))) (locus q) := by
  rw [locus_translate,disjoint_left]
  rintro z ⟨u,hu,rfl⟩ hz
  have lim := D.oldRim
  rw [locus_circuit] at lim
  have off (hb : u + h • w ∈ locus p) : False := by
    have M := emb (x₁ := (u,h)) (x₂ := (u+h • w,0)) ⟨hu,hh.1.le,hh.2⟩
      ⟨hb,le_rfl,zero_le_one⟩ (by simp [sweep])
    exact hh.1.ne' (congrArg Prod.snd M)
  rw [← D.newRim,locus_circuit] at hz
  rcases hz with other | back
  · have hf : u+h • w ∈ locus (k.map (·+D.v)) := by
      rw [← D.farRim,locus_circuit]
      exact Or.inr other
    exact off (lim ▸ Or.inl (fit.2 ⟨⟨(u,h),⟨hu,hh.1.le,hh.2⟩,rfl⟩,far_mem_sweep _ hf⟩))
  · exact off (lim ▸ Or.inr back)

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
