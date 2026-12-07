import Submission.Obl.Piccirillo__adjustAcrossPolygonCollar.Pieces
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit

namespace Submission.Obl.Piccirillo__adjustAcrossPolygonCollar

open Set AffineMap Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (half simple_edges)

variable {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- A strict cut on a segment gives two closed subsegments with just the cut point in common. -/
theorem segment_cut {a b m : E} (hab : a ≠ b) (hm : m ∈ openSegment ℚ a b) :
    a ≠ m ∧ m ≠ b ∧ segment ℚ a m ∪ segment ℚ m b = segment ℚ a b ∧
    ∀ x ∈ segment ℚ a m, x ∈ segment ℚ m b → x = m := by
  rw [openSegment_eq_image_lineMap] at hm
  obtain ⟨t,ht,rfl⟩ := hm
  let L := lineMap (k := ℚ) a b
  have hi : Function.Injective L := lineMap_injective ℚ hab
  have l : L '' Icc 0 t = segment ℚ a (L t) := by rw [← segment_eq_Icc ht.1.le]; simp [L]
  have r : L '' Icc t 1 = segment ℚ (L t) b := by rw [← segment_eq_Icc ht.2.le]; simp [L]
  change a ≠ L t ∧ L t ≠ b ∧ _
  refine ⟨fun h => ht.1.ne (hi (show L 0 = L t by simpa [L] using h)),
    fun h => ht.2.ne (hi (show L t = L 1 by simpa [L] using h)),?_,?_⟩
  · rw [← l,← r,← image_union,Icc_union_Icc_eq_Icc ht.1.le ht.2.le,segment_eq_image_lineMap]
  · rw [← l,← r]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    exact congrArg L (le_antisymm hu.2 ((hi eq) ▸ hv.1))

private theorem carrier_append' (es fs : List Edge) : carrier (es++fs) = carrier es ∪ carrier fs := by
  ext x
  simp [carrier,or_and_right,exists_or]

private theorem half_sub (e : Edge) : half e ⊆ segment ℚ e.1 e.2 := by
  rw [segment_eq_image_lineMap]
  exact image_mono Ico_subset_Icc_self

/-- A directed list of edges with the last endpoint excluded from its half-open edges. -/
structure WalkData (a b : Point) (S : Set Point) (es : List Edge) : Prop where
  chain : a :: es.map Prod.snd = es.map Prod.fst ++ [b]
  trace : carrier es = S
  start_mem : a ∈ S
  end_mem : b ∈ S
  distinct : a ≠ b
  regular : ∀ e ∈ es, e.1 ≠ e.2
  pairs : es.Pairwise (fun e f => Disjoint (half e) (half f))
  terminal : ∀ e ∈ es, b ∉ half e

theorem WalkData.edge {a b : Point} (hab : a ≠ b) :
    WalkData a b (segment ℚ a b) [(a,b)] := by
  refine ⟨rfl,?_,left_mem_segment ..,right_mem_segment ..,hab,by simpa,by simp,?_⟩
  · ext x; simp [carrier]
  · rintro e he; obtain rfl := List.mem_singleton.mp he
    rintro ⟨u,hu,eq⟩
    exact hu.2.ne (lineMap_injective ℚ hab (eq.trans (lineMap_apply_one a b).symm))

theorem WalkData.half_mem {a b S es} (h : WalkData a b S es) {e : Edge} (he : e ∈ es)
    {x : Point} (hx : x ∈ half e) : x ∈ S := h.trace ▸ (show x ∈ carrier es from ⟨e,he,half_sub e hx⟩)

theorem WalkData.join {a b c S T es fs}
    (h : WalkData a b S es) (k : WalkData b c T fs)
    (meet : ∀ x ∈ S, x ∈ T → x = b) : WalkData a c (S ∪ T) (es++fs) := by
  refine ⟨?_,by rw [carrier_append',h.trace,k.trace],Or.inl h.start_mem,Or.inr k.end_mem,
    fun eq => h.distinct (meet a h.start_mem (eq ▸ k.end_mem)),?_,?_,?_⟩
  · simpa only [List.map_append,List.cons_append,List.append_assoc] using
      (calc
        (a :: es.map Prod.snd) ++ fs.map Prod.snd = (es.map Prod.fst ++ [b]) ++ fs.map Prod.snd :=
          congrArg (· ++ fs.map Prod.snd) h.chain
        _ = es.map Prod.fst ++ (fs.map Prod.fst ++ [c]) := by
          simpa only [List.append_assoc,List.singleton_append] using congrArg (es.map Prod.fst ++ ·) k.chain)
  · intro e he
    exact (List.mem_append.mp he).elim (h.regular e) (k.regular e)
  · apply List.pairwise_append.mpr
    refine ⟨h.pairs,k.pairs,?_⟩
    intro e he f hf
    exact Set.disjoint_left.mpr fun x hx hy =>
      h.terminal e he (meet x (h.half_mem he hx) (k.half_mem hf hy) ▸ hx)
  · intro e he
    rcases List.mem_append.mp he with l|r
    · exact fun hc => k.distinct.symm (meet c (h.half_mem l hc) k.end_mem)
    · exact k.terminal e r

def Directed (a b : Point) (S : Set Point) :=
  ∃ es : List Edge, 2 ≤ es.length ∧ WalkData a b S es

def Arc (a b : Point) (S : Set Point) := Directed a b S ∧ Directed b a S

theorem Directed.edge {a b : Point} (h : a ≠ b) : Directed a b (segment ℚ a b) := by
  let m := lineMap a b (1/2 : ℚ)
  have hm : m ∈ openSegment ℚ a b := lineMap_mem_openSegment _ _ _ (by norm_num)
  obtain ⟨ha,hb,eq,meet⟩ := segment_cut h hm
  rw [← eq]
  exact ⟨_,by simp,(WalkData.edge ha).join (WalkData.edge hb) meet⟩

theorem Arc.edge {a b : Point} (h : a ≠ b) : Arc a b (segment ℚ a b) :=
  ⟨Directed.edge h,segment_symm ℚ b a ▸ Directed.edge h.symm⟩

theorem Arc.symm {a b S} (h : Arc a b S) : Arc b a S := ⟨h.2,h.1⟩

theorem Directed.join {a b c S T} (h : Directed a b S) (k : Directed b c T)
    (meet : ∀ x ∈ S, x ∈ T → x = b) : Directed a c (S ∪ T) := by
  obtain ⟨es,hn,he⟩ := h
  obtain ⟨fs,_,hf⟩ := k
  exact ⟨_,by simp only [List.length_append]; omega,he.join hf meet⟩

theorem Arc.join {a b c S T} (h : Arc a b S) (k : Arc b c T)
    (meet : ∀ x ∈ S, x ∈ T → x = b) : Arc a c (S ∪ T) :=
  ⟨h.1.join k.1 meet,union_comm T S ▸ k.2.join h.2 (fun x ht hs => meet x hs ht)⟩

private theorem closed_edges {a : Point} {es : List Edge}
    (h : a :: es.map Prod.snd = es.map Prod.fst ++ [a]) :
    edges (es.map Prod.fst) = es := by
  cases es with
  | nil => rfl
  | cons e es =>
    obtain ⟨b,c⟩ := e
    simp only [List.map_cons,List.cons_append,List.cons.injEq] at h
    change ((b::es.map Prod.fst).zip ((b::es.map Prod.fst).rotate 1)) = _
    rw [List.rotate_cons_succ,List.rotate_zero,← h.1,← h.2]
    simp only [List.zip_cons_cons,List.cons.injEq, true_and]
    exact (List.zip_of_prod (xs := es) rfl rfl).symm

theorem Arc.close {a b S T} (h : Arc a b S) (k : Arc b a T)
    (meet : ∀ x ∈ S, x ∈ T → x = a ∨ x = b) :
    ∃ p : Loop, Simple p ∧ locus p = S ∪ T := by
  obtain ⟨es,hn,he⟩ := h.1
  obtain ⟨fs,hm,hf⟩ := k.1
  let p := (es++fs).map Prod.fst
  have chain : a :: (es++fs).map Prod.snd = (es++fs).map Prod.fst ++ [a] := by
    simp only [List.map_append,← List.cons_append,he.chain,List.append_assoc,List.singleton_append,hf.chain]
  have ee : edges p = es++fs := closed_edges chain
  refine ⟨p,simple_edges.mpr ⟨?_,?_,?_⟩,by rw [locus,ee,carrier_append',he.trace,hf.trace]⟩
  · simp only [p,List.length_map,List.length_append]; omega
  · rw [ee]; exact fun e h => (List.mem_append.mp h).elim (he.regular e) (hf.regular e)
  · rw [ee,List.pairwise_append]
    refine ⟨he.pairs,hf.pairs,?_⟩
    intro e h₁ f h₂
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases meet x (he.half_mem h₁ hx) (hf.half_mem h₂ hy) with rfl|rfl
    · exact hf.terminal f h₂ hy
    · exact he.terminal e h₁ hx

end Submission.Obl.Piccirillo__adjustAcrossPolygonCollar
