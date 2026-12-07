import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TraceSegments

open Set Function AffineMap LeanEval.KnotTheory
open Submission.Lib.PolygonSubdivision

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

private theorem cut_zero {a b : R3} (L : HalfSpaceCut) (ha : L a < 0) (hb : 0 < L b) :
    ∃ z ∈ openSegment ℝ a b, L z = 0 := by
  let f := L.comp (lineMap a b)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Ioo zero_le_one f.continuous_of_finiteDimensional.continuousOn
    (show 0 ∈ Ioo (f 0) (f 1) by simpa [f] using And.intro ha hb)
  exact ⟨lineMap a b t,lineMap_mem_openSegment ℝ a b ht,eq⟩

private theorem triangle_on_one_cut (P : Set R3 → Prop)
    (split : ∀ a b c p : R3, p ∈ openSegment ℝ a b →
      P {a,p,c} → P {p,b,c} → P {a,b,c}) {U : Set R3} (cu : Convex ℝ U)
    (L : HalfSpaceCut) (leaf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, OnOneSide L {a,b,c} → P {a,b,c})
    (a b c : R3) (au : a ∈ U) (bu : b ∈ U) (cu' : c ∈ U) : P {a,b,c} := by
  have pos {x y z} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (px : 0 ≤ L x) (py : 0 ≤ L y) (pz : 0 ≤ L z) : P {x,y,z} :=
    leaf _ hx _ hy _ hz (Or.inl (by rintro _ (rfl|rfl|rfl) <;> assumption))
  have neg {x y z} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (px : L x ≤ 0) (py : L y ≤ 0) (pz : L z ≤ 0) : P {x,y,z} :=
    leaf _ hx _ hy _ hz (Or.inr (by rintro _ (rfl|rfl|rfl) <;> assumption))
  have middle {x y z} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (px : L x < 0) (py : 0 < L y) (pz : L z = 0) : P {x,y,z} := by
    obtain ⟨p,hp,h0⟩ := cut_zero L px py
    have hu := cu.segment_subset hx hy (openSegment_subset_segment ℝ x y hp)
    exact split _ _ _ _ hp (neg hx hu hz px.le h0.le pz.le) (pos hu hy hz h0.ge py.le pz.ge)
  have mixed {x y z} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
      (px : L x < 0) (py : 0 < L y) : P {x,y,z} := by
    obtain ⟨p,hp,h0⟩ := cut_zero L px py
    have pu := cu.segment_subset hx hy (openSegment_subset_segment ℝ x y hp)
    apply split _ _ _ _ hp
    · rcases lt_or_ge 0 (L z) with hpz|hnz
      · simpa only [insert_comm, pair_comm] using middle hx hz pu px hpz h0
      · exact neg hx pu hz px.le h0.le hnz
    · rcases lt_or_ge (L z) 0 with hnz|hpz
      · simpa only [insert_comm, pair_comm] using middle hz hy pu hnz py h0
      · exact pos pu hy hz h0.ge py.le hpz
  by_cases low : ∀ x ∈ ({a,b,c} : Set R3), L x ≤ 0
  · exact leaf _ au _ bu _ cu' (Or.inr low)
  by_cases high : ∀ x ∈ ({a,b,c} : Set R3), 0 ≤ L x
  · exact leaf _ au _ bu _ cu' (Or.inl high)
  push Not at high low
  obtain ⟨x,(rfl|rfl|rfl),hx⟩ := high
  all_goals obtain ⟨y,(rfl|rfl|rfl),hy⟩ := low
  all_goals first
    | exact (lt_asymm hx hy).elim
    | have hm := mixed au bu cu' hx hy
    | have hm := mixed au cu' bu hx hy
    | have hm := mixed bu au cu' hx hy
    | have hm := mixed bu cu' au hx hy
    | have hm := mixed cu' au bu hx hy
    | have hm := mixed cu' bu au hx hy
  all_goals
    convert hm using 1 <;> ext w <;> simp only [mem_insert_iff,mem_singleton_iff] <;> tauto


/-- A triangle property stable under cutting one side may be checked after
subdivision by any finite family of affine planes, staying in a convex region. -/
theorem triangle_cut_induction (P : Set R3 → Prop)
    (split : ∀ a b c p : R3, p ∈ openSegment ℝ a b →
      P {a,p,c} → P {p,b,c} → P {a,b,c}) (cuts : Finset HalfSpaceCut)
    {U : Set R3} (cu : Convex ℝ U)
    (leaf : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, (∀ L ∈ cuts, OnOneSide L {a,b,c}) → P {a,b,c})
    (a b c : R3) (au : a ∈ U) (bu : b ∈ U) (cu' : c ∈ U) : P {a,b,c} := by
  classical
  induction cuts using Finset.induction_on generalizing U a b c with
  | empty => exact leaf _ au _ bu _ cu' (by simp)
  | insert L cuts _ ih =>
    apply triangle_on_one_cut P split cu L _ a b c au bu cu'
    intro x hx y hy z hz side
    have restricted {V : Set R3} (cv : Convex ℝ V) (good : ∀ S ⊆ V, OnOneSide L S)
        (xv : x ∈ V) (yv : y ∈ V) (zv : z ∈ V) : P {x,y,z} := by
      apply ih (U := U ∩ V) (cu.inter cv) _ x y z ⟨hx,xv⟩ ⟨hy,yv⟩ ⟨hz,zv⟩
      intro i hi j hj k hk rest
      apply leaf i hi.1 j hj.1 k hk.1
      intro A memA
      rcases Finset.mem_insert.mp memA with rfl|hA
      · exact good _ (by rintro _ (rfl|rfl|rfl) <;> first | exact hi.2 | exact hj.2 | exact hk.2)
      · exact rest A hA
    rcases side with pos|neg
    · exact restricted ((convex_Ici (0:ℝ)).affine_preimage L) (fun _ h => Or.inl h)
        (pos _ (by simp)) (pos _ (by simp)) (pos _ (by simp))
    · exact restricted ((convex_Iic (0:ℝ)).affine_preimage L) (fun _ h => Or.inr h)
        (neg _ (by simp)) (neg _ (by simp)) (neg _ (by simp))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
