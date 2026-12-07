-- Adapted from: here:o103
import Submission.Lib.AnnularClaspData.Movies

namespace Submission.Lib.AnnularClaspData

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks

def EdgeMatch (p q : List Edge) : Prop :=
  (∀ e ∈ p, e ∈ q ∨ e.swap ∈ q) ∧ (∀ e ∈ q, e ∈ p ∨ e.swap ∈ p)

scoped instance (p q : List Edge) : Decidable (EdgeMatch p q) := by unfold EdgeMatch; infer_instance

private theorem carrier_cons (a b : Point) (r : List Edge) :
    carrier ((a,b)::r) = segment ℚ a b ∪ carrier r := by
  ext p
  simp [carrier, or_and_right, exists_or]

local instance (a b c : Point) : Decidable (subdivisionTest a b c) := by
  delta subdivisionTest
  infer_instance

private theorem split_segment {a b c : Point} (h : subdivisionTest a b c) :
    segment ℚ a c ∪ segment ℚ c b = segment ℚ a b := by
  obtain ⟨i,_,hs,hx⟩ := h
  let f := AffineMap.lineMap (k := ℚ) a b
  let s := (c i - a i)/(b i - a i)
  have hc : f s = c := by simpa [f,s,AffineMap.lineMap_apply_module] using hx
  have hd := congrArg (fun X => f '' X) (Icc_union_Icc_eq_Icc hs.1 hs.2)
  rw [←segment_eq_Icc hs.1, ←segment_eq_Icc hs.2, ←segment_eq_Icc (zero_le_one' ℚ),
    Set.image_union, image_segment, image_segment, image_segment] at hd
  change segment ℚ (f 0) (f s) ∪ segment ℚ (f s) (f 1) = segment ℚ (f 0) (f 1) at hd
  rw [hc] at hd
  simpa only [f, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using hd

def RimTest (rim h : Loop) (f : Edge) (x y : Point) : Prop :=
  let rest := (edges h).erase f
  (edges h).Perm (f :: rest) ∧ subdivisionTest f.1 f.2 y ∧ subdivisionTest f.1 y x ∧
    EdgeMatch (edges rim) ((f.1,x)::(x,y)::(y,f.2)::rest)

scoped instance (r h : Loop) (f : Edge) (x y : Point) : Decidable (RimTest r h f x y) := by
  unfold RimTest
  infer_instance

theorem locus_of_rim {r h : Loop} {f : Edge} {x y : Point} (ht : RimTest r h f x y) :
    locus r = locus h := by
  obtain ⟨hm,hy,hx,he⟩ := ht
  delta locus
  rw [carrier_of_edges he.1 he.2]
  have k : carrier (edges h) = carrier (f :: (edges h).erase f) :=
    carrier_of_edges (fun e h => Or.inl (hm.mem_iff.mp h)) (fun e h => Or.inl (hm.mem_iff.mpr h))
  rw [k]
  simp only [carrier_cons, ←Set.union_assoc, split_segment hx, split_segment hy]
  exact (carrier_cons f.1 f.2 _).symm

end Submission.Lib.AnnularClaspData
