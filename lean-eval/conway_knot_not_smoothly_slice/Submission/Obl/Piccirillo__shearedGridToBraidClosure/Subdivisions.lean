-- Adapted from o134, session x0290, e963bbf, Subdivisions.lean.
import Submission.Obl.Piccirillo__shearedGridToBraidClosure.LinearMovie

/-! Compare rational vertex lists that have different subdivisions of the same straight runs. -/
namespace Submission.Obl.Piccirillo__shearedGridToBraidClosure.Subdivisions

open Set AffineMap Submission.Lib.KirbyBands

private def between (a b c : Point) :=
  (List.finRange 3).any fun i =>
    let t := (b i - a i) / (c i - a i)
    decide (a i ≠ c i ∧ t ∈ Icc (0 : ℚ) 1 ∧ (1-t) • a + t • c = b)

theorem split_at_affine {a b c : Point} (t : ℚ) (hI : t ∈ Icc (0 : ℚ) 1)
    (hr : (1-t) • a + t • c = b) :
    segment ℚ a b ∪ segment ℚ b c = segment ℚ a c := by
  let f := lineMap (k := ℚ) a c
  have hf : f t = b := by simpa [f,lineMap_apply_module] using hr
  have hseg : segment ℚ 0 t ∪ segment ℚ t 1 = segment ℚ 0 1 := by
    rw [segment_eq_Icc hI.1,segment_eq_Icc hI.2,segment_eq_Icc (zero_le_one' ℚ),
      Icc_union_Icc_eq_Icc hI.1 hI.2]
  simpa only [image_union,image_segment,hf,f,lineMap_apply_zero,lineMap_apply_one] using
    congrArg (fun S : Set ℚ => f '' S) hseg

private theorem split_segment {a b c : Point} (h : between a b c) :
    segment ℚ a b ∪ segment ℚ b c = segment ℚ a c := by
  obtain ⟨i, _, ht⟩ := List.any_eq_true.mp h
  obtain ⟨_, hI, hr⟩ := of_decide_eq_true ht
  exact split_at_affine _ hI hr

/-- Discard vertices that lie between their predecessor and their successor. -/
def trim (a : Point) : List Point → List Point
  | b :: c :: l =>
    if between a b c then trim a (c :: l) else b :: trim b (c :: l)
  | l => l

private def path (a : Point) : List Point → Set Point
  | [] => ∅
  | b :: bs => segment ℚ a b ∪ path b bs

private theorem path_trim (a : Point) (l : List Point) : path a (trim a l) = path a l := by
  fun_induction trim a l with
  | case1 a b c l hb ih =>
    rw [ih]
    simp only [path, ←union_assoc,split_segment hb]
  | case2 a b c l _ ih => simp only [path,ih]
  | case3 a l _ => rfl

private theorem path_edges (a : Point) (l : List Point) :
    path a l = carrier ((a::l).zip l) := by
  induction l generalizing a with
  | nil => simp [path,carrier]
  | cons b l ih =>
    rw [path,ih]
    ext p
    simp [carrier,or_and_right,exists_or]

def cutLoop : Loop → List Point
  | [] => []
  | a::l => a :: trim a (l ++ [a])

private theorem locus_eq_path (a : Point) (l : List Point) :
    locus (a::l) = path a (l ++ [a]) := by
  rw [path_edges]
  simp only [locus,edges,List.rotate_cons_succ,List.rotate_zero]
  congr 1
  rw [show a :: (l ++ [a]) = (a::l) ++ [a] from rfl]
  symm
  simpa only [List.append_nil,List.zip_nil_right] using
    (List.zip_append (l₁ := a::l) (l₂ := l ++ [a]) (r₁ := [a]) (r₂ := []) (by simp))

/-- Traverse a subdivided path while remembering its previous retained point. -/
def thin {α : Type*} (test : α → α → α → Bool) (a b : α) : List α → List α
  | [] => [b]
  | c :: cs => if test a b c then thin test a c cs else b :: thin test b c cs

def compact {α : Type*} (test : α → α → α → Bool) : List α → List α
  | [] => []
  | [a] => [a, a]
  | a :: b :: cs => a :: thin test a b (cs ++ [a])

def vertexPath : List Point → Set Point
  | [] => ∅
  | a :: l => path a l

theorem locus_compact {α : Type*} (f : α → Point) (test : α → α → α → Bool)
    (split : ∀ a b c, test a b c = true →
      segment ℚ (f a) (f b) ∪ segment ℚ (f b) (f c) = segment ℚ (f a) (f c))
    (vs : List α) : locus (vs.map f) = vertexPath ((compact test vs).map f) := by
  have h (cs : List α) (a b : α) :
      path (f a) ((thin test a b cs).map f) = path (f a) ((b :: cs).map f) := by
    induction cs generalizing a b with
    | nil => rfl
    | cons c cs ih =>
      by_cases hb : test a b c = true
      · rw [thin, ite_eq_left hb, ih]
        simp only [List.map_cons, path, ← union_assoc, split a b c hb]
      · rw [thin, ite_eq_right hb]
        simp only [List.map_cons, path, ih]
  cases vs with
  | nil => simp [locus, edges, carrier, compact, vertexPath]
  | cons a vs =>
    cases vs with
    | nil => simp [compact, vertexPath, locus_eq_path]
    | cons b cs =>
      simp only [List.map_cons, locus_eq_path, compact, vertexPath, h, List.map_append,
        List.map_nil, List.cons_append]

theorem same_locus {p q : Loop} (h : cutLoop p = cutLoop q) : locus p = locus q := by
  cases p with
  | nil => cases q <;> first | rfl | contradiction
  | cons a l =>
    cases q with
    | nil => contradiction
    | cons b u =>
      obtain ⟨rfl,ht⟩ := List.cons.inj h
      rw [locus_eq_path,locus_eq_path,← path_trim a (l ++ [a]),ht,path_trim]

theorem locus_rotate (p : Loop) (k : ℕ) : locus (p.rotate k) = locus p := by
  have rot := List.zipWith_rotate_distrib Prod.mk p (p.rotate 1) k (by simp)
  simp only [List.rotate_rotate,Nat.add_comm 1 k] at rot
  have h : (edges (p.rotate k)).Perm (edges p) := by
    simpa [edges,List.zip_eq_zipWith,List.rotate_rotate,←rot] using (edges p).rotate_perm k
  exact Submission.Obl.Piccirillo__reducesOfPolygonalPictures.carrier_perm h

end Submission.Obl.Piccirillo__shearedGridToBraidClosure.Subdivisions
