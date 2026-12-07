-- Adapted from LOT o059/x0206, dc5b34e, Submission/Obl/Piccirillo__conwayCompanionPictures/Subdivisions.lean.
import Submission.Lib.IntegralPolygonMoves

namespace Submission.Obl.Piccirillo__shearedBandToGrid.Subdivisions

open Set Submission.Lib.KirbyBands

/-- An oriented subinterval of a particular source edge. -/
structure Piece where
  edge : ℕ
  lo : ℚ
  hi : ℚ
  deriving Inhabited

def atParam (e : Edge) (t : ℚ) : Point := (1-t) • e.1 + t • e.2

def intervals (lo : ℚ) : List ℚ → List (ℚ × ℚ)
  | [] => [(lo,1)]
  | c::cs => (lo,c)::intervals c cs

def Fits (p q : Loop) (part : ℕ → Piece) (i : Fin (edges q).length) : Prop :=
  let s := part i
  s.edge < (edges p).length ∧ 0 ≤ s.lo ∧ s.lo < s.hi ∧ s.hi ≤ 1 ∧
  (edges q)[i.val] = (atParam (edges p)[s.edge]! s.lo, atParam (edges p)[s.edge]! s.hi)

scoped instance instFits (p q : Loop) (part : ℕ → Piece) (i : Fin (edges q).length) : Decidable (Fits p q part i) := by
  delta Fits
  infer_instance

def Separated (a b : Piece) : Prop := a.edge ≠ b.edge ∨ a.hi ≤ b.lo ∨ b.hi ≤ a.lo

scoped instance instSeparated (a b : Piece) : Decidable (Separated a b) := by
  delta Separated
  infer_instance

def Covers (q : Loop) (part : ℕ → Piece) (k : ℕ) (ab : ℚ × ℚ) : Prop :=
  ∃ i : Fin (edges q).length, (part i).edge = k ∧ (part i).lo = ab.1 ∧ (part i).hi = ab.2

scoped instance instCovers (q : Loop) (part : ℕ → Piece) (k : ℕ) (ab : ℚ × ℚ) : Decidable (Covers q part k ab) := by
  delta Covers
  infer_instance

private theorem aff_aff (e : Edge) (a b u : ℚ) :
    atParam (atParam e a,atParam e b) u = atParam e ((1-u)*a+u*b) := by
  ext i
  simp [atParam,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

private theorem mixed_closed {a b u : ℚ} (hab : a ≤ b) (hu : u ∈ Icc (0 : ℚ) 1) :
    (1-u)*a+u*b ∈ Icc a b := by
  constructor
  · nlinarith only [mul_nonneg hu.1 (sub_nonneg.mpr hab)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hab)]

private theorem mixed_half {a b u : ℚ} (hab : a < b) (hu : u ∈ Ico (0 : ℚ) 1) :
    (1-u)*a+u*b ∈ Ico a b :=
  ⟨(mixed_closed hab.le ⟨hu.1,hu.2.le⟩).1, by nlinarith only [mul_pos (sub_pos.mpr hu.2) (sub_pos.mpr hab)]⟩

private theorem some_interval {x a : ℚ} (hx : a ≤ x) (hx' : x ≤ 1) (cs : List ℚ) :
    ∃ ab ∈ intervals a cs, x ∈ Icc ab.1 ab.2 := by
  induction cs generalizing a with
  | nil => exact ⟨(a,1),by simp [intervals],hx,hx'⟩
  | cons c cs ih =>
    by_cases h : x ≤ c
    · exact ⟨(a,c),by simp [intervals],hx,h⟩
    · obtain ⟨ab,hab,hx⟩ := ih (le_of_not_ge h)
      exact ⟨ab,List.mem_cons_of_mem _ hab,hx⟩

private theorem param_mem {e : Edge} {t : ℚ} (ht : t ∈ Icc 0 1) :
    atParam e t ∈ segment ℚ e.1 e.2 := by
  rw [segment_eq_image]
  exact ⟨t,ht,rfl⟩

private theorem simplex {p q : Loop} (hp : Simple p) (len : 3 ≤ q.length)
    {part : ℕ → Piece} (fit : ∀ i, Fits p q part i)
    (apart : ∀ i j : Fin (edges q).length, i < j → Separated (part i) (part j)) : Simple q := by
  refine ⟨len,?_⟩
  intro i j u v hu hv h
  obtain ⟨hi,hlo,hh,hhi,ei⟩ := fit i
  obtain ⟨hj,jlo,jh,jhi,ej⟩ := fit j
  let A := part i
  let B := part j
  let U := (1-u)*A.lo + u*A.hi
  let V := (1-v)*B.lo + v*B.hi
  have hi' : U ∈ Ico A.lo A.hi := mixed_half hh hu
  have hj' : V ∈ Ico B.lo B.hi := mixed_half jh hv
  have h₀ : U ∈ Ico (0 : ℚ) 1 := ⟨hlo.trans hi'.1, hi'.2.trans_le hhi⟩
  have h₁ : V ∈ Ico (0 : ℚ) 1 := ⟨jlo.trans hj'.1, hj'.2.trans_le jhi⟩
  change atParam (edges q)[i.val] u = atParam (edges q)[j.val] v at h
  rw [ei,ej,aff_aff,aff_aff] at h
  rw [getElem!_pos (edges p) _ hi,getElem!_pos (edges p) _ hj] at h
  obtain ⟨he,hx⟩ := hp.2 ⟨A.edge,hi⟩ ⟨B.edge,hj⟩ U V h₀ h₁ h
  have edge : A.edge = B.edge := congrArg Fin.val he
  have nonsep : ¬ Separated A B := by
    rintro (different | h | h)
    · exact different edge
    · exact (hi'.2.trans_le (h.trans hj'.1)).ne hx
    · exact (hj'.2.trans_le (h.trans hi'.1)).ne hx.symm
  have ij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (nonsep (apart i j h))
    · exact h
    · exact False.elim (nonsep ((apart j i h).imp Ne.symm Or.symm))
  refine ⟨ij,?_⟩
  subst j
  change (1-u)*(part i).lo + u*(part i).hi = (1-v)*(part i).lo + v*(part i).hi at hx
  apply (mul_left_inj' (sub_ne_zero.mpr hh.ne')).mp
  linarith only [hx]

/-- A complete partition of every original rational edge, traversed through
disjoint half-open subintervals, preserves the locus and simplicity. -/
theorem same_polygon {p q : Loop} (hp : Simple p) (len : 3 ≤ q.length)
    {part : ℕ → Piece} (fit : ∀ i, Fits p q part i)
    (apart : ∀ i j : Fin (edges q).length, i < j → Separated (part i) (part j))
    {cs : ℕ → List ℚ} (cover : ∀ k : Fin (edges p).length, ∀ ab ∈ intervals 0 (cs k), Covers q part k ab) :
    locus p = locus q ∧ Simple q := by
  refine ⟨?_,simplex hp len fit apart⟩
  apply Set.Subset.antisymm
  · rintro z ⟨e,em,hz⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp em
    rw [segment_eq_image] at hz
    obtain ⟨t,ht,rfl⟩ := hz
    obtain ⟨ab,hm,ht'⟩ := some_interval ht.1 ht.2 (cs k)
    obtain ⟨i,ep,lo,hi⟩ := cover ⟨k,hk⟩ ab hm
    obtain ⟨he,_,inc,_,eq⟩ := fit i
    let a := (part i).lo
    let b := (part i).hi
    have w : t ∈ Icc a b := by simpa only [a,b,lo,hi] using ht'
    let u := (t-a)/(b-a)
    have hba : 0 < b-a := sub_pos.mpr inc
    have mem : u ∈ Icc (0:ℚ) 1 := ⟨div_nonneg (sub_nonneg.mpr w.1) hba.le,(div_le_one hba).mpr (sub_le_sub_right w.2 _)⟩
    have heq : (1-u)*a+u*b = t := by
      dsimp [u];field_simp;ring
    refine ⟨(edges q)[i.val],List.getElem_mem _,?_⟩
    have point := param_mem (e := (edges q)[i.val]) mem
    rw [eq,aff_aff] at point
    change atParam (edges p)[(part i).edge]! ((1-u)*a+u*b) ∈ _ at point
    rw [heq,show (part i).edge = k from ep,getElem!_pos (edges p) _ hk] at point
    rw [eq,show (part i).edge = k from ep,getElem!_pos (edges p) _ hk]
    exact point
  · rintro z ⟨e,em,hz⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp em
    obtain ⟨he,hlo,inc,hhi,eq⟩ := fit ⟨i,hi⟩
    rw [segment_eq_image] at hz
    obtain ⟨u,hu,rfl⟩ := hz
    have hh := mixed_closed inc.le hu
    refine ⟨(edges p)[(part i).edge],List.getElem_mem _,?_⟩
    change atParam (edges q)[i] u ∈ _
    change (edges q)[i] = _ at eq
    rw [eq,aff_aff,getElem!_pos (edges p) _ he]
    exact param_mem ⟨hlo.trans hh.1,hh.2.trans hhi⟩

/-- The indices on a source edge, in the order of the intervals they cover. -/
def rowMatches (n : ℕ) (part : ℕ → Piece) (k : ℕ) : List ℕ → List (ℚ × ℚ) → Bool
  | [], [] => true
  | i::is, ab::xs =>
    decide (i < n ∧ (part i).edge = k ∧ (part i).lo = ab.1 ∧ (part i).hi = ab.2) &&
      rowMatches n part k is xs
  | _, _ => false

private theorem matches_cover {q : Loop} {part : ℕ → Piece} {k : ℕ}
    {indices : List ℕ} {pieces : List (ℚ × ℚ)}
    (ok : rowMatches (edges q).length part k indices pieces = true) :
    ∀ ab ∈ pieces, Covers q part k ab := by
  induction indices generalizing pieces with
  | nil =>
    cases pieces with
    | nil => simp
    | cons ab xs => contradiction
  | cons i is ih =>
    cases pieces with
    | nil => simp
    | cons ab xs =>
      obtain ⟨this,tail⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨bound,edge,lo,hi⟩ := of_decide_eq_true this
      simpa only [List.mem_cons,forall_eq_or_imp] using
        And.intro (show Covers q part k ab from ⟨⟨i,bound⟩,edge,lo,hi⟩) (ih tail)

/-- Grouping the pieces by original edge reduces the comparisons to intervals
on that edge. The index and its membership in the row are checked separately. -/
theorem same_polygon_rows {p q : Loop} (hp : Simple p) (len : 3 ≤ q.length)
    {part : ℕ → Piece} (fit : ∀ i, Fits p q part i)
    {row : ℕ → List ℕ} (atEdge : ∀ i : Fin (edges q).length, i.val ∈ row (part i).edge)
    (apart : ∀ k : Fin (edges p).length, ∀ i ∈ row k, ∀ j ∈ row k,
      i < j → Separated (part i) (part j))
    {cs : ℕ → List ℚ} (cover : ∀ k : Fin (edges p).length,
      rowMatches (edges q).length part k (row k) (intervals 0 (cs k)) = true) :
    locus p = locus q ∧ Simple q := by
  apply same_polygon hp len fit _ (cs := cs) (fun k => matches_cover (cover k))
  intro i j hij
  by_cases h : (part i).edge = (part j).edge
  · have hj : j.val ∈ row (part i).edge := h.symm ▸ atEdge j
    exact apart ⟨(part i).edge,(fit i).1⟩ i (atEdge i) j hj hij
  · exact Or.inl h

end Submission.Obl.Piccirillo__shearedBandToGrid.Subdivisions
