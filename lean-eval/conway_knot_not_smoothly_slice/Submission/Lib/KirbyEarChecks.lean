-- Adapted from: here:o059
import Submission.Lib.KirbyMovieChecks.ArcMovie

/-! Rational separating projections for half-open edges and empty triangle moves. -/

namespace Submission.Lib.KirbyEarChecks
open Submission.Lib.KirbyBands Set
open scoped Matrix

/-- The coordinate projection along a proposed separating normal. -/
def project (n p : Point) : ℚ := n 0 * p 0 + n 1 * p 1 + n 2 * p 2

theorem project_linear (n : Point) : IsLinearMap ℚ (project n) where
  map_add a b := by simp only [project, Pi.add_apply]; ring
  map_smul r a := by simp only [project, Pi.smul_apply, smul_eq_mul]; ring

/-- A nonzero cross product certifies an affinely independent triangle. -/
theorem independent_of_cross {o a b : Point} (h : (a - o) ⨯₃ (b - o) ≠ 0) :
    AffineIndependent ℚ ![o,a,b] := by
  apply affineIndependent_iff_not_collinear_set.mpr
  intro hc
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show o ∈ ({o,a,b} : Set Point) by simp)).mp hc
  obtain ⟨r, hr⟩ := hv a (by simp)
  obtain ⟨s, hs⟩ := hv b (by simp)
  apply h
  change a = r • v + o at hr
  change b = s • v + o at hs
  simp [hr, hs]

end Submission.Lib.KirbyEarChecks

namespace Submission.Lib.KirbyEarChecks.SegmentCheck

open Set Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks
open scoped Matrix

/-- An endpoint kept in each half-open edge must satisfy a strict inequality.
The remaining endpoint comparisons may be equalities. -/
def before (a b c d : ℚ) : Bool :=
  decide (a < c ∧ a ≤ d ∧ b ≤ c ∧ b ≤ d)

def apart (a b c d : ℚ) : Bool := before a b c d || before c d a b

private theorem before_strict {a b c d u v : ℚ} (h : before a b c d = true)
    (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) :
    (1-u)*a + u*b < (1-v)*c + v*d := by
  obtain ⟨hac,had,hbc,hbd⟩ := of_decide_eq_true h
  have ha : 0 < (1-v)*(c-a) + v*(d-a) :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr hac))
      (mul_nonneg hv.1 (sub_nonneg.mpr had))
  have hb : 0 ≤ (1-v)*(c-b) + v*(d-b) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2.le) (sub_nonneg.mpr hbc))
      (mul_nonneg hv.1 (sub_nonneg.mpr hbd))
  nlinarith only [add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu.2) ha) (mul_nonneg hu.1 hb)]

private theorem apart_ne {a b c d u v : ℚ} (h : apart a b c d = true)
    (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) :
    (1-u)*a + u*b ≠ (1-v)*c + v*d := by
  simp only [apart, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (before_strict h hu hv).ne
  · exact (before_strict h hv hu).ne'

private def along (l : Point) (e f : Edge) : Bool :=
  apart (project l e.1) (project l e.2) (project l f.1) (project l f.2)

def testPair (e f : Edge) : Bool :=
  (List.finRange 3).any (fun i => apart (e.1 i) (e.2 i) (f.1 i) (f.2 i)) ||
  let u := e.2 - e.1
  let v := f.2 - f.1
  let n := u ⨯₃ v
  [n, n ⨯₃ u, n ⨯₃ v, (u ⨯₃ (f.1-e.1)) ⨯₃ u, u, v].any (fun l => along l e f)

private theorem edge_param {e : Edge} {p : Point} (h : p ∈ (Cell.halfEdge e).points) :
    ∃ u ∈ Ico (0:ℚ) 1, (1-u) • e.1 + u • e.2 = p := by
  obtain ⟨w,hw,hs,he⟩ := h
  have h₀ : 0 < w 0 := hw 0
  have h₁ : 0 ≤ w 1 := hw 1
  rw [Fin.sum_univ_two] at hs he
  exact ⟨w 1, ⟨h₁, by linarith⟩, by simpa [Cell.halfEdge, show 1 - w 1 = w 0 by linarith] using he⟩

private theorem eval_project (n : Point) (s : ℚ) (a b : Point) :
    project n ((1-s) • a + s • b) = (1-s) * project n a + s * project n b := by
  simp only [project, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem pair_sound {e f : Edge} (h : testPair e f = true) :
    Disjoint (Cell.halfEdge e).points (Cell.halfEdge f).points := by
  apply Set.disjoint_left.mpr
  intro p he hf
  obtain ⟨u,hu,hu'⟩ := edge_param he
  obtain ⟨v,hv,hv'⟩ := edge_param hf
  simp only [testPair, Bool.or_eq_true] at h
  rcases h with hc | hn
  · obtain ⟨i, _, hi⟩ := List.any_eq_true.mp hc
    exact apart_ne hi hu hv (congrFun (hu'.trans hv'.symm) i)
  · obtain ⟨n, _, h⟩ := List.any_eq_true.mp hn
    apply apart_ne h hu hv
    simpa only [eval_project] using congrArg (project n) (hu'.trans hv'.symm)

def pairs : List Edge → Bool
  | [] => true
  | e :: es => es.all (testPair e) && pairs es

private theorem pairs_sound {es : List Edge} (h : pairs es = true) :
    es.Pairwise (fun e f => Disjoint (Cell.halfEdge e).points (Cell.halfEdge f).points) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (fun f hf => pair_sound (List.all_eq_true.mp h1 f hf)) (ih h2)

def simple (p : Loop) : Bool :=
  decide (3 ≤ p.length) && (edges p).all (fun e => decide (e.1 ≠ e.2)) && pairs (edges p)

theorem simple_sound {p : Loop} (h : simple p = true) : Simple p := by
  simp only [simple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact simple_from_pairs h.1.1 h.1.2 (pairs_sound h.2)

private theorem pairs_of_simple {p : Loop} (hs : Simple p) :
    (edges p).Pairwise (fun e f => Disjoint (Cell.halfEdge e).points (Cell.halfEdge f).points) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨s,hs₁,eq₁⟩ := edge_param hz
  obtain ⟨t,ht₁,eq₂⟩ := edge_param hz'
  have eq := hs.2 ⟨i,hi⟩ ⟨j,hj⟩ s t hs₁ ht₁ (eq₁.trans eq₂.symm)
  exact hij.ne (congrArg Fin.val eq.1)

def replacement (q : Loop) (newEdges rest : List Edge) : Bool :=
  decide (3 ≤ q.length) && (edges q).all (fun e => decide (e.1 ≠ e.2)) &&
  pairs newEdges && newEdges.all (fun e => rest.all (testPair e))

theorem simple_of_replacement {p q : Loop} {oldEdges newEdges rest : List Edge}
    (hs : Simple p) (hp : (edges p).Perm (oldEdges ++ rest))
    (hq : (edges q).Perm (newEdges ++ rest)) (h : replacement q newEdges rest = true) :
    Simple q := by
  simp only [replacement,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hl,hn⟩,hnn⟩,hr⟩ := h
  apply simple_from_pairs hl hn
  apply hq.symm.pairwise _ (fun h => Disjoint.symm h)
  have hrest := (List.pairwise_append.mp (hp.pairwise (pairs_of_simple hs)
    (fun h => Disjoint.symm h))).2.1
  exact List.pairwise_append.mpr ⟨pairs_sound hnn,hrest,fun e he f hf => pair_sound (hr e he f hf)⟩

end Submission.Lib.KirbyEarChecks.SegmentCheck

namespace Submission.Lib.KirbyEarChecks.EarChecks
open Set Submission.Lib.KirbyBands Submission.Lib.KirbyMovieChecks
open scoped Matrix

private def allowed (a b s : Point) : Bool := decide (s = a ∨ s = b)

private def beyond (k p q : ℚ) (cp cq : Bool) : Bool :=
  decide (k ≤ p ∧ k ≤ q ∧ (k < p ∨ cp = true) ∧ (k < q ∨ cq = true) ∧
    (k < p ∨ k < q))

private def faceAlong (a b c : Point) (e : Edge) (n : Point) : Bool :=
  beyond (max (project n a) (max (project n b) (project n c)))
    (project n e.1) (project n e.2) (allowed a b e.1) (allowed a b e.2)

private theorem outside {a b c : Point} {e : Edge} {n z : Point}
    (h : faceAlong a b c e n = true)
    (hz : z ∈ segment ℚ e.1 e.2) (ha : z ≠ a) (hb : z ≠ b) :
    z ∉ convexHull ℚ ({a,b,c} : Set Point) := by
  let k := max (project n a) (max (project n b) (project n c))
  have he : k ≤ project n e.1 ∧ k ≤ project n e.2 ∧
      (k < project n e.1 ∨ allowed a b e.1 = true) ∧
      (k < project n e.2 ∨ allowed a b e.2 = true) ∧
      (k < project n e.1 ∨ k < project n e.2) := of_decide_eq_true h
  have hk : convexHull ℚ ({a,b,c} : Set Point) ⊆ {w | project n w ≤ k} := by
    apply convexHull_min _ (convex_halfSpace_le (project_linear n) k)
    intro w hw
    simp only [mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> simp [k]
  rw [segment_eq_image] at hz
  obtain ⟨u, hu, hzu⟩ := hz
  intro hd
  have hl := hk hd
  change project n z ≤ k at hl
  rcases hu.1.eq_or_lt with h0 | h0
  · have hz' : e.1 = z := by simpa [← h0] using hzu
    rcases he.2.2.1 with h | h
    · exact (not_lt.mpr hl) (hz' ▸ h)
    · cases (of_decide_eq_true h : e.1 = a ∨ e.1 = b) with
      | inl h => exact ha (hz'.symm.trans h)
      | inr h => exact hb (hz'.symm.trans h)
  rcases hu.2.lt_or_eq with h1 | h1
  · have ef : project n z = (1-u)*project n e.1 + u*project n e.2 := by
      rw [← hzu, (project_linear n).map_add, (project_linear n).map_smul,
        (project_linear n).map_smul]
      rfl
    rcases he.2.2.2.2 with l | l
    · nlinarith only [ef,hl,mul_pos (sub_pos.mpr h1) (sub_pos.mpr l),
        mul_nonneg hu.1 (sub_nonneg.mpr he.2.1)]
    · nlinarith only [ef,hl,mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr he.1),
        mul_pos h0 (sub_pos.mpr l)]
  · have hz' : e.2 = z := by simpa [h1] using hzu
    rcases he.2.2.2.1 with h | h
    · exact (not_lt.mpr hl) (hz' ▸ h)
    · cases (of_decide_eq_true h : e.2 = a ∨ e.2 = b) with
      | inl h => exact ha (hz'.symm.trans h)
      | inr h => exact hb (hz'.symm.trans h)

/-- Separation from the open part of a complementary edge permits the two
prescribed common vertices at the ends of the short arc. -/
def edgeMisses (a b c : Point) (e : Edge) : Bool :=
  let u := b-a
  let v := c-a
  let w := c-b
  let f := e.2-e.1
  let n := u ⨯₃ v
  let axes : List Point := [![1,0,0],![0,1,0],![0,0,1],n,u ⨯₃ f,v ⨯₃ f,w ⨯₃ f,
    n ⨯₃ u,n ⨯₃ v,n ⨯₃ w,n ⨯₃ f,u,v,w,f]
  axes.any (fun l => faceAlong a b c e l || faceAlong a b c e (-l))

private theorem edgeMisses_sound {a b c : Point} {e : Edge} (h : edgeMisses a b c e = true)
    {z : Point} (hz : z ∈ segment ℚ e.1 e.2) (hd : z ∈ convexHull ℚ ({a,b,c} : Set Point)) :
    z = a ∨ z = b := by
  by_contra! hf
  obtain ⟨l,_,hl⟩ := List.any_eq_true.mp h
  simp only [Bool.or_eq_true] at hl
  exact hl.elim (fun y => outside y hz hf.1 hf.2 hd) (fun y => outside y hz hf.1 hf.2 hd)

private def subdiv (a b c : Point) : Bool :=
  (List.finRange 3).any fun i =>
    let t := (c i-a i)/(b i-a i)
    decide (b i ≠ a i ∧ t ∈ Icc (0:ℚ) 1 ∧ (1-t) • a + t • b = c)

def ear (a b c : Point) (rest : List Edge) : Bool :=
  subdiv a b c || (decide ((b-a) ⨯₃ (c-a) ≠ 0) && rest.all (edgeMisses a b c))

private theorem head_carrier (e : Edge) (rest : List Edge) :
    carrier (e::rest) = segment ℚ e.1 e.2 ∪ carrier rest := by
  ext z
  simp [carrier, or_and_right, exists_or]

private theorem same_carrier {es fs : List Edge} (h : es.Perm fs) : carrier es = carrier fs := by
  ext z
  simp [carrier, h.mem_iff]

theorem ear_sound {p q : Loop} {a b c : Point} {rest : List Edge}
    (hp : (edges p).Perm ((a,b)::rest)) (hq : (edges q).Perm ((a,c)::(c,b)::rest))
    (ht : ear a b c rest = true) : IsotopyStep p q ∅ := by
  simp only [ear,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
  rcases ht with h | ⟨hind,hrest⟩
  · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
    have hs : subdivisionTest a b c := ⟨i,of_decide_eq_true hi⟩
    have he := arc_isotopy (avoid := []) hp hq (Or.inl hs)
    simpa [carrier] using he
  · refine Or.inr (Or.inl ⟨a,b,c,rest,independent_of_cross hind,disjoint_empty _,?_,?_,?_⟩)
    · rintro z ⟨⟨e,he,hz⟩,hd⟩
      exact edgeMisses_sound (hrest e he) hz hd
    · exact (same_carrier hp).trans ((head_carrier _ _).trans (union_comm ..))
    · delta locus
      rw [same_carrier hq,head_carrier,head_carrier]
      ac_rfl

private def splice (expanding : Bool) (p q : Loop) (a b c : Point) : Bool :=
  let rest := (edges p).erase (a,b)
  decide ((edges p).Perm ((a,b)::rest) ∧ (edges q).Perm ((a,c)::(c,b)::rest)) &&
    ear a b c rest &&
    if expanding then SegmentCheck.replacement q [(a,c),(c,b)] rest
    else SegmentCheck.replacement p [(a,b)] rest

private def previous (p : Loop) (i : ℕ) := p.getD ((i + p.length - 1) % p.length) 0

def test : ArcEdit → Loop → Bool
  | .erase i, p => splice false (p.eraseIdx i) p (previous p i)
      (p.getD ((i+1) % p.length) 0) (p.getD i 0)
  | .insert i c, p => splice true p (p.insertIdx i c) (previous p i) (p.getD (i % p.length) 0) c

private theorem step_rev {p q : Loop} (h : IsotopyStep p q ∅) : IsotopyStep q p ∅ :=
  h.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm)

theorem test_sound {e : ArcEdit} {p : Loop} (h : test e p = true) (hs : Simple p) :
    IsotopyStep p (e.apply p) ∅ ∧ Simple (e.apply p) := by
  cases e with
  | erase i =>
    simp only [test, splice, Bool.and_eq_true, Bool.false_eq_true, ite_false,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hq⟩,he⟩,hn⟩ := h
    exact ⟨step_rev (ear_sound hp hq he),
      SegmentCheck.simple_of_replacement (oldEdges := [_,_]) (newEdges := [_]) hs hq hp hn⟩
  | insert i c =>
    simp only [test, splice, Bool.and_eq_true, ite_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp,hq⟩,he⟩,hn⟩ := h
    exact ⟨ear_sound hp hq he,
      SegmentCheck.simple_of_replacement (oldEdges := [_]) (newEdges := [_,_]) hs hp hq hn⟩

def check (p : Loop) : List ArcEdit → Bool
  | [] => true
  | e :: es => test e p && check (e.apply p) es

theorem valid {p : Loop} {m : List ArcEdit} (hs : Simple p) (h : check p m = true) :
    Relation.ReflTransGen (fun q r => IsotopyStep q r ∅ ∧ Simple r) p (endpoint p m) := by
  induction m generalizing p with
  | nil => exact .refl
  | cons e es ih =>
    obtain ⟨he,hrest⟩ := Bool.and_eq_true_iff.mp h
    have s := test_sound he hs
    exact .head s (ih s.2 hrest)

theorem check_append (p : Loop) (a b : List ArcEdit) :
    check p (a ++ b) = (check p a && check (endpoint p a) b) := by
  induction a generalizing p with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,check,endpoint,List.foldl_cons,Bool.and_assoc,ih]

theorem extend {p : Loop} {m : List ArcEdit} {i j : Nat}
    (first : check p (m.take i) = true)
    (next : check (endpoint p (m.take i)) ((m.drop i).take j) = true) :
    check p (m.take (i+j)) = true := by
  rw [List.take_add,check_append,first,next]
  rfl

end Submission.Lib.KirbyEarChecks.EarChecks
