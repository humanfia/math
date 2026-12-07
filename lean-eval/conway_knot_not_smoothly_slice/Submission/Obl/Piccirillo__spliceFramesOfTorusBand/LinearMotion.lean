-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at b424ae5,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/LinearMotion.lean (mesh motion from o148/x0353 at 5a09484).
-- Adapted from o132/x0289, commit d469aa0, LinearMotion.lean.
-- Adapted from LOT tree conway_knot_not_smoothly_slice, o059/x0128,
-- Submission/Obl/Piccirillo__conwayCompanionPictures/LinearMotion.lean.
import Submission.Lib.KirbyEarChecks
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures
import Submission.Lib.KirbyRealization.RationalEdges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.LinearMotion

open Submission.Lib.KirbyEarChecks (project)
open Set LeanEval.KnotTheory Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (clock_edge coord)
open scoped unitInterval Fin.CommRing Matrix

/-- The two positions of a vertex or the two normals of a separating plane. -/
abbrev Track := Point × Point
abbrev EdgeTrack := Track × Track

private def gap (strict : Bool) (l p q : Track) : Bool :=
  let a := project l.1 (q.1-p.1)
  let b := project l.1 (q.2-p.2) + project l.2 (q.1-p.1)
  let c := project l.2 (q.2-p.2)
  decide (0 ≤ b) && (if strict then decide (0 < a ∧ 0 < c) else decide (0 ≤ a ∧ 0 ≤ c))

/-- The interpolated normal separates every point of the first moving half-open
edge from every point of the second. The middle coefficient is the mixed
coefficient of the resulting quadratic in the time variable. -/
def separates (l : Track) (e f : EdgeTrack) : Bool :=
  gap true l e.1 f.1 && gap false l e.1 f.2 && gap false l e.2 f.1 && gap false l e.2 f.2

noncomputable def vertex (p : Track) (s : ℝ) : R3 :=
  (1-s) • realPoint p.1 + s • realPoint p.2

private noncomputable def height (l : Track) (s : ℝ) (p : R3) : ℝ :=
  (vertex l s) 0 * p 0 + (vertex l s) 1 * p 1 + (vertex l s) 2 * p 2

private theorem height_diff (l p q : Track) (s : ℝ) :
    height l s (vertex q s) - height l s (vertex p s) =
      (1-s)^2 * (project l.1 (q.1-p.1) : ℚ) +
      s*(1-s) * ((project l.1 (q.2-p.2) + project l.2 (q.1-p.1) : ℚ) : ℝ) +
      s^2 * (project l.2 (q.2-p.2) : ℚ) := by
  simp only [height, vertex, project]
  delta realPoint
  simp only [Pi.sub_apply, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem gap_le {l p q : Track} (h : gap false l p q = true) {s : ℝ} (hs : s ∈ Icc 0 1) :
    height l s (vertex p s) ≤ height l s (vertex q s) := by
  simp only [gap,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at h
  apply sub_nonneg.mp
  rw [height_diff]
  have ha : 0 ≤ (project l.1 (q.1-p.1) : ℝ) := by exact_mod_cast h.2.1
  have hb : 0 ≤ ((project l.1 (q.2-p.2) + project l.2 (q.1-p.1) : ℚ) : ℝ) := by exact_mod_cast h.1
  have hc : 0 ≤ (project l.2 (q.2-p.2) : ℝ) := by exact_mod_cast h.2.2
  have h0 := hs.1
  have h1 := sub_nonneg.mpr hs.2
  positivity

private theorem gap_lt {l p q : Track} (h : gap true l p q = true) {s : ℝ} (hs : s ∈ Icc 0 1) :
    height l s (vertex p s) < height l s (vertex q s) := by
  simp only [gap,ite_true,Bool.and_eq_true,decide_eq_true_eq] at h
  apply sub_pos.mp
  rw [height_diff]
  have ha : 0 < (project l.1 (q.1-p.1) : ℝ) := by exact_mod_cast h.2.1
  have hb : 0 ≤ ((project l.1 (q.2-p.2) + project l.2 (q.1-p.1) : ℚ) : ℝ) := by exact_mod_cast h.1
  have hc : 0 < (project l.2 (q.2-p.2) : ℝ) := by exact_mod_cast h.2.2
  rcases hs.1.eq_or_lt with h0 | h0
  · subst s
    simpa using ha
  · have h1 := sub_nonneg.mpr hs.2
    positivity

private theorem height_mix (l : Track) (s u : ℝ) (a b : R3) :
    height l s ((1-u) • a + u • b) = (1-u)*height l s a + u*height l s b := by
  simp only [height, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem half_lt {a b c d u v : ℝ} (hac : a < c) (had : a ≤ d) (hbc : b ≤ c) (hbd : b ≤ d)
    (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) : (1-u)*a + u*b < (1-v)*c + v*d := by
  have ha := add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hv.2) (sub_pos.mpr hac))
    (mul_nonneg hv.1 (sub_nonneg.mpr had))
  have hb := add_nonneg (mul_nonneg (sub_nonneg.mpr hv.2.le) (sub_nonneg.mpr hbc))
    (mul_nonneg hv.1 (sub_nonneg.mpr hbd))
  nlinarith only [add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu.2) ha) (mul_nonneg hu.1 hb)]

theorem segments_ne {l : Track} {e f : EdgeTrack} (h : separates l e f = true)
    {s u v : ℝ} (hs : s ∈ Icc 0 1) (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) :
    (1-u) • vertex e.1 s + u • vertex e.2 s ≠ (1-v) • vertex f.1 s + v • vertex f.2 s := by
  simp only [separates,Bool.and_eq_true] at h
  intro eq
  have lt := half_lt (gap_lt h.1.1.1 hs) (gap_le h.1.1.2 hs) (gap_le h.1.2 hs) (gap_le h.2 hs) hu hv
  exact lt.ne (by simpa only [height_mix] using congrArg (height l s) eq)

/-- Candidate separating axes of a pair of spatial segments. The signed index
selects one normal or its negative. -/
private def axis (e f : Edge) (direction : Point) (i : Nat) : Point :=
  let u := e.2-e.1
  let v := f.2-f.1
  let w := f.1-e.1
  let n := u ⨯₃ v
  let z : Point := ![0,0,1]
  let l : Point := match i/2 with
    | 0 => ![1,0,0]
    | 1 => ![0,1,0]
    | 2 => z
    | 3 => z ⨯₃ u
    | 4 => z ⨯₃ v
    | 5 => n
    | 6 => n ⨯₃ u
    | 7 => n ⨯₃ v
    | 8 => u
    | 9 => v
    | 10 => (u ⨯₃ w) ⨯₃ u
    | 11 => (v ⨯₃ w) ⨯₃ v
    | 12 => w
    | 13 => u-v
    | 14 => direction ⨯₃ u
    | _ => direction ⨯₃ v
  if i%2 = 0 then l else -l

private def normal (e f : EdgeTrack) (hint : Nat) : Track :=
  let n := axis (e.1.1,e.2.1) (f.1.1,f.2.1) (e.1.2-e.1.1) (hint%32)
  let m := axis (e.1.2,e.2.2) (f.1.2,f.2.2) (e.1.2-e.1.1) ((hint/32)%32)
  let k := hint/1024
  if k = 5 then (n,n)
  else if k = 6 then (m,m)
  else if k = 0 then (n,m)
  else
    let p := if k ≤ 2 then e.1 else e.2
    let q := if k%2 = 1 then f.1 else f.2
    let factor := -project n (q.2-p.2) / project m (q.1-p.1)
    (n,factor • m)

def before (f : Point → ℚ) (e g : Edge) : Bool :=
  decide (f e.1 < f g.1 ∧ f e.1 ≤ f g.2 ∧ f e.2 ≤ f g.1 ∧ f e.2 ≤ f g.2)

def staticTest (l : Point → ℚ) (e f : EdgeTrack) : Bool :=
  before l (e.1.1,e.2.1) (f.1.1,f.2.1) && before l (e.1.2,e.2.2) (f.1.2,f.2.2)

private theorem proj_sub (n p q : Point) : project n (q-p) = project n q - project n p := by
  simp only [project,Pi.sub_apply]
  ring

theorem constant_sep {n : Point} {e f : EdgeTrack}
    (h : staticTest (project n) e f = true) : separates (n,n) e f = true := by
  simp only [staticTest, before, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [separates,gap,proj_sub,ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true,
    decide_eq_true_eq]
  rcases h with ⟨⟨a,b,c,d⟩,⟨a',b',c',d'⟩⟩
  constructor <;> repeat' constructor
  all_goals linarith

def coordFn (i : Fin 3) (neg : Bool) (p : Point) : ℚ :=
  if neg then -p i else p i

theorem coord_sep {i : Fin 3} {neg : Bool} {e f : EdgeTrack}
    (h : staticTest (coordFn i neg) e f = true) : ∃ l, separates l e f = true := by
  let n : Point := fun j => if j=i then (if neg then -1 else 1) else 0
  refine ⟨(n,n),constant_sep (n := n) ?_⟩
  have eq : project n = coordFn i neg := by
    funext x
    fin_cases i <;> cases neg <;> simp [project,n,coordFn]
  rwa [eq]

private def fast (e f : EdgeTrack) (k : Nat) : Bool :=
  if k/1024=0 ∧ k%32=k/32 ∧ k%32<6 then
    staticTest (coordFn ⟨(k%32/2)%3,Nat.mod_lt _ (by decide)⟩ (k%2==1)) e f
  else if k/1024=5 ∨ k/1024=6 then staticTest (project (normal e f k).1) e f
  else separates (normal e f k) e f

private theorem fast_sound {e f : EdgeTrack} {k : Nat} (h : fast e f k = true) :
    ∃ l, separates l e f = true := by
  unfold fast at h
  split at h
  · exact coord_sep h
  · split at h
    · exact ⟨_,constant_sep h⟩
    · exact ⟨_,h⟩

private def row (e : EdgeTrack) : List EdgeTrack → List Nat → Bool
  | [], _ => true
  | _::_, [] => false
  | f::fs, k::ks => fast e f k && row e fs ks

private def table : List EdgeTrack → List (List Nat) → Bool
  | [], _ => true
  | _::_, [] => false
  | e::es, r::rs => row e es r && table es rs

private theorem row_valid {e : EdgeTrack} {fs : List EdgeTrack} {r : List Nat}
    (h : row e fs r = true) : ∀ f ∈ fs, ∃ l, separates l e f = true := by
  induction fs generalizing r with
  | nil => simp
  | cons f fs ih =>
    cases r with
    | nil => contradiction
    | cons k ks =>
      obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      intro g hg
      rcases List.mem_cons.mp hg with rfl | h'
      · exact fast_sound h0
      · exact ih h1 _ h'

private theorem table_valid {es : List EdgeTrack} {hs : List (List Nat)} (h : table es hs = true) :
    es.Pairwise (fun e f => ∃ l, separates l e f = true) := by
  induction es generalizing hs with
  | nil => exact .nil
  | cons e es ih =>
    cases hs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨he,hr⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (row_valid he) (ih hr)

variable {n : Nat} [NeZero n]

def trackEdge (v : Fin n → Track) (i : Fin n) : EdgeTrack := (v i,v (i+1))

def Separated (v : Fin n → Track) : Prop :=
  ∀ i j : Fin n, i < j → ∃ l, separates l (trackEdge v i) (trackEdge v j) = true

def check (v : Fin n → Track) (hints : List (List Nat)) : Bool :=
  table (List.ofFn (trackEdge v)) hints

theorem separated_of_check {v : Fin n → Track} {hints : List (List Nat)}
    (h : check v hints = true) : Separated v := by
  intro i j hij
  have ht := List.pairwise_iff_getElem.mp (table_valid h)
  simpa using ht i.val j.val (by simp) (by simp) hij

/-- Distinct half-open edges never meet at the same time in the linear motion. -/
def DisjointEdges (v : Fin n → Track) : Prop :=
  ∀ {i j : Fin n}, i ≠ j → ∀ {s u w : ℝ}, s ∈ Icc 0 1 → u ∈ Ico 0 1 → w ∈ Ico 0 1 →
    AffineMap.lineMap (vertex (v i) s) (vertex (v (i+1)) s) u ≠
    AffineMap.lineMap (vertex (v j) s) (vertex (v (j+1)) s) w

private theorem line_ne {v : Fin n → Track} (h : Separated v) {i j : Fin n} (hij : i ≠ j)
    {s u w : ℝ} (hs : s ∈ Icc 0 1) (hu : u ∈ Ico 0 1) (hw : w ∈ Ico 0 1) :
    AffineMap.lineMap (vertex (v i) s) (vertex (v (i+1)) s) u ≠
    AffineMap.lineMap (vertex (v j) s) (vertex (v (j+1)) s) w := by
  rcases lt_or_gt_of_ne hij with lt | gt
  · obtain ⟨l,hl⟩ := h i j lt
    simpa only [trackEdge,AffineMap.lineMap_apply_module] using segments_ne hl hs hu hw
  · obtain ⟨l,hl⟩ := h j i gt
    simpa only [trackEdge,AffineMap.lineMap_apply_module] using (segments_ne hl hs hw hu).symm

private noncomputable def polygon (v : Fin n → Track) (hn : 3 ≤ n) (s : ℝ) : PLKnot :=
  ⟨List.ofFn (fun i => vertex (v i) s),by simpa using hn⟩

omit [NeZero n] in
private theorem polygon_len (v : Fin n → Track) (hn : 3 ≤ n) (s : ℝ) :
    (polygon v hn s).vertices.length = n := List.length_ofFn

omit [NeZero n] in
private theorem polygon_coord (v : Fin n → Track) (hn : 3 ≤ n) (s : ℝ) (j : Fin n) :
    coord (polygon v hn s) j = vertex (v j) s := by
  simp [coord,polygon,List.getD_eq_getElem?_getD,j.isLt]

private theorem vertex_ne {v : Fin n → Track} (h : DisjointEdges v) (hn : 3 ≤ n) (i : Fin n)
    {s : ℝ} (hs : s ∈ Icc 0 1) : vertex (v i) s ≠ vertex (v (i+1)) s := by
  have hn' : 1 < n := by omega
  have hnz : (1:Fin n) ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt hn'] at hh
    omega
  have hdiff : i ≠ i+1 := by
    intro eq
    exact hnz (add_left_cancel (show i+1 = i+0 by simpa using eq.symm))
  have h0 : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
  simpa using (h hdiff hs h0 h0)

private theorem polygon_simple {v : Fin n → Track} (h : DisjointEdges v) (hn : 3 ≤ n)
    {s : ℝ} (hs : s ∈ Icc 0 1) : (polygon v hn s).IsSimple := by
  let P := polygon v hn s
  have hl : P.vertices.length = n := polygon_len ..
  intro a b ha hb he
  rw [hl] at ha hb
  let i : Fin n := ⟨⌊a⌋₊,(Nat.floor_lt ha.1).mpr ha.2⟩
  let j : Fin n := ⟨⌊b⌋₊,(Nat.floor_lt hb.1).mpr hb.2⟩
  have hu : a - i.val ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ha.1),by dsimp [i]; linarith only [Nat.lt_floor_add_one a]⟩
  have hw : b - j.val ∈ Ico (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le hb.1),by dsimp [j]; linarith only [Nat.lt_floor_add_one b]⟩
  have clock (k : Fin n) {x : ℝ} (hx : x-k.val ∈ Ico (0:ℝ) 1) :
      plCurve P.vertices x = AffineMap.lineMap (vertex (v k) s) (vertex (v (k+1)) s) (x-k.val) := by
    simpa only [add_sub_cancel, P, polygon_coord] using clock_edge hl k ⟨hx.1,hx.2.le⟩
  rw [clock i hu,clock j hw] at he
  have eq : i = j := by
    by_contra ne
    exact h ne hs hu hw he
  rw [← eq] at he
  exact sub_left_inj.mp (AffineMap.lineMap_injective ℝ (vertex_ne h hn i hs) he)

/-- Linear interpolation through disjoint half-open edges gives a motion of polygons. -/
theorem motion_of_disjoint {v : Fin n → Track} (hn : 3 ≤ n) (h : DisjointEdges v) :
    Motion (fun _ : Fin 1 => List.ofFn fun i => (v i).1)
      (fun _ : Fin 1 => List.ofFn fun i => (v i).2) := by
  refine ⟨fun s _ => polygon v hn s,?_,?_,?_,?_⟩
  · intro i
    constructor <;> symm <;> apply Submission.Lib.MarkedHandles.loopImage_eq <;>
      simp [polygon,vertex,List.map_ofFn,Function.comp_def]
  · intro s i
    exact ⟨polygon_simple h hn s.property,(polygon_len v hn _).trans (polygon_len v hn _).symm⟩
  · intro s i j h
    exact (h (Subsingleton.elim _ _)).elim
  · intro i k
    have hk : k.val < n := by simpa [polygon] using k.isLt
    let j : Fin n := ⟨k.val,hk⟩
    change Continuous (fun s : unitInterval => coord (polygon v hn s) j)
    simp only [polygon_coord,vertex]
    fun_prop
theorem last_of_disjoint {v : Fin n → Track} (hn : 3 ≤ n) (h : DisjointEdges v) :
    Simple (List.ofFn fun i => (v i).2) := by
  apply (Submission.Lib.KirbyRealization.simple_iff_rationalSimple
    (P := polygon v hn 1) (by simp [polygon,vertex,List.map_ofFn,Function.comp_def])).mp
  exact polygon_simple h hn (by simp)

theorem first_of_disjoint {v : Fin n → Track} (hn : 3 ≤ n) (h : DisjointEdges v) :
    Simple (List.ofFn fun i => (v i).1) := by
  apply (Submission.Lib.KirbyRealization.simple_iff_rationalSimple
    (P := polygon v hn 0) (by simp [polygon,vertex,List.map_ofFn,Function.comp_def])).mp
  exact polygon_simple h hn (by simp)


theorem motion {v : Fin n → Track} (hn : 3 ≤ n) (h : Separated v) :
    Motion (fun _ : Fin 1 => List.ofFn fun i => (v i).1)
      (fun _ : Fin 1 => List.ofFn fun i => (v i).2) :=
  motion_of_disjoint hn (fun ne _ _ _ hs hu hw => line_ne h ne hs hu hw)

theorem simple_first {v : Fin n → Track} (hn : 3 ≤ n) (h : Separated v) :
    Simple (List.ofFn fun i => (v i).1) :=
  first_of_disjoint hn (fun ne _ _ _ hs hu hw => line_ne h ne hs hu hw)

theorem simple_last {v : Fin n → Track} (hn : 3 ≤ n) (h : Separated v) :
    Simple (List.ofFn fun i => (v i).2) :=
  last_of_disjoint hn (fun ne _ _ _ hs hu hw => line_ne h ne hs hu hw)

private def unpack : List Nat → List (List Nat)
  | [] => []
  | v::vs => (List.range vs.length).map (fun j => (v >>> (13*j))%8192) :: unpack vs

/-- Each base-8192 digit selects a pair of separating normals for two edges. -/
def checkLoops (p q : Loop) (rows : List Nat) : Bool :=
  let es := p.zip q
  decide (3 ≤ p.length ∧ p.length = q.length) &&
    if hn : es.length = 0 then false else
      letI : NeZero es.length := ⟨hn⟩
      check (fun i : Fin es.length => es[i.val]) (unpack rows)

theorem checked {p q : Loop} {rows : List Nat} (h : checkLoops p q rows = true) :
    Motion (fun _ : Fin 1 => p) (fun _ => q) ∧ Simple p ∧ Simple q := by
  obtain ⟨len,test⟩ := Bool.and_eq_true_iff.mp h
  have len : 3 ≤ p.length ∧ p.length = q.length := of_decide_eq_true len
  let es := p.zip q
  have n : 3 ≤ es.length := by simp [es,← len.2,len.1]
  have hn : es.length ≠ 0 := by omega
  let : NeZero es.length := ⟨hn⟩
  let v := fun i : Fin es.length => es[i.val]
  have ht : check v (unpack rows) = true := by
    split at test
    · contradiction
    · exact test
  have valid := separated_of_check ht
  have f : (List.ofFn fun i => (v i).1) = p := by
    exact (List.ofFn_getElem_eq_map es Prod.fst).trans (List.map_fst_zip len.2.le)
  have g : (List.ofFn fun i => (v i).2) = q := by
    exact (List.ofFn_getElem_eq_map es Prod.snd).trans (List.map_snd_zip len.2.ge)
  rw [← f,← g]
  exact ⟨motion n valid,simple_first n valid,simple_last n valid⟩

abbrev Steps := Relation.ReflTransGen (fun u w : Loop => IsotopyStep u w ∅ ∧ Simple w)

open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (Movie LinkValid obstacle movie_of_motion)

private theorem single_valid {p : Loop} (h : Simple p) : LinkValid (fun _ : Fin 1 => p) :=
  ⟨fun _ => h, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩

private theorem single_movie {a b : Fin 1 → Loop} (h : Movie a b) : Steps (a 0) (b 0) := by
  induction h with
  | refl => exact .refl
  | @tail x y h s ih =>
    obtain ⟨_,hy,i,_,hi⟩ := s
    have ei : i = 0 := Subsingleton.elim ..
    subst i
    have eh : obstacle x 0 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨j, hj, _⟩
      exact hj (Subsingleton.elim _ _)
    rw [eh] at hi
    exact ih.tail ⟨hi,hy.1 0⟩

theorem steps_of_motion {p q : Loop} (hp : Simple p) (hq : Simple q)
    (hm : Motion (fun _ : Fin 1 => p) (fun _ => q)) : Steps p q :=
  single_movie (movie_of_motion (single_valid hp) (single_valid hq) hm)

theorem steps_of_check {p q : Loop} {rows : List Nat} (h : checkLoops p q rows = true) :
    Steps p q := by
  obtain ⟨hm,hp,hq⟩ := checked h
  exact steps_of_motion hp hq hm

private theorem step_reverse {p q : Loop} {s : Set Point} (h : IsotopyStep p q s) :
    IsotopyStep q p s := h.elim (fun e => Or.inl e.symm) (fun d => Or.inr d.symm)

theorem reverse_with_simple {p q : Loop} (hp : Simple p) (h : Steps p q) : Steps q p ∧ Simple q := by
  induction h with
  | refl => exact ⟨.refl,hp⟩
  | tail _ hs ih => exact ⟨.head ⟨step_reverse hs.1,ih.2⟩ ih.1,hs.2⟩

theorem reverse {p q : Loop} (hp : Simple p) (h : Steps p q) : Steps q p :=
  (reverse_with_simple hp h).1

/-- Reversing every edge and changing the first vertex preserve the unoriented
locus, hence give a one-stage comparison. -/
theorem reversed_edges {p q : Loop} (hq : Simple q)
    (h : (edges p).Perm ((edges q).map Prod.swap)) : Steps p q := by
  apply Relation.ReflTransGen.single
  refine ⟨Or.inl ?_,hq⟩
  ext z
  change (∃ e ∈ edges p, z ∈ segment ℚ e.1 e.2) ↔ ∃ e ∈ edges q, z ∈ segment ℚ e.1 e.2
  simp only [h.mem_iff,List.mem_map]
  constructor
  · rintro ⟨e,⟨d,hd,rfl⟩,hz⟩
    exact ⟨d,hd,segment_symm ℚ d.2 d.1 ▸ hz⟩
  · rintro ⟨e,he,hz⟩
    exact ⟨e.swap,⟨e,he,rfl⟩,segment_symm ℚ e.1 e.2 ▸ hz⟩


end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.LinearMotion
