-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at b424ae5,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/MeshMotion.lean (mesh motion from o148/x0353 at 5a09484).
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshEdges
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshCertificate
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.LinearMotion

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshMotion

open Set AffineMap LinearMotion Static MeshCertificate MeshEdges
open Submission.Lib.KirbyBands Submission.Lib.KirbyPictures
open LeanEval.KnotTheory (R3)
open scoped unitInterval Fin.CommRing

structure Mark where
  site : ℕ
  first : Vertex
  last : Vertex

def Mark.track (m : Mark) : Track := (m.first.point, m.last.point)

def sameXY (a b : Vertex) : Bool :=
  decide (a.x*b.den = b.x*a.den ∧ a.y*b.den = b.y*a.den)

private theorem xy_eq {a b : Vertex} (h : sameXY a b = true) :
    a.point 0 = b.point 0 ∧ a.point 1 = b.point 1 := by
  obtain ⟨hx,hy⟩ := of_decide_eq_true h
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_pos.ne'
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_pos.ne'
  change (a.x : ℚ)/a.den = (b.x : ℚ)/b.den ∧ (a.y : ℚ)/a.den = (b.y : ℚ)/b.den
  rw [div_eq_div_iff ha hb, div_eq_div_iff ha hb]
  exact_mod_cast And.intro hx hy

def aligned (p : ℕ → Vertex) (rim : List (ℕ × ℕ)) (m : Mark) : Bool :=
  sameXY m.first (p m.site) && sameXY m.last (p m.site) &&
    rim.all (fun e => decide (m.site ≠ e.1 ∧ m.site ≠ e.2))

def below (a b : Vertex) : Bool := decide (a.z*b.den < b.z*a.den)

private theorem height_lt {a b : Vertex} (h : below a b = true) : a.point 2 < b.point 2 := by
  have ha : (0 : ℚ) < a.den := by exact_mod_cast a.den_pos
  have hb : (0 : ℚ) < b.den := by exact_mod_cast b.den_pos
  change (a.z : ℚ)/a.den < (b.z : ℚ)/b.den
  rw [div_lt_div_iff₀ ha hb]
  exact_mod_cast (of_decide_eq_true h : a.z*b.den < b.z*a.den)

def heightOrder (a b : Mark) : Bool :=
  a.site != b.site || (below a.first b.first && below a.last b.last) ||
    (below b.first a.first && below b.last a.last)

private theorem same_site_ne {a b : Mark} (ord : heightOrder a b = true) (same : a.site = b.site)
    {s : ℝ} (hs : s ∈ Icc 0 1) : vertex a.track s ≠ vertex b.track s := by
  have lt_at {u v : Mark} (h : below u.first v.first = true ∧ below u.last v.last = true) :
      vertex u.track s 2 < vertex v.track s 2 := by
    have h₀ : (u.first.point 2 : ℝ) < (v.first.point 2 : ℝ) := by exact_mod_cast height_lt h.1
    have h₁ : (u.last.point 2 : ℝ) < (v.last.point 2 : ℝ) := by exact_mod_cast height_lt h.2
    change (1-s)*(u.first.point 2 : ℝ) + s*(u.last.point 2 : ℝ) <
      (1-s)*(v.first.point 2 : ℝ) + s*(v.last.point 2 : ℝ)
    rcases hs.1.eq_or_lt with eq|pos
    · simpa [←eq] using h₀
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.mpr hs.2))
        (mul_lt_mul_of_pos_left h₁ pos)
  simp only [heightOrder,same,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true] at ord
  rintro eq
  exact ord.elim (fun h => (lt_at h).ne (congrArg (fun x : R3 => x 2) eq))
    (fun h => (lt_at h).ne (congrArg (fun x : R3 => x 2) eq.symm))

private theorem screen_vertex {p : ℕ → Vertex} {rim m} (ok : aligned p rim m = true) (s : ℝ) :
    vertex m.track s 0 = ((xy p m.site).1 : ℝ) ∧ vertex m.track s 1 = ((xy p m.site).2 : ℝ) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp ok).1)
  obtain ⟨af,ag⟩ := xy_eq a
  obtain ⟨bf,bg⟩ := xy_eq b
  constructor
  · change (1-s)*(m.first.point 0 : ℝ) + s*(m.last.point 0 : ℝ) = ((p m.site).point 0 : ℝ)
    rw [af,bf]; ring
  · change (1-s)*(m.first.point 1 : ℝ) + s*(m.last.point 1 : ℝ) = ((p m.site).point 1 : ℝ)
    rw [ag,bg]; ring

def key (e : Mark × Mark) : ℕ × ℕ :=
  (min e.1.site e.2.site, max e.1.site e.2.site)

private theorem disjoint_of_faces {n : ℕ} [NeZero n] {marks : Fin n → Mark}
    {fs : List Face} {p : ℕ → Vertex} {rim}
    (bal : BalancedBoundary fs rim) (pos : ∀ f ∈ fs, 0 < area (xy p f.a) (xy p f.b) (xy p f.c))
    (bd : ∀ z, Degree.score (xy p) z rim ≤ 1)
    (occurs : ∀ i, aligned p rim (marks i) = true)
    (edges : ∀ i, InFace fs (marks i).site (marks (i+1)).site)
    (nonzero : ∀ i, (marks i).site ≠ (marks (i+1)).site)
    (unique : Function.Injective (fun i => key (marks i,marks (i+1))))
    (order : ∀ i j, i < j → heightOrder (marks i) (marks j) = true) :
    DisjointEdges (fun i => (marks i).track) := by
  intro i j ne s u w hs hu hw he
  have screen (k : Fin 3) := congrArg (fun x : R3 => x k) he
  have planar (k : Fin 3) :
      (1-u)*vertex (marks i).track s k + u*vertex (marks (i+1)).track s k =
      (1-w)*vertex (marks j).track s k + w*vertex (marks (j+1)).track s k := by
    simpa only [lineMap_apply_module,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] using screen k
  have x := planar 0
  have y := planar 1
  simp only [(screen_vertex (occurs _) s).1] at x
  simp only [(screen_vertex (occurs _) s).2] at y
  have off (k) : OffRim rim (marks k).site := by
    intro e he
    exact of_decide_eq_true (List.all_eq_true.mp ((Bool.and_eq_true_iff.mp (occurs k)).2) e he)
  have ⟨zero,zero',site⟩ := collision bal pos bd (edges i) (edges j) (off i) (off (i+1)) (off j)
    (off (j+1)) (nonzero i) (nonzero j)
    (fun ⟨a,b⟩ => ne (unique (by simp only [key,a,b])))
    (fun ⟨a,b⟩ => ne (unique (by simp only [key,a,b,min_comm,max_comm]))) hu hw x y
  subst u
  subst w
  simp only [lineMap_apply_zero] at he
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact same_site_ne (order i j lt) site hs he
  · exact same_site_ne (order j i gt) site.symm hs he.symm

def neighbors (ms : List Mark) : List (Mark × Mark) := ms.zip (ms.rotate 1)

theorem faces_of_sites {fs : List Face} {c : List (ℕ × ℤ)} {ms : List Mark}
    (sites : ms.map Mark.site = c.map Prod.fst)
    (h : ∀ e ∈ c.zip (c.rotate 1), InFace fs e.1.1 e.2.1) :
    ∀ e ∈ neighbors ms, InFace fs e.1.site e.2.site := by
  have eq : (neighbors ms).map (Prod.map Mark.site Mark.site) =
      (c.zip (c.rotate 1)).map (Prod.map Prod.fst Prod.fst) := by
    simp only [neighbors,← List.zip_map,List.map_rotate,sites]
  intro e he
  have mem : (e.1.site,e.2.site) ∈ (neighbors ms).map (Prod.map Mark.site Mark.site) :=
    List.mem_map.mpr ⟨e,he,rfl⟩
  rw [eq] at mem
  obtain ⟨f,hf,hxy⟩ := List.mem_map.mp mem
  exact (congrArg (fun z : ℕ × ℕ => InFace fs z.1 z.2) hxy).mp (h f hf)

private def pairs {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | x::xs => xs.all (r x) && pairs r xs

private theorem of_pairs {α : Type} {r : α → α → Bool} {xs : List α} (h : pairs r xs = true) :
    xs.Pairwise (fun a b => r a b = true) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (List.all_eq_true.mp h) (ih t)

private theorem of_filters {α : Type} {r : α → α → Prop} (p : α → Bool)
    (cross : ∀ a b, p a ≠ p b → r a b) (xs : List α)
    (l : (xs.filter p).Pairwise r) (h : (xs.filter (fun a => !p a)).Pairwise r) :
    xs.Pairwise r := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases hx : p x
    · simp only [List.filter_cons,hx,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
        List.pairwise_cons] at l h
      refine .cons (fun b hb => ?_) (ih l h.2)
      by_cases e : p x = p b
      · exact h.1 _ (List.mem_filter.mpr ⟨hb,by simp [← e,hx]⟩)
      · exact cross _ _ e
    · simp only [List.filter_cons,hx,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,
        List.pairwise_cons] at l h
      refine .cons (fun b hb => ?_) (ih l.2 h)
      by_cases e : p x = p b
      · exact l.1 _ (List.mem_filter.mpr ⟨hb,e ▸ hx⟩)
      · exact cross _ _ e

/-- Compare only the marks whose keys share the selected low bits. -/
def grouped {α : Type} (k : α → ℕ) (r : α → α → Bool) : ℕ → List α → Bool
  | 0, xs => pairs r xs
  | n+1, xs =>
    let p := fun a => (k a).testBit n
    grouped k r n (xs.filter p) && grouped k r n (xs.filter (fun a => !p a))

theorem of_grouped {α : Type} (k : α → ℕ) (r : α → α → Bool)
    (other : ∀ a b, k a ≠ k b → r a b = true) (n : ℕ) {xs}
    (h : grouped k r n xs = true) : xs.Pairwise (fun a b => r a b = true) := by
  induction n generalizing xs with
  | zero => exact of_pairs h
  | succ n ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    exact of_filters (fun a => (k a).testBit n)
      (fun a b ne => other a b (fun eq => ne (congrArg (fun j : ℕ => j.testBit n) eq))) xs
      (ih left) (ih right)

theorem different_edges {ms : List Mark}
    (h : grouped Prod.fst (· != ·) 5 ((neighbors ms).map key) = true) :
    ((neighbors ms).map key).Nodup := by
  have pp := of_grouped Prod.fst (fun a b : ℕ × ℕ => a != b)
    (fun a b ne => by simpa using fun eq => ne (congrArg Prod.fst eq)) 5 h
  simpa only [bne_iff_ne,List.nodup_iff_pairwise_ne] using pp

theorem ordered_heights {ms : List Mark} (h : grouped Mark.site heightOrder 5 ms = true) :
    ms.Pairwise (fun a b => heightOrder a b = true) :=
  of_grouped Mark.site heightOrder (fun a b ne => by simp [heightOrder,ne]) 5 h

theorem height_motion {fs : List Face} {p : ℕ → Vertex} {rim}
    (bal : BalancedBoundary fs rim) (pos : ∀ f ∈ fs, 0 < area (xy p f.a) (xy p f.b) (xy p f.c))
    (bd : ∀ z, Degree.score (xy p) z rim ≤ 1)
    (ms : List Mark) (len : 3 ≤ ms.length)
    (occurs : ms.all (aligned p rim) = true)
    (hasFace : ∀ e ∈ neighbors ms, InFace fs e.1.site e.2.site)
    (nonzero : (neighbors ms).all (fun e => e.1.site != e.2.site) = true)
    (unique : ((neighbors ms).map key).Nodup)
    (order : ms.Pairwise (fun a b => heightOrder a b = true)) :
    Motion (fun _ : Fin 1 => ms.map (fun m => m.first.point)) (fun _ => ms.map (fun m => m.last.point)) ∧
      Simple (ms.map (fun m => m.first.point)) ∧ Simple (ms.map (fun m => m.last.point)) := by
  let : NeZero ms.length := ⟨by omega⟩
  let v (i : Fin ms.length) := ms[i.val]
  have listEq : neighbors ms = List.ofFn (fun i => (v i,v (i+1))) := by
    apply List.ext_getElem
    · simp [neighbors]
    · intro i hi hj
      simp [neighbors,v,List.getElem_rotate,Fin.val_add]
  have mem (i : Fin ms.length) : (v i,v (i+1)) ∈ neighbors ms := by
    simp only [listEq,List.mem_ofFn]
    exact ⟨i,rfl⟩
  rw [listEq,List.map_ofFn,List.nodup_ofFn] at unique
  have safe : DisjointEdges (fun i => (v i).track) := disjoint_of_faces bal pos bd (marks := v)
    (fun i => List.all_eq_true.mp occurs _ (List.getElem_mem i.isLt))
    (fun i => hasFace _ (mem i)) (fun i => by simpa using List.all_eq_true.mp nonzero _ (mem i))
    unique (fun i j ij => List.pairwise_iff_getElem.mp order i j i.isLt j.isLt ij)
  have eq (d : Mark → Point) : List.ofFn (fun i => d (v i)) = ms.map d := by
    simp [v]
  simpa only [Mark.track,eq (fun m => m.first.point),eq (fun m => m.last.point)] using And.intro (motion_of_disjoint len safe)
    (And.intro (first_of_disjoint len safe) (last_of_disjoint len safe))

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshMotion
