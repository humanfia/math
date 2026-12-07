-- Adapted from LOT tree conway_knot_not_smoothly_slice, o148/x0325 at b424ae5,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/MeshEdges.lean (mesh motion from o148/x0353 at 5a09484).
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.Coherence
import Submission.Lib.KirbyRealization.RationalEdges

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshEdges

open Set AffineMap Static
open Submission.Lib.KirbyBands (Plane)
open Submission.Lib.KirbyRealization (rationalFunctional_on)

/-- Vertices at knot encounters avoid the outer rim, so their scalar values can
be specified freely when transporting an affine function across the mesh. -/
def OffRim (r : List (ℕ × ℕ)) (i : ℕ) : Prop := ∀ e ∈ r, i ≠ e.1 ∧ i ≠ e.2

def InFace (fs : List Face) (a b : ℕ) : Prop := ∃ f ∈ fs, a ∈ f.ids ∧ b ∈ f.ids

private theorem value_on_segment {fs : List Face} {p q : ℕ → Plane} (reg : RegularFaces p fs)
    (agree : Coherent fs p q) {a b s} (edge : InFace fs a b) (hs : s ∈ Icc (0 : ℚ) 1) :
    chartMap fs p q (lineMap (p a) (p b) s) = lineMap (q a) (q b) s := by
  obtain ⟨f,hf,ha,hb⟩ := edge
  have inside := (convex_convexHull ℚ (f.corners p)).segment_subset
    (f.mem_region p ha) (f.mem_region p hb) (lineMap_mem_segment ℚ _ _ hs)
  rw [chartMap_on agree hf inside,apply_lineMap,Face.chart_at reg q hf ha,Face.chart_at reg q hf hb]

private def weight (i a b : ℕ) (s : ℚ) : ℚ :=
  (if i = a then 1-s else 0) + (if i = b then s else 0)

private theorem weight_pos {i a b : ℕ} {s : ℚ} (hs : s ∈ Ico 0 1) :
    0 < weight i a b s ↔ i = a ∨ i = b ∧ 0 < s := by
  rcases hs with ⟨hs,lt⟩
  unfold weight
  split_ifs <;> grind

private theorem smul_x (t : ℚ) (p : Plane) : (t • p).1 = t*p.1 := rfl
private theorem smul_y (t : ℚ) (p : Plane) : (t • p).2 = t*p.2 := rfl

/-- Equality at two half-open mesh edges forces the positive barycentric
coordinates to have the same vertex labels. -/
private theorem common_support {fs : List Face} {p : ℕ → Plane} {rim : List (ℕ × ℕ)}
    (bal : BalancedBoundary fs rim) (pos : ∀ f ∈ fs, 0 < area (p f.a) (p f.b) (p f.c))
    (bd : ∀ z, Degree.score p z rim ≤ 1)
    {a b c d : ℕ} (e : InFace fs a b) (f : InFace fs c d)
    (oa : OffRim rim a) (ob : OffRim rim b) (oc : OffRim rim c) (od : OffRim rim d)
    {s t : ℚ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (h : lineMap (p a) (p b) s = lineMap (p c) (p d) t) (i : ℕ) :
    (i = a ∨ i = b ∧ 0 < s) ↔ (i = c ∨ i = d ∧ 0 < t) := by
  classical
  let q (j : ℕ) : Plane := if OffRim rim j then (if i = j then 1 else 0, 0) else p j
  have fixed : ∀ z ∈ rim, p z.1 = q z.1 ∧ p z.2 = q z.2 := by
    intro z hz
    have ha : ¬ OffRim rim z.1 := fun oh => (oh z hz).1 rfl
    have hb : ¬ OffRim rim z.2 := fun oh => (oh z hz).2 rfl
    simp [q,ha,hb]
  have coh := Degree.coherent bal pos fixed bd
  have reg : RegularFaces p fs := fun t ht => (pos t ht).ne'
  have qeq := congrArg (chartMap fs p q) h
  rw [value_on_segment reg coh e ⟨hs.1,hs.2.le⟩,
    value_on_segment reg coh f ⟨ht.1,ht.2.le⟩] at qeq
  have qx := congrArg Prod.fst qeq
  have eq : weight i a b s = weight i c d t := by
    simpa only [lineMap_apply_module,Prod.fst_add,smul_x,smul_eq_mul,q,
      if_pos oa,if_pos ob,if_pos oc,if_pos od,mul_ite,mul_one,mul_zero,weight] using qx
  rw [← weight_pos hs,← weight_pos ht,eq]

private theorem rationalize (F : ℝ →ₗ[ℚ] ℚ) (unit : F 1 = 1) (a b : ℚ) (s : ℝ) :
    F ((1-s)*(a : ℝ) + s*(b : ℝ)) = (1-F s)*a + F s*b := by
  have mul (x : ℝ) (q : ℚ) : F (x*(q : ℝ)) = F x * q := by
    simpa only [Rat.smul_def, smul_eq_mul, Rat.cast_id, mul_comm] using F.map_smul q x
  rw [map_add,mul,mul,map_sub,unit]

/-- Two points on distinct, unoriented mesh edges can coincide only at the
included starting endpoints in the half-open convention. -/
theorem collision {fs : List Face} {p : ℕ → Plane} {rim}
    (bal : BalancedBoundary fs rim) (pos : ∀ f ∈ fs, 0 < area (p f.a) (p f.b) (p f.c))
    (bd : ∀ z, Degree.score p z rim ≤ 1)
    {a b c d : ℕ} (e : InFace fs a b) (f : InFace fs c d)
    (oa : OffRim rim a) (ob : OffRim rim b) (oc : OffRim rim c) (od : OffRim rim d)
    (ab : a ≠ b) (cd : c ≠ d) (forward : ¬ (a = c ∧ b = d)) (back : ¬ (a = d ∧ b = c))
    {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
    (hx : (1-s)*((p a).1 : ℝ) + s*((p b).1 : ℝ) = (1-t)*((p c).1 : ℝ) + t*((p d).1 : ℝ))
    (hy : (1-s)*((p a).2 : ℝ) + s*((p b).2 : ℝ) = (1-t)*((p c).2 : ℝ) + t*((p d).2 : ℝ)) :
    s = 0 ∧ t = 0 ∧ a = c := by
  let samples : Finset ℝ := {0,1,s,t}
  obtain ⟨F,unit,ord⟩ := rationalFunctional_on samples
  have z : (0:ℝ) ∈ samples := by simp [samples]
  have one : (1:ℝ) ∈ samples := by simp [samples]
  have sm : s ∈ samples := by simp [samples]
  have tm : t ∈ samples := by simp [samples]
  have interval {r : ℝ} (hr : r ∈ samples) (h : r ∈ Ico 0 1) : F r ∈ Ico 0 1 :=
    ⟨by simpa only [map_zero] using ord.monotoneOn z hr h.1,
     by simpa only [unit] using ord hr one h.2⟩
  have qeq : lineMap (p a) (p b) (F s) = lineMap (p c) (p d) (F t) := by
    apply Prod.ext
    · simpa only [rationalize F unit,lineMap_apply_module,Prod.fst_add,smul_x] using congrArg F hx
    · simpa only [rationalize F unit,lineMap_apply_module,Prod.snd_add,smul_y] using congrArg F hy
  have eq := common_support bal pos bd e f oa ob oc od (interval sm hs) (interval tm ht) qeq
  have ps : 0 < F s ↔ 0 < s := by simpa using (ord.lt_iff_lt z sm)
  have pt : 0 < F t ↔ 0 < t := by simpa using (ord.lt_iff_lt z tm)
  simp only [ps,pt] at eq
  have ea := eq a
  have eb := eq b
  have ec := eq c
  have ed := eq d
  rcases hs with ⟨hs,_⟩
  rcases ht with ⟨ht,_⟩
  grind

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand.MeshEdges
