-- Adapted from: here:o103
import Submission.Lib.KirbySplice
import Submission.Lib.KirbyMovieChecks.Feasibility

/-! Certify a translated longitude strip with three-variable rational linear systems.
The unknowns are the two edge parameters and the displacement along the translation. -/
namespace Submission.Lib.AnnularClaspData

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.KirbyMovieChecks

namespace StripTest

private def lower (strict : Bool) : SignTest := if strict then .positive else .nonnegative

private theorem lower_spec {b : Bool} {t : ℚ} :
    (lower b).holds t ↔ (if b then 0 < t else 0 ≤ t) := by
  cases b <;> rfl

/-- Report an intersection of e translated by h • v with f. Endpoints of f
in the supplied list are omitted. The base h = 0 can be omitted as well. -/
private def constraints (e f : Edge) (v : Point) (exempt : List Point) (openBase : Bool) :
    List (Constraint 3) :=
  [.mk .nonnegative 0 ![1,0,0], .mk .nonnegative 1 ![-1,0,0],
   .mk (lower (exempt.contains f.1)) 0 ![0,1,0],
   .mk (lower (exempt.contains f.2)) 1 ![0,-1,0],
   .mk (lower openBase) 0 ![0,0,1], .mk .nonnegative 1 ![0,0,-1]] ++
  (List.finRange 3).map (fun i => ⟨.zero, e.1 i - f.1 i,
    ![e.2 i - e.1 i, f.1 i - f.2 i, v i]⟩)

private theorem holds {e f : Edge} {v : Point} {exempt : List Point} {openBase : Bool}
    {s u h : ℚ} (hs : s ∈ Icc (0 : ℚ) 1) (hu : u ∈ Icc (0 : ℚ) 1)
    (h₀ : f.1 ∈ exempt → 0 < u) (h₁ : f.2 ∈ exempt → u < 1)
    (hh : h ∈ Icc (0 : ℚ) 1) (hop : openBase = true → 0 < h)
    (heq : (1-s) • e.1 + s • e.2 + h • v = (1-u) • f.1 + u • f.2) :
    ∀ r ∈ constraints e f v exempt openBase, r.Holds ![s,u,h] := by
  intro r hr
  simp only [constraints, List.mem_append, List.mem_cons, List.mem_nil_iff,
    List.mem_map, List.mem_finRange, true_and, or_false] at hr
  have hu₀ : (lower (exempt.contains f.1)).holds u := by
    rw [lower_spec]
    split <;> simp_all
  have hu₁ : (lower (exempt.contains f.2)).holds (1-u) := by
    rw [lower_spec]
    split <;> simp_all [sub_pos, sub_nonneg]
  have hh₀ : (lower openBase).holds h := by rw [lower_spec]; split <;> simp_all
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i,rfl⟩
  all_goals simp [Constraint.Holds, Constraint.value, Fin.sum_univ_succ, SignTest.holds, ← sub_eq_add_neg]
  · exact hs.1
  · exact hs.2
  · exact hu₀
  · exact hu₁
  · exact hh₀
  · exact hh.2
  · have he := congrFun heq i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he
    linarith only [he]

/-- A bounding interval for a swept edge in one coordinate. -/
private def boxesClear (e f : Edge) (v : Point) : Bool :=
  (List.finRange 3).any fun i =>
    decide (max (e.1 i) (e.2 i) + max 0 (v i) < min (f.1 i) (f.2 i) ∨
      max (f.1 i) (f.2 i) < min (e.1 i) (e.2 i) + min 0 (v i))

private theorem blend_bounds {a b s : ℚ} (hs : s ∈ Icc (0 : ℚ) 1) :
    min a b ≤ (1-s)*a+s*b ∧ (1-s)*a+s*b ≤ max a b := by
  constructor
  · have l := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left (min_le_right a b) hs.1)
    linarith only [l]
  · have u := add_le_add (mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hs.2))
      (mul_le_mul_of_nonneg_left (le_max_right a b) hs.1)
    linarith only [u]

private theorem no_box_hit {e f : Edge} {v : Point} (hb : boxesClear e f v = true)
    {s t h : ℚ} (hs : s ∈ Icc (0:ℚ) 1) (ht : t ∈ Icc (0:ℚ) 1) (hh : h ∈ Icc (0:ℚ) 1)
    (hit : (1-s) • e.1 + s • e.2 + h • v = (1-t) • f.1 + t • f.2) : False := by
  obtain ⟨i,_,hc⟩ := List.any_eq_true.mp hb
  have le := blend_bounds (a := e.1 i) (b := e.2 i) hs
  have lf := blend_bounds (a := f.1 i) (b := f.2 i) ht
  have lv := blend_bounds (a := 0) (b := v i) hh
  have eq := congrFun hit i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at eq
  rcases of_decide_eq_true hc with left | right <;> linarith

/-- Tests all swept edge pairs. With an obstacle list, only the listed
points at its edge ends are allowed to meet the strip. -/
def clear (k : Loop) (v : Point) (obstacles : List Edge) (exempt : List Point)
    (openBase : Bool) : Bool :=
  (edges k).all fun e => obstacles.all fun f =>
    boxesClear e f v || Constraint.refutes (constraints e f v exempt openBase)

private theorem no_hit {k : Loop} {v : Point} {obstacles : List Edge} {exempt : List Point}
    {openBase : Bool} (ht : clear k v obstacles exempt openBase = true)
    {h : ℚ} (hh : h ∈ Icc (0 : ℚ) 1) (hop : openBase = true → 0 < h)
    {p q : Point} (hp : p ∈ locus k) (hq : q ∈ carrier obstacles) (hq' : q ∉ exempt)
    (he : p + h • v = q) : False := by
  obtain ⟨e, hem, s, hs, rfl⟩ := (show ∃ e ∈ edges k, ∃ s ∈ Icc (0 : ℚ) 1,
    (1-s) • e.1 + s • e.2 = p by simpa [locus, carrier, segment_eq_image] using hp)
  obtain ⟨f, hfm, u, hu, rfl⟩ := (show ∃ f ∈ obstacles, ∃ u ∈ Icc (0 : ℚ) 1,
    (1-u) • f.1 + u • f.2 = q by simpa [carrier, segment_eq_image] using hq)
  have hc := List.all_eq_true.mp (List.all_eq_true.mp ht e hem) f hfm
  rcases Bool.or_eq_true_iff.mp hc with hb | hc
  · exact no_box_hit hb hs hu hh he
  apply Constraint.refutes_sound _ hc ![s,u,h]
  apply holds hs hu _ _ hh hop he
  · intro hf
    exact lt_of_le_of_ne hu.1 (fun hz => by subst u; simp [hf] at hq')
  · intro hf
    exact lt_of_le_of_ne hu.2 (fun hz => by subst u; simp [hf] at hq')

theorem inj {k : Loop} {v : Point} (ht : clear k v (edges k) [] true = true) :
    InjOn (sweep v) (locus k ×ˢ Icc (0:ℚ) 1) := by
  rintro ⟨p,s⟩ ⟨hp,hs⟩ ⟨q,t⟩ ⟨hq,ht'⟩ he
  change p + s • v = q + t • v at he
  have lt_impossible {x y : Point} {a b : ℚ} (hx : x ∈ locus k) (hy : y ∈ locus k)
      (ha : a ∈ Icc (0:ℚ) 1) (hb : b ∈ Icc (0:ℚ) 1) (hle : b < a)
      (eq : x + a • v = y + b • v) : False := by
    apply no_hit ht (h := a-b) ⟨sub_nonneg.mpr hle.le, by linarith [ha.2,hb.1]⟩
      (fun _ => sub_pos.mpr hle) hx hy (by simp)
    rw [sub_smul]
    linear_combination (norm := abel) eq
  rcases lt_trichotomy s t with h | rfl | h
  · exact (lt_impossible hq hp ht' hs h he.symm).elim
  · exact Prod.ext (add_right_cancel he) rfl
  · exact (lt_impossible hp hq hs ht' h he).elim

theorem disjoint {k r : Loop} {v : Point} (ht : clear k v (edges r) [] false = true) :
    Disjoint (sweep v '' (locus k ×ˢ Icc (0:ℚ) 1)) (locus r) := by
  rw [Set.disjoint_left]
  rintro _ ⟨⟨p,h⟩, ⟨hp,hh⟩, rfl⟩ hq
  exact no_hit ht hh (by simp) hp hq (by simp) rfl

theorem arc_clear {k t : Loop} {x y v : Point}
    (ht : let path := x :: (t ++ [y])
      clear k v (path.zip path.tail) [x,y] false = true) :
    sweep v '' (locus k ×ˢ Icc (0:ℚ) 1) ∩ arc x y t ⊆ {x,y} := by
  rintro z ⟨⟨⟨p,h⟩, ⟨hp,hh⟩, rfl⟩, hq⟩
  by_contra hn
  exact no_hit ht hh (by simp) hp hq (by simpa using hn) rfl

end StripTest
end Submission.Lib.AnnularClaspData
