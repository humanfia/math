import Submission.Lib.KirbySplice
import Submission.Lib.KirbyEarChecks

/-! Shared by x0354 from the o146 branch x0354-clear at 5668e89. -/

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.SweepSeparation

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.KirbyEarChecks
open scoped Matrix

/-- A segment may touch the upper support plane at a designated endpoint. -/
private def above (a b w c d : ℚ) (openC openD : Bool) : Bool :=
  let k := max a b + max 0 w
  decide (k ≤ c ∧ k ≤ d ∧ (k < c ∨ openC = true) ∧ (k < d ∨ openD = true) ∧ (k < c ∨ k < d))

private def apart (a b w c d : ℚ) (openC openD : Bool) : Bool :=
  above a b w c d openC openD || above (-a) (-b) (-w) (-c) (-d) openC openD

private theorem above_lt {a b w c d s h t : ℚ} {o₀ o₁ : Bool}
    (hc : above a b w c d o₀ o₁ = true) (hs : s ∈ Icc (0:ℚ) 1)
    (hh : h ∈ Icc (0:ℚ) 1) (ht : t ∈ Icc (0:ℚ) 1)
    (ht₀ : o₀ = true → 0 < t) (ht₁ : o₁ = true → t < 1) :
    (1-s)*a + s*b + h*w < (1-t)*c + t*d := by
  let k := max a b + max 0 w
  obtain ⟨hkc,hkd,hc₀,hd₁,hstrict⟩ := of_decide_eq_true (p :=
    k ≤ c ∧ k ≤ d ∧ (k < c ∨ o₀ = true) ∧ (k < d ∨ o₁ = true) ∧ (k < c ∨ k < d)) hc
  have bound : (1-s)*a + s*b + h*w ≤ k := by
    have h₀ := mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.mpr hs.2)
    have h₁ := mul_le_mul_of_nonneg_left (le_max_right a b) hs.1
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right 0 w) hh.1
    have h₃ := mul_le_mul_of_nonneg_right hh.2 (le_max_left 0 w)
    dsimp [k]
    linarith only [h₀,h₁,h₂,h₃]
  apply lt_of_le_of_lt bound
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    simpa using hc₀.resolve_right (fun e => lt_irrefl 0 (ht₀ e))
  rcases ht.2.lt_or_eq with h1 | h1
  · rcases hstrict with left | right
    · nlinarith only [mul_pos (sub_pos.mpr h1) (sub_pos.mpr left),
        mul_nonneg h0.le (sub_nonneg.mpr hkd)]
    · nlinarith only [mul_pos h0 (sub_pos.mpr right),
        mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hkc)]
  · subst t
    simpa using hd₁.resolve_right (fun e => lt_irrefl 1 (ht₁ e))

private theorem apart_ne {a b w c d s h t : ℚ} {o₀ o₁ : Bool}
    (hc : apart a b w c d o₀ o₁ = true) (hs : s ∈ Icc (0:ℚ) 1)
    (hh : h ∈ Icc (0:ℚ) 1) (ht : t ∈ Icc (0:ℚ) 1)
    (ht₀ : o₀ = true → 0 < t) (ht₁ : o₁ = true → t < 1) :
    (1-s)*a + s*b + h*w ≠ (1-t)*c + t*d := by
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · exact (above_lt hc hs hh ht ht₀ ht₁).ne
  · have h := above_lt hc hs hh ht ht₀ ht₁
    linarith

def flat (n : Point) (k : Loop) : Bool :=
  (edges k).all fun e => decide (project n e.1 = 0 ∧ project n e.2 = 0)

private def along (n v : Point) (e f : Edge) (o₀ o₁ : Bool) : Bool :=
  apart (project n e.1) (project n e.2) (project n v) (project n f.1) (project n f.2) o₀ o₁

private def pair (v : Point) (e f : Edge) (o₀ o₁ : Bool) : Bool :=
  (List.finRange 3).any (fun i => apart (e.1 i) (e.2 i) (v i) (f.1 i) (f.2 i) o₀ o₁) ||
  along ((e.2-e.1) ⨯₃ v) v e f o₀ o₁ ||
  along ((e.2-e.1) ⨯₃ (f.2-f.1)) v e f o₀ o₁

/-- First separate each obstacle from the whole slab, then try the coordinate
axes, the normal of the swept face, and the cross product of the edge directions. -/
def clear (n v : Point) (k : Loop) (obstacles : List Edge) (exempt : Loop) : Bool :=
  obstacles.all fun f =>
    let o₀ := exempt.contains f.1
    let o₁ := exempt.contains f.2
    apart 0 0 (project n v) (project n f.1) (project n f.2) o₀ o₁ ||
      (edges k).all (fun e => pair v e f o₀ o₁)

theorem injective {k : Loop} {n v : Point} (hk : flat n k = true) (hv : project n v ≠ 0) :
    InjOn (sweep v) (locus k ×ˢ Icc (0:ℚ) 1) := by
  have onPlane {p : Point} (hp : p ∈ locus k) : project n p = 0 := by
    obtain ⟨e,he,hp⟩ := hp
    obtain ⟨s,hs,rfl⟩ := segment_eq_image (𝕜 := ℚ) e.1 e.2 ▸ hp
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true (p := project n e.1 = 0 ∧ project n e.2 = 0)
      (List.all_eq_true.mp hk e he)
    simp [(project_linear n).map_add,(project_linear n).map_smul,h₁,h₂]
  rintro ⟨p,s⟩ ⟨hp,_⟩ ⟨q,t⟩ ⟨hq,_⟩ eq
  change p+s • v = q+t • v at eq
  have e := congrArg (project n) eq
  simp only [(project_linear n).map_add,(project_linear n).map_smul,smul_eq_mul,
    onPlane hp,onPlane hq,zero_add] at e
  obtain rfl := mul_right_cancel₀ hv e
  exact Prod.ext (add_right_cancel eq) rfl

private theorem contact {k exempt : Loop} {obstacles : List Edge} {n v : Point}
    (hk : flat n k = true) (hc : clear n v k obstacles exempt = true) :
    sweep v '' (locus k ×ˢ Icc (0:ℚ) 1) ∩ carrier obstacles ⊆ {z | z ∈ exempt} := by
  rintro z ⟨⟨⟨p,h⟩,⟨⟨e,he,hp⟩,hh⟩,hpz⟩,f,hf,hz⟩
  obtain ⟨s,hs,rfl⟩ := segment_eq_image (𝕜 := ℚ) e.1 e.2 ▸ hp
  obtain ⟨t,ht,htz⟩ := segment_eq_image (𝕜 := ℚ) f.1 f.2 ▸ hz
  change z ∈ exempt
  by_contra missing
  have ht₀ (o : exempt.contains f.1 = true) : 0 < t := by
    apply lt_of_le_of_ne ht.1
    rintro rfl
    have ef : f.1 = z := by simpa using htz
    exact missing (ef ▸ List.contains_iff_mem.mp o)
  have ht₁ (o : exempt.contains f.2 = true) : t < 1 := by
    apply lt_of_le_of_ne ht.2
    rintro rfl
    have ef : f.2 = z := by simpa using htz
    exact missing (ef ▸ List.contains_iff_mem.mp o)
  have eq : (1-s) • e.1 + s • e.2 + h • v = (1-t) • f.1 + t • f.2 := hpz.trans htz.symm
  have projEq (l : Point) := congrArg (project l) eq
  simp only [(project_linear _).map_add,(project_linear _).map_smul,smul_eq_mul] at projEq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc f hf) with plane | pairs
  · obtain ⟨h₁,h₂⟩ := of_decide_eq_true (p := project n e.1 = 0 ∧ project n e.2 = 0)
      (List.all_eq_true.mp hk e he)
    exact apart_ne plane hs hh ht ht₀ ht₁ (by simpa only [h₁,h₂] using projEq n)
  · have checked := List.all_eq_true.mp pairs e he
    simp only [pair,Bool.or_eq_true] at checked
    rcases checked with (boxes | face) | mixed
    · obtain ⟨i,_,coord⟩ := List.any_eq_true.mp boxes
      exact apart_ne coord hs hh ht ht₀ ht₁ (congrFun eq i)
    · exact apart_ne face hs hh ht ht₀ ht₁ (projEq _)
    · exact apart_ne mixed hs hh ht ht₀ ht₁ (projEq _)

theorem disjoint {k r : Loop} {n v : Point} (hk : flat n k = true)
    (hc : clear n v k (edges r) [] = true) :
    Disjoint (sweep v '' (locus k ×ˢ Icc (0:ℚ) 1)) (locus r) := by
  rw [Set.disjoint_left]
  intro z hs hr
  exact List.not_mem_nil (contact hk hc ⟨hs,hr⟩)

theorem arc_clear {k t : Loop} {x y n v : Point} (hk : flat n k = true)
    (hc : let path := x :: (t ++ [y])
      clear n v k (path.zip path.tail) [x,y] = true) :
    sweep v '' (locus k ×ˢ Icc (0:ℚ) 1) ∩ arc x y t ⊆ {x,y} := by
  intro z hz
  simpa using contact hk hc hz

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.SweepSeparation
