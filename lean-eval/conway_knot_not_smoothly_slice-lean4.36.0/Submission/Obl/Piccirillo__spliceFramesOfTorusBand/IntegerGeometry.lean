-- Adapted from LOT tree conway_knot_not_smoothly_slice, o147/x0352-grouped at a5023b4,
-- Submission/Obl/Piccirillo__conwayClaspSurvivorToUntwistedBand/IntegerGeometry.lean.
-- Adapted from o132/x0289, commit 878a6ad.
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.Edit
import Submission.Obl.Piccirillo__spliceFramesOfTorusBand.IntegerCertificates

namespace Submission.Obl.Piccirillo__spliceFramesOfTorusBand

open Set Submission.Lib.KirbyBands
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures

theorem Vertex.den_pos (p : Vertex) : 0 < p.den := by unfold Vertex.den; omega

def Vertex.point (p : Vertex) : Point :=
  ![(p.x : ℚ) / p.den, (p.y : ℚ) / p.den, (p.z : ℚ) / p.den]

def Vec.form (v : Vec) : Point →ₗ[ℚ] ℚ :=
  (v.x : ℚ) • LinearMap.proj 0 + (v.y : ℚ) • LinearMap.proj 1 +
    (v.z : ℚ) • LinearMap.proj 2

noncomputable def Vec.height (v : Vec) : Height := ((Algebra.linearMap ℚ ℝ).comp v.form).toAffineMap

theorem eval_form (l : Vec) (p : Vertex) :
    l.form p.point = (l.dot p.toVec : ℚ) / p.den := by
  change _ * ((p.x : ℚ) / p.den) + _ * ((p.y : ℚ) / p.den) +
    _ * ((p.z : ℚ) / p.den) = _
  simp only [Vec.dot, Int.cast_add, Int.cast_mul, mul_div_assoc, add_div]

theorem neg_delta (l : Vec) (p q : Vertex) :
    delta l p q < 0 ↔ l.form p.point < l.form q.point := by
  rw [eval_form,eval_form,div_lt_div_iff₀ (by exact_mod_cast p.den_pos)
    (by exact_mod_cast q.den_pos),delta,sub_neg]
  norm_cast

theorem nonpos_delta (l : Vec) (p q : Vertex) :
    delta l p q ≤ 0 ↔ l.form p.point ≤ l.form q.point := by
  rw [eval_form,eval_form,div_le_div_iff₀ (by exact_mod_cast p.den_pos)
    (by exact_mod_cast q.den_pos),delta,sub_nonpos]
  norm_cast

private theorem upper_form (l : Vec) (a b : Vertex) :
    l.form (upper l a b).point = max (l.form a.point) (l.form b.point) := by
  unfold upper
  split_ifs with h
  · exact (max_eq_right ((neg_delta ..).mp h).le).symm
  · exact (max_eq_left (le_of_not_gt (fun h' => h ((neg_delta ..).mpr h')))).symm

-- From LOT tree conway_knot_not_smoothly_slice, o148/x0325 at b424ae5,
-- Submission/Obl/Piccirillo__twistedClaspSurvivorToShearedBand/IntegerGeometry.lean.
theorem separates_of_strict {l : Vec} {a c b p q : Vertex}
    (hp : l.form a.point < l.form p.point ∧ l.form b.point < l.form p.point ∧ l.form c.point < l.form p.point)
    (hq : l.form a.point < l.form q.point ∧ l.form b.point < l.form q.point ∧ l.form c.point < l.form q.point) :
    separates l a c b p q = true := by
  have top (v : Vertex) (h : l.form a.point < l.form v.point ∧ l.form b.point < l.form v.point ∧
      l.form c.point < l.form v.point) : delta l (upper l (upper l a b) c) v < 0 := by
    rw [neg_delta,upper_form,upper_form,max_lt_iff,max_lt_iff]
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  exact decide_eq_true_eq.mpr ⟨Or.inl (top p hp),Or.inl (top q hq),Or.inl (top p hp)⟩

theorem separates_sound {l a b c p q} (h : separates l a c b p q = true)
    {t : ℚ} (ht : t ∈ Icc 0 1)
    (hm : AffineMap.lineMap p.point q.point t ∈
      convexHull ℚ ({a.point,b.point,c.point} : Set Point)) :
    (t = 0 ∧ p.point = b.point) ∨ (t = 1 ∧ q.point = a.point) := by
  let s := upper l (upper l a b) c
  obtain ⟨hp,hq,hs⟩ := of_decide_eq_true h
  change (delta l s p < 0 ∨ delta l s p ≤ 0 ∧ p = b) at hp
  change (delta l s q < 0 ∨ delta l s q ≤ 0 ∧ q = a) at hq
  change delta l s p < 0 ∨ delta l s q < 0 at hs
  simp only [neg_delta, nonpos_delta] at hp hq hs
  have sub : convexHull ℚ ({a.point,b.point,c.point} : Set Point) ⊆
      {x | l.form x ≤ l.form s.point} := by
    apply convexHull_min _ (convex_halfSpace_le l.form.isLinear _)
    rintro x (rfl | rfl | hx)
    all_goals first | cases hx; simp [s, upper_form] | simp [s, upper_form]
  have below := sub hm
  change l.form (AffineMap.lineMap p.point q.point t) ≤ _ at below
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at below
  rcases ht.1.eq_or_lt with h0 | h0
  · subst t
    simp at below
    exact Or.inl ⟨rfl,congrArg Vertex.point (hp.resolve_left (not_lt.mpr below)).2⟩
  rcases ht.2.lt_or_eq with h1 | h1
  · have hle₁ := hp.elim LT.lt.le (·.1)
    have hle₂ := hq.elim LT.lt.le (·.1)
    rcases hs with hs | hs
    · nlinarith only [below,mul_pos (sub_pos.mpr h1) (sub_pos.mpr hs),
        mul_nonneg h0.le (sub_nonneg.mpr hle₂)]
    · nlinarith only [below,mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr hle₁),
        mul_pos h0 (sub_pos.mpr hs)]
  · subst t
    simp at below
    exact Or.inr ⟨rfl,congrArg Vertex.point (hq.resolve_left (not_lt.mpr below)).2⟩

def coordAxes : List Vec := [⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]

/-- Test the face normal, edge cross products, and in-plane separating axes. -/
def faceClear (a c b p q : Vertex) : Bool :=
  let u := dif c a
  let v := dif b c
  let w := dif b a
  let e := dif q p
  let n := u.cross v
  let test := fun k : Vec => separates k a c b p q || separates k.neg a c b p q
  coordAxes.any test || test n ||
    [u.cross e,v.cross e,w.cross e,n.cross u,n.cross v,n.cross w,n.cross e,
     u,v,w,e,(w.cross e).cross w,(w.cross (dif p a)).cross w,(w.cross e).cross e].any test

theorem faceClear_sound {a c b p q} (h : faceClear a c b p q = true)
    {t : ℚ} (ht : t ∈ Icc 0 1) (hm : AffineMap.lineMap p.point q.point t ∈
      convexHull ℚ ({a.point,b.point,c.point} : Set Point)) :
    (t = 0 ∧ p.point = b.point) ∨ (t = 1 ∧ q.point = a.point) := by
  have use (k : Vec) (hk : separates k a c b p q = true ∨ separates k.neg a c b p q = true) :
      (t = 0 ∧ p.point = b.point) ∨ (t = 1 ∧ q.point = a.point) := by
    rcases hk with h | h <;> exact separates_sound h ht hm
  simp only [faceClear, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (⟨k,_,hk⟩ | hk) | ⟨k,_,hk⟩
  · exact use k hk
  · exact use _ hk
  · exact use k hk

/-- Strict coordinate separation suffices for the homogeneous face test. -/
theorem faceClear_coordinate {a c b p q : Vertex} (i : Fin 3)
    (ordered : (∀ z ∈ [a,c,b], z.point i < p.point i ∧ z.point i < q.point i) ∨
      (∀ z ∈ [a,c,b], p.point i < z.point i ∧ q.point i < z.point i)) :
    faceClear a c b p q = true := by
  let k : Vec := ![⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩] i
  have hk : k ∈ coordAxes := by fin_cases i <;> simp [k,coordAxes]
  have eval (v : Point) : k.form v = v i := by
    fin_cases i <;> simp [k,Vec.form]
  have negEval (v : Point) : k.neg.form v = -v i := by
    fin_cases i <;> simp [k,Vec.neg,Vec.form]
  have separate {l : Vec} (above : ∀ z ∈ [a,c,b],
      l.form z.point < l.form p.point ∧ l.form z.point < l.form q.point) :
      separates l a c b p q = true := by
    let s := upper l (upper l a b) c
    have mem : s ∈ [a,c,b] := by
      dsimp only [s,upper]
      split_ifs <;> simp
    obtain ⟨hp,hq⟩ := above s mem
    exact decide_eq_true ⟨Or.inl ((neg_delta ..).mpr hp),
      Or.inl ((neg_delta ..).mpr hq), Or.inl ((neg_delta ..).mpr hp)⟩
  unfold faceClear
  apply Bool.or_eq_true_iff.mpr
  left
  apply Bool.or_eq_true_iff.mpr
  left
  refine List.any_eq_true.mpr ⟨k,hk,Bool.or_eq_true_iff.mpr ?_⟩
  rcases ordered with ho|ho
  · left
    apply separate
    simpa only [eval] using ho
  · right
    apply separate
    simpa only [negEval,neg_lt_neg_iff] using ho

end Submission.Obl.Piccirillo__spliceFramesOfTorusBand
