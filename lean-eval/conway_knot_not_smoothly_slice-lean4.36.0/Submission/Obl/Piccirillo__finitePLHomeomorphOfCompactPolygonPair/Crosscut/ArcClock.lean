import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Walk
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function LeanEval.KnotTheory AffineMap
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

private theorem walk_clock (v : List R3) (b : R3) : Continuous (walk v b) ∧ Formulas (walk v b) := by
  induction v with
  | nil => exact ⟨continuous_const,Formulas.const b⟩
  | cons a v ih =>
    let L := lineMap a (v.headD b) (k := ℝ)
    let u := AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1
    have cv := ih.1.comp u.continuous_of_finiteDimensional
    have eq (t : ℝ) : walk (a::v) b t = if 1 ≤ t then walk v b (u t) else L t := by
      by_cases ht : t < 1
      · simp [walk,ht,ht.not_ge,L]
      · simp [walk,ht,le_of_not_gt ht,u]
    refine ⟨?_,(ih.2.comp (Formulas.affine u)).select (Formulas.affine L) (fun t => ?_)⟩
    · have c := cv.if_le L.continuous_of_finiteDimensional (continuous_const (y := (1:ℝ))) continuous_id
        (fun t ht => by change (1:ℝ) = t at ht; subst t; change walk v b (1-1) = L 1; simp [L,walk_zero])
      exact c.congr (fun t => (eq t).symm)
    · rw [eq]; split_ifs <;> simp

/-- A spatial polygonal arc admits an injective finite-affine clock on the
unit interval, with both endpoint values in the given order. -/
theorem arc_clock {a b : R3} {S : Set R3} (arc : PolyArc a b S) :
    ∃ f : ℝ → R3, Continuous f ∧ Formulas f ∧ InjOn f (Icc 0 1) ∧
      f '' Icc 0 1 = S ∧ f 0 = a ∧ f 1 = b := by
  obtain ⟨v,emb,car⟩ := arc.realize
  let N : ℝ := (a::v).length
  have pos : 0 < N := by dsimp [N]; positivity
  let scale : ℝ →ᵃ[ℝ] ℝ := N • AffineMap.id ℝ ℝ
  have sc (x : ℝ) : scale x = N*x := rfl
  have im : scale '' Icc (0:ℝ) 1 = Icc 0 N := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [sc]
      exact ⟨mul_nonneg pos.le hx.1,by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hx.2 pos.le)⟩
    · intro ht
      refine ⟨t/N,⟨div_nonneg ht.1 pos.le,(div_le_one pos).mpr ht.2⟩,?_⟩
      rw [sc]; field_simp
  have maps := image_subset_iff.mp im.subset
  obtain ⟨c,pl⟩ := walk_clock (a::v) b
  refine ⟨walk (a::v) b ∘ scale,c.comp scale.continuous_of_finiteDimensional,pl.comp (Formulas.affine scale),
    emb.comp (fun x _ y _ eq => (mul_right_inj' pos.ne').mp eq) maps,?_,?_,?_⟩
  · rw [image_comp,im]; exact car
  · simp [Function.comp_apply,sc,walk_zero]
  · simp only [Function.comp_apply,sc,mul_one]; exact walk_end (a::v) b

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
