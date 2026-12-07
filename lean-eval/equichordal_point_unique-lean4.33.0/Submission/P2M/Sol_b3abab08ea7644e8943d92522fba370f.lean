import Submission.P2M.Context_bf384541421a4f43bb85c49e22f5e7cb
import Submission.Theorems.Thm_Geometry_Equichordal_complex_circle_iff_exists_unique_laurent_parameter
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic
                                                                                           
                                                
                            
                     

open Geometry.Equichordal

private lemma direction_circle (t : ℂˣ) :
    (complexCircleDirection (t : ℂ)).1^2 +
      (complexCircleDirection (t : ℂ)).2^2 = 1 := by
  dsimp [complexCircleDirection]
  field_simp [t.ne_zero, Complex.I_ne_zero]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma direction_recover (t : ℂ) :
    (complexCircleDirection t).1 + Complex.I * (complexCircleDirection t).2 = t := by
  dsimp [complexCircleDirection]
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma direction_neg (t : ℂ) :
    complexCircleDirection (-t) = -complexCircleDirection t := by
  apply Prod.ext <;> simp [complexCircleDirection] <;> ring

private lemma source_radius_square (b : ℂ) (z : ℂ × ℂˣ) :
    z.1 ^ 2 = ((affineRelationParam b z).1.1 - b)^2 +
      (affineRelationParam b z).1.2^2 := by
  have hc := direction_circle z.2
  dsimp [affineRelationParam, signedAffineSource]
  linear_combination -z.1^2 * hc

private lemma source_unique_radius (b : ℂ) (z w : ℂ × ℂˣ)
    (hr : z.1 = w.1) (hz : z.1 ≠ 0)
    (hs : (affineRelationParam b z).1 = (affineRelationParam b w).1) : z = w := by
  have hx := congrArg Prod.fst hs
  have hy := congrArg Prod.snd hs
  dsimp [affineRelationParam, signedAffineSource] at hx hy
  rw [← hr] at hx hy
  have hx' := mul_left_cancel₀ hz (add_left_cancel hx)
  have hy' := mul_left_cancel₀ hz hy
  apply Prod.ext hr
  apply Units.ext
  rw [← direction_recover (z.2 : ℂ), ← direction_recover (w.2 : ℂ), hx', hy']

theorem _root_.P2M_Sol_b3abab08ea7644e8943d92522fba370f.solution (b : ℂ) (p : ℂ × ℂ)
    (hp : (p.1 - b)^2 + p.2^2 ≠ 0) :
    Set.ncard {z : ℂ × ℂˣ | (affineRelationParam b z).1 = p} = 2 := by
  classical
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((p.1-b)^2+p.2^2) (by decide : 0 < 2)
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hr
    exact hp hr.symm
  have hc : ((p.1-b)/r)^2 + (p.2/r)^2 = 1 := by
    field_simp [hr0]
    linear_combination -hr
  obtain ⟨t, ht, _⟩ :=
    (complex_circle_iff_exists_unique_laurent_parameter ((p.1-b)/r) (p.2/r)).mp hc
  let z1 : ℂ × ℂˣ := (r, t)
  let z2 : ℂ × ℂˣ := (-r, -t)
  have h1 : (affineRelationParam b z1).1 = p := by
    dsimp [affineRelationParam, z1]
    rw [ht]
    apply Prod.ext <;> dsimp [signedAffineSource] <;> field_simp [hr0] <;> ring
  have h2 : (affineRelationParam b z2).1 = p := by
    dsimp [affineRelationParam, z2]
    rw [direction_neg, ht]
    apply Prod.ext <;> dsimp [signedAffineSource] <;> field_simp [hr0] <;> ring
  have hne : z1 ≠ z2 := by
    intro h
    have hh := congrArg Prod.fst h
    change r = -r at hh
    apply hr0
    linear_combination hh / 2
  apply Set.ncard_eq_two.mpr
  refine ⟨z1, z2, hne, ?_⟩
  ext z
  change (affineRelationParam b z).1 = p ↔ z = z1 ∨ z = z2
  constructor
  · intro hz
    have hsq : z.1^2 = r^2 := by
      rw [source_radius_square b z, hz, hr]
    rcases eq_or_eq_neg_of_sq_eq_sq z.1 r hsq with hpos | hneg
    · left
      exact source_unique_radius b z z1 hpos (by simpa [hpos] using hr0)
        (hz.trans h1.symm)
    · right
      exact source_unique_radius b z z2 hneg
        (by simpa [hneg] using neg_ne_zero.mpr hr0) (hz.trans h2.symm)
  · rintro (rfl | rfl)
    · exact h1
    · exact h2

