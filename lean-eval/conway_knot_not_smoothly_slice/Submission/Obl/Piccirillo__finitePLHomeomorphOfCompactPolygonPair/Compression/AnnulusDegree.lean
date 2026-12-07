-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/AnnulusDegree.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RotationWinding

/-! The longitudinal degree of an embedded circle in a cylinder is zero or a
unit. This follows from compactness, cyclic coverings and the angular
logarithm, without regularity assumptions on the circle. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Function Topology
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (character exists_character_log zpow_log_eq_zero)

private theorem character_value (a b : ℤ) (z : Circle × Circle) :
    Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.character a b z = z.1 ^ a * z.2 ^ b := rfl

private theorem nontrivial_power_root {n : ℤ} (hn : n ≠ 0) (nonunit : ¬ IsUnit n) :
    ∃ w : Circle, w ≠ 1 ∧ w ^ n = 1 := by
  have nn : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  let θ := 2 * Real.pi / n
  refine ⟨Circle.exp θ,?_,?_⟩
  · intro h
    obtain ⟨j,hj⟩ := Circle.exp_eq_one.mp h
    have e : 2 * Real.pi = (j * (2 * Real.pi)) * (n:ℝ) := (div_eq_iff nn).mp hj
    have re : (1:ℝ) = (n:ℝ) * (j:ℝ) := by
      apply mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0)
      rw [mul_one]
      exact e.trans (by ring)
    have ze : (1:ℤ) = n*j := by exact_mod_cast re
    exact nonunit (isUnit_iff_dvd_one.mpr ⟨j,ze⟩)
  · rw [← Circle.exp_intCast_mul]
    have eq : (n:ℝ) * θ = 2 * Real.pi := by dsimp [θ]; field_simp
    rw [eq,Circle.exp_two_pi]

/-- A circle map has an integral angular degree and a continuous periodic
correction in radians. -/
theorem circle_power_log (u : C(Circle,Circle)) :
    ∃ (n : ℤ) (L : C(Circle,ℝ)), ∀ z, u z = z ^ n * Circle.exp (L z) := by
  obtain ⟨a,b,g,hg⟩ := exists_character_log (u.comp ContinuousMap.fst)
  exact ⟨a,⟨fun z => g (z,1),g.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun z => by simpa [character_value] using hg (z,1)⟩

/-- On an embedded annular loop, any nonzero degree in the angular coordinate
is a unit. The radial coordinate can be any positive continuous function. -/
theorem primitive_angular_degree (u : C(Circle,Circle)) (r : C(Circle,ℝ)) (hr : ∀ z, 0 < r z)
    (inj : Injective (fun z => (u z,r z))) {n : ℤ} (L : C(Circle,ℝ))
    (eq : ∀ z, u z = z ^ n * Circle.exp (L z)) : n = 0 ∨ IsUnit n := by
  by_contra! h
  have nn : (n:ℝ) ≠ 0 := by exact_mod_cast h.1
  obtain ⟨w,hw,wn⟩ := nontrivial_power_root h.1 h.2
  let v : C(Circle,Circle) := ⟨fun z => z * Circle.exp (L z / (n:ℝ)),by fun_prop⟩
  have vp (z : Circle) : v z ^ n = u z := by
    rw [eq]
    change (z * Circle.exp (L z / (n:ℝ))) ^ n = _
    rw [mul_zpow,← Circle.exp_intCast_mul,show (n:ℝ)*(L z/(n:ℝ)) = L z by field_simp]
  have dis (x y : Circle) : r x • (v x : ℂ) ≠ (w:ℂ) * (r y • (v y : ℂ)) := by
    intro clash
    have rx : r x = r y := by
      simpa [norm_smul,Real.norm_of_nonneg (hr x).le,Real.norm_of_nonneg (hr y).le] using congrArg norm clash
    have vv : v x = w * v y := by
      apply Subtype.ext
      apply (smul_right_injective _ (hr x).ne')
      change r x • (v x : ℂ) = r x • ((w:ℂ) * (v y : ℂ))
      calc
        _ = (w:ℂ) * (r y • (v y : ℂ)) := clash
        _ = r x • ((w:ℂ) * (v y : ℂ)) := by rw [rx,mul_smul_comm]
    have ux : u x = u y := by rw [← vp,vv,mul_zpow,wn,one_mul,vp]
    obtain rfl : x = y := inj (Prod.ext ux rx)
    exact hw (mul_right_cancel (vv.symm.trans (one_mul _).symm))
  obtain ⟨B,hB⟩ := logarithm_of_disjoint_rotation v r hr w hw dis
  have bad : (1:ℤ) = 0 := by
    apply zpow_log_eq_zero 1 ⟨fun z => B z - L z / (n:ℝ),by fun_prop⟩
    intro z
    simp [hB,v]
  omega

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
