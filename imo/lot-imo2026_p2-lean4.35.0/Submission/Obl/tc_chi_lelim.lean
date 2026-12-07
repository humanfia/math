import Mathlib
import ChallengeDeps
import Submission.Obl.tc_keq_leq
import Submission.Obl.tc_cot_relations
import Submission.Obl.iso_dist_eq
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

/-!
# `Submission.tc_chi_lelim`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.tc_chi_lelim`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/tc_chi_lelim/`
belong to this obligation.
-/

open EuclideanGeometry
open Real
open scoped EuclideanGeometry

namespace Submission.Obl.tc_chi_lelim

/-- The algebraic core of the `L`-elimination.

`hcot` is the `L`-cotangent relation `cot a = cot x + 2 cot z` in division-free form
(`tc_cot_relations`), and `hLeq` is the `L`-equation of `tc_keq_leq`.  With
`sin z ≠ 0`, they imply the frozen division-free identity, in which `cot z` has
been eliminated.  The proof multiplies the goal by `sin z ^ 2` and rewrites the
three bracket factors using `hcot`; `hLeq` then closes it. -/
lemma elim_identity {α β x a z : ℝ}
    (hsz : Real.sin z ≠ 0)
    (hcot : Real.cos a * Real.sin x * Real.sin z
        = Real.sin a * Real.cos x * Real.sin z + 2 * Real.sin a * Real.sin x * Real.cos z)
    (hLeq : 2 * Real.sin α * Real.sin (β - x - z) * Real.sin (x + z)
        = Real.sin β * Real.sin z * Real.sin (α + 2 * x + z)) :
    2 * Real.sin α *
        (Real.sin (β - x) * Real.sin (x - a) - Real.cos (β - x) * (2 * Real.sin a * Real.sin x)) *
        (Real.sin x * Real.sin (x - a) + Real.cos x * (2 * Real.sin a * Real.sin x))
      = Real.sin β *
        (Real.sin (α + 2 * x) * Real.sin (x - a) + Real.cos (α + 2 * x) * (2 * Real.sin a * Real.sin x)) *
        (2 * Real.sin a * Real.sin x) := by
  have hsub : Real.sin (β - x - z)
      = Real.sin (β - x) * Real.cos z - Real.cos (β - x) * Real.sin z :=
    Real.sin_sub (β - x) z
  have hadd : Real.sin (x + z)
      = Real.sin x * Real.cos z + Real.cos x * Real.sin z :=
    Real.sin_add x z
  have hadd2 : Real.sin (α + 2 * x + z)
      = Real.sin (α + 2 * x) * Real.cos z + Real.cos (α + 2 * x) * Real.sin z :=
    Real.sin_add (α + 2 * x) z
  -- the cotangent relation, solved for `sin (x - a) * sin z`
  have hU : Real.sin (x - a) * Real.sin z
      = 2 * Real.sin a * Real.sin x * Real.cos z := by
    rw [Real.sin_sub]
    linear_combination hcot
  have e1 : (Real.sin (β - x) * Real.sin (x - a)
        - Real.cos (β - x) * (2 * Real.sin a * Real.sin x)) * Real.sin z
      = 2 * Real.sin a * Real.sin x * Real.sin (β - x - z) := by
    rw [hsub]
    linear_combination (Real.sin (β - x)) * hU
  have e2 : (Real.sin x * Real.sin (x - a)
        + Real.cos x * (2 * Real.sin a * Real.sin x)) * Real.sin z
      = 2 * Real.sin a * Real.sin x * Real.sin (x + z) := by
    rw [hadd]
    linear_combination (Real.sin x) * hU
  have e3 : (Real.sin (α + 2 * x) * Real.sin (x - a)
        + Real.cos (α + 2 * x) * (2 * Real.sin a * Real.sin x)) * Real.sin z
      = 2 * Real.sin a * Real.sin x * Real.sin (α + 2 * x + z) := by
    rw [hadd2]
    linear_combination (Real.sin (α + 2 * x)) * hU
  have key :
      (2 * Real.sin α *
        (Real.sin (β - x) * Real.sin (x - a) - Real.cos (β - x) * (2 * Real.sin a * Real.sin x)) *
        (Real.sin x * Real.sin (x - a) + Real.cos x * (2 * Real.sin a * Real.sin x))) *
        Real.sin z ^ 2
      = (Real.sin β *
        (Real.sin (α + 2 * x) * Real.sin (x - a) + Real.cos (α + 2 * x) * (2 * Real.sin a * Real.sin x)) *
        (2 * Real.sin a * Real.sin x)) * Real.sin z ^ 2 := by
    calc (2 * Real.sin α *
        (Real.sin (β - x) * Real.sin (x - a) - Real.cos (β - x) * (2 * Real.sin a * Real.sin x)) *
        (Real.sin x * Real.sin (x - a) + Real.cos x * (2 * Real.sin a * Real.sin x))) *
        Real.sin z ^ 2
        = 2 * Real.sin α *
            ((Real.sin (β - x) * Real.sin (x - a) - Real.cos (β - x) * (2 * Real.sin a * Real.sin x)) *
              Real.sin z) *
            ((Real.sin x * Real.sin (x - a) + Real.cos x * (2 * Real.sin a * Real.sin x)) *
              Real.sin z) := by ring
      _ = 2 * Real.sin α *
            (2 * Real.sin a * Real.sin x * Real.sin (β - x - z)) *
            (2 * Real.sin a * Real.sin x * Real.sin (x + z)) := by rw [e1, e2]
      _ = (2 * Real.sin a * Real.sin x) ^ 2 *
            (2 * Real.sin α * Real.sin (β - x - z) * Real.sin (x + z)) := by ring
      _ = (2 * Real.sin a * Real.sin x) ^ 2 *
            (Real.sin β * Real.sin z * Real.sin (α + 2 * x + z)) := by rw [hLeq]
      _ = (2 * Real.sin a * Real.sin x) * (Real.sin β * Real.sin z) *
            ((2 * Real.sin a * Real.sin x) * Real.sin (α + 2 * x + z)) := by ring
      _ = (2 * Real.sin a * Real.sin x) * (Real.sin β * Real.sin z) *
            ((Real.sin (α + 2 * x) * Real.sin (x - a)
              + Real.cos (α + 2 * x) * (2 * Real.sin a * Real.sin x)) * Real.sin z) := by rw [e3]
      _ = (Real.sin β *
        (Real.sin (α + 2 * x) * Real.sin (x - a) + Real.cos (α + 2 * x) * (2 * Real.sin a * Real.sin x)) *
        (2 * Real.sin a * Real.sin x)) * Real.sin z ^ 2 := by ring
  exact mul_right_cancel₀ (pow_ne_zero 2 hsz) key

/-- If `L` lies inside the angle `A B C` and `K` inside the angle `L B A`, then the
rays `B K` and `B L` are neither equal nor opposite: `sin ∠K B L ≠ 0`. -/
lemma sin_angle_KBL_ne_zero {A B C K L : Plane}
    (hABC : ¬ Collinear ℝ ({A, B, C} : Set Plane))
    (hL : InsideAngle A B C L) (hK : InsideAngle L B A K) :
    Real.sin (∠ K B L) ≠ 0 := by
  obtain ⟨α, β, hα, hβ, hLrep⟩ := hL
  obtain ⟨s, t, hs, ht, hKrep⟩ := hK
  have hlin : LinearIndependent ℝ ![A - B, C - B] :=
    Submission.Obl.iso_dist_eq.linearIndependent_vsub_of_not_collinear hABC
  -- `L - B` is not a nonzero multiple of `K - B`
  have ray_impossible : ∀ r : ℝ, r ≠ 0 → L - B = r • (K - B) → False := by
    intro r hr0 hrep
    have hK' : r⁻¹ • (L - B) = K - B := by
      rw [hrep, smul_smul, inv_mul_cancel₀ hr0, one_smul]
    have e : r⁻¹ • (L - B) - (s • (L - B) + t • (A - B)) = 0 := by
      rw [hK', hKrep, sub_self]
    have hcoef : ((r⁻¹ - s) * α - t) • (A - B) + ((r⁻¹ - s) * β) • (C - B) = 0 := by
      have h4 : r⁻¹ • (L - B) - (s • (L - B) + t • (A - B))
          = ((r⁻¹ - s) * α - t) • (A - B) + ((r⁻¹ - s) * β) • (C - B) := by
        rw [hLrep]
        module
      rw [h4] at e
      exact e
    have hc := Submission.Obl.iso_dist_eq.coeff_eq_of_linIndependent
      (u := A - B) (v := C - B) hlin hcoef
    have hβne : β ≠ 0 := ne_of_gt hβ
    have hrs : r⁻¹ - s = 0 := by
      rcases mul_eq_zero.mp hc.2 with h | h
      · exact h
      · exact absurd h hβne
    have ht0 : t = 0 := by
      have h : -t = 0 := by simpa [hrs] using hc.1
      linarith
    linarith
  have hvsub : ∀ (X Y : Plane), VSub.vsub X Y = X - Y := fun X Y => rfl
  intro hsin
  rw [sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi] at hsin
  rcases hsin with h0 | hpi
  · have hangle : InnerProductGeometry.angle (K - B) (L - B) = 0 := by
      simpa only [EuclideanGeometry.angle, hvsub] using h0
    obtain ⟨-, r, hr, hrep⟩ := InnerProductGeometry.angle_eq_zero_iff.mp hangle
    exact ray_impossible r (ne_of_gt hr) hrep
  · have hangle : InnerProductGeometry.angle (K - B) (L - B) = π := by
      simpa only [EuclideanGeometry.angle, hvsub] using hpi
    obtain ⟨-, r, hr, hrep⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hangle
    exact ray_impossible r (ne_of_lt hr) hrep

end Submission.Obl.tc_chi_lelim

theorem Submission.tc_chi_lelim : ∀ (A B C K L O M N : Plane), ¬ Collinear ℝ ({A, B, C} : Set Plane) → M = midpoint ℝ A B → N = midpoint ℝ A C → InsideTriangle B M C K → InsideTriangle B N C L → InsideAngle L B A K → InsideAngle A C K L → EuclideanGeometry.angle K B A = EuclideanGeometry.angle A C L → IsCircumcentre A K L O → dist A B ≠ dist A C → 2 * dist C L * Real.sin (EuclideanGeometry.angle A B L) = dist A C * Real.sin (EuclideanGeometry.angle K B L) → 2 * dist B K * Real.sin (EuclideanGeometry.angle A C K) = dist A B * Real.sin (EuclideanGeometry.angle L C K) → (2 * Real.sin (EuclideanGeometry.angle B A C) * (Real.sin (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) - Real.cos (EuclideanGeometry.angle A B C - EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (Real.sin (EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) = Real.sin (EuclideanGeometry.angle A B C) * (Real.sin (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * Real.sin (EuclideanGeometry.angle A C L - EuclideanGeometry.angle C A L) + Real.cos (EuclideanGeometry.angle B A C + 2 * EuclideanGeometry.angle A C L) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) * (2 * Real.sin (EuclideanGeometry.angle C A L) * Real.sin (EuclideanGeometry.angle A C L))) := by
  intro A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3
  -- the `L`-equation (`o018`) and the `L`-cotangent relation (`o019`)
  have hLeq :=
    (Submission.tc_keq_leq A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3).2
  have hcot :=
    (Submission.tc_cot_relations A B C K L O M N hABC hM hN hK hL hKa hLa h1 hO hne hE2 hE3).2
  -- `L` is inside the angle `A B C`, so `sin ∠K B L ≠ 0`
  have hL_ABC : InsideAngle A B C L :=
    Submission.Obl.tc_keq_leq.insideAngle_ABC_of_insideTriangle_BNC hN hL
  have hsz : Real.sin (∠ K B L) ≠ 0 :=
    Submission.Obl.tc_chi_lelim.sin_angle_KBL_ne_zero hABC hL_ABC hKa
  exact Submission.Obl.tc_chi_lelim.elim_identity hsz hcot hLeq
