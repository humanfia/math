import Mathlib
import ChallengeDeps
import Submission.Obl.Mazur__five_integral_j_of_prime_isogeny.KernelPolynomial
import Submission.Obl.Mazur__five_integral_j_of_prime_isogeny.ChartPoint
import Submission.Obl.Mazur__x0_point_of_rational_kernel_polynomial
import Submission.Obl.Mazur__x0_section_reducing_to_infinity
import Submission.Obl.Mazur__prime_level_eisenstein_cusp_map
import Submission.Lib.GroupSchemeSpecialization
import Submission.Lib.CuspSpecialization
open AlgebraicGeometry CategoryTheory
open Submission.Lib.ModularCuspChart
open Submission.Obl.Mazur__five_integral_j_of_prime_isogeny
theorem Submission.Mazur.five_integral_j_of_prime_isogeny : ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] [DecidableEq (AlgebraicClosure ℚ)] (T : WeierstrassCurve.Affine.Point (E.baseChange (AlgebraicClosure ℚ))), Nat.Prime (addOrderOf T) → 13 < addOrderOf T → (∀ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, WeierstrassCurve.Affine.Point.map σ.toAlgHom T ∈ AddSubgroup.zmultiples T) → ¬ 5 ∣ E.j.den := by
  intro E _ _ T hp hlarge hstable hden
  let p := addOrderOf T
  have hj : E.j.den ≠ 1 := fun h => (by decide : ¬5 ∣ 1) (h ▸ hden)
  obtain ⟨g, hmonic, hsep, hdeg, _, hroots⟩ :=
    exists_kernelPolynomial T hp.pos hstable
  obtain ⟨x, hx⟩ := Submission.Mazur.x0_point_of_rational_kernel_polynomial
    E T g hp hj hmonic hsep hdeg (fun u v h => hroots (.some u v h) (by simp))
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let v := Rat.padicValuation 5
  have hjval : 1 < v E.j := lt_of_not_ge (fun h => Rat.padicValuation_le_one_iff.mp h hden)
  have ht : v (x (parameter p)) < 1 := by
    rw [hx, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hjval
  obtain ⟨s, hs⟩ := integral_chart_point x ht.le
  have hs0 : s (parameter p) ≠ 0 := by
    intro he
    have he' : E.j⁻¹ = 0 := hx.symm.trans ((hs _).symm.trans (congrArg Subtype.val he))
    exact hj (by simp [inv_eq_zero.mp he'])
  have hsm := (v.mem_maximalIdeal_iff).mpr (by rwa [hs] : v (s (parameter p) : ℚ) < 1)
  obtain ⟨y, hne, hred⟩ := Submission.Mazur.x0_section_reducing_to_infinity p hp
    (by dsimp [p]; omega) s hs0 hsm
  obtain ⟨A, hgroup, f, hsmooth, hfinite, U, hU, hram, hft⟩ :=
    Submission.Mazur.prime_level_eisenstein_cusp_map p hp hlarge
  have him : y ≫ f = infinity p ≫ f := by
    apply Submission.Lib.GroupSchemeSpecialization.five_reduction_injective A
    simpa only [reduction, Over.comp_left, Category.assoc] using
      congrArg (fun t => t ≫ f.left) hred
  apply hne
  apply Over.OverMorphism.ext
  exact Submission.Lib.CuspSpecialization.hom_eq_of_unramified_near_cusp f.left U
    y.left (infinity p).left hU hred (congrArg (fun t => t.left) him)
