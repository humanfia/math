import Submission.Lib.LevelThirteenDescent
import Submission.Obl.Mazur__x1_13_rational_abscissas.LinearNorm
namespace Submission.Obl.Mazur__x1_13_rational_abscissas
open Polynomial Submission.Lib.LevelThirteenDescent
noncomputable section
private def pointEval (x y : ℚ) (h : y^2 = curvePolynomial.eval x) : AffineRing →+* ℚ where
  toFun z := z.re.eval x + z.im.eval x * y
  map_one' := by
    change (1 : ℚ[X]).eval x + (0 : ℚ[X]).eval x * y = 1
    simp
  map_zero' := by simp
  map_add' := by intro a b; simp; ring
  map_mul' := by
    intro a b
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ← h]
    ring
/-- Principality gives a polynomial norm of degree one at an affine rational point. -/
theorem abscissa_of_principal (hprincipal : ∀ I : Ideal AffineRing, I ≠ ⊥ → I.IsPrincipal)
    (x y : ℚ) (h : y^2 = curvePolynomial.eval x) : x = 0 ∨ x = -1 := by
  let φ := pointEval x y h
  let p : AffineRing := ⟨X-C x, 0⟩
  let v : AffineRing := ⟨-C y, 1⟩
  have hp : p ∈ RingHom.ker φ := by change (X-C x).eval x + (0 : ℚ[X]).eval x * y = 0; simp
  have hv : v ∈ RingHom.ker φ := by change (-C y).eval x + (1 : ℚ[X]).eval x * y = 0; simp
  have hker : RingHom.ker φ ≠ ⊥ := by
    intro hz
    have hp0 : p = 0 := by simpa [hz] using hp
    exact X_sub_C_ne_zero x (congrArg QuadraticAlgebra.re hp0)
  obtain ⟨g, hg⟩ := (hprincipal _ hker).principal
  change RingHom.ker φ = Ideal.span {g} at hg
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp (hg ▸ hp)
  have hdv : g ∣ v := Ideal.mem_span_singleton.mp (hg ▸ hv)
  have hkn : ¬IsUnit k := by
    rintro ⟨e, rfl⟩
    have hpg : p ∣ g := ⟨↑e⁻¹, by rw [hk]; simp [mul_assoc]⟩
    obtain ⟨b, he⟩ := hpg.trans hdv
    have := congrArg (fun a : AffineRing => a.im.eval x) he
    simp [v,p,QuadraticAlgebra.im_mul] at this
  have hgv : g.re.eval x + g.im.eval x * y = 0 := by
    change g ∈ RingHom.ker φ
    rw [hg]
    exact Ideal.subset_span (by simp)
  have hdiv : X-C x ∣ g.norm := by
    apply dvd_iff_isRoot.mpr
    change g.norm.eval x = 0
    simp only [QuadraticAlgebra.norm_def, eval_sub, eval_mul, zero_mul,
      add_zero, ← h]
    linear_combination (g.re.eval x - g.im.eval x * y) * hgv
  obtain ⟨b,hb⟩ := hdiv
  have hprod := congrArg QuadraticAlgebra.norm hk
  have hbn : X - C x = b * k.norm := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero x)
    calc
      (X-C x) * (X-C x) = p.norm := by simp [p,QuadraticAlgebra.norm_def]
      _ = g.norm * k.norm := hprod.trans (map_mul _ _ _)
      _ = _ := by rw [hb]; ring
  obtain ⟨c,hc,hC⟩ := Polynomial.isUnit_iff.mp
    (((irreducible_X_sub_C x).isUnit_or_isUnit hbn).resolve_right
      (fun hn => hkn (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hn)))
  apply linear_norm_root x c g.re g.im hc.ne_zero
  calc
    _ = g.norm := by rw [QuadraticAlgebra.norm_def]; unfold curvePolynomial; ring
    _ = _ := by rw [hb, ← hC, mul_comm]
end
end Submission.Obl.Mazur__x1_13_rational_abscissas
