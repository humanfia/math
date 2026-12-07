import Submission.Obl.Mazur__level_twentyFive_quintic.EllipticCover
import Submission.Obl.Mazur__level_twentyFive_quintic.EightTest
import Submission.Obl.Mazur__level_twentyFive_quintic.KummerGlue
import Submission.Obl.Mazur__level_twentyFive_quintic.Independence
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable local instance finalDecidableEq : DecidableEq K := Classical.decEq K
private theorem generator_dependence (P : curve.toAffine.Point) :
    ∃ m n : ℤ, m ≠ 0 ∧ m • P = n • generator := by
  apply dependent_of_descent _ P
  intro Q
  rcases Q with _|⟨x,y,h⟩
  · refine ⟨0,0,0,IsOfFinAddOrder.zero,?_⟩
    change (0 : curve.toAffine.Point) = (0:ℤ)•generator+0+(2:ℕ)•0
    simp
  by_cases hy : y=0
  · subst y
    refine ⟨0,some _ _ h,0,?_,by simp⟩
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨2,by decide,?_⟩
    rw [two_nsmul,add_self_of_Y_eq (by simp [negY,curve])]
  obtain ⟨i,j,hal,ha,hb,_⟩ := Eight.elliptic_classes h.1 hy
  exact represented_mod_double h hy hal ha hb
theorem no_quintic_root {h z : ℚ} (hh : h ≠ 0)
    (hf : let N := z^2-(h^3+h+1)*z+h
          let D := (h^2-h+1)*z-h
          h^3*z*N^2+((1-h^5)*z-h)*N*D = h*z*(z-h)*D^2) : False := by
  obtain ⟨x,hden,y,he⟩ := quintic_elliptic_point hh hf
  have hp := curve.toAffine.equation_iff_nonsingular.mp he
  obtain ⟨m,n,hm,hmn⟩ := generator_dependence (some _ _ hp)
  exact independent_of_generator x hden y hp hm hmn
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
/-- The affine degree-five level-25 cover has no rational point with nonzero parameter. -/
theorem Submission.Mazur.level_twentyFive_quintic : ∀ h z n d : ℚ, h ≠ 0 → h ^ 10 - 11 * h ^ 5 - 1 ≠ 0 → n = z ^ 2 - (h ^ 3 + h + 1) * z + h → d = (h ^ 2 - h + 1) * z - h → h ^ 3 * z * n ^ 2 + ((1 - h ^ 5) * z - h) * n * d ≠ h * z * (z - h) * d ^ 2 := by
  intro h z n d hh _ hn hd hroot
  subst n d
  exact Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo.no_quintic_root hh (z := z) hroot
