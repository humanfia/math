import Submission.Obl.Mazur__level_twentyFive_quintic.Cyclotomic
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
noncomputable section
def a : O := t+t^2
def b : O := -1-t-t^2
def c : O := -1-t-t^3
def d : O := t+t^3
theorem lam_ne : lam ≠ 0 := by
  have ht := (IsCyclotomicExtension.zeta_spec 5 ℚ K).toInteger_isPrimitiveRoot.ne_one (by decide)
  exact sub_ne_zero.mpr ht.symm
/-- The pairwise root differences are all divisors of 1−ζ. -/
theorem differences : (a-b ∣ lam) ∧ (a-c ∣ lam) ∧ (b-c ∣ lam) ∧
    (d-a ∣ lam) ∧ (d-b ∣ lam) ∧ (d-c ∣ lam) := by
  dsimp only [a,b,c,d,lam]
  refine ⟨⟨1+t+2*t^3,?_⟩,⟨-1-t-t^3,?_⟩,⟨-t^3,?_⟩,
    ⟨-t^3,?_⟩,⟨-1-t-t^3,?_⟩,⟨-1-t,?_⟩⟩
  · linear_combination -4*t*rel
  · linear_combination (2+t^2)*rel
  · linear_combination (1-2*t+t^2)*rel
  · linear_combination (1-2*t+t^2)*rel
  · linear_combination (2+t^2)*rel
  · linear_combination 2*rel
def curve : WeierstrassCurve K :=
  ⟨0,-((a:K)+b+c),0,(a:K)*b+(b:K)*c+(c:K)*a,-(a:K)*b*c⟩
theorem delta_eq :
    curve.Δ = 16*((a:K)-b)^2*((a:K)-c)^2*((b:K)-c)^2 := by
  unfold WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
    WeierstrassCurve.b₈ curve
  ring
scoped instance elliptic : curve.IsElliptic := by
  have ne {r s : O} (h : r-s ∣ lam) : (r:K)-s ≠ 0 := by
    exact_mod_cast ne_zero_of_dvd_ne_zero lam_ne h
  have ⟨hab,hac,hbc,_⟩ := differences
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [delta_eq]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (ne hab)))
    (pow_ne_zero _ (ne hac))) (pow_ne_zero _ (ne hbc))
theorem equation_iff (x y : K) : curve.toAffine.Equation x y ↔
    y^2=(x-a)*(x-b)*(x-c) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [curve]
  constructor <;> intro h <;> linear_combination h
theorem t_relation_K : (t:K)^4+t^3+t^2+t+1=0 := by exact_mod_cast rel
theorem generator_equation : curve.toAffine.Equation (1+(t:K)) (1+(t:K)-2*t^3) := by
  rw [equation_iff]
  dsimp only [a,b,c]
  push_cast
  linear_combination (-3-3*(t:K)+5*t^2+t^3)*t_relation_K
def generator : curve.toAffine.Point :=
  .some _ _ (curve.toAffine.equation_iff_nonsingular.mp generator_equation)
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
