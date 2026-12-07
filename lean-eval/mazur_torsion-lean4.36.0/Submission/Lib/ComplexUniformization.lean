import Submission.Lib.ComplexUniformization.UniformizationChord
/-! # Complex uniformization by the Weierstrass functions
Adapted from: here:root
Original proof by x0001, commit e207ae3, Submission/Obl/Root/ComplexUniformization.lean.
-/
namespace Submission.Lib.ComplexUniformization
open Filter Set WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped Topology Classical
noncomputable section
/-- The Weierstrass equation associated to a pair of complex periods. -/
def latticeCurve (L : PeriodPair) : WeierstrassCurve ℂ := ⟨0,0,0,coeffA L,coeffB L⟩
theorem latticeEquation (L : PeriodPair) (x y : ℂ) :
    (latticeCurve L).toAffine.Equation x y ↔ y^2 = x^3+coeffA L*x+coeffB L := by
  rw [equation_iff]
  simp [latticeCurve]
variable (L : PeriodPair) [(latticeCurve L).IsElliptic]
private theorem exp_nonsingular {z : ℂ} (h : z ∉ L.lattice) :
    (latticeCurve L).toAffine.Nonsingular (xcoord L z) (ycoord L z) :=
  equation_iff_nonsingular.mp ((latticeEquation L _ _).mpr (on_cubic L h))
/-- Uniformization in affine coordinates, with lattice parameters sent to infinity. -/
def expPoint (z : ℂ) : (latticeCurve L).toAffine.Point :=
  if h : z ∈ L.lattice then 0 else some _ _ (exp_nonsingular L h)
theorem exp_affine {z : ℂ} (h : z ∉ L.lattice) : expPoint L z = some _ _ (exp_nonsingular L h) :=
  dite_eq_right h
theorem exp_eq_zero {z : ℂ} : expPoint L z = 0 ↔ z ∈ L.lattice := by
  by_cases h : z ∈ L.lattice <;> simp [expPoint,h]
theorem exp_periodic (z : ℂ) {w : ℂ} (hw : w ∈ L.lattice) : expPoint L (z+w) = expPoint L z := by
  by_cases h : z ∈ L.lattice
  · rw [(exp_eq_zero L).mpr (add_mem h hw),(exp_eq_zero L).mpr h]
  have hz : z+w ∉ L.lattice := fun hn => h ((add_mem_cancel_right hw).mp hn)
  rw [exp_affine L hz,exp_affine L h,some.injEq]
  exact ⟨L.weierstrassP_add_coe z ⟨w,hw⟩,congrArg (· / 2) (L.derivWeierstrassP_add_coe z ⟨w,hw⟩)⟩
private theorem exp_chord {z w : ℂ} (hw : w ∉ L.lattice) (hz : z ∉ L.lattice) (hzw : z+w ∉ L.lattice)
    (hne : xcoord L (z+w) ≠ xcoord L z) : expPoint L (z+w) = expPoint L z + expPoint L w := by
  apply (sub_eq_iff_eq_add').mp
  rw [exp_affine L hzw,exp_affine L hz,exp_affine L hw,sub_eq_add_neg,neg_some,add_of_X_ne hne,
    some.injEq]
  let s := (ycoord L (z+w)+ycoord L z)/(xcoord L (z+w)-xcoord L z)
  have hs : (latticeCurve L).toAffine.slope (xcoord L (z+w)) (xcoord L z)
      (ycoord L (z+w)) ((latticeCurve L).toAffine.negY (xcoord L z) (ycoord L z)) = s := by
    rw [slope_of_X_ne hne]; simp [s,latticeCurve,negY]
  obtain ⟨hX,hY⟩ := chord_difference L hw hz hzw hne
  have hx : (latticeCurve L).toAffine.addX (xcoord L (z+w)) (xcoord L z) s = xcoord L w := by
    simpa only [addX,latticeCurve,zero_mul,add_zero,sub_zero] using hX
  rw [hs]
  refine ⟨hx,?_⟩
  rw [addY,negAddY,hx]
  simp only [negY,latticeCurve,zero_mul,sub_zero]
  change s*(xcoord L (z+w)-xcoord L w)-ycoord L (z+w) = ycoord L w at hY
  linear_combination hY
private theorem eventually_exp_add (w a : ℂ) :
    ∀ᶠ z in 𝓝[≠] a, expPoint L (z+w) = expPoint L z + expPoint L w := by
  by_cases hw : w ∈ L.lattice
  · filter_upwards with z; rw [exp_periodic L z hw,(exp_eq_zero L).mpr hw,add_zero]
  · filter_upwards [eventually_chord_domain L hw a] with z hz
    exact exp_chord L hw hz.1 hz.2.1 hz.2.2
theorem exp_add (z w : ℂ) : expPoint L (z+w) = expPoint L z+expPoint L w := by
  have hshift : Tendsto (fun t : ℂ => t+z) (𝓝[≠] (0:ℂ)) (𝓝[≠] z) := by simp [Tendsto]
  obtain ⟨t,ht,hz,hw⟩ := (((eventually_exp_add L (z+w) 0).and
    ((eventually_exp_add L z 0).and (hshift.eventually (eventually_exp_add L w z))))).exists
  change expPoint L (t+z+w) = expPoint L (t+z)+expPoint L w at hw
  rw [add_assoc,ht,hz,add_assoc] at hw
  exact add_left_cancel hw
/-- Additive analytic parametrization of the complex points. -/
def latticeExp : ℂ →+ (latticeCurve L).toAffine.Point where
  toFun := expPoint L
  map_zero' := (exp_eq_zero L).mpr (zero_mem _)
  map_add' := exp_add L
theorem latticeExp_ker : (latticeExp L).ker = L.lattice.toAddSubgroup := by
  ext z
  exact exp_eq_zero L
theorem latticeExp_surjective : Function.Surjective (latticeExp L) := by
  rintro (_ | ⟨x,y,h⟩)
  · exact ⟨0,(latticeExp L).map_zero⟩
  obtain ⟨z,hz,hx⟩ := xcoord_surjective L x
  have hy := (latticeEquation L x y).mp h.1
  have hs : (ycoord L z)^2 = y^2 := by rw [on_cubic L hz,hx,hy]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · refine ⟨z,?_⟩
    change expPoint L z = _
    rw [exp_affine L hz,some.injEq]
    exact ⟨hx,he⟩
  · refine ⟨-z,?_⟩
    change expPoint L (-z) = _
    rw [exp_affine L (fun h => hz (neg_mem_iff.mp h)),some.injEq]
    refine ⟨(L.weierstrassP_neg z).trans hx,?_⟩
    have hY : ycoord L (-z) = -ycoord L z := by unfold ycoord; rw [L.derivWeierstrassP_neg]; ring
    rw [hY,he,neg_neg]
end
end Submission.Lib.ComplexUniformization
