import Submission.Obl.Mazur__x13_affine_two_separation.Infinity
import Submission.Obl.Mazur__x13_affine_two_separation.Lattice
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Submission.Lib.LevelThirteenChartPairs Submission.Lib.LevelThirteenDescent
open Submission.Lib.TwoChartSections Polynomial LaurentPolynomial HahnSeries
noncomputable section
private abbrev reverseEval : Laurent →+* Series :=
  LaurentPolynomial.eval₂ (Int.castRingHom Series) (Units.mk0 parameter⁻¹ (inv_ne_zero parameter_ne))
private theorem reverseEval_T (i : ℤ) : reverseEval (T i) = single (-i) 1 := by
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0, RatFunc.single_zpow,
    zpow_neg, inv_zpow, parameter]
/-- Evaluation on the overlap, allowing a prescribed Laurent series for the ordinate. -/
def expandAt (s : Series) : Overlap →ₗ[ℤ] Series :=
  AddMonoidHom.toIntLinearMap {
    toFun z := reverseEval z.1 + reverseEval z.2 * s
    map_zero' := by simp
    map_add' z w := by simp; ring }
private lemma expandAt_apply (s : Series) (z : Overlap) :
    expandAt s z = reverseEval z.1 + reverseEval z.2*s := rfl
theorem expand_shift (s : Series) (i : ℤ) (z : Overlap) :
    expandAt s ((T i : Laurent) • z) = single (-i) 1 * expandAt s z := by
  simp only [expandAt_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul,
    reverseEval_T, mul_add, mul_assoc]
def conjugateOrdinate : Series := -polyAtInfinity (hPoly ℤ) - ordinate
theorem expand_affine (s : Series) (w : Chart ℤ) :
    expandAt s (onOverlap w) = polyAtInfinity w.re + polyAtInfinity w.im * s := by
  change reverseEval (toLaurent _) + reverseEval (toLaurent _) * s = _
  rw [LaurentPolynomial.eval₂_toLaurent, LaurentPolynomial.eval₂_toLaurent]
  rfl
theorem expand_product (w : Chart ℤ) :
    expandAt ordinate (onOverlap w) * expandAt conjugateOrdinate (onOverlap w) =
      polyAtInfinity w.norm := by
  rw [←branch_norm, expand_affine, expand_affine]
  congr 1
  simp [branch,conjugateOrdinate]
  ring
def infinitySections (I : Ideal AffineRing) (r s : ℤ) : Submodule ℤ (overlapLattice I) where
  carrier := {z | (r : WithTop ℤ) ≤ (expandAt ordinate z).orderTop ∧
    (s : WithTop ℤ) ≤ (expandAt conjugateOrdinate z).orderTop}
  zero_mem' := by simp
  add_mem' := by
    rintro z w ⟨hz, hz'⟩ ⟨hw, hw'⟩
    exact ⟨by simpa only [Submodule.coe_add, map_add] using
                (le_min hz hw).trans min_orderTop_le_orderTop_add,
      by simpa only [Submodule.coe_add, map_add] using
                (le_min hz' hw').trans min_orderTop_le_orderTop_add⟩
  smul_mem' := by
    rintro c z ⟨hz,hz'⟩
    change _ ≤ (expandAt ordinate (c • (z : Overlap))).orderTop ∧
      _ ≤ (expandAt conjugateOrdinate (c • (z : Overlap))).orderTop
    exact ⟨by simpa only [map_smul] using
              hz.trans (orderTop_le_orderTop_smul c _),
      by simpa only [map_smul] using
              hz'.trans (orderTop_le_orderTop_smul c _)⟩
private theorem lower_bound (a : WithTop ℤ) : ∃ j : ℤ, (j : WithTop ℤ) ≤ a := by
  cases a with
  | top => exact ⟨0, le_top⟩
  | coe a => exact ⟨a, le_rfl⟩
private theorem shift_bound {r i b : ℤ} {s : Series} {z : Overlap}
    (hb : (b : WithTop ℤ) ≤ (expandAt s z).orderTop) (hi : i ≤ b-r) :
    (r : WithTop ℤ) ≤ (expandAt s ((T i : Laurent) • z)).orderTop := by
  rw [expand_shift, orderTop_mul, orderTop_single one_ne_zero]
  calc
    (r : WithTop ℤ) ≤ ((-i+b : ℤ) : WithTop ℤ) := WithTop.coe_le_coe.mpr (by omega)
    _ ≤ _ := by rw [WithTop.coe_add]; exact add_le_add_right hb _
theorem negative_tail (I : Ideal AffineRing) (r s : ℤ) (z : overlapLattice I) :
    ∃ l : ℤ, ∀ i ≤ l, (T i : Laurent) • z ∈ infinitySections I r s := by
  obtain ⟨b,hb⟩ := lower_bound (expandAt ordinate z).orderTop
  obtain ⟨c,hc⟩ := lower_bound (expandAt conjugateOrdinate z).orderTop
  exact ⟨min (b-r) (c-s), fun i hi =>
    ⟨shift_bound hb (hi.trans (min_le_left ..)), shift_bound hc (hi.trans (min_le_right ..))⟩⟩
private theorem two_unit_affine : IsUnit (2 : AffineRing) := by
  simpa only [map_ofNat] using
    ((isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0)).map
      ((algebraMap ℚ[X] AffineRing).comp Polynomial.C))
theorem common_section (I : Ideal AffineRing) (r s : ℤ) :
    ∃ k : ℕ, ∀ (u w : Chart ℤ) (m : ℕ), ChartPair I (k+1) u w m →
      (T (-(m : ℤ)) : Laurent) • onOverlap w ∈
        Set.image (fun z : overlapLattice I ↦ (z : Overlap)) (infinitySections I r s) →
      ∃ f : Chart ℤ, toAffine f ∈ I ∧ f ≠ 0 ∧
        (r : WithTop ℤ) ≤ (expandAt ordinate (onOverlap f)).orderTop ∧
        (s : WithTop ℤ) ≤ (expandAt conjugateOrdinate (onOverlap f)).orderTop := by
  let A := affineSections I
  let B := infinitySections I r s
  let M := overlapLattice I
  let : IsNoetherianRing Laurent :=
    IsLocalization.isNoetherianRing (Submonoid.powers (X : ℤ[X])) Laurent inferInstance
  have : Module.Finite ℤ (M ⧸ (A ⊔ B)) :=
    finite_overlap_quotient A B (positive_tail I) (negative_tail I r s)
  obtain ⟨k,hk⟩ := lift_common_section A B (2 : ℤ)
  refine ⟨k, fun u w m ⟨hu,hw,hu2,hd,_⟩ ⟨b,hb,hbval⟩ => ?_⟩
  obtain ⟨g,hg⟩ := hd
  have hgm : toAffine g ∈ I := by
    apply (I.unit_mul_mem_iff_mem (two_unit_affine.pow (k+1))).mp
    rw [←map_ofNat toAffine 2, ←map_pow, ←map_mul, ←hg, map_sub, map_mul]
    exact I.sub_mem hw (I.mul_mem_left _ hu)
  have ha : onOverlap u ∈ affineLattice I := ⟨u,hu,rfl⟩
  have hgt : onOverlap g ∈ affineLattice I := ⟨g,hgm,rfl⟩
  let a : M := ⟨onOverlap u, affine_mem_overlap ha⟩
  let g' : M := ⟨onOverlap g, affine_mem_overlap hgt⟩
  let t : M := -((T (-(m : ℤ)) : Laurent) • g')
  have he : onOverlap w - (T (m : ℤ) : Laurent) • onOverlap u =
      (2 : ℤ) ^ (k+1) • onOverlap g := by
    have h₁ := congrArg onOverlap hg
    rw [map_sub,onOverlap_x_pow_mul] at h₁
    rw [← onOverlap.map_smul]
    convert h₁ using 2
    simp [zsmul_eq_mul]
  have hdiff : a - b = (2 : ℤ) ^ (1+k) • t := by
    apply Subtype.ext
    change onOverlap u - (b : Overlap) = (2 : ℤ) ^ (1+k) • -((T (-(m:ℤ)) : Laurent) • onOverlap g)
    dsimp only at hbval
    rw [hbval, ←neg_sub, add_comm 1 k, smul_neg, ← smul_comm (T (-(m : ℤ)) : Laurent),
      ←he, smul_sub, smul_smul, ←T_add, neg_add_cancel, T_zero, one_smul]
  obtain ⟨z,⟨a',ha'⟩,_,⟨hzA,hzB⟩,hza,_⟩ :=
    hk 1 ⟨a,ha⟩ ⟨b,hb⟩ t hdiff
  obtain ⟨f,hf,hfz⟩ : (z : Overlap) ∈ affineLattice I := hzA
  obtain ⟨v,_,hva⟩ : (a' : Overlap) ∈ affineLattice I := ha'
  refine ⟨f,hf,?_,hfz.symm ▸ hzB.1,hfz.symm ▸ hzB.2⟩
  intro heq
  apply hu2
  refine ⟨v, onOverlap_injective ?_⟩
  have eq := congrArg (fun y : M ↦ (y : Overlap)) hza
  change onOverlap u = (z : Overlap) + (2 : ℤ)^1 • (a' : Overlap) at eq
  rw [←hfz,heq,map_zero,zero_add,←hva,pow_one,←onOverlap.map_smul] at eq
  simpa [zsmul_eq_mul] using eq
end
end Submission.Obl.Mazur__x13_affine_two_separation
