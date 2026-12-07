-- Adapted from: here:o048
import Mathlib
namespace Submission.Lib.RationalCurveConstancy.RationalJet
open Polynomial TrivSqZeroExt
open scoped Polynomial nonZeroDivisors
noncomputable section
variable {R A : Type*} [CommRing R] [CommRing A]
/-- Apply a ring map to both components of a dual number. -/
def dualMap (f : R →+* A) : DualNumber R →+* DualNumber A where
  toFun z := (f z.fst, f z.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    change f (x.fst * y.snd + x.snd * y.fst) = _ * _ + _ * _
    simp)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
lemma dualMap_injective (f : R →+* A) (hf : Function.Injective f) :
    Function.Injective (dualMap f) := fun _ _ e =>
  TrivSqZeroExt.ext (hf (congrArg fst e)) (hf (congrArg snd e))
abbrev stationary (R : Type*) [CommRing R] : R →+* DualNumber R := inlHom R R
abbrev reduction (R : Type*) [CommRing R] : DualNumber R →+* R := (fstHom R R R).toRingHom
/-- The first Taylor polynomial at the varying point of the affine line. -/
def polyJet (R : Type*) [CommRing R] : R[X] →+* DualNumber R[X] where
  toFun p := (p, p.derivative)
  map_zero' := TrivSqZeroExt.ext rfl (map_zero _)
  map_one' := TrivSqZeroExt.ext rfl derivative_one
  map_add' p q := TrivSqZeroExt.ext rfl (map_add _ _ _)
  map_mul' p q := TrivSqZeroExt.ext rfl (by
    change (p * q).derivative = p * q.derivative + p.derivative * q
    simp [derivative_mul, add_comm])
variable (K : Type*) [Field K]
abbrev inclPoly := algebraMap K[X] (RatFunc K)
/-- Extension of the Taylor map to fractions, using that a nonzero polynomial has invertible
constant component at the generic point. -/
def jet : RatFunc K →+* DualNumber (RatFunc K) :=
  IsLocalization.lift (M := K[X]⁰) (g := (dualMap (inclPoly K)).comp (polyJet K)) fun p =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr <| isUnit_iff_ne_zero.mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp p.2))
lemma jet_poly (p : K[X]) : jet K (inclPoly K p) = (inclPoly K p, inclPoly K p.derivative) :=
  IsLocalization.lift_eq ..
lemma fst_jet (x : RatFunc K) : (jet K x).fst = x := by
  suffices (reduction _).comp (jet K) = RingHom.id _ from DFunLike.congr_fun this x
  apply IsLocalization.ringHom_ext K[X]⁰
  apply RingHom.ext
  intro p
  exact congrArg fst (jet_poly K p)
/-- Quotient rule, with the numerator and denominator in reduced form. -/
lemma snd_jet (x : RatFunc K) : (jet K x).snd = inclPoly K
    (x.num.derivative * x.denom - x.num * x.denom.derivative) / inclPoly K (x.denom ^ 2) := by
  let P := inclPoly K
  have hd : P x.denom ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr x.denom_ne_zero
  have he : x * P x.denom = P x.num := (eq_div_iff hd).mp x.num_div_denom.symm
  have h := congrArg snd (congrArg (jet K) he)
  rw [map_mul, jet_poly, jet_poly] at h
  change (jet K x).fst * P x.denom.derivative + (jet K x).snd * P x.denom = P x.num.derivative at h
  rw [fst_jet] at h
  change _ = P _ / P _
  rw [map_pow, eq_div_iff (pow_ne_zero 2 hd), map_sub, map_mul, map_mul, ← he]
  linear_combination (P x.denom) * h
private theorem derivatives_eq_zero {x : RatFunc K} (hx : (jet K x).snd = 0) :
    x.num.derivative = 0 ∧ x.denom.derivative = 0 := by
  have hd' : inclPoly K (x.denom ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (pow_ne_zero _ x.denom_ne_zero)
  rw [snd_jet, div_eq_zero_iff] at hx
  have h := sub_eq_zero.mp ((map_eq_zero_iff _ (IsFractionRing.injective ..)).mp (hx.resolve_right hd'))
  have ha : x.num ∣ x.num.derivative := x.isCoprime_num_denom.dvd_of_dvd_mul_right
    (h ▸ dvd_mul_right x.num x.denom.derivative)
  have hb : x.denom ∣ x.denom.derivative := x.isCoprime_num_denom.symm.dvd_of_dvd_mul_left
    (h ▸ dvd_mul_left x.denom x.num.derivative)
  have kill (p : K[X]) (hp : p ∣ p.derivative) : p.derivative = 0 := by
    by_cases h0 : p = 0
    · simp [h0]
    exact eq_zero_of_dvd_of_degree_lt hp (degree_derivative_lt h0)
  exact ⟨kill _ ha, kill _ hb⟩
/-- Constants are the kernel of differentiation in one rational variable in characteristic zero. -/
theorem constant_of_snd_jet_eq_zero [CharZero K] {x : RatFunc K} (hx : (jet K x).snd = 0) :
    x ∈ (RatFunc.C : K →+* RatFunc K).range := by
  obtain ⟨ha, hb⟩ := derivatives_eq_zero K hx
  refine ⟨x.num.coeff 0 / x.denom.coeff 0, ?_⟩
  rw [map_div₀, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C,
    ← eq_C_of_derivative_eq_zero ha, ← eq_C_of_derivative_eq_zero hb,
    x.num_div_denom]
/-- Substitution of the p-th power of the variable, fixing the coefficient field. -/
def substitutePower (p : ℕ) (hp : 0 < p) : RatFunc K →+* RatFunc K :=
  IsFractionRing.lift (g := (inclPoly K).comp (expand K p).toRingHom)
    ((IsFractionRing.injective K[X] (RatFunc K)).comp (expand_injective hp))
private lemma substitutePower_poly (p : ℕ) (hp : 0 < p) (f : K[X]) :
    substitutePower K p hp (inclPoly K f) = inclPoly K (expand K p f) :=
  IsFractionRing.lift_algebraMap _ _
lemma substitutePower_C (p : ℕ) (hp : 0 < p) (c : K) :
    substitutePower K p hp (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_C, substitutePower_poly, expand_C]
/-- Sum of the degrees in the reduced expression of a rational function. -/
def height (x : RatFunc K) := x.num.natDegree + x.denom.natDegree
private lemma constant_of_height_zero {x : RatFunc K} (h : height K x = 0) :
    x ∈ (RatFunc.C : K →+* RatFunc K).range := by
  obtain ⟨ha,hb⟩ := Nat.add_eq_zero_iff.mp h
  refine ⟨x.num.coeff 0 / x.denom.coeff 0, ?_⟩
  rw [map_div₀, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C,
    ← eq_C_of_natDegree_eq_zero ha, ← eq_C_of_natDegree_eq_zero hb, x.num_div_denom]
/-- In positive characteristic a stationary rational function descends along t ↦ t^p.
The preimage of a nonconstant function has strictly smaller height. -/
theorem smaller_preimage (p : ℕ) [CharP K p] (hp : p.Prime) {x : RatFunc K}
    (hx : (jet K x).snd = 0) : ∃ y, substitutePower K p hp.pos y = x ∧
      (x ∉ (RatFunc.C : K →+* RatFunc K).range → height K y < height K x) := by
  classical
  obtain ⟨hn,hd⟩ := derivatives_eq_zero K hx
  let a := contract p x.num
  let b := contract p x.denom
  have ha : expand K p a = x.num := expand_contract p hn hp.ne_zero
  have hb : expand K p b = x.denom := expand_contract p hd hp.ne_zero
  have hb0 : b ≠ 0 := fun h => x.denom_ne_zero <| hb.symm.trans (by rw [h, map_zero])
  let y := inclPoly K a / inclPoly K b
  refine ⟨y, ?_, ?_⟩
  · change substitutePower K p hp.pos (_ / _) = _
    rw [map_div₀, substitutePower_poly, substitutePower_poly, ha, hb, x.num_div_denom]
  intro h
  have hx0 : x ≠ 0 := fun e => h ⟨0, (map_zero _).trans e.symm⟩
  have ha0 : a ≠ 0 := fun e => x.num_ne_zero hx0 <| ha.symm.trans (by rw [e, map_zero])
  have hy : height K y ≤ a.natDegree + b.natDegree := Nat.add_le_add
    (natDegree_le_of_dvd (RatFunc.num_div_dvd a hb0) ha0)
    (natDegree_le_of_dvd (RatFunc.denom_div_dvd a b) hb0)
  have eq : height K x = (a.natDegree + b.natDegree) * p := by
    change x.num.natDegree + x.denom.natDegree = _
    rw [← ha, ← hb, natDegree_expand, natDegree_expand, Nat.add_mul]
  have hpos : 0 < a.natDegree + b.natDegree := by
    by_contra! hz
    exact h (constant_of_height_zero K (by rw [eq, Nat.eq_zero_of_le_zero hz, zero_mul]))
  rw [eq]
  exact hy.trans_lt <| by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hpos
variable [DecidableEq (RatFunc K)]
abbrev O := (RatFunc.inftyValuation K).valuationSubring
/-- The derivative of a regular function at infinity vanishes there. -/
theorem derivative_small (x : O K) : RatFunc.inftyValuation K (jet K x.val).snd < 1 := by
  let a := x.val
  by_cases hz : (jet K a).snd = 0
  · rw [show x.val = a from rfl, hz, map_zero]; exact zero_lt_one
  have ha : a ≠ 0 := by intro ha0; simp [ha0] at hz
  have hle : a.num.natDegree ≤ a.denom.natDegree := by
    have hx : RatFunc.inftyValuation K a ≤ 1 := x.2
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero _ ha, WithZero.exp_le_one_iff,
      RatFunc.intDegree, sub_nonpos, Int.ofNat_le] at hx
    exact hx
  let b := a.num.derivative * a.denom - a.num * a.denom.derivative
  have hb : b ≠ 0 := by intro h; apply hz; rw [snd_jet]; change inclPoly K b / _ = 0; simp [h]
  have hb' : inclPoly K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr hb
  have hq : inclPoly K (a.denom ^ 2) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr
    (pow_ne_zero _ a.denom_ne_zero)
  have hdeg : b.degree < (a.denom ^ 2).degree := by
    have hnd : a.num.degree ≤ a.denom.degree := by
      rw [degree_eq_natDegree (a.num_ne_zero ha), degree_eq_natDegree a.denom_ne_zero]
      exact_mod_cast hle
    rw [pow_two, degree_mul]
    apply (degree_sub_le ..).trans_lt
    refine max_lt ?_ ?_
    · rw [degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr a.denom_ne_zero)
        ((degree_derivative_lt (a.num_ne_zero ha)).trans_le hnd)
    · rw [degree_mul]
      exact (add_le_add_left hnd _).trans_lt (WithBot.add_lt_add_left (degree_ne_bot.mpr a.denom_ne_zero)
        (degree_derivative_lt a.denom_ne_zero))
  have hn := natDegree_lt_natDegree hb hdeg
  change RatFunc.inftyValuation K (jet K a).snd < 1
  rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_ne_zero _ hz, WithZero.exp_lt_one_iff,
    snd_jet, RatFunc.intDegree_div hb' hq, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  omega
/-- Restriction of the Taylor map to the valuation ring at infinity. -/
def jetAtInfinity : O K →+* DualNumber (O K) := by
  let j (x : O K) : DualNumber (O K) := (x, ⟨(jet K x.val).snd, (derivative_small K x).le⟩)
  let ι := dualMap (O K).subtype
  have hi : Function.Injective ι := dualMap_injective (O K).subtype Subtype.val_injective
  have hj (x : O K) : ι (j x) = jet K x.val := TrivSqZeroExt.ext (fst_jet K _).symm rfl
  exact
    { toFun := j
      map_zero' := hi (by rw [map_zero ι, hj]; exact map_zero _)
      map_one' := hi (by rw [map_one ι, hj]; exact map_one _)
      map_add' := fun x y => hi <| (hj _).trans <| (map_add (jet K) x.val y.val).trans <|
        (congrArg₂ (· + ·) (hj x).symm (hj y).symm).trans (ι.map_add' _ _).symm
      map_mul' := fun x y => hi <| (hj _).trans <| (map_mul (jet K) x.val y.val).trans <|
        (congrArg₂ (· * ·) (hj x).symm (hj y).symm).trans (ι.map_mul' _ _).symm }
lemma dualMap_jetAtInfinity (x : O K) :
    dualMap (O K).subtype (jetAtInfinity K x) = jet K x.val :=
  TrivSqZeroExt.ext (fst_jet K _).symm rfl
lemma residue_snd_jetAtInfinity (x : O K) :
    IsLocalRing.residue (O K) (jetAtInfinity K x).snd = 0 :=
  (IsLocalRing.residue_eq_zero_iff _).mpr ((RatFunc.inftyValuation K).mem_maximalIdeal_iff.mpr
    (derivative_small K x))
lemma polynomial_eq_zero_of_residue_eq_zero {p : K[X]} {o : O K}
    (he : inclPoly K p = o.val) (hz : IsLocalRing.residue (O K) o = 0) : p = 0 := by
  by_contra hp
  have h := (RatFunc.inftyValuation K).mem_maximalIdeal_iff.mp ((IsLocalRing.residue_eq_zero_iff _).mp hz)
  rw [← he, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial _ hp,
    WithZero.exp_lt_one_iff] at h
  omega
end
end Submission.Lib.RationalCurveConstancy.RationalJet
