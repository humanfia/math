-- Adapted from: here:o024
import Submission.Lib.PrimeChartNormalization
namespace Submission.Lib.CuspTangent
open IsLocalRing
open scoped TensorProduct
noncomputable section
/-- For a local algebra essentially of finite type, vanishing of all tangent vectors
with residue-field coefficients detects formal unramifiedness. -/
theorem formallyUnramified_iff_tangent (A S : Type*) [CommRing A] [CommRing S] [Algebra A S]
    [IsLocalRing S] [Algebra.EssFiniteType A S] :
    Algebra.FormallyUnramified A S ↔ Subsingleton (Derivation A S (ResidueField S)) := by
  let k := ResidueField S
  rw [Algebra.formallyUnramified_iff, ← subsingleton_tensorProduct (R := S),
    ← Module.subsingleton_dual_iff (ResidueField S)]
  let e₁ := LinearMap.liftBaseChangeEquiv (R := S) (M := Ω[S⁄A]) (N := k) k
  let e₂ := KaehlerDifferential.linearMapEquivDerivation A S (M := k)
  exact (e₁.toEquiv.symm.trans e₂.toEquiv).subsingleton_congr
/-- On a relative tangent line a single target germ with nonzero derivative
suffices for the stalk map to be formally unramified. -/
theorem formallyUnramified_of_nonzero_tangent (R A S : Type*)
    [CommRing R] [CommRing A] [CommRing S] [Algebra R A] [Algebra A S] [Algebra R S]
    [IsScalarTower R A S] [IsLocalRing S] [Algebra.EssFiniteType A S]
    (hdim : Module.finrank (ResidueField S) (Derivation R S (ResidueField S)) = 1)
    (v : Derivation R S (ResidueField S)) (a : A) (ha : v (algebraMap A S a) ≠ 0) :
    Algebra.FormallyUnramified A S := by
  have hv : v ≠ 0 := fun h => ha (by simp [h])
  apply (formallyUnramified_iff_tangent A S).mpr
  refine subsingleton_of_forall_eq 0 fun d => ?_
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp hdim (d.restrictScalars R)
  have hc' := Derivation.congr_fun hc (algebraMap A S a)
  have hc0 : c = 0 := (mul_eq_zero.mp (by simpa [smul_eq_mul] using hc')).resolve_right ha
  ext s
  simpa [hc0] using (Derivation.congr_fun hc s).symm
open AlgebraicGeometry CategoryTheory PowerSeries
open Submission.Lib.ModularCuspChart Submission.Lib.ModularPolynomialChart
open scoped PowerSeries
/-- The width-one cusp in the closed fiber. -/
abbrev cuspPoint (n : ℕ) : PrimeSpectrum (chartAlgebra n) :=
  (infinity n).left (closedPoint BaseRing)
abbrev cuspStalk (n : ℕ) := (chart n).left.presheaf.stalk (cuspPoint n)
scoped instance (n : ℕ) : Algebra (chartAlgebra n) (cuspStalk n) :=
  inferInstanceAs (Algebra (chartAlgebra n)
    ((Spec.structureSheaf (CommRingCat.of (chartAlgebra n))).presheaf.stalk (cuspPoint n)))
scoped instance (n : ℕ) : IsLocalization.AtPrime (cuspStalk n) (cuspPoint n).asIdeal :=
  inferInstanceAs (IsLocalization.AtPrime
    ((Spec.structureSheaf (CommRingCat.of (chartAlgebra n))).presheaf.stalk (cuspPoint n))
    (cuspPoint n).asIdeal)
abbrev cuspResidueField (n : ℕ) := ResidueField (cuspStalk n)
private abbrev germ (n : ℕ) := algebraMap (chartAlgebra n) (cuspStalk n)
private abbrev baseToResidue (n : ℕ) : BaseRing →+* cuspResidueField n :=
  (residue (cuspStalk n)).comp ((germ n).comp (algebraMap BaseRing (chartAlgebra n)))
theorem cusp_residue_germ (n : ℕ) (b : chartAlgebra n) :
    residue (cuspStalk n) (germ n b) = baseToResidue n (constantCoeff (b : PowerSeries BaseRing)) := by
  let c := algebraMap BaseRing (chartAlgebra n) (constantCoeff (b : PowerSeries BaseRing))
  change residue (cuspStalk n) (germ n b) = residue (cuspStalk n) (germ n c)
  rw [← sub_eq_zero, ← map_sub, ← map_sub, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (cuspPoint n).asIdeal]
  change constantCoeff ((b : PowerSeries BaseRing) - C (constantCoeff (b : PowerSeries BaseRing)))
    ∈ maximalIdeal BaseRing
  simp
private theorem coeff_one_mul {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    coeff 1 (a*b) = constantCoeff a * coeff 1 b + coeff 1 a * constantCoeff b := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp [coeff_zero_eq_constantCoeff_apply]
/-- Truncation after the linear coefficient, with change of coefficient ring. -/
def firstOrder {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) :
    R⟦X⟧ →+* DualNumber S where
  toFun a := ⟨g (constantCoeff a), g (coeff 1 a)⟩
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp [PowerSeries.coeff_one])
  map_add' a b := TrivSqZeroExt.ext
    (show g (constantCoeff (a+b)) = g (constantCoeff a) + g (constantCoeff b) by simp)
    (show g (coeff 1 (a+b)) = g (coeff 1 a) + g (coeff 1 b) by simp)
  map_mul' a b := TrivSqZeroExt.ext
    (show g (constantCoeff (a*b)) = g (constantCoeff a) * g (constantCoeff b) by simp)
    (show g (coeff 1 (a*b)) = g (constantCoeff a) * g (coeff 1 b) + g (coeff 1 a) * g (constantCoeff b) by
      simp [coeff_one_mul])
private abbrev globalJet (n : ℕ) :=
  (firstOrder (baseToResidue n)).comp (chartAlgebra n).val.toRingHom
private theorem isUnit_globalJet (n : ℕ) (b : (cuspPoint n).asIdeal.primeCompl) :
    IsUnit (globalJet n b.val) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero]
  change baseToResidue n (constantCoeff (b.val : PowerSeries BaseRing)) ≠ 0
  rw [← cusp_residue_germ, ne_eq, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (cuspPoint n).asIdeal]
  exact b.property
/-- The first-order q-expansion extends to all germs at the cusp. -/
def cuspJet (n : ℕ) : cuspStalk n →+* DualNumber (cuspResidueField n) :=
  IsLocalization.lift (isUnit_globalJet n)
theorem cuspJet_germ (n : ℕ) (b : chartAlgebra n) : cuspJet n (germ n b) = globalJet n b :=
  IsLocalization.lift_eq (isUnit_globalJet n) b
theorem cuspJet_fst (n : ℕ) (b : cuspStalk n) : (cuspJet n b).fst = residue (cuspStalk n) b := by
  let F := (TrivSqZeroExt.fstHom (cuspResidueField n) (cuspResidueField n) (cuspResidueField n)).toRingHom.comp (cuspJet n)
  have h : F = residue (cuspStalk n) := by
    apply IsLocalization.ringHom_ext (cuspPoint n).asIdeal.primeCompl
    ext x
    change (cuspJet n (germ n x)).fst = residue (cuspStalk n) (germ n x)
    rw [cuspJet_germ, cusp_residue_germ]
    rfl
  exact RingHom.congr_fun h b
/-- The tangent vector defined by q at the width-one cusp. -/
def cuspTangent (n : ℕ) : Derivation ℤ (cuspStalk n) (cuspResidueField n) :=
  Derivation.mk' (((TrivSqZeroExt.sndHom (cuspResidueField n) (cuspResidueField n)).toAddMonoidHom.comp
    (cuspJet n).toAddMonoidHom).toIntLinearMap) (fun a b => by
      change (cuspJet n (a*b)).snd = a • (cuspJet n b).snd + b • (cuspJet n a).snd
      simp only [map_mul, TrivSqZeroExt.snd_mul, cuspJet_fst, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Algebra.smul_def, ResidueField.algebraMap_eq]
      ring)
/-- On coordinate functions the tangent vector reads the linear coefficient modulo five. -/
theorem cuspTangent_germ (n : ℕ) (b : chartAlgebra n) :
    cuspTangent n (germ n b) = baseToResidue n (coeff 1 (b : PowerSeries BaseRing)) :=
  congrArg TrivSqZeroExt.snd (cuspJet_germ n b)
theorem cuspTangent_parameter (n : ℕ) : cuspTangent n (germ n (parameter n)) = 1 := by
  rw [cuspTangent_germ]
  change baseToResidue n (coeff 1 invJ) = 1
  let j := PowerSeries.map (Int.castRingHom BaseRing) Submission.Lib.PrimeModularPolynomial.jqInt
  have h : invJ * j = PowerSeries.X := invJ_mul_jq
  have hj : constantCoeff j = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, coeff_zero_eq_constantCoeff_apply,
      Submission.Lib.PrimeModularPolynomial.constantCoeff_jqInt, map_one]
  have h0 : constantCoeff invJ = 0 := by
    simpa only [map_mul, hj, mul_one, constantCoeff_X] using congrArg constantCoeff h
  have h1 : coeff 1 invJ = 1 := by
    simpa only [coeff_one_mul, hj, h0, zero_mul, zero_add, mul_one, coeff_one_X] using congrArg (coeff 1) h
  simp [h1]
open Submission.Lib.PrimeChartNormalization
abbrev lineGerm (n : ℕ) : reciprocalLine →+* cuspStalk n :=
  (germ n).comp (lineToChart n).toRingHom
/-- A derivation of a ring containing the image of a rational subring annihilates
that image. Each reduced denominator is a unit already in the subring. -/
private theorem derivation_constants {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (d : Derivation ℤ S M) (f : BaseRing →+* S) (r : BaseRing) : d (f r) = 0 := by
  let q : ℚ := r.val
  have he : (q.den : BaseRing) * r = (q.num : BaseRing) := Subtype.ext q.den_mul_eq_num
  obtain ⟨u, v, huv⟩ := q.isCoprime_num_den
  have hu : IsUnit (q.den : BaseRing) := by
    refine isUnit_iff_exists_inv.mpr ⟨(u : BaseRing) * r + v, ?_⟩
    calc
      _ = u * ((q.den : BaseRing) * r) + v * q.den := by ring
      _ = 1 := by rw [he]; exact_mod_cast huv
  have hd := congrArg d (congrArg f he)
  rw [map_mul, map_natCast, map_intCast, d.leibniz] at hd
  simp only [Derivation.map_natCast, Derivation.map_intCast, smul_zero, add_zero] at hd
  exact (hu.map f).smul_eq_zero.mp (by simpa using hd)
/-- Vanishing on the scalar ring turns a derivation into a relative derivation. -/
private theorem derivation_eq_zero_of_vanishing {A S : Type*} [CommRing A] [CommRing S]
    [Algebra A S] [IsLocalRing S] [Algebra.FormallyUnramified A S]
    (v : Derivation ℤ S (ResidueField S)) (h : ∀ a : A, v (algebraMap A S a) = 0) :
    v = 0 := by
  let v' : Derivation A S (ResidueField S) :=
    { toFun := v
      map_one_eq_zero' := v.map_one_eq_zero
      map_add' := v.map_add
      leibniz' := v.leibniz
      map_smul' a b := by simp [Algebra.smul_def a b, v.leibniz, h] }
  have : Subsingleton (Derivation A S (ResidueField S)) :=
    (KaehlerDifferential.linearMapEquivDerivation A S).surjective.subsingleton
  exact Derivation.ext fun a => Derivation.congr_fun (Subsingleton.elim v' 0) a
/-- When the chart is unramified over its parameter at the cusp, its tangent space
has dimension one. In fact every tangent vector is its value on the parameter times
the q-direction. -/
theorem tangent_finrank_of_unramified_parameter (n : ℕ)
    (h : (lineGerm n).FormallyUnramified) :
    Module.finrank (cuspResidueField n) (Derivation ℤ (cuspStalk n) (cuspResidueField n)) = 1 := by
  have hv : cuspTangent n ≠ 0 := fun hz =>
    one_ne_zero ((cuspTangent_parameter n).symm.trans (Derivation.congr_fun hz _))
  apply (finrank_eq_one_iff_of_ne_zero' _ hv).mpr
  intro w
  let t := germ n (parameter n)
  let c := w t
  let d := w - c • cuspTangent n
  have ht : d t = 0 := by simp [d, c, t, cuspTangent_parameter]
  suffices hd : d = 0 from ⟨c, (sub_eq_zero.mp hd).symm⟩
  let := (lineGerm n).toAlgebra
  have : Algebra.FormallyUnramified reciprocalLine (cuspStalk n) := h
  apply derivation_eq_zero_of_vanishing (A := reciprocalLine) d
  rintro ⟨a, ha⟩
  change d (lineGerm n ⟨a, ha⟩) = 0
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain rfl := Set.mem_singleton_iff.mp hx; exact ht
  | algebraMap r =>
    exact derivation_constants d ((germ n).comp (algebraMap BaseRing (chartAlgebra n))) r
  | add x y hx hy hdx hdy =>
    change d (lineGerm n (⟨x, hx⟩ + ⟨y, hy⟩)) = 0
    rw [map_add, map_add, hdx, hdy, add_zero]
  | mul x y hx hy hdx hdy =>
    change d (lineGerm n (⟨x, hx⟩ * ⟨y, hy⟩)) = 0
    rw [map_mul, d.leibniz, hdx, hdy, smul_zero, smul_zero, add_zero]
/-- If the chart has a tangent line at the cusp, detecting its q-direction
by a target germ proves that the stalk map is formally unramified. -/
theorem unramified_stalk_of_q_direction {p : ℕ} [Fact p.Prime] {A : Over base}
    (f : chart p ⟶ A)
    (hdim : Module.finrank (cuspResidueField p) (Derivation ℤ (cuspStalk p) (cuspResidueField p)) = 1)
    (a : A.left.presheaf.stalk (f.left (cuspPoint p)))
    (ha : cuspTangent p ((f.left.stalkMap (cuspPoint p)).hom a) ≠ 0) :
    (f.left.stalkMap (cuspPoint p)).hom.FormallyUnramified := by
  have : LocallyOfFiniteType (f.left ≫ A.hom) :=
    f.w.symm ▸ Submission.Lib.PrimeChartNormalization.chart_locallyOfFiniteType p
  have : LocallyOfFiniteType f.left := locallyOfFiniteType_of_comp _ A.hom
  let φ := (f.left.stalkMap (cuspPoint p)).hom
  let := φ.toAlgebra
  have hφ : φ.EssFiniteType := LocallyOfFiniteType.stalkMap f.left (cuspPoint p)
  have : Algebra.EssFiniteType _ (cuspStalk p) := hφ
  exact formallyUnramified_of_nonzero_tangent ℤ _ (cuspStalk p) hdim (cuspTangent p) a ha
end
end Submission.Lib.CuspTangent
