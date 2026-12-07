import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IsogenyGoodModel
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.SmoothJetChart
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.FiniteKernelJets
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.TangentIsogeny
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
open IsLocalRing AlgebraicGeometry CategoryTheory MonObj GrpObj
open Submission.Lib.PointedAlbanese Kummer InfinitesimalIndices TangentCoordinates
noncomputable section
variable (ℓ : ℕ) [hp : Fact ℓ.Prime]
local notation "R" => (primeLocalRing ℓ)
/-- The rational prime is a uniformizer in its valuation ring. -/
theorem maximalIdeal_primeLocalRing : maximalIdeal R = Ideal.span {(ℓ : R)} := by
  let v := Rat.padicValuation ℓ
  have hv : v (ℓ : ℚ) = WithZero.exp (-1) := Rat.padicValuation_self ℓ
  have : v.IsNontrivial := ⟨ℓ, hv ▸ WithZero.exp_ne_zero, by
    rw [hv, ← WithZero.exp_zero, ne_eq, WithZero.exp_injective.eq_iff]; decide⟩
  apply Valuation.IsUniformizer.is_generator (v := v)
  rw [Valuation.IsUniformizer.iff,
    Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (Rat.surjective_padicValuation ℓ)]
  exact hv
/-- Reduction of rational numbers integral at ℓ has exactly the prime residue field. -/
def primeResidueEquiv : ZMod ℓ ≃+* ResidueField R := by
  have : CharP (ResidueField R) ℓ := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast (residue R)]
    exact (residue_eq_zero_iff _).mpr ((maximalIdeal_primeLocalRing ℓ).symm ▸
      Ideal.subset_span (Set.mem_singleton (ℓ : R))))
  let t := ZMod.castHom (dvd_refl ℓ) (ResidueField R)
  apply RingEquiv.ofBijective t
  refine ⟨t.injective, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := residue_surjective y
  have hd : ¬ ℓ ∣ x.val.den := Rat.padicValuation_le_one_iff.mp x.prop
  have hd' : (x.val.den : ResidueField R) ≠ 0 := (CharP.cast_eq_zero_iff _ ℓ _).not.mpr hd
  refine ⟨(x.val.num : ZMod ℓ)/(x.val.den : ZMod ℓ), ?_⟩
  rw [map_div₀, map_intCast, map_natCast, div_eq_iff hd', ← map_natCast (residue R),
    ← map_intCast (residue R), ← map_mul]
  exact congrArg (residue R) (Subtype.ext (Rat.mul_den_eq_num x.val).symm)
/-- Integer localization at the prime realizes the same subring of ℚ. -/
theorem isLocalization_primeLocalRing (I : Ideal ℤ) [I.IsPrime] (hI : I = Ideal.span {(ℓ : ℤ)}) :
    IsLocalization.AtPrime R I := by
  have mem (z : ℤ) : z ∈ I ↔ (ℓ : ℤ) ∣ z := by rw [hI, Ideal.mem_span_singleton]
  apply (isLocalization_iff I.primeCompl R).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have hm : a.val ∉ I := a.prop
    have ha : ¬ (ℓ : ℤ) ∣ a.val := (mem _).not.mp hm
    apply (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (Rat.padicValuation ℓ))).mpr
    exact Int.padicValuation_eq_one_iff.mpr ha
  · intro x
    have hd : ¬ ℓ ∣ x.val.den := Rat.padicValuation_le_one_iff.mp x.prop
    refine ⟨⟨x.val.num, ⟨x.val.den, fun h ↦ hd ?_⟩⟩, ?_⟩
    · change (x.val.den : ℤ) ∈ I at h
      rw [hI, Ideal.mem_span_singleton] at h
      exact_mod_cast h
    · exact Subtype.ext (Rat.mul_den_eq_num x.val)
  · intro x y he
    refine ⟨1, ?_⟩
    have h : (x : ℚ) = (y : ℚ) := congrArg Subtype.val he
    exact congrArg (fun z : ℤ ↦ (1 : ℤ)*z) (Int.cast_injective (α := ℚ) h)
variable (A B : AbelianScheme (Spec (.of (primeLocalRing ℓ))))
/-- Each non-étale integral isogeny contributes ℓ to its tangent index. -/
theorem prime_dvd_isogeny_tangent_index (f : A.group.X ⟶ B.group.X) [IsMonHom f]
    [AlgebraicGeometry.IsFinite f.left] [Surjective f.left] (h : ¬ Etale f.left) :
    ℓ ∣ (mapJets R f).range.index := by
  have := primeLocalRing_dvr ℓ
  have := A.smooth
  have := B.smooth
  have := A.commutative
  have := B.commutative
  have := flat_finite_isogeny R A B f
  have : LocallyOfFiniteType (f.left ≫ B.group.X.hom) := f.w.symm ▸ inferInstance
  have := locallyOfFiniteType_of_comp f.left B.group.X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian B.group.X.hom
  exact residue_prime_dvd_index_of_not_etale ℓ hp.out (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    (maximalIdeal_primeLocalRing ℓ) h (integral_tangent_injective A B f)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian
