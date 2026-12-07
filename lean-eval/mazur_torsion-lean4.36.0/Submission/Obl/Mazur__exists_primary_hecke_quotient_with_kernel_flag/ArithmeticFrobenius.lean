import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ResidualFlag.FiniteReduction
import Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.PointTransport
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFrobenius
open NumberField IsDedekindDomain IsLocalRing
open ResidualFlag
noncomputable section
variable {E : Type} [Field E] [NumberField E] (Q : HeightOneSpectrum (𝓞 E))
abbrev O := localInteger E Q
abbrev k := ResidueField (O Q)
abbrev r := (rationalPrime E Q).val
local instance prime : Fact (r Q).Prime := ⟨(rationalPrime E Q).property⟩
theorem char_residue : CharP (k Q) (r Q) := by
  apply (CharP.charP_iff_prime_eq_zero (rationalPrime E Q).property).mpr
  rw [← map_natCast (residue (O Q))]
  apply (residue_eq_zero_iff _).mpr
  rw [← map_natCast (algebraMap (𝓞 E) (O Q))]
  apply (IsLocalization.AtPrime.to_map_mem_maximal_iff (O Q) Q.asIdeal _).mpr
  simpa only [map_natCast, r, rationalPrime] using
    (Ideal.mem_under ℤ Q.asIdeal).mp (Q.asIdeal.under ℤ).absNorm_mem
attribute [local instance] char_residue
local instance residueAlgebra : Algebra (ZMod (r Q)) (k Q) := ZMod.algebra _ _
/-- A model over any presentation of the rational local base can be
evaluated on the valuation ring of the division field. -/
def baseMap (R : Type) [CommRing R] [IsLocalization.AtPrime R (Q.asIdeal.under ℤ)] : R →+* O Q :=
  IsLocalization.map (O Q) (algebraMap ℤ (𝓞 E)) (M := (Q.asIdeal.under ℤ).primeCompl)
    (T := Q.asIdeal.primeCompl) (fun _ hx ↦ hx)
omit [NumberField E] in
theorem comp_eq {R T : Type} [CommRing R] [CommRing T]
    [IsLocalization.AtPrime R (Q.asIdeal.under ℤ)] (f g : R →+* T) : f = g :=
  IsLocalization.ringHom_ext (Q.asIdeal.under ℤ).primeCompl (RingHom.ext_int _ _)
variable {g : Gal(E/ℚ)} (hg : IsArithFrobAt ℤ g Q.asIdeal)
include hg in
private theorem maps_complement : Q.asIdeal.primeCompl ≤
    Q.asIdeal.primeCompl.comap (MulSemiringAction.toAlgHom ℤ (𝓞 E) g).toRingHom := by
  intro x hx
  change (MulSemiringAction.toAlgHom ℤ (𝓞 E) g) x ∉ Q.asIdeal
  change x ∉ Q.asIdeal.comap _
  rw [hg.comap_eq]
  exact hx
def lift : O Q →+* O Q := IsLocalization.map (O Q) _ (maps_complement Q hg)
theorem lift_generic : (algebraMap (O Q) E).comp (lift Q hg) =
    g.toRingHom.comp (algebraMap (O Q) E) := by
  apply IsLocalization.ringHom_ext Q.asIdeal.primeCompl
  apply RingHom.ext
  intro x
  change (algebraMap (O Q) E) (IsLocalization.map (O Q) _ _ (algebraMap (𝓞 E) (O Q) x)) = _
  rw [IsLocalization.map_eq]
  rfl
theorem lift_residue : (residue (O Q)).comp (lift Q hg) =
    (FiniteField.frobeniusAlgHom (ZMod (r Q)) (k Q)).toRingHom.comp (residue (O Q)) := by
  apply RingHom.ext
  intro x
  have h := local_frobenius_reduction E Q g hg x (lift Q hg x) (DFunLike.congr_fun (lift_generic Q hg) x)
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    FiniteField.frobeniusAlgHom_apply, ZMod.card] using h
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag.ArithmeticFrobenius
