-- From o098/x0227 at 2d2e165.
-- Adapted from o035/x0177, IntegralDiscriminant.lean at 1ce2afd.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.LevelSaturation
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings.PrimeBaseChange
namespace Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
open Polynomial Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeLevelModularUnit
open scoped Polynomial
noncomputable section
variable (p : ℕ) [hp : Fact p.Prime]
abbrev localizedFiniteChart := atLevel p (primeFiniteJModel p)
abbrev localizedParameter : localizedFiniteChart p :=
  algebraMap (primeFiniteJModel p) _ (algebraMap ℤ[X] (primeFiniteJModel p) X)
private theorem localized_expansions {N : Type*} [CommRing N] (f : atLevel p N →+* CuspSeriesField)
    (g : atLevel p N →+* LevelSeriesField p) (h : ∀ a : N,
      (f (algebraMap N _ a),g (algebraMap N _ a)) ∈ levelSeriesGraph p) (x : atLevel p N) :
    (f x,g x) ∈ levelSeriesGraph p := by
  obtain ⟨n,hn,b,hb⟩ := atLevel_denominator p x
  have hg : (n:LevelSeriesField p) ≠ 0 := by
    rw [← map_intCast (algebraMap (ZMod p) (LevelSeriesField p)) n]
    exact (map_ne_zero_iff _ (algebraMap (ZMod p) _).injective).mpr hn
  have hs : ((n:CuspSeriesField),(n:LevelSeriesField p)) ∈ levelSeriesGraph p := intCast_mem _ n
  apply specializes_of_mul _ _ integerSeries_injective hs hg
  rw [← map_intCast f n,← map_intCast g n,← map_mul,← map_mul,← hb]
  exact h b
/-- Over Z_(p) both ratios are regular on the normalized affine chart.
Their product is p¹² and their restrictions to the two components are
(H,0) and (0,H), where H(j(q)) = Δ(q)^(1−p). -/
theorem integral_discriminant_factors :
    ∃ (j : localizedFiniteChart p →+* functionField p)
      (F : localizedFiniteChart p →+* (ZMod p)[X] × (ZMod p)[X]) (I : Ideal (ZMod p)[X])
      (A B : localizedFiniteChart p) (H : (ZMod p)[X]),
      Function.Injective j ∧ RingHom.ker F = Ideal.span {(p:localizedFiniteChart p)} ∧
      X-X^(p*p) ∈ I ∧ (∀ z, z ∈ F.range ↔ z.2-z.1.comp (X^p) ∈ I) ∧
      j A = inverseDiscriminant p ∧ j B = scaledDiscriminant p ∧ A*B = (p:localizedFiniteChart p)^12 ∧
      F A = (H,0) ∧ F B = (0,H) ∧ aeval (levelJ p) H = levelDeltaRatio p ∧
      F (localizedParameter p) = (X,X^p) := by
  let K := functionField p
  let T := (ZMod p)[X]
  let k (z : (ZMod p)[X]) := aeval (levelJ p) z
  have ki : Function.Injective k := transcendental_iff_injective.mp (levelJ_transcendental p)
  obtain ⟨e,he₀,he₁⟩ := finite_j_field_equiv p
  obtain ⟨w,hw,hw',_⟩ := exists_fricke p
  obtain ⟨r,I,hker,hI,hR,hparam,hExp⟩ := normalized_level_expansions p e he₀ he₁ w hw hw'
  let ι := normalInField p e
  have hι : Function.Injective ι := e.symm.injective.comp Subtype.val_injective
  have hK (n : ℤ) (hn : (n:ZMod p) ≠ 0) : IsUnit (n:K) := by
    have hn₀ : n ≠ 0 := by rintro rfl; simp at hn
    exact (Int.cast_ne_zero.mpr hn₀ : (n:K) ≠ 0).isUnit
  have hT (n : ℤ) (hn : (n:ZMod p) ≠ 0) : IsUnit (n:T × T) := by
    rw [← map_intCast (algebraMap (ZMod p) (T×T)) n]
    exact hn.isUnit.map _
  let j := atLevelLift p ι hK
  let F := atLevelLift p r hT
  let E := (functionField p).subtype
  let E' := E.comp w.toRingHom
  have loc {x : K} (u v : LevelSeriesField p) (hu : (E x,u) ∈ levelSeriesGraph p)
      (hv : (E' x,v) ∈ levelSeriesGraph p) (hx : IsIntegral (finiteJLine p) x) : x ∈ j.range := by
    obtain ⟨n,hn,h⟩ := remove_level_denominator p ι r E E' hker hExp x u v hu hv
      (multiple_in_normalization p e he₀ hx)
    exact mem_atLevelLift_range p hK n (fun hz => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hz)) h
  obtain ⟨ha,hb,hwA,hwB⟩ := discriminant_pair_expansions p w hw hw'
  obtain ⟨hi,hii⟩ := discriminant_ratio_integral p
  have hir : IsIntegral (finiteJLine p) (scaledDiscriminant p) := by
    apply IsIntegral.mul _ hi
    exact (isIntegral_natCast (R := finiteJLine p) p).pow 12
  obtain ⟨A,hA⟩ := loc (x := inverseDiscriminant p) (levelDeltaRatio p) 0 ha (by change ((w (inverseDiscriminant p)).val,0) ∈ _; rwa [hwA]) hii
  obtain ⟨B,hB⟩ := loc (x := scaledDiscriminant p) 0 (levelDeltaRatio p) hb (by change ((w (scaledDiscriminant p)).val,levelDeltaRatio p) ∈ _; rwa [hwB]) hir
  let f := (aeval (R := ZMod p) (levelJ p)).toRingHom
  have hx (z : localizedFiniteChart p) :
      (E (j z),k (F z).1) ∈ levelSeriesGraph p ∧ (E' (j z),k (F z).2) ∈ levelSeriesGraph p := by
    constructor
    · apply localized_expansions p (E.comp j) (f.comp ((RingHom.fst T T).comp F)) _ z
      intro a
      change (E (j _),k (F _).1) ∈ _
      rw [atLevelLift_algebraMap,atLevelLift_algebraMap]
      exact (hExp a).1
    · apply localized_expansions p (E'.comp j) (f.comp ((RingHom.snd T T).comp F)) _ z
      intro a
      change (E' (j _),k (F _).2) ∈ _
      rw [atLevelLift_algebraMap,atLevelLift_algebraMap]
      exact (hExp a).2
  obtain ⟨a,a'⟩ := hx A
  obtain ⟨b,b'⟩ := hx B
  rw [hA] at a a'
  rw [hB] at b b'
  change (E (w _),_) ∈ _ at a' b'
  rw [hwA] at a'
  rw [hwB] at b'
  have hH := specialization_unique _ _ integerSeries_injective a ha
  have H₁ := specialization_unique _ _ integerSeries_injective a' hb
  have H₂ := specialization_unique _ _ integerSeries_injective b hb
  have H₃ := specialization_unique _ _ integerSeries_injective b' ha
  have hj := atLevelLift_injective p ι hK hι
  refine ⟨j,F,I,A,B,(F A).1,hj,atLevelLift_ker p _ _ hker,hI,?_,hA,hB,?_,?_,?_,hH,?_⟩
  · simpa only [F,atLevelLift_range] using hR
  · apply hj
    rw [map_mul,map_pow,map_natCast,hA,hB,inverseDiscriminant,scaledDiscriminant]
    field_simp [fieldUnit_ne_zero p]
  · exact Prod.ext rfl (ki (H₁.trans (map_zero f).symm))
  · exact Prod.ext (ki (H₂.trans (map_zero f).symm)) (ki (H₃.trans hH.symm))
  · exact (atLevelLift_algebraMap p r hT _).trans hparam
end
end Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.LevelCrossings
