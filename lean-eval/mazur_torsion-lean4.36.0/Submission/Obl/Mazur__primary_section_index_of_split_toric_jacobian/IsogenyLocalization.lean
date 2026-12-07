import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.SinglePrimeIsogeny
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.KummerFiber
import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.UnramifiedPowerClass
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open Submission.Obl.Mazur__isogeny_chain_of_geometric_kernel_flag.Isogeny (etale_isogeny)
open AlgebraicGeometry CategoryTheory MonObj GrpObj Submission.Lib.PointedAlbanese
open Submission.Lib.EisensteinWeakDescent.RationalKummer
open scoped WithZero
noncomputable section
universe u
variable {K : Type u} [Field K] (D : Type u) [CommRing D] [Algebra K D]
  {X Y : Over (Spec (.of K))} [GrpObj X] [GrpObj Y] [IsCommMonObj Y]
  (h : X ⟶ Y) [IsMonHom h]
/-- The localization map on isogeny cokernels, given by evaluation on a test algebra. -/
def cokernelRestriction : ((Over.mk (𝟙 (Spec (.of K))) ⟶ Y) ⧸ (rationalMap h).range) →*
    ((test K D ⟶ Y) ⧸ (testGroupMap h D).range) := by
  let π : test K D ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk (test K D).hom
  let e : (Over.mk (𝟙 (Spec (.of K))) ⟶ Y) →* (test K D ⟶ Y) := {
    toFun b := π ≫ b
    map_one' := comp_one _
    map_mul' _ _ := MonObj.comp_mul .. }
  refine QuotientGroup.map _ _ e ?_
  rintro b ⟨y,rfl⟩
  refine ⟨π ≫ y, ?_⟩
  change (π ≫ y) ≫ h = π ≫ y ≫ h
  exact Category.assoc π y h
theorem cokernelRestriction_ker (b : Over.mk (𝟙 (Spec (.of K))) ⟶ Y) :
    QuotientGroup.mk b ∈ (cokernelRestriction D h).ker ↔ Nonempty (fiberPoints h b D) := by
  change (QuotientGroup.mk (sectionAt b D) : _ ⧸ (testGroupMap h D).range) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  exact ⟨fun ⟨x,e⟩ ↦ ⟨x,e⟩, fun ⟨x⟩ ↦ ⟨x.val,x.prop⟩⟩
attribute [local instance] AbelianScheme.commutative
variable (A B : AbelianScheme (Spec (.of ℚ))) (h : A.group ⟶ B.group)
  [AlgebraicGeometry.IsFinite h.hom.hom.left] [Surjective h.hom.hom.left]
  {n : ℕ} [NeZero n] {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] [IsGalois ℚ L]
  (χ : (geometricMap h.hom.hom L).ker ≃* rootsOfUnity n L) (hc : IsCyclotomic h.hom.hom χ)
  {p : ℕ} (hp : p.Prime) (hg : GoodAway A p) (F : Type) [Field F] [CharZero F]
include hc hp hg in
/-- Over any extension in which the level prime remains a uniformizer, the
kernel on isogeny cokernels embeds in the image of the rational roots of unity. -/
theorem localization_kernel_embeds (v : Valuation F ℤᵐ⁰) (hv : v (p : F) = WithZero.exp (-1)) :
    ∃ d : (cokernelRestriction F h.hom.hom).ker →* (signClass n).range,
      Function.Injective d := by
  have := A.smooth
  have := etale_isogeny A B h
  obtain ⟨δ, hδ, hr⟩ := isogeny_cokernel_embeds h.hom.hom χ hc
  let ρ := cokernelRestriction F h.hom.hom
  let d := δ.comp ρ.ker.subtype
  have hs (z : ρ.ker) : d z ∈ (signClass n).range := by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective z.val
    have hx : Nonempty (fiberPoints h.hom.hom b F) :=
      (cokernelRestriction_ker F h.hom.hom b).mp (hb ▸ z.prop)
    obtain ⟨a, ha⟩ := exists_representative h.hom.hom χ hc b
      (Submission.Lib.AbelianTorsionPoints.lift_geometric_points_of_surjective h.hom.hom
        (pointDomain ℚ L).hom (extend L b))
    change δ z.val ∈ _
    rw [← hb, hr b a ha]
    exact sign_of_unramified_power v hv hp a (admissible_of_represents A B h χ hc hg ha)
      ((ha.lift_iff_power hc).mp hx)
  exact ⟨d.codRestrict _ hs, fun _ _ e ↦ Subtype.ext (hδ (congrArg Subtype.val e))⟩
include hc hp hg in
/-- The global cokernel index divides the local cokernel index times the
rational kernel size, including the real sign in dyadic degree. -/
theorem index_dvd_local_index (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] (hπ : Irreducible (p : R)) :
    (rationalMap h.hom.hom).range.index ∣
      Nat.card (rationalMap h.hom.hom).ker * (testGroupMap h.hom.hom F).range.index := by
  let ρ := cokernelRestriction F h.hom.hom
  obtain ⟨d, hd⟩ := localization_kernel_embeds A B h χ hc hp hg F
    ((IsDiscreteValuationRing.maximalIdeal R).valuation F) (valuation_of_prime_uniformizer R F p hπ)
  obtain ⟨e⟩ := rational_kernel_equiv h.hom.hom χ hc
  have hsign := Subgroup.card_dvd_of_surjective (signClass n).rangeRestrict_surjective
  have hk : Nat.card ρ.ker ∣ Nat.card (rationalMap h.hom.hom).ker :=
    (Nat.card_congr e.toEquiv).symm ▸ (Subgroup.card_dvd_of_injective d hd).trans hsign
  rw [Subgroup.index_eq_card, ← Subgroup.card_ker_mul_card_range ρ]
  exact Nat.mul_dvd_mul hk (Subgroup.card_subgroup_dvd_card ρ.range)
include hc in
/-- Over the comparison field the local kernel consists of its nth roots of unity. -/
theorem local_kernel_card : Nat.card (testGroupMap h.hom.hom F).ker = Nat.card (rootsOfUnity n F) := by
  have := etale_isogeny A B h
  obtain ⟨κ, _⟩ := exists_cyclotomicKernel χ hc
  exact Nat.card_congr (κ.root F).symm.toEquiv
include hc hp hg in
/-- Each cyclotomic layer costs a factor of at most n when comparing the
global and local cokernel-to-kernel ratios. -/
theorem ratio_le_local_ratio (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Algebra R F] [IsFractionRing R F] (hπ : Irreducible (p : R))
    [(testGroupMap h.hom.hom F).range.FiniteIndex] :
    ((rationalMap h.hom.hom).range.index : ℚ) / Nat.card (rationalMap h.hom.hom).ker ≤
      n * ((testGroupMap h.hom.hom F).range.index / (Nat.card (testGroupMap h.hom.hom F).ker : ℚ)) := by
  obtain ⟨hf, _, _⟩ := single_prime_isogeny_index A B h χ hc hp hg
  have hk := local_kernel_card A B h χ hc F
  have hpos : 0 < Nat.card (testGroupMap h.hom.hom F).ker := hk ▸ Nat.card_pos
  have H := Nat.le_of_dvd (Nat.mul_pos Nat.card_pos (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero))
    (index_dvd_local_index A B h χ hc hp hg F R hπ)
  apply le_trans (b := ((testGroupMap h.hom.hom F).range.index : ℚ))
  · apply (div_le_iff₀ (by exact_mod_cast Nat.card_pos (α := (rationalMap h.hom.hom).ker))).mpr
    exact_mod_cast Nat.mul_comm _ _ ▸ H
  · rw [← mul_div_assoc]
    apply (le_div_iff₀ (by exact_mod_cast hpos)).mpr
    have hl : Nat.card (testGroupMap h.hom.hom F).ker ≤ n := hk ▸ card_rootsOfUnity F n
    exact_mod_cast (Nat.mul_le_mul_left (testGroupMap h.hom.hom F).range.index hl).trans_eq (Nat.mul_comm _ _)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
