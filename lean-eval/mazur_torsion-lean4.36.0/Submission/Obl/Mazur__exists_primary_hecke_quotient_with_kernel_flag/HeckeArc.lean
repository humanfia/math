import Submission.Lib.PrimeEisensteinQuotient
import Submission.Lib.HeckePrimeIndex
import Submission.Lib.PrimeChartNormalization
import Submission.Lib.ValuativeHomExtension
import Submission.Lib.SmoothCurveExtension.CurveExtension
import Submission.Lib.SmoothCurveExtension.CurveStalk
namespace Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
open AlgebraicGeometry CategoryTheory Limits MonObj PowerSeries
open Submission.Lib.HeckeCuspDisk Submission.Lib.ModularCuspChart
open Submission.Lib.PrimeModularPolynomial Submission.Lib.PointedAlbanese
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.PrimeEisensteinQuotient
open scoped PowerSeries
noncomputable section
abbrev complexDiskQ := testScheme ((C (R := ℂ)).comp (Rat.castHom ℂ))
abbrev arcQ (p : ℕ) (m : ℕ+) (w : ℂ) := genericArc (branchArc complexEmbedding p m m.pos.ne' w)
/-- Composition of monomial substitutions in a formal parameter. -/
theorem branch_comp_substitution {R : Type*} [CommRing R] (e : R →+* ℂ)
    (k m : ℕ+) (w z : ℂ) :
    (branch (RingHom.id ℂ) k k.pos.ne' w).comp (branch e m m.pos.ne' z) =
      branch e (k * m : ℕ+) (k * m).pos.ne' (z * w ^ (m : ℕ)) := by
  ext f i
  rw [RingHom.comp_apply]
  by_cases hd : (k : ℕ) * m ∣ i
  · obtain ⟨j, rfl⟩ := hd
    rw [show (k : ℕ) * m * j = (↑(k*m) : ℕ) * j from rfl, coeff_branch_mul e]
    change coeff ((k : ℕ) * m * j) _ = _
    rw [Nat.mul_assoc, coeff_branch_mul, coeff_branch_mul, RingHom.id_apply, pow_mul, mul_pow]
    ring
  · have hkm : ¬(↑(k*m) : ℕ) ∣ i := hd
    rw [coeff_branch_of_not_dvd e _ _ _ _ hkm]
    by_cases hk : (k : ℕ) ∣ i
    · obtain ⟨j, rfl⟩ := hk
      have hm : ¬(m : ℕ) ∣ j := fun h ↦ hd (Nat.mul_dvd_mul_left _ h)
      rw [coeff_branch_mul, RingHom.id_apply, coeff_branch_of_not_dvd e _ _ _ _ hm, mul_zero]
    · exact coeff_branch_of_not_dvd _ _ _ _ _ hk
def reparametrize (k : ℕ+) (w : ℂ) : complexDiskQ ⟶ complexDiskQ :=
  testMap (branch (RingHom.id ℂ) k k.pos.ne' w)
    (RingHom.ext fun r ↦ branch_C (RingHom.id ℂ) k k.pos.ne' w (r : ℂ))
/-- The projection of a rational cusp arc to the integral chart recovers
the original arc. -/
theorem genericArc_fst {p : ℕ} (a : testScheme (diskBaseMap complexEmbedding) ⟶ chart p) :
    (genericArc a).left ≫ pullback.fst (chart p).hom genericInclusion = a.left := by
  simp [genericArc, Adjunction.homEquiv_unit]
theorem reparametrize_arcQ (p : ℕ) (k m : ℕ+) (w z : ℂ) :
    reparametrize k w ≫ arcQ p m z = arcQ p (k * m) (z * w ^ (m : ℕ)) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change ((reparametrize k w).left ≫ _) ≫ _ = _
    rw [Category.assoc, genericArc_fst, genericArc_fst]
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, Spec.map_inj]
    apply CommRingCat.hom_ext
    change ((branch _ _ _ _).comp ((branch _ _ _ _).comp _)) = _
    rw [← RingHom.comp_assoc, branch_comp_substitution]
    rfl
  · exact (Over.w (reparametrize k w ≫ arcQ p m z)).trans (Over.w _).symm
/-- Every arc with nonzero phase is dominant on the rational chart. -/
theorem arcQ_dominant (p : ℕ) (m : ℕ+) {w : ℂ} (hw : w ≠ 0) :
    IsDominant (arcQ p m w).left := by
  have := Submission.Lib.PrimeChartNormalization.baseRing_isDiscreteValuationRing
  have : IsOpenImmersion genericInclusion :=
    Submission.Lib.ValuativeHomExtension.isOpenImmersion_dvr_generic BaseRing ℚ
  let i := pullback.fst (chart p).hom genericInclusion
  have : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))
  let e := (branch complexEmbedding m m.pos.ne' w).comp (chartAlgebra p).val.toRingHom
  have hi : Function.Injective e := by
    intro f g he
    apply Subtype.ext
    apply PowerSeries.ext
    intro j
    have h := congrArg (coeff ((m : ℕ) * j)) he
    change coeff _ (branch complexEmbedding m m.pos.ne' w f.val) = coeff _ (branch complexEmbedding m m.pos.ne' w g.val) at h
    rw [coeff_branch_mul, coeff_branch_mul] at h
    exact (Rat.cast_injective.comp Subtype.val_injective) (mul_left_cancel₀ (pow_ne_zero _ hw) h)
  have he : DenseRange (Spec.map (CommRingCat.ofHom e)) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp hi).le.trans bot_le)
  have hd : DenseRange ((arcQ p m w).left ≫ i) := by
    rw [show (arcQ p m w).left ≫ i = Spec.map (CommRingCat.ofHom e) from genericArc_fst _]
    exact he
  constructor
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨_, ⟨x, hx, rfl⟩, z, hz⟩ := dense_iff_inter_open.mp hd (i '' U)
    (i.isOpenEmbedding.isOpenMap U hU) (hne.image i)
  exact ⟨x, hx, z, i.isOpenEmbedding.injective hz⟩
/-- Hecke trace after arbitrary monomial substitution in the common disk
coordinate. -/
theorem reparametrized_prime_trace {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    {J : AbelianScheme baseQ} (a : chartQ p ⟶ J.group.X) (t : J.group ⟶ J.group)
    (ht : IsHeckeTrace a r hr t) (k : ℕ+) (w : ℂ) :
    letI := J.commutative
    letI : NeZero r := ⟨hr.ne_zero⟩
    let R : ℕ+ := ⟨r, hr.pos⟩
    arcQ p (k * R) (w ^ r) ≫ a ≫ t.hom.hom =
      (∏ b : ZMod r, arcQ p k (zetaM r ^ b.val * w) ≫ a) *
        if r = p then 1 else arcQ p (k * R ^ 2) (w ^ (r ^ 2)) ≫ a := by
  classical
  let := J.commutative
  let := Fact.mk hr
  let R : ℕ+ := ⟨r, hr.pos⟩
  have h0 : arcQ p R 1 ≫ a ≫ t.hom.hom =
      (∏ b : ZMod r, arcQ p 1 (zetaM r ^ b.val) ≫ a) *
        if r = p then 1 else arcQ p (R ^ 2) 1 ≫ a :=
    ht.trans (Submission.Lib.HeckePrimeIndex.prod_prime_index p r hp
      (fun m hm z ↦ arcQ p ⟨m, Nat.pos_of_ne_zero hm⟩ z ≫ a))
  have hpull (m : ℕ+) (z : ℂ) (v : chartQ p ⟶ J.group.X) :
      reparametrize k w ≫ arcQ p m z ≫ v = arcQ p (k*m) (z * w ^ (m : ℕ)) ≫ v := by
    rw [← Category.assoc, reparametrize_arcQ]
  have h := congrArg (reparametrize k w ≫ ·) h0
  rw [comp_mul, comp_prod_points] at h
  by_cases hrp : r = p
  · simp only [ite_eq_left hrp, comp_one, _root_.mul_one, hpull, PNat.val_ofNat, pow_one, _root_.one_mul] at h
    simp only [ite_eq_left hrp, _root_.mul_one]
    convert! h using 4
  · simp only [ite_eq_right hrp, hpull, PNat.val_ofNat, pow_one, _root_.one_mul, _root_.mul_one] at h
    simp only [ite_eq_right hrp]
    convert! h using 4
end
end Submission.Obl.Mazur__exists_primary_hecke_quotient_with_kernel_flag
