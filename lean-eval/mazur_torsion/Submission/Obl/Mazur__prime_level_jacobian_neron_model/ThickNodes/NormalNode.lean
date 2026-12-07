-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/NormalNode.lean.
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.NormEquation
import Submission.Obl.Mazur__abelian_quotient_good_reduction_at_five.ReducedDivisor
import Submission.Lib.FiniteCurveDescent.WildQuotient
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open IsLocalRing Polynomial
open scoped nonZeroDivisors
noncomputable section
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
private theorem localization_of_generators {A S E : Type*} [CommRing A] [CommRing S]
    [CommRing E] [Algebra A S] [Algebra A E] [Algebra S E] [IsScalarTower A S E]
    (π : A) [IsLocalization.Away π S] (B : Subalgebra A E) (hg : Algebra.adjoin S (B : Set E) = ⊤) :
    IsLocalization.Away (algebraMap A B π) E := by
  let w := algebraMap A E π
  have hw : w ∈ B := B.algebraMap_mem π
  apply IsLocalization.Away.mk
  · change IsUnit w
    rw [show w = algebraMap S E (algebraMap A S π) from IsScalarTower.algebraMap_apply A S E π]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) π).map _
  · intro z
    suffices ∃ n : ℕ, z*w^n ∈ B by
      obtain ⟨n,hn⟩ := this
      exact ⟨n,⟨_,hn⟩,rfl⟩
    have hz : z ∈ Algebra.adjoin S (B : Set E) := hg ▸ Algebra.mem_top
    apply Algebra.adjoin_induction (p := fun b _ ↦ ∃ n : ℕ, b*w^n ∈ B) _ _ _ _ hz
    · intro b hb
      exact ⟨0,by simpa using hb⟩
    · intro a
      obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj π a
      refine ⟨n,?_⟩
      change algebraMap S E a * (algebraMap A E π)^n ∈ B
      rw [IsScalarTower.algebraMap_apply A S E π,← map_pow,← map_mul,hc,← IsScalarTower.algebraMap_apply]
      exact B.algebraMap_mem c
    · rintro a b _ _ ⟨m,hm⟩ ⟨n,hn⟩
      refine ⟨m+n,?_⟩
      convert B.add_mem (B.mul_mem hm (B.pow_mem hw n)) (B.mul_mem hn (B.pow_mem hw m)) using 1
      rw [pow_add]
      ring
    · rintro a b _ _ ⟨m,hm⟩ ⟨n,hn⟩
      refine ⟨m+n,?_⟩
      convert B.mul_mem hm hn using 1
      rw [pow_add]
      ring
  · rintro a b hab
    exact ⟨0,by rw [show a = b from Subtype.ext hab]⟩
/-- A local ring flat at its uniformizer with nonzero smoothing parameter and reduced
special fiber is itself a normal domain with divisorial Cartier index dividing the thickness. The root cover becomes finite free over the
punctured trait, where its factoriality implies normality by descent. -/
theorem node_thickness_index {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {x y π : A} (hπ : IsRegular π) {n : ℕ} (hn : 0 < n) (hxy : x*y = π^n)
    (hm : maximalIdeal A = Ideal.span {x,y,π}) (P : Ideal A) [P.IsPrime]
    (hxP : x ∈ P) (hyP : y ∉ P) [IsReduced (A ⧸ Ideal.span {π})] :
    IsDomain A ∧ IsIntegrallyClosed A ∧ ∀ I : Ideal A, (divHull (I^n)).IsPrincipal := by
  let S := Localization.Away π
  have iS := IsLocalization.injective S (Submonoid.powers_le.mpr hπ.mem_nonZeroDivisors)
  have : Nontrivial S := iS.nontrivial
  let F : S[X] := X^n - C (algebraMap A S x)
  have mon : F.Monic := monic_X_pow_sub_C _ hn.ne'
  have deg : 0 < F.degree := by dsimp only [F]; rw [degree_X_pow_sub_C hn]; exact_mod_cast hn
  let E := AdjoinRoot F
  have iE : Function.Injective (algebraMap S E) := AdjoinRoot.of.injective_of_monic_of_degree_pos mon deg
  let f := algebraMap A E
  have inj : Function.Injective f := iE.comp iS
  have : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective ..).mpr inj
  let s := AdjoinRoot.root F
  have hs : s^n = f x := by
    apply sub_eq_zero.mp
    change (AdjoinRoot.root F)^n - (AdjoinRoot.of F) ((algebraMap A S) x) = 0
    have e := AdjoinRoot.eval₂_root F
    change (X^n - C (algebraMap A S x)).eval₂ (AdjoinRoot.of F) (AdjoinRoot.root F) = 0 at e
    simpa only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C] using e
  have hπu : IsUnit (f π) := (IsLocalization.Away.algebraMap_isUnit (S := S) π).map (algebraMap S E)
  have hu : IsUnit s := by
    apply (isUnit_pow_iff hn.ne').mp
    rw [hs]
    apply isUnit_of_mul_isUnit_left (y := f y)
    rw [← map_mul,hxy,map_pow]
    exact hπu.pow _
  let t := f π * (↑(hu.unit⁻¹) : E)
  have hst : s*t = f π := by
    dsimp only [t]
    rw [mul_left_comm,hu.mul_val_inv,mul_one]
  have ht : t^n = f y := by
    apply (hu.pow n).mul_right_inj.mp
    rw [← mul_pow,hst,hs,← map_mul,hxy,map_pow]
  let B := Algebra.adjoin A ({s,t} : Set E)
  let b : B := ⟨s,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let c : B := ⟨t,Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  have hg : Algebra.adjoin A {b,c} = ⊤ := by
    rw [← Algebra.adjoin_adjoin_coe_preimage (R := A) (s := {s,t})]
    congr 1
    ext z
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_preimage]
    exact or_congr Subtype.ext_iff Subtype.ext_iff
  have : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _)
    (by rintro z (rfl | rfl)
        · exact IsIntegral.of_pow hn (hs.symm ▸ isIntegral_algebraMap)
        · exact IsIntegral.of_pow hn (ht.symm ▸ isIntegral_algebraMap))
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr
    (fun a b eq ↦ inj (congrArg Subtype.val eq))
  have hbreg : IsLeftRegular b := fun a a' h ↦ Subtype.ext (hu.mul_right_inj.mp (congrArg Subtype.val h))
  obtain ⟨dB,ufd⟩ := domain_factorial_of_roots hm hbreg hn (s := b) (t := c) (Subtype.ext hs)
    (Subtype.ext ht) (Subtype.ext hst) hg P hxP hyP
  have : IsDomain A := (FaithfulSMul.algebraMap_injective A B).isDomain _
  have : IsLocalization.Away (algebraMap A B π) E := localization_of_generators (S := S) π B
    (top_unique (AdjoinRoot.adjoinRoot_eq_top (f := F) ▸ Algebra.adjoin_mono
      (Set.singleton_subset_iff.mpr b.prop)))
  have unif : algebraMap A B π ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).mpr hπ.left.ne_zero
  have : IsDomain E := IsLocalization.Away.isDomain E unif
  have : IsIntegrallyClosed E := isIntegrallyClosed_of_isLocalization E
    (Submonoid.powers (algebraMap A B π)) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero unif))
  have : Module.Free S E := mon.free_adjoinRoot
  have : IsIntegrallyClosed S := Submission.Lib.FiniteCurveDescent.integrallyClosed_of_faithfullyFlat S E
  have : FaithfulSMul A S := (faithfulSMul_iff_algebraMap_injective ..).mpr iS
  have : IsDomain S := IsLocalization.Away.isDomain S hπ.left.ne_zero
  have : IsIntegrallyClosedIn A S :=
    Mazur__abelian_quotient_good_reduction_at_five.integrallyClosedIn_away_of_reduced π iS
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn A S
  have loc : IsLocalization (Algebra.algebraMapSubmonoid B (Submonoid.powers π)) E := by
    rw [Algebra.algebraMapSubmonoid,Submonoid.map_powers]
    infer_instance
  have regular := Submonoid.powers_le.mpr hπ.mem_nonZeroDivisors
  have idx : Module.finrank (FractionRing A) (FractionRing B) = n := calc
    _ = Module.finrank A B := IsFractionRing.finrank_eq A _ B _
    _ = Module.finrank A E := (IsLocalizedModule.finrank_eq _ (IsScalarTower.toAlgHom A B E).toLinearMap regular).symm
    _ = Module.finrank S E := (IsLocalization.finrank_eq S _ regular).symm
    _ = F.natDegree := (AdjoinRoot.powerBasis' mon).finrank
    _ = n := natDegree_X_pow_sub_C _
  exact ⟨inferInstance,inferInstance,fun I ↦ idx ▸ norm_equation A B I (IsNoetherian.noetherian I)⟩
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
