import Mathlib
namespace Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
open TensorProduct IsLocalRing Module
universe u
/-- Freeness of a finite module over a local ring can be tested after an
injective local extension: lift a basis of the residue fiber and test its
linear independence after the extension. -/
theorem free_of_local_baseChange (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    (hinj : Function.Injective (algebraMap R S))
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Flat S (S ⊗[R] M)] : Module.Free R M := by
  classical
  let k := ResidueField R
  let l := ResidueField S
  let b := Free.chooseBasis k (k ⊗[R] M)
  choose v hv using fun i => TensorProduct.mk_surjective R M k Ideal.Quotient.mk_surjective (b i)
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  let e := AlgebraTensorModule.cancelBaseChange R k l l M ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R S l l M).symm
  let b' := (b.baseChange l).map e
  let v' (i) := (1 : S) ⊗ₜ[R] v i
  have he : TensorProduct.mk S l (S ⊗[R] M) 1 ∘ v' = ⇑b' := by
    funext i
    simp [b', e, ← hv, v']
  have := Module.free_of_flat_of_isLocalRing (R := S) (P := S ⊗[R] M)
  have := Module.finitePresentation_of_projective S (S ⊗[R] M)
  obtain ⟨bS, hbS⟩ := Module.exists_basis_of_basis_baseChange v'
    (he ▸ b'.linearIndependent) (he ▸ b'.span_eq)
    (Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))
  have hli : LinearIndependent S v' := (funext hbS) ▸ bS.linearIndependent
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : LinearIndependent R v := (hli.restrict_scalars' R).of_comp (TensorProduct.mk R S M 1)
  exact Free.of_basis (Basis.mk this (by rw [hspan]))
/-- A finite injective extension of domains is flat if its base change
along itself is flat. -/
theorem flat_of_self_tensor (R B : Type u) [CommRing R] [CommRing B] [IsDomain B]
    [Algebra R B] (hi : Function.Injective (algebraMap R B))
    [Module.Finite R B] [Module.Flat B (B ⊗[R] B)] : Module.Flat R B := by
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  apply Module.flat_of_localized_maximal
  intro p hp
  obtain ⟨q, hq, hpq⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := B) p
  let T := Localization.AtPrime p
  let V := Localization.AtPrime q
  let g := Localization.localRingHom p q (algebraMap R B) (Ideal.over_def q p)
  let : Algebra T V := g.toAlgebra
  have : IsLocalHom (algebraMap T V) := Localization.isLocalHom_localRingHom ..
  have : IsScalarTower R T V := IsScalarTower.of_algebraMap_eq fun r =>
    (Localization.localRingHom_to_map p q _ _ r).symm
  have hg : Function.Injective (algebraMap T V) :=
    IsLocalization.map_injective_of_injective' p.primeCompl B (N := q.primeCompl) V (fun _ hx h => hx ((Ideal.over_def q p).ge h)) (fun h => h q.zero_mem) hi
  let e := AlgebraTensorModule.cancelBaseChange R T V V B ≪≫ₗ
    (AlgebraTensorModule.cancelBaseChange R B V V B).symm
  have : Module.Flat V (V ⊗[T] (T ⊗[R] B)) := Module.Flat.of_linearEquiv e
  have := free_of_local_baseChange T V (T ⊗[R] B) hg
  have := Module.Flat.trans R T (T ⊗[R] B)
  exact Module.Flat.of_linearEquiv ((LocalizedModule.equivTensorProduct p.primeCompl B).restrictScalars R)
open AlgebraicGeometry CategoryTheory Limits
private theorem flat_self_pullback_baseChange {X Y T Z : Scheme.{u}}
    {f : X ⟶ Y} {q : T ⟶ Y} {i : Z ⟶ X} {v : Z ⟶ T}
    (H : IsPullback i v f q) [AlgebraicGeometry.Flat (pullback.snd f f)] :
    AlgebraicGeometry.Flat (pullback.fst v v) := by
  have K := ((IsPullback.of_hasPullback v v).flip.paste_horiz H)
  rw [← H.w] at K
  have : AlgebraicGeometry.Flat (pullback.snd f (i ≫ f)) := by
    rw [← pullbackLeftPullbackSndIso_inv_snd_snd]
    infer_instance
  rw [← K.isoPullback_hom_snd]
  infer_instance
set_option backward.isDefEq.respectTransparency false in
/-- Finite flatness for a surjection between integral schemes can be
tested on the pullback along that same surjection. -/
theorem flat_of_flat_self_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsReduced Y] [Surjective f] [IsFinite f]
    [AlgebraicGeometry.Flat (pullback.snd f f)] : AlgebraicGeometry.Flat f := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @AlgebraicGeometry.Flat.{u}) Y.affineCover]
  intro i
  let j := Y.affineCover.f i
  let Z := pullback f j
  let g := pullback.snd f j
  change AlgebraicGeometry.Flat g
  by_cases hn : Nonempty Z
  · have := isIntegral_of_isOpenImmersion (pullback.fst f j)
    have := isAffine_of_isAffineHom g
    let R := Y.affineOpenCover.X i
    let B := Γ(Z, ⊤)
    let φ : R ⟶ B := Spec.preimage (Z.isoSpec.inv ≫ g)
    have he : Spec.map φ = Z.isoSpec.inv ≫ g := Spec.map_preimage _
    have K : IsPullback (Z.isoSpec.inv ≫ pullback.fst f j) (Spec.map φ) f j :=
      (IsPullback.of_hasPullback f j).of_iso Z.isoSpec (.refl _) (.refl _) (.refl _)
        (by simp) (by simp [he, g]) (by simp) (by simp)
    have : IsDomain B := AlgebraicGeometry.IsIntegral.component_integral ⊤
    have : _root_.IsReduced R := (affine_isReduced_iff R).mp (isReduced_of_isOpenImmersion j)
    have hs : Surjective (Spec.map φ) := MorphismProperty.of_isPullback K inferInstance
    have hi : Function.Injective φ.hom := (RingHom.injective_iff_ker_eq_bot _).mpr
      (le_bot_iff.mp (((PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mp
        hs.surj.denseRange).trans_eq (nilradical_eq_zero R)))
    let : Algebra R B := φ.hom.toAlgebra
    have : Module.Finite R B := (IsFinite.SpecMap_iff φ).mp (MorphismProperty.of_isPullback K ‹IsFinite f›)
    have h := flat_self_pullback_baseChange K
    have h' : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[R] B)))) := by
      rw [← pullbackSpecIso_inv_fst']
      exact inferInstanceAs (AlgebraicGeometry.Flat (_ ≫ pullback.fst (Spec.map φ) (Spec.map φ)))
    have : Module.Flat B (B ⊗[R] B) :=
      RingHom.flat_algebraMap_iff.mp (Flat.SpecMap_iff.mp h')
    have hflat : AlgebraicGeometry.Flat (Spec.map φ) :=
      Flat.SpecMap_iff.mpr (flat_of_self_tensor R B hi)
    rwa [he, MorphismProperty.cancel_left_of_respectsIso (P := @AlgebraicGeometry.Flat.{u})] at hflat
  · exact AlgebraicGeometry.Flat.of_stalkMap _ fun x => (hn ⟨x⟩).elim
end Submission.Obl.Mazur__identity_tangent_surjective_of_flat_five_torsion
