import Mathlib
namespace Submission.Obl.Mazur__normalized_finite_j_open_smooth
open scoped TensorProduct
noncomputable section
/-- The integral closure of a normal ring in finitely many copies of its total
ring of fractions is the corresponding product of copies of the ring. -/
def splitIntegralClosure (S F ι : Type*) [CommRing S] [CommRing F] [Algebra S F]
    [IsFractionRing S F] [IsIntegrallyClosed S] [Finite ι] :
    (ι → S) ≃ₐ[S] integralClosure S (ι → F) := by
  let f := (Algebra.ofId S F).compLeft ι
  let g := f.codRestrict (integralClosure S _) fun x ↦ (Algebra.IsIntegral.isIntegral x).map f
  apply AlgEquiv.ofBijective g
  constructor
  · intro x y h
    funext i
    exact IsFractionRing.injective S F (congrArg (fun z : integralClosure S (ι → F) ↦ z.val i) h)
  · intro x
    choose a ha using fun i ↦ (isIntegrallyClosed_iff F).1 ‹IsIntegrallyClosed S›
      (x.property.map (Pi.evalAlgHom S (fun _ : ι ↦ F) i))
    exact ⟨a, Subtype.ext (funext ha)⟩
/-- If an algebra splits generically over a smooth faithfully flat cover, its
normalization descends from a disjoint union of copies of the cover. -/
theorem finite_etale_integralClosure_of_split (R S F L ι : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.FaithfullyFlat R S] [Algebra.Smooth R S] [IsIntegrallyClosed S]
    [CommRing F] [Algebra S F] [IsFractionRing S F] [CommRing L] [Algebra R L] [Finite ι]
    (e : S ⊗[R] L ≃ₐ[S] (ι → F)) :
    Module.Finite R (integralClosure R L) ∧ Algebra.Etale R (integralClosure R L) := by
  let a := AlgEquiv.ofBijective (TensorProduct.toIntegralClosure R S L)
    TensorProduct.toIntegralClosure_bijective_of_smooth
  let b := (a.trans e.mapIntegralClosure).trans (splitIntegralClosure S F ι).symm
  have : Module.Finite S (S ⊗[R] (integralClosure R L)) := Module.Finite.equiv b.symm.toLinearEquiv
  have : Algebra.Etale S (S ⊗[R] (integralClosure R L)) := Algebra.Etale.of_equiv b.symm
  exact ⟨.of_finite_tensorProduct_of_faithfullyFlat S, .of_etale_tensorProduct_of_faithfullyFlat S⟩
/-- Evaluation at distinct rational points surjects onto the product of the residue fields. -/
private theorem rationalEvaluations_surjective {k A ι : Type*} [Field k] [CommRing A]
    [Algebra k A] [Finite ι] (f : ι → A →ₐ[k] k) (hf : Function.Injective f) :
    Function.Surjective (AlgHom.pi f) := by
  let I (i : ι) := RingHom.ker (f i).toRingHom
  have hmax (i : ι) : (I i).IsMaximal := RingHom.ker_isMaximal_of_surjective (f i) fun z ↦
    ⟨algebraMap k A z, (f i).commutes z⟩
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    apply Ideal.isCoprime_of_isMaximal
    intro e
    apply hij (hf (AlgHom.ext fun x ↦ ?_))
    have h : x - algebraMap k A (f i x) ∈ I i := by change f i _ = 0; simp
    have h' : x - algebraMap k A (f i x) ∈ I j := e ▸ h
    change f j _ = 0 at h'
    exact Eq.symm (sub_eq_zero.mp (by simpa only [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply] using h'))
  intro t
  obtain ⟨x, hx⟩ := Ideal.pi_mkQ_surjective hc (fun i ↦ Ideal.Quotient.mk (I i) (algebraMap k A (t i)))
  refine ⟨x, funext fun i ↦ ?_⟩
  have h := Ideal.Quotient.eq.mp (congrFun hx i)
  change f i (x - algebraMap k A (t i)) = 0 at h
  simpa [sub_eq_zero] using h
/-- Over a splitting field a separable extension is the product indexed by its embeddings. -/
def splitGenericTensor (K L F : Type*) [Field K] [Field L] [Field F] [Algebra K L] [Algebra K F]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (h : ∀ x : L, ((minpoly K x).map (algebraMap K F)).Splits) :
    F ⊗[K] L ≃ₐ[F] ((L →ₐ[K] F) → F) := by
  let eval := AlgHom.liftEquiv K F L F
  have hs := rationalEvaluations_surjective eval eval.injective
  have hr : Module.finrank F (F ⊗[K] L) = Module.finrank F ((L →ₐ[K] F) → F) := by
    rw [Module.finrank_baseChange, Module.finrank_pi, AlgHom.card_of_splits K L F h]
  exact AlgEquiv.ofBijective (AlgHom.pi eval)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr (f := (AlgHom.pi eval).toLinearMap)).2 hs, hs⟩
open scoped nonZeroDivisors
/-- After passing to a generic field algebra the finite cover itself is replaced by
its field of fractions. -/
def genericCoverTensor (R S K F L : Type*) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Field K] [Field F] [CommRing L] [Algebra R S] [FaithfulSMul R S] [Algebra.IsIntegral R S]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    [Algebra R F] [Algebra K F] [IsScalarTower R S F] [IsScalarTower R K F]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] :
    S ⊗[R] L ≃ₐ[S] F ⊗[K] L := by
  let := Algebra.TensorProduct.rightAlgebra (R := K) (A := F) (B := L)
  have : IsScalarTower R L (F ⊗[K] L) := .to₁₃₄ R K L _
  have : Algebra.IsPushout R S K F := Algebra.isPushout_of_isLocalization R⁰ K S F
  have : Algebra.IsPushout R K S F := Algebra.IsPushout.symm inferInstance
  have : Algebra.IsPushout R L S (F ⊗[K] L) := (Algebra.IsPushout.comp_iff R K S F).mpr
    (Algebra.IsPushout.symm inferInstance)
  have : Algebra.IsPushout R S L (F ⊗[K] L) := Algebra.IsPushout.symm inferInstance
  exact Algebra.IsPushout.equiv R S L _
/-- Smooth base change of an inclusion that is integrally closed in a larger algebra. -/
theorem integrallyClosedIn_of_smooth_pushout (R S K T : Type*) [CommRing R] [CommRing S]
    [CommRing K] [CommRing T] [Algebra R S] [Algebra R K] [Algebra R T] [Algebra S T]
    [Algebra K T] [IsScalarTower R S T] [IsScalarTower R K T] [Algebra.IsPushout R S K T]
    [IsIntegrallyClosedIn R K] [Algebra.Smooth R S] : IsIntegrallyClosedIn S T := by
  let e₀ := IsIntegralClosure.equiv R R K (integralClosure R K)
  let e₁ := (Algebra.TensorProduct.rid R S S).symm.trans
    (Algebra.TensorProduct.congr (AlgEquiv.refl (R := S) (A₁ := S)) e₀)
  let e₂ := AlgEquiv.ofBijective (TensorProduct.toIntegralClosure R S K)
    TensorProduct.toIntegralClosure_bijective_of_smooth
  let e := (e₁.trans e₂).trans (Algebra.IsPushout.equiv R S K T).mapIntegralClosure
  have he (s : S) : (e s : T) = algebraMap S T s := congrArg Subtype.val (e.commutes s)
  refine isIntegrallyClosedIn_iff.mpr ⟨fun x y h ↦ e.injective (Subtype.ext ((he x).trans (h.trans (he y).symm))), ?_⟩
  intro z hz
  exact ⟨e.symm ⟨z, hz⟩, (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
/-- A finite smooth domain over a normal domain is normal. -/
theorem integrallyClosed_of_finite_smooth (R S : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Module.Finite R S] [Algebra.Smooth R S] : IsIntegrallyClosed S := by
  let := FractionRing.liftAlgebra R (FractionRing S)
  exact integrallyClosedIn_of_smooth_pushout R S (FractionRing R) (FractionRing S)
/-- Any intermediate separable field of a finite étale cover with normal generic
field extension has finite étale normalization. -/
theorem finite_etale_integralClosure_of_embedding (R S K F L : Type*) [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Module.Finite R S] [Algebra.Etale R S] [Field K] [Field F] [Field L]
    [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
    [Algebra R F] [Algebra K F] [IsScalarTower R S F] [IsScalarTower R K F]
    [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] [Normal K F] (φ : L →ₐ[K] F) :
    Module.Finite R (integralClosure R L) ∧ Algebra.Etale R (integralClosure R L) := by
  have := integrallyClosed_of_finite_smooth R S
  have : Module.FaithfullyFlat R S := .of_comap_surjective (Algebra.IsIntegral.comap_surjective R S)
  have h (x : L) : ((minpoly K x).map (algebraMap K F)).Splits := by
    rw [← minpoly.algHom_eq φ φ.injective x]
    exact Normal.splits inferInstance _
  let e := (genericCoverTensor R S K F L).trans ((splitGenericTensor K L F h).restrictScalars S)
  exact finite_etale_integralClosure_of_split R S F L _ e
end
end Submission.Obl.Mazur__normalized_finite_j_open_smooth
