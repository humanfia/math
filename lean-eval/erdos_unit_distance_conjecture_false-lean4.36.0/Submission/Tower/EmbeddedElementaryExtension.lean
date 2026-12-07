import Submission.Tower.UniversalProperty

/-!
Embed a finite unramified elementary `p`-extension into the maximal
unramified pro-`p` extension.  Keeping the embedded field (rather than only
the resulting abstract quotient map) lets complete splitting be fed directly
to `splittingDetectorAt_spec`.
-/

namespace Submission.Tower

open NumberField

set_option linter.style.haveILetI false

structure EmbeddedElementaryExtension
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : ℕ) where
  N : IntermediateField F (maximalUnramifiedProPF F p)
  [finiteDimensional : FiniteDimensional F N]
  [numberField : NumberField N]
  [galoisF : IsGalois F N]
  [galoisQ : IsGalois ℚ N]
  unramified : IsEverywhereUnramified F N
  pgroup : IsPGroup p (N ≃ₐ[F] N)
  elementary : Nonempty
    ((N ≃ₐ[F] N) ≃* Multiplicative (Fin k → ZMod p))

attribute [instance]
  EmbeddedElementaryExtension.finiteDimensional
  EmbeddedElementaryExtension.numberField
  EmbeddedElementaryExtension.galoisF
  EmbeddedElementaryExtension.galoisQ

/-- Every abstract finite unramified elementary extension has an isomorphic
copy inside the maximal unramified pro-`p` extension. -/
theorem exists_embeddedElementaryExtension
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] (k : ℕ)
    (M : Type) [Field M] [NumberField M] [Algebra F M]
    [IsGalois F M] [FiniteDimensional F M] [IsGalois ℚ M]
    (hunr : IsEverywhereUnramified F M)
    (hp : IsPGroup p (M ≃ₐ[F] M))
    (helem : Nonempty
      ((M ≃ₐ[F] M) ≃* Multiplicative (Fin k → ZMod p))) :
    Nonempty (EmbeddedElementaryExtension F p k) := by
  classical
  let f : M →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let N : IntermediateField F (AlgebraicClosure F) :=
    (⊤ : IntermediateField F M).map f
  let e : M ≃ₐ[F] N :=
    (IntermediateField.topEquiv (F := F) (E := M)).symm.trans
      (IntermediateField.equivMap (L := (⊤ : IntermediateField F M)) f)
  letI : FiniteDimensional F N := e.toLinearEquiv.finiteDimensional
  letI : NumberField N := NumberField.of_module_finite F N
  letI : IsGalois F N := IsGalois.of_algEquiv e
  have hNunr : IsEverywhereUnramified F N :=
    IsEverywhereUnramified.transport e hunr
  have hNp : IsPGroup p (N ≃ₐ[F] N) :=
    IsPGroup.of_equiv hp (AlgEquiv.autCongr e)
  have hNle : N ≤ maximalUnramifiedProPF F p := by
    unfold maximalUnramifiedProPF
    exact le_iSup_of_le N <|
      le_iSup_of_le (inferInstance : FiniteDimensional F N) <|
      le_iSup_of_le (inferInstance : IsGalois F N) <|
      le_iSup_of_le hNp <|
      le_iSup_of_le (inferInstance : NumberField N) <|
      le_iSup_of_le hNunr le_rfl
  let N' : IntermediateField F (maximalUnramifiedProPF F p) :=
    IntermediateField.restrict hNle
  let eN : N' ≃ₐ[F] N :=
    (IntermediateField.liftAlgEquiv (F := N')).trans
      (IntermediateField.equivOfEq (IntermediateField.lift_restrict hNle))
  let e' : M ≃ₐ[F] N' := e.trans eN.symm
  letI : FiniteDimensional F N' := e'.toLinearEquiv.finiteDimensional
  letI : NumberField N' := NumberField.of_module_finite F N'
  letI : IsGalois F N' := IsGalois.of_algEquiv e'
  have hN'unr : IsEverywhereUnramified F N' :=
    IsEverywhereUnramified.transport e' hunr
  have hN'p : IsPGroup p (N' ≃ₐ[F] N') :=
    IsPGroup.of_equiv hp (AlgEquiv.autCongr e')
  have hN'elem : Nonempty
      ((N' ≃ₐ[F] N') ≃* Multiplicative (Fin k → ZMod p)) := by
    let a : (M ≃ₐ[F] M) ≃* Multiplicative (Fin k → ZMod p) :=
      Classical.choice helem
    exact ⟨(AlgEquiv.autCongr e'.symm).trans a⟩
  letI : IsScalarTower ℚ F M :=
    IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  letI : IsScalarTower ℚ F N' :=
    IsScalarTower.of_algebraMap_eq' (by ext x; simp)
  let eQ : M ≃ₐ[ℚ] N' := e'.restrictScalars ℚ
  letI : IsGalois ℚ N' := IsGalois.of_algEquiv eQ
  exact ⟨
    { N := N'
      unramified := hN'unr
      pgroup := hN'p
      elementary := hN'elem }⟩

namespace EmbeddedElementaryExtension

noncomputable def quotientMap
    {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {k : ℕ}
    (E : EmbeddedElementaryExtension F p k) :
    MaxUnramifiedProPGaloisGroup F p →* (E.N ≃ₐ[F] E.N) := by
  letI : IsGalois F (maximalUnramifiedProPF F p) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F p
  exact AlgEquiv.restrictNormalHom E.N

theorem quotientMap_surjective
    {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {k : ℕ}
    (E : EmbeddedElementaryExtension F p k) :
    Function.Surjective E.quotientMap := by
  letI : IsGalois F (maximalUnramifiedProPF F p) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F p
  exact AlgEquiv.restrictNormalHom_surjective
    (F := F) (K₁ := E.N) (E := maximalUnramifiedProPF F p)

/-- A splitting detector maps trivially to the embedded elementary quotient
as soon as its prime splits completely in that embedded field. -/
theorem quotientMap_detector_eq_one_of_split
    {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] {k : ℕ}
    (E : EmbeddedElementaryExtension F p k)
    (𝔭 : Ideal (𝓞 F)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    (hsplit : ∀ 𝔓 ∈ 𝔭.primesOver (𝓞 E.N),
      𝔓.inertiaDeg (𝓞 F) = 1) :
    E.quotientMap (splittingDetectorAt F p 𝔭 hp hne) = 1 := by
  letI : IsGalois F (maximalUnramifiedProPF F p) :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F p
  exact (splittingDetectorAt_spec F p 𝔭 hp hne E.N E.pgroup).2 hsplit

end EmbeddedElementaryExtension

end Submission.Tower
