import Submission.Tower.CyclotomicAntiInvariantCocycleSplit
import Submission.Tower.UniversalProperty

/-!
# Embedding zero-pullbacks in the maximal unramified tower

A finite everywhere-unramified Galois `p`-extension which contains a chosen
finite stage can be embedded into the maximal unramified pro-`p` field while
preserving the chosen inclusion of that stage.  Consequently, a literal
primitive on the auxiliary extension becomes a literal primitive on a later
stage, and hence on the full maximal Galois group after restriction.
-/

namespace Submission.Tower

open NumberField

set_option linter.style.haveILetI false

noncomputable section

/-- Embed an everywhere-unramified finite Galois `p`-extension containing a
given stage into the maximal unramified pro-`p` field.  The resulting
equivalence agrees literally with the prescribed inclusion on the stage. -/
theorem exists_compatible_embedded_unramified_extension
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (L : IntermediateField F (maximalUnramifiedProPF F p))
    [FiniteDimensional F L] [NumberField L] [IsGalois F L]
    (D : Type) [Field D] [NumberField D] [Algebra F D]
    [FiniteDimensional F D] [IsGalois F D]
    (i : L →ₐ[F] D)
    (hunram : IsEverywhereUnramified F D)
    (hp : IsPGroup p Gal(D/F)) :
    ∃ (N : IntermediateField F (maximalUnramifiedProPF F p))
        (hLN : L ≤ N) (e : D ≃ₐ[F] N),
      ∀ x : L, e (i x) = IntermediateField.inclusion hLN x := by
  let Kmax := maximalUnramifiedProPF F p
  let j : L →ₐ[F] AlgebraicClosure F :=
    (IntermediateField.val Kmax).comp (IntermediateField.val L)
  letI : Algebra L D := i.toRingHom.toAlgebra
  letI hLDModule : Module L D := Algebra.toModule
  letI hTowerFLD : IsScalarTower F L D := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    exact fun x => (i.commutes x).symm)
  letI : FaithfulSMul L D :=
    (faithfulSMul_iff_algebraMap_injective L D).mpr
      (RingHom.injective (algebraMap L D))
  letI hFiniteLD : @FiniteDimensional L D _ _ hLDModule := by
    letI hFDModule : Module F D := Algebra.toModule
    exact @Module.Finite.of_restrictScalars_finite F L D
      _ _ _ hFDModule hLDModule _ hTowerFLD inferInstance
  let hAlgLD : Algebra.IsAlgebraic L D := Algebra.IsAlgebraic.of_finite L D
  letI : Algebra.IsAlgebraic L D := hAlgLD
  letI : Algebra L (AlgebraicClosure F) := j.toRingHom.toAlgebra
  letI : FaithfulSMul L (AlgebraicClosure F) :=
    (faithfulSMul_iff_algebraMap_injective L (AlgebraicClosure F)).mpr
      (RingHom.injective (algebraMap L (AlgebraicClosure F)))
  let hTorsLAC : Module.IsTorsionFree L (AlgebraicClosure F) :=
    DivisionSemiring.to_moduleIsTorsionFree
  letI : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq' (by
      apply RingHom.ext
      exact fun x => (j.commutes x).symm)
  let hTorsLD : Module.IsTorsionFree L D :=
    DivisionSemiring.to_moduleIsTorsionFree
  let f : D →ₐ[L] AlgebraicClosure F :=
    @IsAlgClosed.lift (AlgebraicClosure F) _ _ L _ _ D _ _ _ _
      hTorsLD hTorsLAC hAlgLD
  let fF : D →ₐ[F] AlgebraicClosure F := f.restrictScalars F
  let N₀ : IntermediateField F (AlgebraicClosure F) := fF.fieldRange
  let e₀ : D ≃ₐ[F] N₀ := fF.equivFieldRange
  have hL₀ : IntermediateField.lift L ≤ N₀ := by
    intro x hx
    let xL : L := (IntermediateField.liftAlgEquiv L).symm ⟨x, hx⟩
    apply (AlgHom.mem_fieldRange).2
    refine ⟨i xL, ?_⟩
    change f (algebraMap L D xL) = x
    rw [f.commutes]
    rfl
  letI : FiniteDimensional F N₀ := e₀.toLinearEquiv.finiteDimensional
  letI : NumberField N₀ := NumberField.of_module_finite F N₀
  letI : IsGalois F N₀ := IsGalois.of_algEquiv e₀
  have hN₀unram : IsEverywhereUnramified F N₀ :=
    IsEverywhereUnramified.transport e₀ hunram
  have hN₀p : IsPGroup p Gal(N₀/F) :=
    IsPGroup.of_equiv hp (AlgEquiv.autCongr e₀)
  have hN₀le : N₀ ≤ Kmax := by
    unfold Kmax maximalUnramifiedProPF
    exact le_iSup_of_le N₀ <|
      le_iSup_of_le (inferInstance : FiniteDimensional F N₀) <|
      le_iSup_of_le (inferInstance : IsGalois F N₀) <|
      le_iSup_of_le hN₀p <|
      le_iSup_of_le (inferInstance : NumberField N₀) <|
      le_iSup_of_le hN₀unram le_rfl
  let N : IntermediateField F Kmax := IntermediateField.restrict hN₀le
  have hLN : L ≤ N := by
    intro x hx
    have hxLift : (x : AlgebraicClosure F) ∈ IntermediateField.lift L :=
      (IntermediateField.mem_lift x).2 hx
    have hxN₀ : (x : AlgebraicClosure F) ∈ N₀ := hL₀ hxLift
    exact (IntermediateField.mem_restrict hN₀le
      ⟨x, hN₀le hxN₀⟩).2 hxN₀
  let eN : N ≃ₐ[F] N₀ :=
    (IntermediateField.liftAlgEquiv N).trans
      (IntermediateField.equivOfEq
        (IntermediateField.lift_restrict hN₀le))
  let e : D ≃ₐ[F] N := e₀.trans eN.symm
  refine ⟨N, hLN, e, ?_⟩
  intro x
  have hfx : f (algebraMap L D x) = (x : AlgebraicClosure F) := by
    rw [f.commutes]
    rfl
  apply Subtype.ext
  apply Subtype.ext
  exact hfx

/-- A literal primitive on a finite stage lying above the specified stage of
the maximal unramified pro-three tower. -/
structure MaximalTowerCocycleZeroPullbackData
    (F : Type) [Field F] [NumberField F]
    (L : IntermediateField F (maximalUnramifiedProPF F 3))
    [FiniteDimensional F L] [NumberField L] [IsGalois F L]
    (c : Gal(L/F) × Gal(L/F) → ZMod 3) where
  N : IntermediateField F (maximalUnramifiedProPF F 3)
  [finiteDimensionalFN : FiniteDimensional F N]
  [numberFieldN : NumberField N]
  [galoisFN : IsGalois F N]
  contains : L ≤ N
  zeroPullback :
    letI : Algebra L N :=
      (IntermediateField.inclusion contains).toRingHom.toAlgebra
    letI : IsScalarTower F L N :=
      IsScalarTower.of_algHom (IntermediateField.inclusion contains)
    ∃ d : Gal(N/F) → ZMod 3, ∀ s t,
      d t - d (s * t) + d s =
        c (AlgEquiv.restrictNormalHom L s,
          AlgEquiv.restrictNormalHom L t)

attribute [instance]
  MaximalTowerCocycleZeroPullbackData.finiteDimensionalFN
  MaximalTowerCocycleZeroPullbackData.numberFieldN
  MaximalTowerCocycleZeroPullbackData.galoisFN

/-- Move an abstract finite everywhere-unramified zero-pullback extension to
an actual later stage of the maximal unramified pro-three tower. -/
theorem UnramifiedCocycleZeroPullbackData.embedInMaximalTower
    (F : Type) [Field F] [NumberField F]
    (L : IntermediateField F (maximalUnramifiedProPF F 3))
    [FiniteDimensional F L] [NumberField L] [IsGalois F L]
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (X : UnramifiedCocycleZeroPullbackData F L c) :
    Nonempty (MaximalTowerCocycleZeroPullbackData F L c) := by
  classical
  obtain ⟨N, hLN, e, he⟩ :=
    exists_compatible_embedded_unramified_extension
      F 3 L X.D X.inclusion X.unramified X.pgroup
  letI : FiniteDimensional F N := e.toLinearEquiv.finiteDimensional
  letI : NumberField N := NumberField.of_module_finite F N
  letI : IsGalois F N := IsGalois.of_algEquiv e
  letI : Algebra L X.D := X.inclusion.toRingHom.toAlgebra
  letI : IsScalarTower F L X.D := IsScalarTower.of_algebraMap_eq' (by
    apply RingHom.ext
    exact fun x => (X.inclusion.commutes x).symm)
  obtain ⟨dD, hdD⟩ := X.zeroPullback
  let iN : L →ₐ[F] N := IntermediateField.inclusion hLN
  letI : Algebra L N := iN.toRingHom.toAlgebra
  letI : IsScalarTower F L N := IsScalarTower.of_algHom iN
  let q : Gal(N/F) ≃* Gal(X.D/F) := AlgEquiv.autCongr e.symm
  have hres (s : Gal(N/F)) :
      AlgEquiv.restrictNormalHom L (q s) =
        AlgEquiv.restrictNormalHom L s := by
    apply AlgEquiv.ext
    intro x
    apply X.inclusion_injective
    apply e.injective
    calc
      e (X.inclusion ((AlgEquiv.restrictNormalHom L (q s)) x)) =
          e ((q s) (X.inclusion x)) := by
            change e (algebraMap L X.D
              ((AlgEquiv.restrictNormalHom L (q s)) x)) = _
            exact congrArg e
              (AlgEquiv.restrictNormal_commutes (q s) L x)
      _ = s (e (X.inclusion x)) := by
            simp [q, AlgEquiv.autCongr_apply]
      _ = s (iN x) := by rw [he]
      _ = iN ((AlgEquiv.restrictNormalHom L s) x) := by
            change s (algebraMap L N x) = algebraMap L N _
            exact (AlgEquiv.restrictNormal_commutes s L x).symm
      _ = e (X.inclusion
          ((AlgEquiv.restrictNormalHom L s) x)) := by
            rw [he]
  let dN : Gal(N/F) → ZMod 3 := fun s => dD (q s)
  refine ⟨{
    N := N
    contains := hLN
    zeroPullback := ⟨dN, ?_⟩ }⟩
  intro s t
  dsimp only [dN]
  rw [map_mul, hdD, hres, hres]

set_option maxHeartbeats 800000 in
/-- Either kind of finite-stage zero-pullback supplied by the cyclotomic
obstruction argument is a literal coboundary after inflation to the full
maximal unramified pro-three Galois group. -/
theorem zeroPullbackAlternative_global
    (F : Type) [Field F] [NumberField F]
    (L : IntermediateField F (maximalUnramifiedProPF F 3))
    [FiniteDimensional F L] [NumberField L] [IsGalois F L]
    (c : Gal(L/F) × Gal(L/F) → ZMod 3)
    (hzero :
      (∃ d : Gal(L/F) → ZMod 3, ∀ s t,
        d t - d (s * t) + d s = c (s, t)) ∨
      Nonempty (UnramifiedCocycleZeroPullbackData F L c)) :
    let G := MaxUnramifiedProPGaloisGroup F 3
    ∃ d : C(G, ZMod 3), ∀ s t,
      d t - d (s * t) + d s =
        c (AlgEquiv.restrictNormalHom L s,
          AlgEquiv.restrictNormalHom L t) := by
  dsimp only
  classical
  let Kmax := maximalUnramifiedProPF F 3
  letI : IsGalois F Kmax :=
    MaxUnramifiedProPGaloisGroup.isGalois_maximalUnramifiedProPF F 3
  rcases hzero with ⟨dL, hdL⟩ | hX
  · letI : TopologicalSpace Gal(L/F) := krullTopology F L
    letI : DiscreteTopology Gal(L/F) :=
      krullTopology_discreteTopology_of_finiteDimensional F L
    let dG : C(MaxUnramifiedProPGaloisGroup F 3, ZMod 3) :=
      ⟨fun s => dL (AlgEquiv.restrictNormalHom L s),
        continuous_of_discreteTopology.comp
          (InfiniteGalois.restrictNormalHom_continuous
            (k := F) (K := Kmax) L)⟩
    refine ⟨dG, ?_⟩
    intro s t
    change
      dL (AlgEquiv.restrictNormalHom L t) -
          dL (AlgEquiv.restrictNormalHom L (s * t)) +
        dL (AlgEquiv.restrictNormalHom L s) = _
    rw [map_mul, hdL]
  · obtain ⟨X⟩ := hX
    obtain ⟨Y⟩ := X.embedInMaximalTower F L c
    let iLN : L →ₐ[F] Y.N := IntermediateField.inclusion Y.contains
    letI hAlgLN : Algebra L Y.N := iLN.toRingHom.toAlgebra
    letI hTowerFLN : IsScalarTower F L Y.N := IsScalarTower.of_algHom iLN
    obtain ⟨dN, hdN⟩ := Y.zeroPullback
    letI hAlgNK : Algebra Y.N Kmax := IntermediateField.toAlgebra Y.N
    letI hTowerFNK : IsScalarTower F Y.N Kmax := inferInstance
    letI hAlgLK : Algebra L Kmax := IntermediateField.toAlgebra L
    letI hTowerFLK : IsScalarTower F L Kmax := inferInstance
    letI hTowerLNK : IsScalarTower L Y.N Kmax :=
      IsScalarTower.of_algebraMap_eq' (by
        apply RingHom.ext
        exact fun _ => rfl)
    letI : TopologicalSpace Gal(Y.N/F) := krullTopology F Y.N
    letI : DiscreteTopology Gal(Y.N/F) :=
      krullTopology_discreteTopology_of_finiteDimensional F Y.N
    let dG : C(MaxUnramifiedProPGaloisGroup F 3, ZMod 3) :=
      ⟨fun s => dN (AlgEquiv.restrictNormalHom Y.N s),
        continuous_of_discreteTopology.comp
          (InfiniteGalois.restrictNormalHom_continuous
            (k := F) (K := Kmax) Y.N)⟩
    refine ⟨dG, ?_⟩
    intro s t
    have hscomp :
        AlgEquiv.restrictNormalHom L s =
          AlgEquiv.restrictNormalHom L
            (AlgEquiv.restrictNormalHom Y.N s) :=
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply
        L Y.N (F := F) (K₃ := Kmax) s
    have htcomp :
        AlgEquiv.restrictNormalHom L t =
          AlgEquiv.restrictNormalHom L
            (AlgEquiv.restrictNormalHom Y.N t) :=
      IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply
        L Y.N (F := F) (K₃ := Kmax) t
    change
      dN (AlgEquiv.restrictNormalHom Y.N t) -
          dN (AlgEquiv.restrictNormalHom Y.N (s * t)) +
        dN (AlgEquiv.restrictNormalHom Y.N s) = _
    rw [map_mul, hdN]
    rw [← hscomp, ← htcomp]

end

end Submission.Tower
