import ChallengeDeps
import Submission.CompleteReducibility
import Submission.G2HighestWeight
import Submission.G2TensorClassification
import Submission.Helpers

-- The frozen child type uses tensor notation without opening its scoped notation.
notation:100 (priority := low) M:100 " ⊗[" R "] " N:101 => TensorProduct R M N

namespace Submission

theorem exists_pinned_g2_chevalley_quotient :
    ∃ (G : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G) (_ : Module.Finite ℂ G)
      (q : LieAlgebra.g₂ ℂ →ₗ⁅ℂ⁆ G) (h e f : Fin 2 → G),
      Module.finrank ℂ G = 14 ∧
      LieAlgebra.IsSimple ℂ G ∧
      Function.Surjective q ∧
      LinearIndependent ℂ h ∧
      LieSubalgebra.lieSpan ℂ G (Set.range e ∪ Set.range f) = ⊤ ∧
      (∀ i j, ⁅h i, h j⁆ = 0) ∧
      (∀ i j, ⁅h i, e j⁆ = (CartanMatrix.G₂ i j) • e j) ∧
      (∀ i j, ⁅h i, f j⁆ = (-(CartanMatrix.G₂ i j)) • f j) ∧
      (∀ i, ⁅e i, f i⁆ = h i) ∧
      (∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) := by
  exact ⟨Helpers.ConcreteG2, inferInstance, inferInstance, inferInstance,
    Helpers.g2QuotientMap, Helpers.pinnedH, Helpers.pinnedE, Helpers.pinnedF,
    Helpers.concreteG2_finrank, Helpers.concreteG2_isSimple,
    Helpers.g2QuotientMap_surjective, Helpers.linearIndependent_pinnedH,
    Helpers.lieSpan_pinnedE_union_pinnedF, Helpers.lie_pinnedH_pinnedH,
    Helpers.lie_pinnedH_pinnedE, Helpers.lie_pinnedH_pinnedF,
    Helpers.lie_pinnedE_pinnedF_self, Helpers.lie_pinnedE_pinnedF_of_ne⟩

theorem exists_lie_submodule_complement_of_simple :
    ∀ {G M : Type*} [LieRing G] [LieAlgebra ℂ G] [Module.Finite ℂ G]
      [AddCommGroup M] [Module ℂ M] [LieRingModule G M] [LieModule ℂ G M]
      [Module.Finite ℂ M],
      LieAlgebra.IsSimple ℂ G →
        ∀ N : LieSubmodule ℂ G M, ∃ N' : LieSubmodule ℂ G M, IsCompl N N' := by
  intro G M _ _ _ _ _ _ _ _ hSimple N
  let _ : LieAlgebra.IsSimple ℂ G := hSimple
  exact CompleteReducibility.exists_isCompl_of_simple N

theorem exists_g2_highest_weight_one_one_module :
    ∀ {G : Type*} [LieRing G] [LieAlgebra ℂ G] [Module.Finite ℂ G]
      (h e f : Fin 2 → G),
      Module.finrank ℂ G = 14 →
      LieAlgebra.IsSimple ℂ G →
      LinearIndependent ℂ h →
      LieSubalgebra.lieSpan ℂ G (Set.range e ∪ Set.range f) = ⊤ →
      (∀ i j, ⁅h i, h j⁆ = 0) →
      (∀ i j, ⁅h i, e j⁆ = (CartanMatrix.G₂ i j) • e j) →
      (∀ i j, ⁅h i, f j⁆ = (-(CartanMatrix.G₂ i j)) • f j) →
      (∀ i, ⁅e i, f i⁆ = h i) →
      (∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) →
      ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (_ : LieRingModule G V) (_ : LieModule ℂ G V) (_ : Module.Finite ℂ V)
        (v : V),
        Module.finrank ℂ V = 64 ∧
        LieModule.IsIrreducible ℂ G V ∧
        v ≠ 0 ∧
        (∀ i : Fin 2, ⁅e i, v⁆ = 0) ∧
        ⁅h 0, v⁆ = v ∧
        ⁅h 1, v⁆ = v ∧
        LieSubmodule.lieSpan ℂ G ({v} : Set V) = ⊤ := by
  intro G _ _ _ h e f hdim hsimple hLI hgenerate
    lie_h_h lie_h_e lie_h_f lie_e_f_self lie_e_f_ne
  let p : G2NormalForm.Pinning G :=
    G2NormalForm.Pinning.ofRelations h e f hLI lie_h_h lie_h_e lie_h_f
      lie_e_f_self lie_e_f_ne
  let _ : LieRingModule G G2Representation.RepSpace :=
    G2HighestWeight.representationLieRingModule p hgenerate hdim
  let _ : LieModule ℂ G G2Representation.RepSpace :=
    G2HighestWeight.representationLieModule p hgenerate hdim
  refine ⟨G2Representation.RepSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, G2Representation.basisVector 0,
    G2Representation.finrank_repSpace,
    G2HighestWeight.irreducible p hgenerate hdim hsimple,
    G2HighestWeight.basisVector_zero_ne_zero, ?_, ?_, ?_,
    G2HighestWeight.cyclic p hgenerate hdim⟩
  · intro i
    change ⁅p.e i, G2Representation.basisVector 0⁆ = 0
    rw [G2HighestWeight.lie_e_eq p hgenerate hdim]
    exact G2Representation.rootOp_e_highest i
  · change ⁅p.h 0, G2Representation.basisVector 0⁆ =
      G2Representation.basisVector 0
    exact G2HighestWeight.lie_h_basisVector_zero p hgenerate hdim 0
  · change ⁅p.h 1, G2Representation.basisVector 0⁆ =
      G2Representation.basisVector 0
    exact G2HighestWeight.lie_h_basisVector_zero p hgenerate hdim 1

theorem exists_concrete_g2_tensor_classification :
    ∃ (G V : Type) (_ : LieRing G) (_ : LieAlgebra ℂ G)
      (_ : AddCommGroup V) (_ : Module ℂ V) (_ : LieRingModule G V)
      (_ : LieModule ℂ G V) (_ : Module.Finite ℂ G) (_ : Module.Finite ℂ V)
      (q : LieAlgebra.g₂ ℂ →ₗ⁅ℂ⁆ G),
      Module.finrank ℂ G = 14 ∧
      LieAlgebra.IsSimple ℂ G ∧
      Function.Surjective q ∧
      Module.finrank ℂ V = 64 ∧
      LieModule.IsIrreducible ℂ G V ∧
      ∃ S : Fin 14 → LieSubmodule ℂ G (TensorProduct ℂ V V),
        (∀ i, LieModule.IsIrreducible ℂ G (S i)) ∧
        (∀ i j, Nonempty (S i ≃ₗ⁅ℂ,G⁆ S j) → i = j) ∧
        ∀ T : LieSubmodule ℂ G (TensorProduct ℂ V V),
          LieModule.IsIrreducible ℂ G T →
            ∃ i, Nonempty (T ≃ₗ⁅ℂ,G⁆ S i) := by
  obtain ⟨G, instLieRingG, instLieAlgebraG, instFiniteG, q, h, e, f,
      hGdim, hGsimple, hq, hLI, hgenerate, h_h, h_e, h_f, h_ef, h_ef_ne⟩ :=
    exists_pinned_g2_chevalley_quotient
  let _ : LieRing G := instLieRingG
  let _ : LieAlgebra ℂ G := instLieAlgebraG
  let _ : Module.Finite ℂ G := instFiniteG
  obtain ⟨V, instAddCommGroupV, instModuleV, instLieRingModuleV, instLieModuleV,
      instFiniteV, v, hVdim, hVirr, hv, he_v, hh0, hh1, hcyclic⟩ :=
    exists_g2_highest_weight_one_one_module h e f hGdim hGsimple hLI hgenerate
      h_h h_e h_f h_ef h_ef_ne
  let _ : AddCommGroup V := instAddCommGroupV
  let _ : Module ℂ V := instModuleV
  let _ : LieRingModule G V := instLieRingModuleV
  let _ : LieModule ℂ G V := instLieModuleV
  let _ : Module.Finite ℂ V := instFiniteV
  obtain ⟨S, hSirreducible, hSnonisomorphic, hSexhaustive⟩ :=
    g2_tensor_classification_of_highest_weight_one_one h e f v hGdim hGsimple hLI
      hgenerate h_h h_e h_f h_ef h_ef_ne hVdim hVirr hv he_v hh0 hh1 hcyclic
  exact ⟨G, V, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, q, hGdim, hGsimple,
    hq, hVdim, hVirr, S, hSirreducible, hSnonisomorphic, hSexhaustive⟩

theorem isotypic_components_ncard_of_classification
    {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M] [Fintype ι]
    (S : ι → Submodule R M)
    (hS : ∀ i, IsSimpleModule R (S i))
    (hseparate : ∀ i j, Nonempty (S i ≃ₗ[R] S j) → i = j)
    (hexhaust : ∀ T : Submodule R M, IsSimpleModule R T →
      ∃ i, Nonempty (T ≃ₗ[R] S i)) :
    (isotypicComponents R M).ncard = Fintype.card ι := by
  let component : ι → Submodule R M := fun i ↦ isotypicComponent R M (S i)
  have component_injective : Function.Injective component := by
    intro i j hij
    let _ : IsSimpleModule R (S i) := hS i
    let _ : IsSimpleModule R (S j) := hS j
    apply hseparate i j
    apply isIsotypicOfType_submodule_iff.mp
      (IsIsotypicOfType.isotypicComponent R M (S j))
    change isotypicComponent R M (S i) = isotypicComponent R M (S j) at hij
    rw [← hij]
    exact Submodule.le_isotypicComponent (S i)
  have component_range : Set.range component = isotypicComponents R M := by
    ext c
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨S i, hS i, rfl⟩
    · rintro ⟨T, hT, rfl⟩
      obtain ⟨i, ⟨e⟩⟩ := hexhaust T hT
      exact ⟨i, e.isotypicComponent_eq.symm⟩
  rw [← component_range, Set.ncard_range_of_injective component_injective,
    Nat.card_eq_fintype_card]

theorem corresponding_lie_submodule_equiv_iff_of_surjective
    {R 𝔰 𝔤 M : Type*} [CommRing R]
    [LieRing 𝔰] [LieAlgebra R 𝔰] [LieRing 𝔤] [LieAlgebra R 𝔤]
    [AddCommGroup M] [Module R M]
    [LieRingModule 𝔰 M] [LieModule R 𝔰 M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (q : 𝔰 →ₗ⁅R⁆ 𝔤) (hq : Function.Surjective q)
    (hcompat : ∀ (x : 𝔰) (m : M), ⁅x, m⁆ = ⁅q x, m⁆)
    (A B : LieSubmodule R 𝔤 M) (A' B' : LieSubmodule R 𝔰 M)
    (hA : A'.toSubmodule = A.toSubmodule)
    (hB : B'.toSubmodule = B.toSubmodule) :
    Nonempty (A ≃ₗ⁅R,𝔤⁆ B) ↔ Nonempty (A' ≃ₗ⁅R,𝔰⁆ B') := by
  let iA : A' ≃ₗ[R] A := LinearEquiv.ofEq A'.toSubmodule A.toSubmodule hA
  let iB : B' ≃ₗ[R] B := LinearEquiv.ofEq B'.toSubmodule B.toSubmodule hB
  have iA_map (x : 𝔰) (a : A') : iA ⁅x, a⁆ = ⁅q x, iA a⁆ := by
    apply Subtype.ext
    exact hcompat x a
  have iA_symm_map (x : 𝔰) (a : A) : iA.symm ⁅q x, a⁆ = ⁅x, iA.symm a⁆ := by
    apply Subtype.ext
    exact (hcompat x a).symm
  have iB_map (x : 𝔰) (b : B') : iB ⁅x, b⁆ = ⁅q x, iB b⁆ := by
    apply Subtype.ext
    exact hcompat x b
  have iB_symm_map (x : 𝔰) (b : B) : iB.symm ⁅q x, b⁆ = ⁅x, iB.symm b⁆ := by
    apply Subtype.ext
    exact (hcompat x b).symm
  constructor
  · rintro ⟨e⟩
    refine ⟨{ (iA.trans e.toLinearEquiv).trans iB.symm with map_lie' := ?_ }⟩
    intro x a
    change iB.symm (e (iA ⁅x, a⁆)) = ⁅x, iB.symm (e (iA a))⁆
    calc
      iB.symm (e (iA ⁅x, a⁆)) = iB.symm (e ⁅q x, iA a⁆) := by rw [iA_map]
      _ = iB.symm ⁅q x, e (iA a)⁆ := congrArg iB.symm (e.map_lie (q x) (iA a))
      _ = ⁅x, iB.symm (e (iA a))⁆ := iB_symm_map x _
  · rintro ⟨e⟩
    refine ⟨{ (iA.symm.trans e.toLinearEquiv).trans iB with map_lie' := ?_ }⟩
    intro y a
    obtain ⟨x, rfl⟩ := hq y
    change iB (e (iA.symm ⁅q x, a⁆)) = ⁅q x, iB (e (iA.symm a))⁆
    calc
      iB (e (iA.symm ⁅q x, a⁆)) = iB (e ⁅x, iA.symm a⁆) := by rw [iA_symm_map]
      _ = iB ⁅x, e (iA.symm a)⁆ := congrArg iB (e.map_lie x (iA.symm a))
      _ = ⁅q x, iB (e (iA.symm a))⁆ := iB_map x _

theorem exists_pullback_lie_action_with_tensor_compatibility :
    ∀ {R 𝔰 𝔤 V : Type*} [CommRing R] [LieRing 𝔰] [LieAlgebra R 𝔰]
      [LieRing 𝔤] [LieAlgebra R 𝔤] [AddCommGroup V] [Module R V]
      [LieRingModule 𝔤 V] [LieModule R 𝔤 V] (q : 𝔰 →ₗ⁅R⁆ 𝔤),
      ∃ (_ : LieRingModule 𝔰 V) (_ : LieModule R 𝔰 V),
        (∀ (x : 𝔰) (v : V), ⁅x, v⁆ = ⁅q x, v⁆) ∧
          (∀ (x : 𝔰) (t : V ⊗[R] V), ⁅x, t⁆ = ⁅q x, t⁆) := by
  intro R 𝔰 𝔤 V _ _ _ _ _ _ _ _ _ q
  refine ⟨LieRingModule.compLieHom V q, LieModule.compLieHom V q, ?_, ?_⟩
  · exact LieRingModule.compLieHom_apply V q
  · intro x t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
        simp only [TensorProduct.LieModule.lie_tmul_right,
          LieRingModule.compLieHom_apply]
    | add t u ht hu => simp only [lie_add, ht, hu]

theorem lie_submodule_order_iso_of_surjective
    {R 𝔰 𝔤 M : Type*} [CommRing R]
    [LieRing 𝔰] [LieAlgebra R 𝔰] [LieRing 𝔤] [LieAlgebra R 𝔤]
    [AddCommGroup M] [Module R M]
    [LieRingModule 𝔰 M] [LieModule R 𝔰 M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (q : 𝔰 →ₗ⁅R⁆ 𝔤) (hq : Function.Surjective q)
    (hcompat : ∀ (x : 𝔰) (m : M), ⁅x, m⁆ = ⁅q x, m⁆) :
    ∃ e : LieSubmodule R 𝔤 M ≃o LieSubmodule R 𝔰 M,
      (∀ A, (e A).toSubmodule = A.toSubmodule) ∧
        (∀ B, (e.symm B).toSubmodule = B.toSubmodule) := by
  let forward : LieSubmodule R 𝔤 M → LieSubmodule R 𝔰 M := fun A ↦
    { toSubmodule := A.toSubmodule
      lie_mem := fun {x m} hm ↦ by
        rw [hcompat x m]
        exact A.lie_mem hm }
  let reverse : LieSubmodule R 𝔰 M → LieSubmodule R 𝔤 M := fun B ↦
    { toSubmodule := B.toSubmodule
      lie_mem := fun {y m} hm ↦ by
        obtain ⟨x, rfl⟩ := hq y
        rw [← hcompat x m]
        exact B.lie_mem hm }
  let e : LieSubmodule R 𝔤 M ≃o LieSubmodule R 𝔰 M :=
    { toFun := forward
      invFun := reverse
      left_inv := fun A ↦ LieSubmodule.toSubmodule_injective rfl
      right_inv := fun B ↦ LieSubmodule.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨e, ?_, ?_⟩
  · intro A
    rfl
  · intro B
    rfl

theorem restrict_tensor_classification_along_surjection :
    ∀ {R 𝔰 𝔤 V ι : Type*} [CommRing R]
      [LieRing 𝔰] [LieAlgebra R 𝔰] [LieRing 𝔤] [LieAlgebra R 𝔤]
      [AddCommGroup V] [Module R V] [LieRingModule 𝔤 V] [LieModule R 𝔤 V]
      (q : 𝔰 →ₗ⁅R⁆ 𝔤),
      Function.Surjective q →
      LieModule.IsIrreducible R 𝔤 V →
      (S : ι → LieSubmodule R 𝔤 (V ⊗[R] V)) →
      (∀ i, LieModule.IsIrreducible R 𝔤 (S i)) →
      (∀ i j, Nonempty (S i ≃ₗ⁅R,𝔤⁆ S j) → i = j) →
      (∀ T : LieSubmodule R 𝔤 (V ⊗[R] V),
        LieModule.IsIrreducible R 𝔤 T →
          ∃ i, Nonempty (T ≃ₗ⁅R,𝔤⁆ S i)) →
      ∃ (_ : LieRingModule 𝔰 V) (_ : LieModule R 𝔰 V),
        (∀ (x : 𝔰) (v : V), ⁅x, v⁆ = ⁅q x, v⁆) ∧
          LieModule.IsIrreducible R 𝔰 V ∧
            ∃ T : ι → LieSubmodule R 𝔰 (V ⊗[R] V),
              (∀ i, LieModule.IsIrreducible R 𝔰 (T i)) ∧
                (∀ i j, Nonempty (T i ≃ₗ⁅R,𝔰⁆ T j) → i = j) ∧
                  ∀ P : LieSubmodule R 𝔰 (V ⊗[R] V),
                    LieModule.IsIrreducible R 𝔰 P →
                      ∃ i, Nonempty (P ≃ₗ⁅R,𝔰⁆ T i) := by
  intro R 𝔰 𝔤 V ι _ _ _ _ _ _ _ _ _ q hq hV S hS hseparate hexhaust
  obtain ⟨instLieRingModule, instLieModule, hcompatV, hcompatTensor⟩ :=
    exists_pullback_lie_action_with_tensor_compatibility (V := V) q
  let _ : LieRingModule 𝔰 V := instLieRingModule
  let _ : LieModule R 𝔰 V := instLieModule
  obtain ⟨eV, _, _⟩ :=
    lie_submodule_order_iso_of_surjective (M := V) q hq hcompatV
  obtain ⟨eTensor, hforward, hreverse⟩ :=
    lie_submodule_order_iso_of_surjective (M := V ⊗[R] V) q hq hcompatTensor
  refine ⟨instLieRingModule, instLieModule, hcompatV,
    (eV.isSimpleOrder_iff).mp hV, ?_⟩
  let T : ι → LieSubmodule R 𝔰 (V ⊗[R] V) := fun i ↦ eTensor (S i)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i
    apply (CompleteReducibility.isIrreducible_iff_isAtom (T i)).2
    exact (eTensor.isAtom_iff (S i)).2
      ((CompleteReducibility.isIrreducible_iff_isAtom (S i)).1 (hS i))
  · intro i j hij
    apply hseparate i j
    exact (corresponding_lie_submodule_equiv_iff_of_surjective
      q hq hcompatTensor (S i) (S j) (T i) (T j)
        (by simpa [T] using hforward (S i))
        (by simpa [T] using hforward (S j))).2 hij
  · intro P hP
    let Q : LieSubmodule R 𝔤 (V ⊗[R] V) := eTensor.symm P
    have hQ : LieModule.IsIrreducible R 𝔤 Q := by
      apply (CompleteReducibility.isIrreducible_iff_isAtom Q).2
      exact (eTensor.symm.isAtom_iff P).2
        ((CompleteReducibility.isIrreducible_iff_isAtom P).1 hP)
    obtain ⟨i, hi⟩ := hexhaust Q hQ
    refine ⟨i, ?_⟩
    exact (corresponding_lie_submodule_equiv_iff_of_surjective
      q hq hcompatTensor Q (S i) P (T i)
        (by simpa [Q] using (hreverse P).symm)
        (by simpa [T] using hforward (S i))).1 hi

theorem uea_induction_on_generators :
    ∀ {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
      (C : UniversalEnvelopingAlgebra R L → Prop),
      (∀ r : R, C (algebraMap R (UniversalEnvelopingAlgebra R L) r)) →
      (∀ x : L, C (UniversalEnvelopingAlgebra.ι R x)) →
      (∀ u v, C u → C v → C (u + v)) →
      (∀ u v, C u → C v → C (u * v)) →
      ∀ u, C u := by
  intro R L _ _ _ C hscalar hι hadd hmul u
  have hsurjective :
      Function.Surjective (UniversalEnvelopingAlgebra.mkAlgHom R L) := by
    exact RingCon.mkₐ_surjective (α := R)
      (UniversalEnvelopingAlgebra.ringCon R L)
  obtain ⟨t, rfl⟩ := hsurjective u
  induction t using TensorAlgebra.induction with
  | algebraMap r => simpa using hscalar r
  | ι x =>
      change C (UniversalEnvelopingAlgebra.ι R x)
      exact hι x
  | mul a b ha hb => simpa using hmul _ _ ha hb
  | add a b ha hb => simpa using hadd _ _ ha hb

theorem canonical_uea_submodule_simplicity_iff
    {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (e : LieSubmodule R L M ≃o
      Submodule (UniversalEnvelopingAlgebra R L) M)
    (P : LieSubmodule R L M) :
    IsSimpleModule (UniversalEnvelopingAlgebra R L) (e P) ↔
      LieModule.IsIrreducible R L P :=
  isSimpleModule_iff_isAtom.trans <|
    (e.isAtom_iff P).trans
      (CompleteReducibility.isIrreducible_iff_isAtom P).symm

theorem canonical_uea_corresponding_submodule_equiv_iff
    {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
    (e : LieSubmodule R L M ≃o
      Submodule (UniversalEnvelopingAlgebra R L) M)
    (hcarrier : ∀ P, (e P : Set M) = P)
    (P Q : LieSubmodule R L M) :
    Nonempty (e P ≃ₗ[UniversalEnvelopingAlgebra R L] e Q) ↔
      Nonempty (P ≃ₗ⁅R,L⁆ Q) := by
  let U := UniversalEnvelopingAlgebra R L
  have algebraMap_smul (r : R) (m : M) :
      algebraMap R U r • m = r • m := by
    change (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
      (algebraMap R U r)) m = r • m
    rw [AlgHom.commutes]
    rfl
  have iota_smul (x : L) (m : M) :
      UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆ := by
    change (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
      (UniversalEnvelopingAlgebra.ι R x)) m = ⁅x, m⁆
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  let toU (A : LieSubmodule R L M) : A → e A := fun a =>
    ⟨a, by
      change (a : M) ∈ (e A : Set M)
      rw [hcarrier A]
      exact a.property⟩
  let toLie (A : LieSubmodule R L M) : e A → A := fun a =>
    ⟨a, by
      change (a : M) ∈ (A : Set M)
      rw [← hcarrier A]
      exact a.property⟩
  have toU_toLie (A : LieSubmodule R L M) (a : e A) :
      toU A (toLie A a) = a := by
    apply Subtype.ext
    rfl
  have toLie_toU (A : LieSubmodule R L M) (a : A) :
      toLie A (toU A a) = a := by
    apply Subtype.ext
    rfl
  have toU_add (A : LieSubmodule R L M) (a b : A) :
      toU A (a + b) = toU A a + toU A b := by
    apply Subtype.ext
    rfl
  have toLie_add (A : LieSubmodule R L M) (a b : e A) :
      toLie A (a + b) = toLie A a + toLie A b := by
    apply Subtype.ext
    rfl
  have toU_smul (A : LieSubmodule R L M) (r : R) (a : A) :
      toU A (r • a) = algebraMap R U r • toU A a := by
    apply Subtype.ext
    exact (algebraMap_smul r (a : M)).symm
  have toLie_algebraMap_smul (A : LieSubmodule R L M) (r : R) (a : e A) :
      toLie A (algebraMap R U r • a) = r • toLie A a := by
    apply Subtype.ext
    exact algebraMap_smul r (a : M)
  have toU_lie (A : LieSubmodule R L M) (x : L) (a : A) :
      toU A ⁅x, a⁆ = UniversalEnvelopingAlgebra.ι R x • toU A a := by
    apply Subtype.ext
    exact (iota_smul x (a : M)).symm
  have toLie_iota_smul (A : LieSubmodule R L M) (x : L) (a : e A) :
      toLie A (UniversalEnvelopingAlgebra.ι R x • a) = ⁅x, toLie A a⁆ := by
    apply Subtype.ext
    exact iota_smul x (a : M)
  constructor
  · rintro ⟨f⟩
    let g : P ≃ₗ[R] Q :=
      { toFun := fun p => toLie Q (f (toU P p))
        invFun := fun q => toLie P (f.symm (toU Q q))
        left_inv := by
          intro p
          apply Subtype.ext
          change ((f.symm (toU Q (toLie Q (f (toU P p)))) : e P) : M) = p
          rw [toU_toLie, f.symm_apply_apply]
        right_inv := by
          intro q
          apply Subtype.ext
          change ((f (toU P (toLie P (f.symm (toU Q q)))) : e Q) : M) = q
          rw [toU_toLie, f.apply_symm_apply]
        map_add' := by
          intro p q
          apply Subtype.ext
          change ((f (toU P (p + q)) : e Q) : M) =
            (f (toU P p) : M) + (f (toU P q) : M)
          rw [toU_add, f.map_add]
          rfl
        map_smul' := by
          intro r p
          apply Subtype.ext
          change ((f (toU P (r • p)) : e Q) : M) =
            r • (f (toU P p) : M)
          rw [toU_smul, f.map_smul]
          exact algebraMap_smul r _ }
    refine ⟨{ g with map_lie' := ?_ }⟩
    intro x p
    apply Subtype.ext
    change ((f (toU P ⁅x, p⁆) : e Q) : M) =
      ⁅x, (f (toU P p) : M)⁆
    rw [toU_lie, f.map_smul]
    exact iota_smul x _
  · rintro ⟨f⟩
    have map_smul_all :
        ∀ u : U, ∀ a : e P,
          toU Q (f (toLie P (u • a))) = u • toU Q (f (toLie P a)) := by
      apply uea_induction_on_generators
      · intro r a
        calc
          toU Q (f (toLie P (algebraMap R U r • a))) =
              toU Q (f (r • toLie P a)) :=
            congrArg (fun p : P => toU Q (f p))
              (toLie_algebraMap_smul P r a)
          _ = toU Q (r • f (toLie P a)) :=
            congrArg (toU Q) (f.toLinearEquiv.map_smul r (toLie P a))
          _ = algebraMap R U r • toU Q (f (toLie P a)) :=
            toU_smul Q r (f (toLie P a))
      · intro x a
        calc
          toU Q (f (toLie P (UniversalEnvelopingAlgebra.ι R x • a))) =
              toU Q (f ⁅x, toLie P a⁆) :=
            congrArg (fun p : P => toU Q (f p)) (toLie_iota_smul P x a)
          _ = toU Q ⁅x, f (toLie P a)⁆ :=
            congrArg (toU Q) (f.map_lie x (toLie P a))
          _ = UniversalEnvelopingAlgebra.ι R x • toU Q (f (toLie P a)) :=
            toU_lie Q x (f (toLie P a))
      · intro u v hu hv a
        calc
          toU Q (f (toLie P ((u + v) • a))) =
              toU Q (f (toLie P (u • a + v • a))) := by rw [add_smul]
          _ = toU Q (f (toLie P (u • a) + toLie P (v • a))) :=
            congrArg (fun p : P => toU Q (f p)) (toLie_add P (u • a) (v • a))
          _ = toU Q (f (toLie P (u • a)) + f (toLie P (v • a))) :=
            congrArg (toU Q)
              (f.toLinearEquiv.map_add (toLie P (u • a)) (toLie P (v • a)))
          _ = toU Q (f (toLie P (u • a))) +
              toU Q (f (toLie P (v • a))) :=
            toU_add Q _ _
          _ = u • toU Q (f (toLie P a)) + v • toU Q (f (toLie P a)) :=
            congrArg₂ (· + ·) (hu a) (hv a)
          _ = (u + v) • toU Q (f (toLie P a)) := by rw [add_smul]
      · intro u v hu hv a
        rw [mul_smul, mul_smul, hu, hv]
    refine ⟨
      { toFun := fun a => toU Q (f (toLie P a))
        invFun := fun b => toU P (f.symm (toLie Q b))
        left_inv := by
          intro a
          change toU P (f.symm (toLie Q (toU Q (f (toLie P a))))) = a
          rw [toLie_toU, f.symm_apply_apply, toU_toLie]
        right_inv := by
          intro b
          change toU Q (f (toLie P (toU P (f.symm (toLie Q b))))) = b
          rw [toLie_toU, f.apply_symm_apply, toU_toLie]
        map_add' := by
          intro a b
          change toU Q (f (toLie P (a + b))) =
            toU Q (f (toLie P a)) + toU Q (f (toLie P b))
          calc
            toU Q (f (toLie P (a + b))) =
                toU Q (f (toLie P a + toLie P b)) :=
              congrArg (fun p : P => toU Q (f p)) (toLie_add P a b)
            _ = toU Q (f (toLie P a) + f (toLie P b)) :=
              congrArg (toU Q)
                (f.toLinearEquiv.map_add (toLie P a) (toLie P b))
            _ = toU Q (f (toLie P a)) + toU Q (f (toLie P b)) :=
              toU_add Q _ _
        map_smul' := map_smul_all }⟩

theorem canonical_uea_lie_submodule_order_iso :
    ∀ {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
      [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M],
      ∃ e : LieSubmodule R L M ≃o
          Submodule (UniversalEnvelopingAlgebra R L) M,
        (∀ P, (e P : Set M) = P) ∧
          ∀ Q, (((e.symm Q : LieSubmodule R L M) : Set M) = Q) := by
  intro R L M _ _ _ _ _ _ _
  let U := UniversalEnvelopingAlgebra R L
  have algebraMap_smul (r : R) (m : M) :
      algebraMap R U r • m = r • m := by
    change (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
      (algebraMap R U r)) m = r • m
    rw [AlgHom.commutes]
    rfl
  have iota_smul (x : L) (m : M) :
      UniversalEnvelopingAlgebra.ι R x • m = ⁅x, m⁆ := by
    change (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L M)
      (UniversalEnvelopingAlgebra.ι R x)) m = ⁅x, m⁆
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have stable (P : LieSubmodule R L M) :
      ∀ u : U, ∀ m : M, m ∈ P → u • m ∈ P := by
    apply uea_induction_on_generators
    · intro r m hm
      rw [algebraMap_smul]
      exact P.smul_mem r hm
    · intro x m hm
      rw [iota_smul]
      exact P.lie_mem hm
    · intro u v hu hv m hm
      rw [add_smul]
      exact P.add_mem (hu m hm) (hv m hm)
    · intro u v hu hv m hm
      rw [mul_smul]
      exact hu _ (hv m hm)
  let forward : LieSubmodule R L M → Submodule U M := fun P ↦
    { carrier := P
      zero_mem' := P.zero_mem
      add_mem' := fun ha hb ↦ P.add_mem ha hb
      smul_mem' := fun u m hm ↦ stable P u m hm }
  let reverse : Submodule U M → LieSubmodule R L M := fun Q ↦
    { toSubmodule :=
        { carrier := Q
          zero_mem' := Q.zero_mem
          add_mem' := fun ha hb ↦ Q.add_mem ha hb
          smul_mem' := fun r m hm ↦ by
            rw [← algebraMap_smul r m]
            exact Q.smul_mem _ hm }
      lie_mem := fun {x m} hm ↦ by
        rw [← iota_smul x m]
        exact Q.smul_mem _ hm }
  let e : LieSubmodule R L M ≃o Submodule U M :=
    { toFun := forward
      invFun := reverse
      left_inv := fun _ ↦ SetLike.coe_injective rfl
      right_inv := fun _ ↦ SetLike.coe_injective rfl
      map_rel_iff' := Iff.rfl }
  refine ⟨e, ?_, ?_⟩
  · intro P
    rfl
  · intro Q
    rfl

theorem uea_classification_of_lie_classification :
    ∀ {R L M ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
      [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
      (S : ι → LieSubmodule R L M),
      (∀ i, LieModule.IsIrreducible R L (S i)) →
      (∀ i j, Nonempty (S i ≃ₗ⁅R,L⁆ S j) → i = j) →
      (∀ P : LieSubmodule R L M, LieModule.IsIrreducible R L P →
        ∃ i, Nonempty (P ≃ₗ⁅R,L⁆ S i)) →
      ∃ T : ι → Submodule (UniversalEnvelopingAlgebra R L) M,
        (∀ i, IsSimpleModule (UniversalEnvelopingAlgebra R L) (T i)) ∧
        (∀ i j,
          Nonempty (T i ≃ₗ[UniversalEnvelopingAlgebra R L] T j) → i = j) ∧
        ∀ P : Submodule (UniversalEnvelopingAlgebra R L) M,
          IsSimpleModule (UniversalEnvelopingAlgebra R L) P →
            ∃ i, Nonempty (P ≃ₗ[UniversalEnvelopingAlgebra R L] T i) := by
  intro R L M ι _ _ _ _ _ _ _ S hirreducible hseparate hexhaustive
  obtain ⟨e, hcarrier, _⟩ :=
    canonical_uea_lie_submodule_order_iso (R := R) (L := L) (M := M)
  let T : ι → Submodule (UniversalEnvelopingAlgebra R L) M := fun i ↦ e (S i)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro i
    exact (canonical_uea_submodule_simplicity_iff e (S i)).2 (hirreducible i)
  · intro i j hij
    apply hseparate i j
    exact (canonical_uea_corresponding_submodule_equiv_iff
      e hcarrier (S i) (S j)).1 (by simpa [T] using hij)
  · intro P hP
    let Q : LieSubmodule R L M := e.symm P
    have heQ : e Q = P := by
      simp [Q]
    have hsimpleQ : IsSimpleModule (UniversalEnvelopingAlgebra R L) (e Q) := by
      rw [heQ]
      exact hP
    have hQ : LieModule.IsIrreducible R L Q :=
      (canonical_uea_submodule_simplicity_iff e Q).1 hsimpleQ
    obtain ⟨i, hi⟩ := hexhaustive Q hQ
    refine ⟨i, ?_⟩
    have hQi := (canonical_uea_corresponding_submodule_equiv_iff
      e hcarrier Q (S i)).2 hi
    rw [heQ] at hQi
    simpa [T] using hQi

end Submission

namespace Submission

open LeanEval.RepresentationTheory

theorem g2_irrep_tensor_square_decomp :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (_ : LieRingModule (LieAlgebra.g₂ ℂ) V)
      (_ : LieModule ℂ (LieAlgebra.g₂ ℂ) V),
      Module.finrank ℂ V = 64 ∧
      LieModule.IsIrreducible ℂ (LieAlgebra.g₂ ℂ) V ∧
      (isotypicComponents (UniversalEnvelopingAlgebra ℂ (LieAlgebra.g₂ ℂ))
        (V ⊗[ℂ] V)).ncard = 14 := by
  obtain ⟨G, V, instLieRingG, instLieAlgebraG, instAddCommGroupV, instModuleV,
      instLieRingModuleGV, instLieModuleGV, instFiniteG, instFiniteV, q,
      hGdim, hGsimple, hq, hVdim, hVirreducible, S, hSirreducible,
      hSseparate, hSexhaustive⟩ :=
    Submission.exists_concrete_g2_tensor_classification
  let _ : LieRing G := instLieRingG
  let _ : LieAlgebra ℂ G := instLieAlgebraG
  let _ : AddCommGroup V := instAddCommGroupV
  let _ : Module ℂ V := instModuleV
  let _ : LieRingModule G V := instLieRingModuleGV
  let _ : LieModule ℂ G V := instLieModuleGV
  let _ : Module.Finite ℂ G := instFiniteG
  let _ : Module.Finite ℂ V := instFiniteV
  obtain ⟨instLieRingModuleSV, instLieModuleSV, _, hSVirreducible, T,
      hTirreducible, hTseparate, hTexhaustive⟩ :=
    Submission.restrict_tensor_classification_along_surjection
      q hq hVirreducible S hSirreducible hSseparate hSexhaustive
  let _ : LieRingModule (LieAlgebra.g₂ ℂ) V := instLieRingModuleSV
  let _ : LieModule ℂ (LieAlgebra.g₂ ℂ) V := instLieModuleSV
  obtain ⟨U, hUsimple, hUseparate, hUexhaustive⟩ :=
    Submission.uea_classification_of_lie_classification
      T hTirreducible hTseparate hTexhaustive
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance,
    hVdim, hSVirreducible, ?_⟩
  simpa using Submission.isotypic_components_ncard_of_classification
    U hUsimple hUseparate hUexhaustive

end Submission
