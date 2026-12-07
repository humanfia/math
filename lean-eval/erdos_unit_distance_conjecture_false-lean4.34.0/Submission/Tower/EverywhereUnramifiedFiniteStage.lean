/-
The real-place argument in this file is adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ClassFieldTheory/Witness.lean`.  The finite-prime part uses the
already-checked compositum result in
`MaxUnramifiedProPGaloisGroupExtras.lean`.
-/

import Submission.Tower.FiniteTopologicalRank

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedSectionVars false

namespace Submission.Tower

open NumberField

/-- If every real place of `F` stays real in each of two finite Galois
extensions, then it also stays real in their compositum. -/
theorem two_field_sup_real_lifts_real
    (F : Type) [Field F] [NumberField F]
    (K M : IntermediateField F (AlgebraicClosure F))
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)]
    [IsGalois F K] [IsGalois F M]
    (hK : IsEverywhereUnramified F K)
    (hM : IsEverywhereUnramified F M) :
    ∀ (w : InfinitePlace F), w.IsReal →
      ∀ (w' : InfinitePlace ↥(K ⊔ M)),
        w'.comap (algebraMap F ↥(K ⊔ M)) = w → w'.IsReal := by
  set_option maxHeartbeats 600000 in
  intro w hw w' hw'
  let N : IntermediateField F (AlgebraicClosure F) := K ⊔ M
  let S : Set (AlgebraicClosure F) :=
    (K : Set (AlgebraicClosure F)) ∪ (M : Set (AlgebraicClosure F))
  have hN : N = IntermediateField.adjoin F S := by
    simpa [N, S] using (IntermediateField.sup_def K M)
  letI : Algebra K ↥N :=
    (IntermediateField.inclusion (show K ≤ N from le_sup_left)).toAlgebra
  letI : IsScalarTower F K ↥N := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra M ↥N :=
    (IntermediateField.inclusion (show M ≤ N from le_sup_right)).toAlgebra
  letI : IsScalarTower F M ↥N := IsScalarTower.of_algebraMap_eq' rfl
  let vK : InfinitePlace K := w'.comap (algebraMap K ↥N)
  let vM : InfinitePlace M := w'.comap (algebraMap M ↥N)
  have hvKcomap : vK.comap (algebraMap F K) = w := by
    dsimp [vK]
    rw [← InfinitePlace.comap_comp]
    rw [← IsScalarTower.algebraMap_eq F K ↥N]
    simpa [N] using hw'
  have hvMcomap : vM.comap (algebraMap F M) = w := by
    dsimp [vM]
    rw [← InfinitePlace.comap_comp]
    rw [← IsScalarTower.algebraMap_eq F M ↥N]
    simpa [N] using hw'
  have hvKreal : vK.IsReal := hK.real_lifts_real w hw vK hvKcomap
  have hvMreal : vM.IsReal := hM.real_lifts_real w hw vM hvMcomap
  letI : Algebra F ℂ := w.embedding.toAlgebra
  have hbase : w'.embedding.comp (algebraMap F ↥N) = w.embedding := by
    symm
    simpa [N, hw'] using
      (InfinitePlace.comap_embedding_of_isReal
        (f := algebraMap F ↥N) (w := w') (by simpa [N, hw'] using hw))
  let φ : ↥N →ₐ[F] ℂ :=
    { toRingHom := w'.embedding
      commutes' := by
        intro x
        exact congrArg (fun f => f x) hbase }
  let ψ : ↥N →ₐ[F] ℂ :=
    { toRingHom := ComplexEmbedding.conjugate w'.embedding
      commutes' := by
        intro x
        have hbase_conj :
            (ComplexEmbedding.conjugate w'.embedding).comp
                (algebraMap F ↥N) = w.embedding := by
          calc
            (ComplexEmbedding.conjugate w'.embedding).comp
                  (algebraMap F ↥N) =
                ComplexEmbedding.conjugate
                  (w'.embedding.comp (algebraMap F ↥N)) := by
                    rw [ComplexEmbedding.conjugate_comp]
            _ = ComplexEmbedding.conjugate w.embedding := by rw [hbase]
            _ = w.embedding :=
              InfinitePlace.conjugate_embedding_eq_of_isReal hw
        exact congrArg (fun f => f x) hbase_conj }
  have hgenK : ∀ x (hxK : x ∈ K),
      let hxS : x ∈ S := Or.inl hxK
      let xN : N :=
        ⟨x, hN.ge (IntermediateField.subset_adjoin F S hxS)⟩
      let xK : K := ⟨x, hxK⟩
      ψ xN = φ xN := by
    intro x hxK
    let hxS : x ∈ S := Or.inl hxK
    let xN : N :=
      ⟨x, hN.ge (IntermediateField.subset_adjoin F S hxS)⟩
    let xK : K := ⟨x, hxK⟩
    have hkemb :
        vK.embedding = w'.embedding.comp (algebraMap K ↥N) :=
      InfinitePlace.comap_embedding_of_isReal
        (f := algebraMap K ↥N) (w := w') hvKreal
    have hkemb_conj :
        ComplexEmbedding.conjugate vK.embedding =
          (ComplexEmbedding.conjugate w'.embedding).comp
            (algebraMap K ↥N) := by
      rw [hkemb, ComplexEmbedding.conjugate_comp]
    have hxN : algebraMap K ↥N xK = xN := by
      apply Subtype.ext
      rfl
    have hkval : vK.embedding xK = w'.embedding xN := by
      rw [← hxN]
      exact congrArg (fun f => f xK) hkemb
    have hkval_conj :
        (ComplexEmbedding.conjugate vK.embedding) xK =
          (ComplexEmbedding.conjugate w'.embedding) xN := by
      rw [← hxN]
      exact congrArg (fun f => f xK) hkemb_conj
    calc
      ψ xN = (ComplexEmbedding.conjugate w'.embedding) xN := rfl
      _ = (ComplexEmbedding.conjugate vK.embedding) xK := by
        symm
        exact hkval_conj
      _ = vK.embedding xK := by
        exact congrArg (fun f => f xK)
          (InfinitePlace.conjugate_embedding_eq_of_isReal hvKreal)
      _ = w'.embedding xN := hkval
      _ = φ xN := rfl
  have hgenM : ∀ x (hxM : x ∈ M),
      let hxS : x ∈ S := Or.inr hxM
      let xN : N :=
        ⟨x, hN.ge (IntermediateField.subset_adjoin F S hxS)⟩
      let xM : M := ⟨x, hxM⟩
      ψ xN = φ xN := by
    intro x hxM
    let hxS : x ∈ S := Or.inr hxM
    let xN : N :=
      ⟨x, hN.ge (IntermediateField.subset_adjoin F S hxS)⟩
    let xM : M := ⟨x, hxM⟩
    have hmemb :
        vM.embedding = w'.embedding.comp (algebraMap M ↥N) :=
      InfinitePlace.comap_embedding_of_isReal
        (f := algebraMap M ↥N) (w := w') hvMreal
    have hmemb_conj :
        ComplexEmbedding.conjugate vM.embedding =
          (ComplexEmbedding.conjugate w'.embedding).comp
            (algebraMap M ↥N) := by
      rw [hmemb, ComplexEmbedding.conjugate_comp]
    have hxN : algebraMap M ↥N xM = xN := by
      apply Subtype.ext
      rfl
    have hmval : vM.embedding xM = w'.embedding xN := by
      rw [← hxN]
      exact congrArg (fun f => f xM) hmemb
    have hmval_conj :
        (ComplexEmbedding.conjugate vM.embedding) xM =
          (ComplexEmbedding.conjugate w'.embedding) xN := by
      rw [← hxN]
      exact congrArg (fun f => f xM) hmemb_conj
    calc
      ψ xN = (ComplexEmbedding.conjugate w'.embedding) xN := rfl
      _ = (ComplexEmbedding.conjugate vM.embedding) xM := by
        symm
        exact hmval_conj
      _ = vM.embedding xM := by
        exact congrArg (fun f => f xM)
          (InfinitePlace.conjugate_embedding_eq_of_isReal hvMreal)
      _ = w'.embedding xN := hmval
      _ = φ xN := rfl
  have hψφ : ψ = φ := by
    refine IntermediateField.algHom_ext_of_eq_adjoin
      (F := F) (E := AlgebraicClosure F) (S := N) (K := ℂ) hN ?_
    intro x hx
    rcases hx with hxK | hxM
    · simpa [S] using hgenK x hxK
    · simpa [S] using hgenM x hxM
  have hconj :
      ComplexEmbedding.conjugate w'.embedding = w'.embedding := by
    simpa [ψ, φ] using
      congrArg (fun f : ↥N →ₐ[F] ℂ => (f : ↥N →+* ℂ)) hψφ
  exact InfinitePlace.isReal_iff.mpr
    (ComplexEmbedding.isReal_iff.mpr hconj)

/-- Everywhere-unramified finite Galois extensions are closed under
compositum inside a fixed algebraic closure. -/
theorem two_field_sup_isEverywhereUnramified
    (F : Type) [Field F] [NumberField F]
    (K M : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F K] [FiniteDimensional F M]
    [FiniteDimensional F ↥(K ⊔ M)]
    [NumberField K] [NumberField M] [NumberField ↥(K ⊔ M)]
    [IsGalois F K] [IsGalois F M] [IsGalois F ↥(K ⊔ M)]
    (hK : IsEverywhereUnramified F K)
    (hM : IsEverywhereUnramified F M) :
    IsEverywhereUnramified F ↥(K ⊔ M) := by
  refine IsEverywhereUnramified.of_local F ↥(K ⊔ M) ?_ ?_
  · intro 𝔭 𝔓 hp hne h𝔓
    exact two_field_sup_locally_unramified F 𝔭 hp hne K M
      (fun 𝔔 h𝔔 => hK.unramified_at_finite 𝔭 𝔔 hp hne h𝔔)
      (fun 𝔔 h𝔔 => hM.unramified_at_finite 𝔭 𝔔 hp hne h𝔔)
      𝔓 h𝔓
  · exact two_field_sup_real_lifts_real F K M hK hM

/-- The ground field, viewed as an extension of itself, is everywhere
unramified. -/
theorem isEverywhereUnramified_self
    (F : Type) [Field F] [NumberField F] :
    IsEverywhereUnramified F F := by
  refine IsEverywhereUnramified.of_local F F ?_ ?_
  · intro 𝔭 𝔓 hp hne h𝔓
    letI : 𝔭.IsPrime := hp
    letI : 𝔓.IsPrime := h𝔓.1
    letI : 𝔓.LiesOver 𝔭 := h𝔓.2
    exact Ideal.ramificationIdx_eq_one 𝔓 (𝓞 F)
  · intro w hw w' hw'
    have hwEq : w' = w := by
      rw [Algebra.algebraMap_self, InfinitePlace.comap_id] at hw'
      exact hw'
    rw [hwEq]
    exact hw

/-- Every finite compositum occurring in the definition of the maximal
everywhere-unramified pro-`p` field is itself everywhere unramified. -/
theorem maximalUnramifiedFiniteStage_isEverywhereUnramified
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (s : Finset (maximalUnramifiedProPFIndex F p))
    [NumberField (maximalUnramifiedFiniteStage F p s)] :
    IsEverywhereUnramified F (maximalUnramifiedFiniteStage F p s) := by
  classical
  let P : Finset (maximalUnramifiedProPFIndex F p) → Prop :=
    fun t =>
      ∀ [_inst : NumberField (maximalUnramifiedFiniteStage F p t)],
        IsEverywhereUnramified F (maximalUnramifiedFiniteStage F p t)
  have hP : ∀ t : Finset (maximalUnramifiedProPFIndex F p), P t := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        intro _inst
        have hEmpty :
            maximalUnramifiedFiniteStage F p
                (∅ : Finset (maximalUnramifiedProPFIndex F p)) =
              (⊥ : IntermediateField F (AlgebraicClosure F)) := by
          simp [maximalUnramifiedFiniteStage]
        let eBot :
            F ≃ₐ[F]
              ↥(maximalUnramifiedFiniteStage F p
                (∅ : Finset (maximalUnramifiedProPFIndex F p))) :=
          (IntermediateField.botEquiv F (AlgebraicClosure F)).symm.trans
            (IntermediateField.equivOfEq hEmpty.symm)
        exact IsEverywhereUnramified.transport eBot
          (isEverywhereUnramified_self F)
    | @insert i t hit ih =>
        intro _inst
        let T : IntermediateField F (AlgebraicClosure F) :=
          maximalUnramifiedFiniteStage F p t
        letI : FiniteDimensional F i.M := i.hfd
        letI : NumberField i.M := i.hnf
        letI : IsGalois F i.M := i.hg
        letI : ∀ j : maximalUnramifiedProPFIndex F p,
            FiniteDimensional F j.M := fun j => j.hfd
        letI : FiniteDimensional F T := by
          change FiniteDimensional F ↥(⨆ j ∈ t, j.M)
          exact IntermediateField.finiteDimensional_iSup_of_finset
            (K := F) (L := AlgebraicClosure F)
            (t := fun j : maximalUnramifiedProPFIndex F p => j.M) (s := t)
        letI : NumberField T := NumberField.of_module_finite F T
        letI : IsGalois F T := finsetSup_isGalois (F := F) (p := p) (s := t)
        letI : FiniteDimensional F ↥(i.M ⊔ T) :=
          IntermediateField.finiteDimensional_sup (K := F) (E1 := i.M) (E2 := T)
        letI : NumberField ↥(i.M ⊔ T) :=
          NumberField.of_module_finite F ↥(i.M ⊔ T)
        letI : IsGalois F ↥(i.M ⊔ T) := by infer_instance
        have hi : IsEverywhereUnramified F i.M := i.hunr
        have hT : IsEverywhereUnramified F T := by
          simpa [T] using
            (ih :
              IsEverywhereUnramified F
                (maximalUnramifiedFiniteStage F p t))
        have hSup : IsEverywhereUnramified F ↥(i.M ⊔ T) :=
          two_field_sup_isEverywhereUnramified F i.M T hi hT
        have hInsert :
            (i.M ⊔ T : IntermediateField F (AlgebraicClosure F)) =
              maximalUnramifiedFiniteStage F p (insert i t) := by
          simpa [T, maximalUnramifiedFiniteStage] using
            (Finset.iSup_insert i t
              (fun j : maximalUnramifiedProPFIndex F p => j.M)).symm
        exact IsEverywhereUnramified.transport
          (IntermediateField.equivOfEq hInsert) hSup
  exact hP s

/-- A finite Galois intermediate field of the maximal everywhere-unramified
pro-`p` compositum is everywhere unramified over the ground field. -/
theorem finite_galois_subextension_of_maximalUnramified_isEverywhereUnramified
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (L : IntermediateField F (maximalUnramifiedProPF F p))
    [FiniteDimensional F L] [NumberField L] [IsGalois F L] :
    IsEverywhereUnramified F L := by
  classical
  let L₀ : IntermediateField F (AlgebraicClosure F) :=
    IntermediateField.lift L
  let e : L ≃ₐ[F] L₀ := IntermediateField.liftAlgEquiv L
  letI : FiniteDimensional F L₀ := e.toLinearEquiv.finiteDimensional
  letI : NumberField L₀ := NumberField.of_module_finite F L₀
  letI : IsGalois F L₀ := IsGalois.of_algEquiv e
  obtain ⟨s, hs⟩ :=
    finiteIntermediate_lift_le_finsetSup (F := F) (p := p) (L := L)
  let M : IntermediateField F (AlgebraicClosure F) :=
    maximalUnramifiedFiniteStage F p s
  have hLM : L₀ ≤ M := by
    simpa [L₀, M, maximalUnramifiedFiniteStage] using hs
  letI : ∀ i : maximalUnramifiedProPFIndex F p,
      FiniteDimensional F i.M := fun i => i.hfd
  letI : FiniteDimensional F M := by
    change FiniteDimensional F ↥(⨆ i ∈ s, i.M)
    exact IntermediateField.finiteDimensional_iSup_of_finset
      (K := F) (L := AlgebraicClosure F)
      (t := fun i : maximalUnramifiedProPFIndex F p => i.M) (s := s)
  letI : NumberField M := NumberField.of_module_finite F M
  have hM : IsEverywhereUnramified F M :=
    maximalUnramifiedFiniteStage_isEverywhereUnramified F p s
  have hL₀ : IsEverywhereUnramified F L₀ :=
    IsEverywhereUnramified.descend_intermediateField hLM hM
  exact IsEverywhereUnramified.transport e.symm hL₀

end Submission.Tower
