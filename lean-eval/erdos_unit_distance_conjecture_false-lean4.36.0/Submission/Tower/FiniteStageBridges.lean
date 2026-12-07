/-
Small unconditional finite-stage lemmas adapted from
`logical-intelligence/erdos-unit-distance`, commit
`b6493074dd103ca32ea4f5e9b0bc9cb3a0379f2e` (Apache-2.0),
`Internal/ClassFieldTheory/Witness.lean`.
-/

import Submission.Tower.MaxUnramifiedProPGaloisGroupExtras

set_option linter.style.haveILetI false

namespace Submission.Tower

theorem finiteIntermediate_lift_le_finsetSup
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (L : IntermediateField F (maximalUnramifiedProPF F p))
    [FiniteDimensional F L] :
    ∃ s : Finset (maximalUnramifiedProPFIndex F p),
      IntermediateField.lift L ≤
        (⨆ i ∈ s, i.M : IntermediateField F (AlgebraicClosure F)) := by
  classical
  let I := maximalUnramifiedProPFIndex F p
  have hFG : L.FG := by
    simpa using
      (IntermediateField.essFiniteType_iff
        (F := F) (E := maximalUnramifiedProPF F p) (K := L)).mp
        (inferInstance : Algebra.EssFiniteType F L)
  have hx_all :
      ∀ x : maximalUnramifiedProPF F p,
        ∃ t : Finset I,
          (x : AlgebraicClosure F) ∈
            (⨆ i ∈ t, i.M : IntermediateField F (AlgebraicClosure F)) := by
    intro x
    have hx :
        (x : AlgebraicClosure F) ∈
          (⨆ i : I, i.M : IntermediateField F (AlgebraicClosure F)) := by
      simpa [MaxUnramifiedProPGaloisGroup.maximalUnramifiedProPF_eq_iSup_index
        (F := F) (p := p)] using x.2
    exact IntermediateField.exists_finset_of_mem_iSup hx
  choose t ht using hx_all
  obtain ⟨u, hu⟩ := hFG
  refine ⟨u.biUnion t, ?_⟩
  rw [← hu, IntermediateField.lift_adjoin,
    IntermediateField.adjoin_le_iff]
  rintro _ ⟨x, hx, rfl⟩
  have h1 : (⨆ i ∈ t x, i.M : IntermediateField F (AlgebraicClosure F)) ≤
      ⨆ i ∈ u.biUnion t, i.M :=
    iSup₂_le fun i hi => le_iSup₂_of_le (f := fun i (_ : i ∈ u.biUnion t) => i.M) i
      (Finset.subset_biUnion_of_mem t hx hi) le_rfl
  exact h1 (ht x)

theorem finsetSup_isGalois
    (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime]
    (s : Finset (maximalUnramifiedProPFIndex F p)) :
    IsGalois F
      ↥(⨆ i ∈ s, i.M : IntermediateField F (AlgebraicClosure F)) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · by_cases h : Nonempty (maximalUnramifiedProPFIndex F p)
    · letI := h
      have hempty :
          (⨆ i ∈ (∅ : Finset (maximalUnramifiedProPFIndex F p)), i.M :
            IntermediateField F (AlgebraicClosure F)) = ⊥ := by
        simp only [Finset.notMem_empty, iSup_false, iSup_const]
      rw [hempty]
      simpa using isGalois_bot (F := F) (E := AlgebraicClosure F)
    · letI : IsEmpty (maximalUnramifiedProPFIndex F p) :=
        not_nonempty_iff.mp h
      have hempty :
          (⨆ i ∈ (∅ : Finset (maximalUnramifiedProPFIndex F p)), i.M :
            IntermediateField F (AlgebraicClosure F)) = ⊥ := by
        rw [show (⨆ i ∈
            (∅ : Finset (maximalUnramifiedProPFIndex F p)), i.M :
              IntermediateField F (AlgebraicClosure F)) =
            ⨆ i : maximalUnramifiedProPFIndex F p,
              ⨆ _ : i ∈ (∅ : Finset (maximalUnramifiedProPFIndex F p)), i.M by rfl]
        rw [iSup_of_empty]
      rw [hempty]
      simpa using isGalois_bot (F := F) (E := AlgebraicClosure F)
  · intro i s _his ih
    rw [Finset.iSup_insert]
    let Ks : IntermediateField F (AlgebraicClosure F) := ⨆ j ∈ s, j.M
    haveI : IsGalois F Ks := by
      simpa [Ks] using ih
    haveI : IsGalois F i.M := i.hg
    simpa [Ks] using (inferInstance : IsGalois F ↥(i.M ⊔ Ks))

theorem fixedField_openNormal_finiteGalois
    (k : Type) [Field k]
    (K : Type) [Field K] [Algebra k K] [IsGalois k K]
    (N : OpenNormalSubgroup Gal(K/k)) :
    FiniteDimensional k
        (IntermediateField.fixedField (N : Subgroup Gal(K/k))) ∧
      IsGalois k (IntermediateField.fixedField (N : Subgroup Gal(K/k))) := by
  let H : ClosedSubgroup Gal(K/k) :=
    { toSubgroup := (N : Subgroup Gal(K/k))
      isClosed' := by
        change IsClosed (N.toOpenSubgroup : Set Gal(K/k))
        exact N.toOpenSubgroup.isClosed }
  let L := IntermediateField.fixedField (H : Subgroup Gal(K/k))
  have hfix : L.fixingSubgroup = (N : Subgroup Gal(K/k)) := by
    simpa [L] using InfiniteGalois.fixingSubgroup_fixedField
      (k := k) (K := K) H
  have hopen : IsOpen (L.fixingSubgroup : Set Gal(K/k)) := by
    simpa [hfix] using N.toOpenSubgroup.isOpen
  have hnormal : (L.fixingSubgroup : Subgroup Gal(K/k)).Normal := by
    simpa [hfix] using
      (show (N : Subgroup Gal(K/k)).Normal from inferInstance)
  have h :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois
      (k := k) (K := K) (L := L)).mp ⟨hopen, hnormal⟩
  simpa [L] using h

end Submission.Tower
