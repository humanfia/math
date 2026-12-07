import Submission.Obl.hs304_as_polyhedral_refinement.FineCover

namespace Submission.Obl.hs304_as_polyhedral_refinement

open Set Function Geometry

/-- The finite-nerve assembly, with its analytic tolerance isolated as a hypothesis. -/
theorem refinement_of_tolerance (X : Type) [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {n N : ℕ}
    (K : SimplicialComplex ℝ (Fin N → ℝ)) (hK : K.faces.Finite)
    (a : C(X, K.space)) (c : Cochain K.space (n + 1))
    (hex : IsExact (fun v => c (a ∘ v))) (ε : ℝ) (hε : 0 < ε)
    (htransfer : ∀ (Y : Type) [TopologicalSpace Y] (f : Y → K.space) (g : C(Y, K.space)),
      (∀ y (t : unitInterval),
        (1 - (t : ℝ)) • (f y : Fin N → ℝ) + (t : ℝ) • (g y : Fin N → ℝ) ∈ K.space) →
      (∀ y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
        ∀ z ∈ U, ∀ w ∈ U, dist (f z) (f w) < ε) →
      IsExact (fun v => c (f ∘ v)) → IsExact (fun v => c (g ∘ v))) :
    ∃ (M : ℕ) (L : SimplicialComplex ℝ (Fin M → ℝ))
      (a' : C(X, L.space)) (rho : C(L.space, K.space)),
      L.faces.Finite ∧ a.Homotopic (rho.comp a') ∧ IsExact (fun v => c (rho ∘ v)) := by
  classical
  obtain ⟨u, hu⟩ := hex
  obtain ⟨m, U, z, hUo, hUc, hz, hsmall, hprim⟩ :=
    exists_fine_cover K hK a c u hu ε hε
  obtain ⟨P, hP⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hUc
  let rho := nerveMap U K a z hz
  refine ⟨m, nerve U, partitionMap U P hP, rho,
    standardComplex_finite (abstractNerve U), ⟨nerveHomotopy U K a z hz P hP⟩, ?_⟩
  apply htransfer (nerve U).space (a ∘ sample) rho
  · intro y t
    exact sample_mix_mem U K a z hz y t
  · exact sample_small a ε hsmall
  · exact sample_exact a c u hprim

end Submission.Obl.hs304_as_polyhedral_refinement
