import Submission.P2M.Context_7c75f201f0ea4bd18324164dd075a3b8
import Submission.Definitions.Def_Geometry_Equichordal_ComplexProjective
                                                             

open Topology Filter Metric Set

namespace Geometry.Equichordal

private theorem unitVector_compact (n : ℕ) : CompactSpace (UnitVector n) := by
  change CompactSpace {v : Fin (n + 1) → ℂ // ‖v‖ = 1}
  have hset : {v : Fin (n + 1) → ℂ | ‖v‖ = 1} =
      sphere (0 : Fin (n + 1) → ℂ) 1 := by
    ext v
    simp
  let e : {v : Fin (n + 1) → ℂ // ‖v‖ = 1} ≃ₜ
      sphere (0 : Fin (n + 1) → ℂ) 1 := Homeomorph.setCongr hset
  let _ : CompactSpace (sphere (0 : Fin (n + 1) → ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  exact e.symm.compactSpace
private theorem unitComplex_action_continuous (n : ℕ) :
    Continuous fun p : UnitComplex × UnitVector n => p.1 • p.2 := by
  apply Continuous.subtype_mk
  fun_prop
private theorem unitComplex_compact : CompactSpace UnitComplex := by
  let f : UnitComplex → ℂ := fun u => (u.1 : ℂ)
  have hf : Topology.IsEmbedding f :=
    Units.isEmbedding_val₀.comp Topology.IsEmbedding.subtypeVal
  have himage : f '' Set.univ = sphere (0 : ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨u, -, rfl⟩
      change dist ((u.1 : ℂˣ) : ℂ) 0 = 1
      rw [dist_zero_right]
      exact u.2
    · intro hz
      have hnorm : ‖z‖ = 1 := by
        simpa [mem_sphere_zero_iff_norm] using hz
      have hz0 : z ≠ 0 := by
        intro hzero
        simp [hzero] at hnorm
      let u : UnitComplex := ⟨Units.mk0 z hz0, by
        change ‖z‖ = 1
        exact hnorm⟩
      exact ⟨u, Set.mem_univ u, rfl⟩
  refine isCompact_univ_iff.mp ?_
  apply hf.isCompact_iff.mpr
  rw [himage]
  exact isCompact_sphere 0 1
private theorem unitComplexOrbitRel_closed (n : ℕ) :
    IsClosed {p : UnitVector n × UnitVector n |
      (unitComplexOrbitRel n).r p.1 p.2} := by
  let _ : CompactSpace UnitComplex := unitComplex_compact
  let _ : CompactSpace (UnitVector n) := unitVector_compact n
  let _ : T2Space (UnitVector n) := by
    change T2Space {v : Fin (n + 1) → ℂ // ‖v‖ = 1}
    infer_instance
  let f : UnitComplex × UnitVector n → UnitVector n × UnitVector n :=
    fun p => (p.1 • p.2, p.2)
  have hf : Continuous f :=
    (unitComplex_action_continuous n).prodMk continuous_snd
  have himage : f '' Set.univ =
      {p : UnitVector n × UnitVector n |
        (unitComplexOrbitRel n).r p.1 p.2} := by
    ext p
    constructor
    · rintro ⟨⟨u, v⟩, -, rfl⟩
      change (unitComplexOrbitRel n).r (u • v) v
      rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
        MulAction.mem_orbit_iff]
      exact ⟨u, rfl⟩
    · intro hp
      change (unitComplexOrbitRel n).r p.1 p.2 at hp
      rw [unitComplexOrbitRel, MulAction.orbitRel_apply,
        MulAction.mem_orbit_iff] at hp
      obtain ⟨u, hu⟩ := hp
      refine ⟨(u, p.2), Set.mem_univ _, ?_⟩
      apply Prod.ext
      · exact hu
      · rfl
  rw [← himage]
  exact (isCompact_univ.image hf).isClosed
private theorem cp_compact (n : ℕ) : CompactSpace (CP n) := by
  exact @Quotient.compactSpace (UnitVector n) (unitVectorTopologicalSpace n)
    (unitComplexOrbitRel n) (unitVector_compact n)
private theorem cp_t2 (n : ℕ) : T2Space (CP n) := by
  let _ : ContinuousSMul UnitComplex (UnitVector n) :=
    ⟨unitComplex_action_continuous n⟩
  apply (t2Space_iff_of_isOpenQuotientMap
    MulAction.isOpenQuotientMap_quotientMk).2
  have hq : IsClosed {q : UnitVector n × UnitVector n |
      Quotient.mk (unitComplexOrbitRel n) q.1 =
        Quotient.mk (unitComplexOrbitRel n) q.2} := by
    rw [show {q : UnitVector n × UnitVector n |
        Quotient.mk (unitComplexOrbitRel n) q.1 =
          Quotient.mk (unitComplexOrbitRel n) q.2} =
        {q | (unitComplexOrbitRel n).r q.1 q.2} by
      ext q
      exact Quotient.eq]
    exact unitComplexOrbitRel_closed n
  exact hq
private theorem cp_secondCountable (n : ℕ) : SecondCountableTopology (CP n) := by
  let _ : ContinuousSMul UnitComplex (UnitVector n) :=
    ⟨unitComplex_action_continuous n⟩
  let _ : SecondCountableTopology (UnitVector n) := by
    change SecondCountableTopology {v : Fin (n + 1) → ℂ // ‖v‖ = 1}
    infer_instance
  exact ContinuousConstSMul.secondCountableTopology

end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_9f11fbe022084b9caad12857a795e513.solution (n : ℕ) :
    CompactSpace (CP n) ∧ T2Space (CP n) ∧ SecondCountableTopology (CP n) ∧
    IsOpenQuotientMap (Quotient.mk (unitComplexOrbitRel n)) := by
  let : ContinuousSMul UnitComplex (UnitVector n) := ⟨unitComplex_action_continuous n⟩
  exact ⟨cp_compact n, cp_t2 n, cp_secondCountable n,
    MulAction.isOpenQuotientMap_quotientMk⟩

