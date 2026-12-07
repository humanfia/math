import Submission.Obl.hs304_cw_universal_cover_exists.NeighborhoodContraction

/-! # Elementary local-contractibility transport for CW cell charts -/

open Set Topology

namespace Submission.Obl.hs304_cw_universal_cover_exists

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Classical local contractibility is invariant under homeomorphisms. -/
theorem locallyContractible_of_homeomorph (e : X ≃ₜ Y) (hX : LocallyContractibleSpace X) :
    LocallyContractibleSpace Y := by
  intro y U hUy
  have hUx : e ⁻¹' U ∈ 𝓝 (e.symm y) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa using hUy)
  obtain ⟨W, hWU, hWx, hWnull⟩ := hX (e.symm y) (e ⁻¹' U) hUx
  let V := e '' W
  have hVU : V ⊆ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact hWU hx
  have hVy : V ∈ 𝓝 y := by
    simpa only [e.apply_symm_apply] using e.isOpenMap.image_mem_nhds hWx
  have hmem : ∀ z : V, e.symm z ∈ W := by
    rintro ⟨z, w, hw, rfl⟩
    simpa only [e.symm_apply_apply] using hw
  let i : ContinuousMap V W := ⟨fun z => ⟨e.symm z, hmem z⟩,
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let j : ContinuousMap (e ⁻¹' U) U := ⟨fun z => ⟨e z, z.property⟩,
    (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hnull := (hWnull.comp_left i).comp_right j
  have hmap : j.comp ((ContinuousMap.inclusion hWU).comp i) =
      ContinuousMap.inclusion hVU := by
    ext z
    exact e.apply_symm_apply z
  rw [hmap] at hnull
  exact ⟨V, hVU, hVy, hnull⟩

/-- Local contractibility on an open subspace gives the ambient local condition. -/
theorem localContractibility_at_of_isOpen {V : Set X} (hVo : IsOpen V)
    (hV : LocallyContractibleSpace V) (x : V) (U : Set X) (hU : U ∈ 𝓝 x.val) :
    ∃ (W : Set X) (hWU : W ⊆ U), W ∈ 𝓝 x.val ∧
      (ContinuousMap.inclusion hWU).Nullhomotopic := by
  exact localContractibility_at_of_strong_neighborhood_retraction
    (A := V) (N := V) subset_rfl hVo (ContinuousMap.id V) rfl
    (ContinuousMap.Homotopy.refl (ContinuousMap.subtypeVal V)) (fun _ _ => rfl) hV x U hU

/-- Real normed vector spaces have contractible ball neighborhood bases. -/
theorem normedSpace_stronglyLocallyContractible (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : StronglyLocallyContractibleSpace E := by
  apply StronglyLocallyContractibleSpace.of_bases (fun x : E => Metric.nhds_basis_ball)
  intro x r hr
  exact (convex_ball x r).contractibleSpace ⟨x, by simpa using hr⟩

end Submission.Obl.hs304_cw_universal_cover_exists
