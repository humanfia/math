import Mathlib

/-! # Local contractions near a strong neighborhood retraction -/

open Set Topology unitInterval

namespace Submission.Obl.hs304_cw_universal_cover_exists

variable {X : Type*} [TopologicalSpace X]

/-- A strong deformation in a neighborhood onto a locally contractible subspace
gives local contractibility at every point of that subspace. The homotopy need
only take values in the ambient space. -/
theorem localContractibility_at_of_strong_neighborhood_retraction
    {A N : Set X} (hAN : A ⊆ N) (hNo : IsOpen N) (r : ContinuousMap N A)
    (hr : r.comp (ContinuousMap.inclusion hAN) = ContinuousMap.id A)
    (H : (ContinuousMap.subtypeVal N).Homotopy ((ContinuousMap.subtypeVal A).comp r))
    (hfix : ∀ (t : I) (a : A), H (t, ContinuousMap.inclusion hAN a) = a.val)
    (hA : LocallyContractibleSpace A) (a : A) (U : Set X) (hU : U ∈ 𝓝 a.val) :
    ∃ (V : Set X) (hVU : V ⊆ U), V ∈ 𝓝 a.val ∧
      (ContinuousMap.inclusion hVU).Nullhomotopic := by
  obtain ⟨O, hOU, hOo, haO⟩ := mem_nhds_iff.mp hU
  let Oa : Set A := Subtype.val ⁻¹' O
  have hOa : Oa ∈ 𝓝 a := (hOo.preimage continuous_subtype_val).mem_nhds haO
  obtain ⟨B, hBOa, hBa, hBnull⟩ := hA a Oa hOa
  obtain ⟨B', hB'B, hB'o, haB'⟩ := mem_nhds_iff.mp hBa
  let an : N := ContinuousMap.inclusion hAN a
  have hran : r an = a := congrArg (fun f : ContinuousMap A A => f a) hr
  have hprod : (univ : Set I) ×ˢ ({an} : Set N) ⊆ H ⁻¹' O := by
    rintro ⟨t, z⟩ ⟨-, rfl⟩
    change H (t, ContinuousMap.inclusion hAN a) ∈ O
    rw [hfix]
    exact haO
  obtain ⟨T, W, -, hWo, hT, hanW, hTW⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set I)) isCompact_singleton
    (hOo.preimage H.continuous) hprod
  have hanW' : an ∈ W := hanW (mem_singleton an)
  let S : Set N := W ∩ r ⁻¹' B'
  have hSo : IsOpen S := hWo.inter (hB'o.preimage r.continuous)
  have hanS : an ∈ S := ⟨hanW', by change r an ∈ B'; rwa [hran]⟩
  let V : Set X := Subtype.val '' S
  have hVo : IsOpen V := hNo.isOpenMap_subtype_val S hSo
  have haV : a.val ∈ V := ⟨an, hanS, rfl⟩
  have hVN : V ⊆ N := by
    rintro _ ⟨z, -, rfl⟩
    exact z.property
  let j : ContinuousMap V N := ContinuousMap.inclusion hVN
  have hjS : ∀ z : V, j z ∈ S := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw, he⟩ := hz
    have hj : j ⟨z, ⟨w, hw, he⟩⟩ = w := Subtype.ext he.symm
    rw [hj]
    exact hw
  have hHU : ∀ (t : I) (z : V), H (t, j z) ∈ U := by
    intro t z
    exact hOU (hTW ⟨hT (mem_univ t), (hjS z).1⟩)
  have hVU : V ⊆ U := by
    intro z hz
    have hzU := hHU 0 ⟨z, hz⟩
    rw [H.apply_zero] at hzU
    exact hzU
  let k : ContinuousMap V B := ⟨fun z => ⟨r (j z), hB'B (hjS z).2⟩,
    (r.continuous.comp j.continuous).subtype_mk _⟩
  let g : ContinuousMap Oa U := ⟨fun z => ⟨z.val.val, hOU z.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let f : ContinuousMap V U := g.comp ((ContinuousMap.inclusion hBOa).comp k)
  have hfnull : f.Nullhomotopic := (hBnull.comp_left k).comp_right g
  let K : (ContinuousMap.inclusion hVU).Homotopy f :=
    { toFun p := ⟨H (p.1, j p.2), hHU p.1 p.2⟩
      continuous_toFun := (H.continuous.comp
        (continuous_fst.prodMk (j.continuous.comp continuous_snd))).subtype_mk _
      map_zero_left z := Subtype.ext (H.apply_zero (j z))
      map_one_left z := Subtype.ext (H.apply_one (j z)) }
  obtain ⟨u, ⟨L⟩⟩ := hfnull
  exact ⟨V, hVU, hVo.mem_nhds haV, u, ⟨K.trans L⟩⟩

end Submission.Obl.hs304_cw_universal_cover_exists
