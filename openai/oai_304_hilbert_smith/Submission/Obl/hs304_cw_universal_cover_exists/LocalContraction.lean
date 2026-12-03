import Mathlib

/-! # From local nullhomotopies of inclusions to based loop nullhomotopies -/

open Set Topology

namespace Submission.Obl.hs304_cw_universal_cover_exists

universe u v

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

set_option backward.isDefEq.respectTransparency false in
/-- A nullhomotopic map kills each based loop, even when its nullhomotopy
moves the basepoint. -/
theorem map_loop_nullhomotopic {f : ContinuousMap X Y} (hf : f.Nullhomotopic)
    (x : X) (γ : Path x x) : (γ.map f.continuous).Homotopic (Path.refl (f x)) := by
  obtain ⟨y, ⟨H⟩⟩ := hf
  have hh := Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H γ)
  have hconst : γ.map (ContinuousMap.const X y).continuous = Path.refl y := by
    ext t
    rfl
  open Path.Homotopic.Quotient in
    have he : trans (mk (γ.map f.continuous)) (mk (H.evalAt x)) = mk (H.evalAt x) := by
      change trans (mk (γ.map f.continuous)) (mk (H.evalAt x)) =
        trans (mk (H.evalAt x)) (mk (γ.map (ContinuousMap.const X y).continuous)) at hh
      dsimp only [ContinuousMap.const_apply] at hh
      rw [hconst, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl] at hh
      exact hh
    have hc := congrArg (fun (p : Path.Homotopic.Quotient (f x) y) =>
      p.trans (mk (H.evalAt x)).symm) he
    apply Path.Homotopic.Quotient.eq.mp
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.mk_refl] using hc

/-- A neighborhood whose inclusion is nullhomotopic has only ambiently trivial loops. -/
theorem loops_nullhomotopic_of_inclusion {U : Set X}
    (hU : (⟨Subtype.val, continuous_subtype_val⟩ : ContinuousMap U X).Nullhomotopic)
    (x : X) (hx : x ∈ U) (γ : Path x x) (hγ : ∀ t, γ t ∈ U) :
    γ.Homotopic (Path.refl x) := by
  let p : Path (⟨x, hx⟩ : U) ⟨x, hx⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩,
      Subtype.ext γ.source, Subtype.ext γ.target⟩
  exact map_loop_nullhomotopic hU ⟨x, hx⟩ p

/-- Local contractibility gives open neighborhoods with ambiently nullhomotopic inclusions. -/
theorem exists_nullhomotopic_neighborhood (hX : LocallyContractibleSpace X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (ContinuousMap.subtypeVal U).Nullhomotopic := by
  obtain ⟨V, hVuniv, hVx, hVnull⟩ := hX x univ Filter.univ_mem
  obtain ⟨U, hUV, hUo, hxU⟩ := mem_nhds_iff.mp hVx
  have hVnull' : (ContinuousMap.subtypeVal V).Nullhomotopic := by
    exact hVnull.comp_right (ContinuousMap.subtypeVal (univ : Set X))
  exact ⟨U, hUo, hxU, hVnull'.comp_left (ContinuousMap.inclusion hUV)⟩

/-- Classical local contractibility implies semilocal simple connectivity. -/
theorem semilocal_of_locallyContractible (hX : LocallyContractibleSpace X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x) := by
  obtain ⟨U, hUo, hxU, hUnull⟩ := exists_nullhomotopic_neighborhood hX x
  exact ⟨U, hUo, hxU, fun γ hγ => loops_nullhomotopic_of_inclusion hUnull x hxU γ hγ⟩

/-- Local contractibility of a neighborhood retract gives semilocal simple
connectivity at each point of that retract in the ambient space. -/
theorem semilocal_of_neighborhood_retraction {E N : Set X} (hEN : E ⊆ N)
    (hNo : IsOpen N) (r : ContinuousMap N E)
    (hr : r.comp (ContinuousMap.inclusion hEN) = ContinuousMap.id E)
    (hH : (ContinuousMap.subtypeVal N).Homotopic ((ContinuousMap.subtypeVal E).comp r))
    (hE : LocallyContractibleSpace E) (x : E) :
    ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      ∀ γ : Path x.val x.val, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x.val) := by
  obtain ⟨V, hVo, hxV, hVnull⟩ := exists_nullhomotopic_neighborhood hE x
  let S : Set N := r ⁻¹' V
  let U : Set X := Subtype.val '' S
  have hSo : IsOpen S := hVo.preimage r.continuous
  have hUo : IsOpen U := hNo.isOpenMap_subtype_val S hSo
  have hrx : r ⟨x.val, hEN x.property⟩ = x :=
    congrArg (fun f : ContinuousMap E E => f x) hr
  have hxU : x.val ∈ U := by
    refine ⟨⟨x.val, hEN x.property⟩, ?_, rfl⟩
    change r ⟨x.val, hEN x.property⟩ ∈ V
    rwa [hrx]
  have hUN : U ⊆ N := by
    rintro _ ⟨z, -, rfl⟩
    exact z.property
  let j : ContinuousMap U N := ContinuousMap.inclusion hUN
  have hjV : ∀ z : U, r (j z) ∈ V := by
    rintro ⟨z, hz⟩
    obtain ⟨w, hw, he⟩ := hz
    have hj : j ⟨z, ⟨w, hw, he⟩⟩ = w := Subtype.ext he.symm
    rw [hj]
    exact hw
  let k : ContinuousMap U V := ⟨fun z => ⟨r (j z), hjV z⟩,
    (r.continuous.comp j.continuous).subtype_mk _⟩
  have hnull : ((ContinuousMap.subtypeVal E).comp
      ((ContinuousMap.subtypeVal V).comp k)).Nullhomotopic :=
    (hVnull.comp_left k).comp_right (ContinuousMap.subtypeVal E)
  have hnull' : ((ContinuousMap.subtypeVal U) : ContinuousMap U X).Nullhomotopic := by
    obtain ⟨y, hy⟩ := hnull
    obtain ⟨H⟩ := hH
    exact ⟨y, ContinuousMap.Homotopic.trans ⟨H.compContinuousMap j⟩ hy⟩
  exact ⟨U, hUo, hxU,
    fun γ hγ => loops_nullhomotopic_of_inclusion hnull' x.val hxU γ hγ⟩

end Submission.Obl.hs304_cw_universal_cover_exists
