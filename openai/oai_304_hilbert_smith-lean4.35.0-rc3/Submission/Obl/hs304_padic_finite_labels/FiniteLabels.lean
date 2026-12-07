import Mathlib

namespace Submission.Obl.hs304_padic_finite_labels

open Set Filter Topology

/-- A finite quotient label on one orbit extends to an invariant open neighborhood
of that orbit, provided the stabilizer preserves the label. -/
theorem finite_labels_of_stabilizer
    {K : Type*} [AddGroup K] [TopologicalSpace K] [CompactSpace K]
    {W : Type*} [TopologicalSpace W] [T2Space W]
    [AddAction K W] [ContinuousVAdd K W]
    {J : Type*} [AddCommGroup J] [Finite J] [TopologicalSpace J] [T2Space J]
    (q : K →+ J) (hq : Continuous q)
    (x : W) (hx : ∀ a : K, a +ᵥ x = x → q a = 0) :
    ∃ (U : Set W) (β : W → J),
      IsOpen U ∧ U.Nonempty ∧ (∀ a : K, ∀ y ∈ U, a +ᵥ y ∈ U) ∧
      IsLocallyConstant (U.restrict β) ∧
      ∀ a : K, ∀ y ∈ U, β (a +ᵥ y) = β y + q a := by
  classical
  let C : J → Set W := fun j => (fun a : K => a +ᵥ x) '' (q ⁻¹' {j})
  have hCc (j : J) : IsCompact (C j) :=
    (isClosed_singleton.preimage hq).isCompact.image (by fun_prop)
  have hCd : Pairwise (fun i j : J => Disjoint (C i) (C j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    change b +ᵥ x = a +ᵥ x at hab
    have hfix : (-b + a) +ᵥ x = x := by
      rw [add_vadd, ← hab, neg_vadd_vadd]
    have hqeq : q a = q b := by
      have h := hx (-b + a) hfix
      exact (show q b = q a by
        simpa only [map_add, map_neg, neg_add_eq_zero] using h).symm
    exact hij ((mem_singleton_iff.mp ha).symm.trans
      (hqeq.trans (mem_singleton_iff.mp hb)))
  have hfilters : Pairwise (fun i j : J => Disjoint (𝓝ˢ (C i)) (𝓝ˢ (C j))) :=
    fun i j hij =>
      (SeparatedNhds.of_isCompact_isCompact (hCc i) (hCc j) (hCd hij)).disjoint_nhdsSet
  obtain ⟨V, hV, hVd⟩ := hfilters.exists_mem_filter_basis_of_disjoint
    (fun j => hasBasis_nhdsSet (C j))
  let N : Set W := {y | ∀ a : K, a +ᵥ y ∈ V (q a)}
  have hxN : x ∈ N := by
    intro a
    exact (hV (q a)).2 ⟨a, rfl, rfl⟩
  have hNo : IsOpen N := by
    have hNj (j : J) : IsOpen {y : W | ∀ a ∈ q ⁻¹' {j}, a +ᵥ y ∈ V j} := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      apply (isClosed_singleton.preimage hq).isCompact.eventually_forall_of_forall_eventually
      intro a ha
      have hc : Continuous (fun z : W × K => z.2 +ᵥ z.1) := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds ((hV j).1.mem_nhds (hy a ha))
    have hN : N = ⋂ j : J, {y : W | ∀ a ∈ q ⁻¹' {j}, a +ᵥ y ∈ V j} := by
      ext y
      simp only [N, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
      exact ⟨fun hy j a ha => ha ▸ hy a, fun hy a => hy (q a) a rfl⟩
    rw [hN]
    exact isOpen_iInter_of_finite hNj
  let U : Set W := ⋃ b : K, (fun y : W => b +ᵥ y) '' N
  have hUo : IsOpen U :=
    isOpen_iUnion (fun b => (Homeomorph.vadd b).isOpenMap N hNo)
  have hUne : U.Nonempty := ⟨x, mem_iUnion.mpr ⟨0, x, hxN, zero_vadd K x⟩⟩
  have hUi : ∀ a : K, ∀ y ∈ U, a +ᵥ y ∈ U := by
    intro a y hy
    obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨a + b, z, hz, add_vadd a b z⟩
  let β : W → J := fun y => if h : ∃ j : J, y ∈ V j then h.choose else 0
  have hβ {y : W} {j : J} (hy : y ∈ V j) : β y = j := by
    have hex : ∃ i : J, y ∈ V i := ⟨j, hy⟩
    dsimp [β]
    rw [dite_eq_left hex]
    by_contra hne
    exact Set.disjoint_left.mp (hVd hne) hex.choose_spec hy
  have hcover {y : W} (hy : y ∈ U) : y ∈ V (β y) := by
    obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp hy
    rw [hβ (hz b)]
    exact hz b
  refine ⟨U, β, hUo, hUne, hUi, ?_, ?_⟩
  · apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro j
    have hfiber : (U.restrict β) ⁻¹' {j} = (Subtype.val : U → W) ⁻¹' V j := by
      ext y
      change β (y : W) = j ↔ (y : W) ∈ V j
      exact ⟨fun h => h ▸ hcover y.property, fun h => hβ h⟩
    rw [hfiber]
    exact (hV j).1.preimage continuous_subtype_val
  · intro a y hy
    obtain ⟨b, z, hz, rfl⟩ := mem_iUnion.mp hy
    rw [← add_vadd, hβ (hz (a + b)), hβ (hz b), map_add, add_comm]

end Submission.Obl.hs304_padic_finite_labels
