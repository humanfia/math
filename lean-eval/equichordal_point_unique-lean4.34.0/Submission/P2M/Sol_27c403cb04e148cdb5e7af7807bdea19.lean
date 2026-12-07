import Submission.P2M.Context_741cae02869b490aa0842f26566430bd
import Submission.Theorems.Thm_Geometry_Equichordal_primitive_equalizer_isEmbedding_of_locally_injective
                                                                                             

open Geometry.Equichordal Set Filter Topology Function

private theorem primitive_parameter_embedding {X A B : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    (p : X → A) (r : A → B) (hp : Continuous p) (hr : Continuous r)
    (ho : IsOpenMap (r ∘ p)) (hi : IsLocallyInjective r)
    (hs : Injective (pointedImageGerm p)) :
    IsEmbedding p ∧ IsLocalHomeomorph (r ∘ p) := by
  let P : X → B × A := fun x => (r (p x), p x)
  have hP : Continuous P := (hr.comp hp).prodMk hp
  have hsep : Injective (pointedImageGerm P) := by
    intro x y h
    apply hs
    have hh := congrArg (fun v : (B × A) × Filter (B × A) =>
      (v.1.2, v.2.map Prod.snd)) h
    simpa [pointedImageGerm, Filter.map_map, P, Function.comp_def] using hh
  obtain ⟨hPe, hPl⟩ := primitive_equalizer_isEmbedding_of_locally_injective
    (id : B → B) r P hP ho hi (fun _ => rfl) hsep
  refine ⟨?_, hPl⟩
  exact IsEmbedding.of_comp hp (hr.prodMk continuous_id) hPe

theorem _root_.P2M_Sol_27c403cb04e148cdb5e7af7807bdea19.solution {X A B : Type*}
    [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    (p : X → A) (r : A → B) (hp : Continuous p)
    (hopen : IsOpenMap (r ∘ p))
    (hsep : Injective (pointedImageGerm p))
    (O : Set A) (hO : IsOpen O) (hrlocal : IsLocalHomeomorphOn r O)
    (hcover : O ⊆ range p) :
    IsLocalHomeomorphOn p (p ⁻¹' O) ∧
    IsLocalHomeomorphOn (r ∘ p) (p ⁻¹' O) ∧
    InjOn p (p ⁻¹' O) ∧
    ∃ e : (p ⁻¹' O) ≃ₜ O, ∀ x, (e x).val = p x.val := by
  let pO : (p ⁻¹' O) → O := fun x => ⟨p x.val, x.property⟩
  let rO : O → B := fun a => r a.val
  have hXp : IsOpenEmbedding (Subtype.val : (p ⁻¹' O) → X) :=
    (hO.preimage hp).isOpenEmbedding_subtypeVal
  have hAp : IsOpenEmbedding (Subtype.val : O → A) := hO.isOpenEmbedding_subtypeVal
  have hpO : Continuous pO := (hp.comp continuous_subtype_val).subtype_mk _
  have hrO : IsLocalHomeomorph rO := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact hrlocal.comp hAp.isLocalHomeomorph.isLocalHomeomorphOn (fun _ _ => Subtype.property _)
  have hopenO : IsOpenMap (rO ∘ pO) := hopen.comp hXp.isOpenMap
  have hsepO : Injective (pointedImageGerm pO) := by
    intro x y h
    apply Subtype.ext
    apply hsep
    have hh := congrArg (fun v : O × Filter O =>
      (v.1.val, v.2.map Subtype.val)) h
    have hmap (z : p ⁻¹' O) :
        Filter.map (Subtype.val ∘ pO) (𝓝 z) = Filter.map p (𝓝 z.val) := by
      rw [show Subtype.val ∘ pO = p ∘ Subtype.val from rfl,
        ← Filter.map_map, hXp.map_nhds_eq]
    simpa only [pointedImageGerm, Filter.map_map, hmap] using hh
  obtain ⟨hpOi, hqOl⟩ := primitive_parameter_embedding pO rO hpO hrO.continuous
    hopenO hrO.isLocallyInjective hsepO
  have hpOl : IsLocalHomeomorph pO := hqOl.of_comp hrO hpO
  have hpl : IsLocalHomeomorphOn p (p ⁻¹' O) := by
    have htotal : IsLocalHomeomorph (p ∘ (Subtype.val : (p ⁻¹' O) → X)) :=
      hAp.isLocalHomeomorph.comp hpOl
    have h := htotal.isLocalHomeomorphOn.of_comp_right
      (s := univ) hXp.isLocalHomeomorph.isLocalHomeomorphOn
    simpa only [image_univ, Subtype.range_val] using h
  refine ⟨hpl, hrlocal.comp hpl (fun _ hx => hx), ?_, ?_⟩
  · intro x hx y hy hxy
    exact congrArg Subtype.val (hpOi.injective (Subtype.ext hxy : pO ⟨x, hx⟩ = pO ⟨y, hy⟩))
  · have hsurj : Surjective pO := by
      intro a
      obtain ⟨x, hx⟩ := hcover a.property
      exact ⟨⟨x, show p x ∈ O from hx.symm ▸ a.property⟩, Subtype.ext hx⟩
    exact ⟨hpOl.toHomeomorphOfBijective ⟨hpOi.injective, hsurj⟩, fun _ => rfl⟩

