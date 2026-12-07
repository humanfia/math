import Submission.P2M.Context_d8c4e36944694a738c30d9e916ef6950
import Submission.Definitions.Def_Geometry_Equichordal_CurrentImageGermQuotient
import Mathlib.Topology.Maps.Basic
                                                                    
                                  

open Geometry.Equichordal Topology Filter Set

theorem _root_.P2M_Sol_c3e4b9f9a9c34b93b459d5e1da945e14.solution {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f)
    (hlocal : ∀ a b, pointedImageGerm f a = pointedImageGerm f b →
      ∃ U V : Set X, IsOpen U ∧ a ∈ U ∧ IsOpen V ∧ b ∈ V ∧
        ∀ x ∈ U, ∀ y ∈ V, f x = f y →
          pointedImageGerm f x = pointedImageGerm f y) :
    IsOpenQuotientMap (currentImageGermQuotientMap f) ∧
      Continuous (currentImageGermProjection f) ∧
      range (currentImageGermProjection f) = range f ∧
      (∀ p : CurrentImageGermQuotient f, ∃ W : Set (CurrentImageGermQuotient f),
        IsOpen W ∧ p ∈ W ∧ InjOn (currentImageGermProjection f) W) ∧
      (∀ a, pointedImageGerm (currentImageGermProjection f)
        (currentImageGermQuotientMap f a) = pointedImageGerm f a) := by
  let q := currentImageGermQuotientMap f
  let π := currentImageGermProjection f
  have hqcont : Continuous q := continuous_quotient_mk'
  have hqsurj : Function.Surjective q := Quotient.mk_surjective
  have hqeq : ∀ x y, q x = q y ↔ pointedImageGerm f x = pointedImageGerm f y :=
    fun x y => Quotient.eq
  have hqopen : IsOpenMap q := by
    intro O hO
    apply isQuotientMap_quotient_mk'.isCoinducing.isOpen_preimage.mp
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    obtain ⟨a, haO, hab⟩ := hb
    have habg := (hqeq a b).mp hab
    obtain ⟨U, V, hU, haU, hV, hbV, hUV⟩ := hlocal a b habg
    have hA : U ∩ O ∈ 𝓝 a := inter_mem (hU.mem_nhds haU) (hO.mem_nhds haO)
    have him : f '' (U ∩ O) ∈ Filter.map f (𝓝 b) := by
      have hgerm : Filter.map f (𝓝 a) = Filter.map f (𝓝 b) := congrArg Prod.snd habg
      rw [← hgerm]
      exact image_mem_map hA
    filter_upwards [hV.mem_nhds hbV, him] with y hyV hy
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨x, hx.2, (hqeq x y).mpr (hUV x hx.1 y hyV hxy)⟩
  have hπcont : Continuous π := hf.quotient_lift _
  refine ⟨⟨hqsurj, hqcont, hqopen⟩, hπcont, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨a, rfl⟩ := hqsurj p
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨q a, rfl⟩
  · intro p
    obtain ⟨a, rfl⟩ := hqsurj p
    obtain ⟨U, V, hU, haU, hV, haV, hUV⟩ := hlocal a a rfl
    refine ⟨q '' (U ∩ V), hqopen _ (hU.inter hV), ⟨a, ⟨haU, haV⟩, rfl⟩, ?_⟩
    rintro p ⟨x, hx, rfl⟩ p' ⟨y, hy, rfl⟩ hxy
    exact (hqeq x y).mpr (hUV x hx.1 y hy.2 hxy)
  · intro a
    apply Prod.ext
    · rfl
    · change Filter.map π (𝓝 (q a)) = Filter.map f (𝓝 a)
      rw [← hqopen.map_nhds_eq hqcont.continuousAt, Filter.map_map]
      rfl

