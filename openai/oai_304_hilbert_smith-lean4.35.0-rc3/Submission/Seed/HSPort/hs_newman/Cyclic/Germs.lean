-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/Germs.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from same-tree o008/x0017 commit 2618167, Germs.lean. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Chains

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A family of local homology classes. -/
abbrev LocalFamily (X : Type) [TopologicalSpace X] (n : ℕ) :=
  ∀ x : X, homology ({x}ᶜ : Set X) n

/-- A local family is coherent if near each point it is represented by one
relative homology class supported on a neighborhood. -/
@[expose] def LocallyRepresented (s : LocalFamily X n) : Prop :=
  ∀ x : X, ∃ K : Set X, K ∈ 𝓝 x ∧ ∃ a : homology Kᶜ n,
    ∀ y (hy : y ∈ K), localizePoint y hy n a = s y

theorem locallyRepresented_zsmul {s : LocalFamily X n} (hs : LocallyRepresented s) (r : ℤ) :
    LocallyRepresented (fun x => r • s x) := by
  intro x
  obtain ⟨K, hK, a, ha⟩ := hs x
  refine ⟨K, hK, r • a, ?_⟩
  intro y hy
  rw [map_zsmul, ha]

/-- Equality of coherent local homology families is an open condition. -/
theorem isOpen_eq_of_locallyRepresented [T2Space X] {s t : LocalFamily X n}
    (hs : LocallyRepresented s) (ht : LocallyRepresented t) :
    IsOpen {x | s x = t x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨K, hK, a, ha⟩ := hs x
  obtain ⟨L, hL, b, hb⟩ := ht x
  let c : homology (K ∩ L)ᶜ n :=
    localize inter_subset_left n a - localize inter_subset_right n b
  have hloc (y : X) (hy : y ∈ K ∩ L) : localizePoint y hy n c = s y - t y := by
    change localizePoint y hy n
      (localize inter_subset_left n a - localize inter_subset_right n b) = _
    rw [map_sub, ← LinearMap.comp_apply, localizePoint_trans,
      ← LinearMap.comp_apply, localizePoint_trans, ha, hb]
  have hxKL : x ∈ K ∩ L := ⟨mem_of_mem_nhds hK, mem_of_mem_nhds hL⟩
  have hz : localizePoint x hxKL n c = 0 := by rw [hloc, hx, sub_self]
  obtain ⟨V, hV, hxV, hvan⟩ := exists_open_localizePoint_eq_zero (K ∩ L) n c x hxKL hz
  apply mem_of_superset (inter_mem (inter_mem hK hL) (hV.mem_nhds hxV))
  intro y hy
  have h := hvan y hy.1 hy.2
  rw [hloc, sub_eq_zero] at h
  exact h

/-- In a coherent system of rank-one coordinates, the coordinate of any
coherent local class is locally constant. -/
theorem isLocallyConstant_local_coordinate [T2Space X]
    (e : ∀ x : X, homology ({x}ᶜ : Set X) n ≃ₗ[ℤ] ℤ)
    (he : LocallyRepresented (fun x => (e x).symm 1))
    (s : LocalFamily X n) (hs : LocallyRepresented s) :
    IsLocallyConstant (fun x => e x (s x)) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro r
  have hset : (fun x => e x (s x)) ⁻¹' {r} =
      {x | s x = r • (e x).symm 1} := by
    ext x
    change e x (s x) = r ↔ s x = r • (e x).symm 1
    constructor
    · intro h
      apply (e x).injective
      simpa only [map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id] using h
    · intro h
      rw [h, map_zsmul, LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id]
  rw [hset]
  exact isOpen_eq_of_locallyRepresented hs (locallyRepresented_zsmul he r)

/-- On a connected space, a coherent local class is determined by its value
at one point when a coherent local orientation has been chosen. -/
theorem localFamily_eq_of_eq_at [T2Space X] [PreconnectedSpace X]
    (e : ∀ x : X, homology ({x}ᶜ : Set X) n ≃ₗ[ℤ] ℤ)
    (he : LocallyRepresented (fun x => (e x).symm 1))
    (s t : LocalFamily X n) (hs : LocallyRepresented s) (ht : LocallyRepresented t)
    (x : X) (hx : s x = t x) : s = t := by
  have hs' := isLocallyConstant_local_coordinate e he s hs
  have ht' := isLocallyConstant_local_coordinate e he t ht
  funext y
  apply (e y).injective
  calc
    _ = e x (s x) := hs'.apply_eq_of_preconnectedSpace y x
    _ = e x (t x) := congrArg (e x) hx
    _ = _ := ht'.apply_eq_of_preconnectedSpace x y

variable {Y : Type} [TopologicalSpace Y]

theorem homeomorph_point_mapsTo (g : X ≃ₜ Y) (y : Y) :
    MapsTo (g : C(X, Y)) ({g.symm y}ᶜ) ({y}ᶜ) := by
  intro x hx hxy
  exact hx (g.injective (hxy.trans (g.apply_symm_apply y).symm))

/-- Push a family of local homology classes through a homeomorphism. -/
@[expose] def pushLocalFamily (g : X ≃ₜ Y) (s : LocalFamily X n) : LocalFamily Y n :=
  fun y => homologyMap (g : C(X, Y)) ({g.symm y}ᶜ) ({y}ᶜ)
    (homeomorph_point_mapsTo g y) n (s (g.symm y))

theorem pushLocalFamily_apply_image (g : X ≃ₜ Y) (s : LocalFamily X n) (x : X) :
    pushLocalFamily g s (g x) = homeomorphPointEquiv g x n (s x) := by
  change homologyMap (g : C(X, Y)) ({g.symm (g x)}ᶜ) ({g x}ᶜ) _ n (s (g.symm (g x))) =
    homologyMap (g : C(X, Y)) ({x}ᶜ) ({g x}ᶜ) _ n (s x)
  generalize_proofs hm
  revert hm
  rw [g.symm_apply_apply]
  intros
  rfl

theorem homeomorphPointEquiv_apply_of_push_eq (g : X ≃ₜ X) (s : LocalFamily X n)
    (h : pushLocalFamily g s = s) (x : X) :
    homeomorphPointEquiv g x n (s x) = s (g x) := by
  rw [← pushLocalFamily_apply_image, h]

theorem pushLocalFamily_eq_iff (g : X ≃ₜ X) (s : LocalFamily X n) :
    pushLocalFamily g s = s ↔ ∀ x, homeomorphPointEquiv g x n (s x) = s (g x) := by
  constructor
  · exact fun h x => homeomorphPointEquiv_apply_of_push_eq g s h x
  · intro h
    funext y
    obtain ⟨x, rfl⟩ := g.surjective y
    exact (pushLocalFamily_apply_image g s x).trans (h x)

/-- Homeomorphisms preserve coherent local homology families. -/
theorem locallyRepresented_push {s : LocalFamily X n} (hs : LocallyRepresented s)
    (g : X ≃ₜ Y) : LocallyRepresented (pushLocalFamily g s) := by
  intro y
  obtain ⟨K, hK, a, ha⟩ := hs (g.symm y)
  have hL : g '' K ∈ 𝓝 y := by
    simpa only [g.apply_symm_apply] using g.isOpenMap.image_mem_nhds hK
  have hpre : g ⁻¹' (g '' K) ⊆ K := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hx
    exact g.injective hzx ▸ hz
  refine ⟨g '' K, hL, supportMap (g : C(X, Y)) K (g '' K) hpre n a, ?_⟩
  intro z hz
  have hgz : g.symm z ∈ K := by
    apply hpre
    change g (g.symm z) ∈ g '' K
    rw [g.apply_symm_apply]
    exact hz
  change homologyMap (ContinuousMap.id Y) (g '' K)ᶜ ({z}ᶜ) _ n
    (homologyMap (g : C(X, Y)) Kᶜ (g '' K)ᶜ _ n a) =
    homologyMap (g : C(X, Y)) ({g.symm z}ᶜ) ({z}ᶜ) _ n (s (g.symm z))
  rw [← ha (g.symm z) hgz]
  change homologyMap (ContinuousMap.id Y) (g '' K)ᶜ ({z}ᶜ) _ n
    (homologyMap (g : C(X, Y)) Kᶜ (g '' K)ᶜ _ n a) =
    homologyMap (g : C(X, Y)) ({g.symm z}ᶜ) ({z}ᶜ) _ n
      (homologyMap (ContinuousMap.id X) Kᶜ ({g.symm z}ᶜ) _ n a)
  rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
  rfl

/-- At an identity germ, pushing a local family leaves its value unchanged. -/
theorem pushLocalFamily_eq_of_identity_near [T1Space X] (g : X ≃ₜ X)
    (s : LocalFamily X n) (x : X) (V : Set X) (hV : IsOpen V) (hx : x ∈ V)
    (hg : ∀ y ∈ V, g y = y) : pushLocalFamily g s x = s x := by
  have hgx : g x = x := hg x hx
  have hsym : g.symm x = x := g.injective ((g.apply_symm_apply x).trans hgx.symm)
  have hmaps : MapsTo (g : C(X, X)) ({x}ᶜ) ({x}ᶜ) := by
    intro y hy hyx
    exact hy (g.injective (hyx.trans hgx.symm))
  have hmap := homologyMap_eq_id_of_identity_near (g : C(X, X)) x hmaps V hV hx hg n
  have hlocal : pushLocalFamily g s x =
      homologyMap (g : C(X, X)) ({x}ᶜ) ({x}ᶜ) hmaps n (s x) := by
    unfold pushLocalFamily
    generalize_proofs hm
    revert hm
    rw [hsym]
    intros
    rfl
  rw [hlocal, hmap, LinearMap.id_apply]

/-- A homeomorphism with an identity germ preserves a coherent orientation on
a connected domain. No assumption on the order of the homeomorphism is used. -/
theorem pushLocalFamily_eq_of_identity_patch [T2Space X] [PreconnectedSpace X]
    (e : ∀ x : X, homology ({x}ᶜ : Set X) n ≃ₗ[ℤ] ℤ)
    (he : LocallyRepresented (fun x => (e x).symm 1))
    (g : X ≃ₜ X) (V : Set X) (hV : IsOpen V) (hne : V.Nonempty)
    (hg : ∀ y ∈ V, g y = y) :
    pushLocalFamily g (fun x => (e x).symm 1) = fun x => (e x).symm 1 := by
  obtain ⟨x, hx⟩ := hne
  apply localFamily_eq_of_eq_at e he _ _ (locallyRepresented_push he g) he x
  exact pushLocalFamily_eq_of_identity_near g _ x V hV hx hg

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
