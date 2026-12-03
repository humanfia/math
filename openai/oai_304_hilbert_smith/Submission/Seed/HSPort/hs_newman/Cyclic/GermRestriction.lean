-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o001 `hs_newman` (accepted at 7a6a378dc46f),
-- file Submission/Obl/hs_newman/Cyclic/GermRestriction.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
module

/- Adapted from same-tree o008/x0017 commit 2618167, GermRestriction.lean. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.Germs

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Topology

noncomputable section

namespace Submission.Seed.HSPort.hs_newman.Cyclic.Relative

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A family is coherent if it is coherent in open neighborhoods and agrees
with their local classes under inclusion. -/
theorem locallyRepresented_of_open_cover (s : LocalFamily X n)
    (h : ∀ x : X, ∃ (U : Set X) (_hU : IsOpen U) (_hx : x ∈ U)
      (t : LocalFamily U n), LocallyRepresented t ∧
        ∀ z : U, openPointMap U z.val z.property n (t z) = s z.val) :
    LocallyRepresented s := by
  intro x
  obtain ⟨U, hU, hx, t, ht, hts⟩ := h x
  obtain ⟨K, hK, a, ha⟩ := ht ⟨x, hx⟩
  have hpre : (Subtype.val : U → X) ⁻¹' ((Subtype.val : U → X) '' K) ⊆ K := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := hz
    exact Subtype.ext hwz ▸ hw
  refine ⟨(Subtype.val : U → X) '' K, hU.isOpenMap_subtype_val.image_mem_nhds hK,
    supportMap (subtypeMap U) K ((Subtype.val : U → X) '' K) hpre n a, ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hnat : localizePoint w.val (mem_image_of_mem Subtype.val hw) n
      (supportMap (subtypeMap U) K ((Subtype.val : U → X) '' K) hpre n a) =
      openPointMap U w.val w.property n (localizePoint w hw n a) := by
    change (homologyMap (ContinuousMap.id X) _ _ _ n)
      ((homologyMap (subtypeMap U) _ _ _ n) a) =
      (homologyMap (subtypeMap U) _ _ _ n)
        ((homologyMap (ContinuousMap.id U) _ _ _ n) a)
    rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
    rfl
  rw [hnat, ha, hts]

/-- Restrict a family to an open subspace using the local inclusion isomorphism. -/
@[expose] def restrictLocalFamily [T1Space X] (s : LocalFamily X n)
    (U : Set X) (hU : IsOpen U) : LocalFamily U n :=
  fun x => (openPointEquiv U hU x.val x.property n).symm (s x.val)

theorem openPointMap_restrictLocalFamily [T1Space X] (s : LocalFamily X n)
    (U : Set X) (hU : IsOpen U) (x : U) :
    openPointMap U x.val x.property n (restrictLocalFamily s U hU x) = s x.val :=
  (openPointEquiv U hU x.val x.property n).apply_symm_apply _

/-- Coherence of local classes survives restriction to an open subspace. -/
theorem locallyRepresented_restrict [T1Space X] [RegularSpace X]
    {s : LocalFamily X n} (hs : LocallyRepresented s) (U : Set X) (hU : IsOpen U) :
    LocallyRepresented (restrictLocalFamily s U hU) := by
  intro x
  obtain ⟨K, hK, a, ha⟩ := hs x.val
  obtain ⟨L, hL, hLc, hLK⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hK (hU.mem_nhds x.property))
  have hLK' : L ⊆ K := hLK.trans inter_subset_left
  have hLU : L ⊆ U := hLK.trans inter_subset_right
  have hc : Lᶜ ∪ U = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ L
    · exact Or.inr (hLU hy)
    · exact Or.inl hy
  let e := excisionEquiv Lᶜ U hLc.isOpen_compl hU hc n
  let b := e.symm (localize hLK' n a)
  refine ⟨(Subtype.val : U → X) ⁻¹' L,
    continuous_subtype_val.continuousAt.preimage_mem_nhds hL, b, ?_⟩
  intro y hy
  apply (openPointEquiv U hU y.val y.property n).injective
  rw [show restrictLocalFamily s U hU y =
    (openPointEquiv U hU y.val y.property n).symm (s y.val) from rfl,
    LinearEquiv.apply_symm_apply]
  change openPointMap U y.val y.property n (localizePoint y hy n b) = s y.val
  calc
    _ = localizePoint y.val hy n (e b) := by
      change (homologyMap (subtypeMap U) _ _ _ n)
        ((homologyMap (ContinuousMap.id U) _ _ _ n) b) =
        (homologyMap (ContinuousMap.id X) _ _ _ n)
          ((homologyMap (subtypeMap U) _ _ _ n) b)
      rw [← LinearMap.comp_apply, homologyMap_comp, ← LinearMap.comp_apply, homologyMap_comp]
      rfl
    _ = localizePoint y.val hy n (localize hLK' n a) := by
      rw [show e b = localize hLK' n a from e.apply_symm_apply _]
    _ = _ := by
      rw [← LinearMap.comp_apply, localizePoint_trans]
      exact ha y.val (hLK' hy)

/-- A symmetry preserving a local family also preserves its restriction to
an invariant open subspace. -/
theorem restrictLocalFamily_preserved [T1Space X] (s : LocalFamily X n)
    (g : X ≃ₜ X) (hs : pushLocalFamily g s = s)
    (U : Set X) (hU : IsOpen U) (hgu : ∀ x, x ∈ U ↔ g x ∈ U) :
    pushLocalFamily (g.subtype hgu) (restrictLocalFamily s U hU) =
      restrictLocalFamily s U hU := by
  apply (pushLocalFamily_eq_iff _ _).mpr
  intro x
  let gr := g.subtype hgu
  have hnat : (openPointMap U (g x.val) (hgu x.val |>.mp x.property) n).comp
      (homeomorphPointEquiv gr x n).toLinearMap =
      (homeomorphPointEquiv g x.val n).toLinearMap.comp (openPointMap U x.val x.property n) := by
    change (homologyMap (subtypeMap U) _ _ _ n).comp
      (homologyMap (gr : C(U, U)) _ _ _ n) =
      (homologyMap (g : C(X, X)) _ _ _ n).comp
        (homologyMap (subtypeMap U) _ _ _ n)
    rw [homologyMap_comp, homologyMap_comp]
    rfl
  apply (openPointEquiv U hU (g x.val) (hgu x.val |>.mp x.property) n).injective
  change openPointMap U (g x.val) _ n
      (homeomorphPointEquiv gr x n (restrictLocalFamily s U hU x)) =
    openPointMap U (g x.val) _ n (restrictLocalFamily s U hU (gr x))
  refine (congrArg (fun k => k (restrictLocalFamily s U hU x)) hnat).trans ?_
  change homeomorphPointEquiv g x.val n
    (openPointMap U x.val x.property n (restrictLocalFamily s U hU x)) = _
  calc
    _ = s (g x.val) := by
      rw [openPointMap_restrictLocalFamily, homeomorphPointEquiv_apply_of_push_eq g s hs]
    _ = _ := (openPointMap_restrictLocalFamily s U hU (gr x)).symm

end Submission.Seed.HSPort.hs_newman.Cyclic.Relative
