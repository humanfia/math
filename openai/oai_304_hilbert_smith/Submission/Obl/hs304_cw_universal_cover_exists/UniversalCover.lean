import Submission.Obl.hs304_cw_universal_cover_exists.PathLift

/-! # Universal covering existence from semilocal simple connectivity -/

open Set Topology
open scoped Submission.Obl.hs304_cw_universal_cover_exists.PathCover

namespace Submission.Obl.hs304_cw_universal_cover_exists

universe u

variable {X : Type u} [TopologicalSpace X]

/-- Local nullhomotopy at a single center gives path uniqueness on a smaller
path-connected open neighborhood. -/
theorem local_pathsTrivial_of_loops [LocallyPathConnectedSpace X] (x : X)
    (h : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧ PathCover.PathsTrivialIn V := by
  obtain ⟨U, hUo, hxU, hU⟩ := h
  let V := pathComponentIn U x
  have hxV : x ∈ V := mem_pathComponentIn_self hxU
  have hVc : IsPathConnected V := isPathConnected_pathComponentIn hxU
  refine ⟨V, hUo.pathComponentIn x, hxV, hVc, ?_⟩
  intro y z p q hp hq
  have hyV : y ∈ V := by simpa using hp 0
  obtain ⟨r, hr⟩ := hVc.joinedIn x hxV y hyV
  have hrU : range r ⊆ U := fun _ ⟨t, ht⟩ => ht ▸ pathComponentIn_subset (hr t)
  have hpU : range p ⊆ U := fun _ ⟨t, ht⟩ => ht ▸ pathComponentIn_subset (hp t)
  have hqU : range q ⊆ U := fun _ ⟨t, ht⟩ => ht ▸ pathComponentIn_subset (hq t)
  let γ : Path x x := (r.trans p).trans (q.symm.trans r.symm)
  have hγU : range γ ⊆ U := by
    simp only [γ, Path.trans_range, Path.symm_range]
    exact union_subset (union_subset hrU hpU) (union_subset hqU hrU)
  have hh := Path.Homotopic.Quotient.eq.mpr (hU γ (fun t => hγU ⟨t, rfl⟩))
  open Path.Homotopic.Quotient in
    have he : trans (trans (mk r) (mk p)) (trans (symm (mk q)) (symm (mk r))) = refl x := by
      simpa only [γ, mk_trans, mk_symm, mk_refl] using hh
    have hc := congrArg (fun k => trans (trans (symm (mk r)) k) (mk r)) he
    simp only [trans_assoc, symm_trans, trans_refl] at hc
    have hc' : trans (mk p) (symm (mk q)) = refl y := by
      simpa only [← trans_assoc, symm_trans, refl_trans] using hc
    have hc'' := congrArg (fun k => trans k (mk q)) hc'
    apply Path.Homotopic.Quotient.eq.mp
    simpa only [trans_assoc, symm_trans, trans_refl, refl_trans] using hc''

/-- A path-connected, locally path-connected space with semilocally trivial loops
has a simply connected, surjective covering. -/
theorem exists_simplyConnected_cover (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)) :
    ∃ (W : Type u) (_ : TopologicalSpace W), SimplyConnectedSpace W ∧
      ∃ p : ContinuousMap W X, IsCoveringMap p ∧ Function.Surjective p := by
  let a : X := Classical.choice (inferInstance : Nonempty X)
  have cov : IsCoveringMap (PathCover.point : PathCover a → X) :=
    PathCover.isCoveringMap_point (fun x => local_pathsTrivial_of_loops x (h x))
  exact ⟨PathCover a, inferInstance, PathCover.simplyConnectedSpace cov,
    ⟨PathCover.point, PathCover.continuous_point⟩, cov, PathCover.surjective_point a⟩

/-- The same construction with the local path-uniqueness hypothesis explicit. -/
theorem exists_simplyConnected_cover_of_paths (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧
      PathCover.PathsTrivialIn U) :
    ∃ (W : Type u) (_ : TopologicalSpace W), SimplyConnectedSpace W ∧
      ∃ p : ContinuousMap W X, IsCoveringMap p ∧ Function.Surjective p := by
  let a : X := Classical.choice (inferInstance : Nonempty X)
  have cov : IsCoveringMap (PathCover.point : PathCover a → X) :=
    PathCover.isCoveringMap_point h
  exact ⟨PathCover a, inferInstance, PathCover.simplyConnectedSpace cov,
    ⟨PathCover.point, PathCover.continuous_point⟩, cov, PathCover.surjective_point a⟩

end Submission.Obl.hs304_cw_universal_cover_exists
