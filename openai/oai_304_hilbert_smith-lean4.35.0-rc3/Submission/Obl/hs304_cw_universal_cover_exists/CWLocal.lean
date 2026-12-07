import Submission.Obl.hs304_cw_universal_cover_exists.StarLoops

/-!
# Local regularity of Hausdorff CW complexes

The input the path-class construction of a universal cover needs from a CW complex:

* `cw_locallyPathConnected`: a Hausdorff CW complex is locally path connected;
* `cw_hlocal`: every point has a path-connected open neighbourhood `U` such that any two paths
  inside `U` with the same endpoints are homotopic (rel endpoints) in the whole space.
-/

open Set Topology

namespace Submission.Obl.hs304_cw_universal_cover_exists

/-- If all loops at `x` inside a path-connected set `U` are null-homotopic, then any two paths
inside `U` with the same endpoints are homotopic. -/
theorem paths_homotopic_of_loops {Y : Type*} [TopologicalSpace Y] {U : Set Y} {x : Y}
    (hU : IsPathConnected U) (hx : x ∈ U)
    (h : ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x))
    (y z : Y) (p q : Path y z) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) : p.Homotopic q := by
  have hy : y ∈ U := by simpa using hp 0
  have hj := hU.joinedIn x hx y hy
  set ρ : Path x y := hj.somePath
  have hρ : ∀ t, ρ t ∈ U := hj.somePath_mem
  have hrange : ∀ t, ((ρ.trans p).trans (q.symm.trans ρ.symm)) t ∈ U := by
    intro t
    have ht := mem_range_self (f := (ρ.trans p).trans (q.symm.trans ρ.symm)) t
    rw [Path.trans_range, Path.trans_range, Path.trans_range, Path.symm_range,
      Path.symm_range] at ht
    rcases ht with (⟨s, hs⟩ | ⟨s, hs⟩) | (⟨s, hs⟩ | ⟨s, hs⟩) <;> rw [← hs]
    exacts [hρ s, hp s, hq s, hρ s]
  have hℓ := h _ hrange
  apply Path.Homotopic.Quotient.eq.mp
  open Path.Homotopic.Quotient in
    have hh : trans (trans (mk ρ) (mk p)) (trans (symm (mk q)) (symm (mk ρ))) = refl x := by
      simpa only [mk_trans, mk_symm, mk_refl] using (Path.Homotopic.Quotient.eq.mpr hℓ)
    have hh' := congrArg (fun k => trans (trans (symm (mk ρ)) k) (trans (mk ρ) (mk q))) hh
    simp only [trans_assoc, trans_refl] at hh'
    simpa only [← trans_assoc, symm_trans, trans_symm, refl_trans, trans_refl] using hh'

variable {X : Type*} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (univ : Set X)]

/-- A Hausdorff CW complex is locally path connected. -/
theorem cw_locallyPathConnected : LocallyPathConnectedSpace X :=
  locallyPathConnectedSpace_of_cw

/-- Every point of a Hausdorff CW complex has a path-connected open neighbourhood in which any
two paths with the same endpoints are homotopic in the whole space. -/
theorem cw_hlocal (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧
      ∀ (y z : X) (p q : Path y z), (∀ t, p t ∈ U) → (∀ t, q t ∈ U) → p.Homotopic q := by
  have := cw_locallyPathConnected (X := X)
  obtain ⟨N, hNo, hxN, hN⟩ := exists_open_loops_null x
  have hpc := isPathConnected_pathComponentIn hxN
  have hxU := mem_pathComponentIn_self hxN
  refine ⟨pathComponentIn N x, hNo.pathComponentIn x, hxU, hpc, ?_⟩
  exact paths_homotopic_of_loops hpc hxU fun γ hγ => hN γ fun t => pathComponentIn_subset (hγ t)

end Submission.Obl.hs304_cw_universal_cover_exists
