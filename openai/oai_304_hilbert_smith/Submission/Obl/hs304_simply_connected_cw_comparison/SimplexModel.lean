import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.SimplexFaces
import Submission.Obl.hs304_simply_connected_cw_comparison.SimplexCube
import Submission.Obl.hs304_simply_connected_cw_comparison.Cubes
import Submission.Obl.hs304_simply_connected_cw_comparison.DiskHEP

/-!
# Lifting, cellular approximation and homotopy extension on simplices and prisms

The simplex `Δᵐ` and the prism `Δᵐ × I` are homeomorphic, as pairs with their boundaries,
to the cubes `[-1,1]ᵐ` and `[-1,1]ᵐ⁺¹`. Through these homeomorphisms the properties of a
cellular model (`Interface.lean`) and the homotopy extension property of cubes
(`DiskHEP.lean`) hold for simplices and prisms.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open Convexity
open scoped unitInterval

/-- `Δᵐ ≃ₜ [-1,1]ᵐ`, boundary to boundary. -/
noncomputable def simplexDisk (m : ℕ) : Simplex m ≃ₜ Disk m :=
  (simplexCubeHomeomorph m).trans (cubeDisk m)

theorem simplexDisk_bdry_iff (m : ℕ) (t : Simplex m) :
    ((simplexDisk m t : Disk m) : Fin m → ℝ) ∈ Bdry m ↔ t ∈ SBdry m := by
  rw [simplexDisk, Homeomorph.trans_apply, cubeDisk_mem_bdry_iff,
    simplexCubeHomeomorph_boundary_iff]
  rfl

/-- The boundary of the prism `Δᵐ × I`. -/
def PBdry (m : ℕ) : Set (Simplex m × I) := {p | (p.2 = 0 ∨ p.2 = 1) ∨ p.1 ∈ SBdry m}

/-- `Δᵐ × I ≃ₜ [-1,1]ᵐ⁺¹`, boundary to boundary. -/
noncomputable def prismDisk (m : ℕ) : Simplex m × I ≃ₜ Disk (m + 1) :=
  (Homeomorph.prodComm (Simplex m) I).trans
    (((Homeomorph.refl I).prodCongr (simplexCubeHomeomorph m)).trans (cylDisk m))

theorem prismDisk_bdry_iff (m : ℕ) (p : Simplex m × I) :
    ((prismDisk m p : Disk (m + 1)) : Fin (m + 1) → ℝ) ∈ Bdry (m + 1) ↔ p ∈ PBdry m := by
  obtain ⟨t, s⟩ := p
  rw [prismDisk, Homeomorph.trans_apply, Homeomorph.trans_apply]
  have : ((Homeomorph.refl I).prodCongr (simplexCubeHomeomorph m))
      ((Homeomorph.prodComm (Simplex m) I) (t, s)) = (s, simplexCubeHomeomorph m t) := rfl
  rw [this, cylDisk_mem_bdry_iff, simplexCubeHomeomorph_boundary_iff]
  rfl

section Transport

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {f : C(W, Y)}
  {skel : ℕ → Set W}

variable {K : Type} [TopologicalSpace K] {A : Set K} {n : ℕ} (e : K ≃ₜ Disk n)
  (he : ∀ x, ((e x : Disk n) : Fin n → ℝ) ∈ Bdry n ↔ x ∈ A)

include he

theorem mem_of_bdry (b : Bdry n) : e.symm (toDisk b) ∈ A := by
  rw [← he, Homeomorph.apply_symm_apply]; exact b.2

/-- The boundary map `Bdry n → A` induced by `e`. -/
noncomputable def bdryMap : C(Bdry n, A) :=
  ⟨fun b => ⟨e.symm (toDisk b), mem_of_bdry e he b⟩, by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp (by fun_prop)⟩

theorem toDisk_bdryMap (x : A) :
    toDisk (⟨((e x : Disk n) : Fin n → ℝ), (he x).mpr x.2⟩ : Bdry n) = e x := rfl

theorem bdryMap_apply (x : A) :
    bdryMap e he ⟨((e x : Disk n) : Fin n → ℝ), (he x).mpr x.2⟩ = x := by
  apply Subtype.ext
  simp [bdryMap]

omit he in
include he in
theorem CellularModel.lift_of_homeo (hM : CellularModel f skel) (u : C(A, W))
    (hu : ∀ x, u x ∈ skel n) (v : C(K, Y)) (hv : ∀ x : A, f (u x) = v x) :
    ∃ w : C(K, W), (∀ x, w x ∈ skel (n + 1)) ∧ (∀ x : A, w x = u x) ∧ ∀ x, f (w x) = v x := by
  obtain ⟨w', hw1, hw2, hw3⟩ := hM.lift n (u.comp (bdryMap e he)) (fun b => hu _)
    (v.comp ⟨e.symm, e.symm.continuous⟩) (fun b => by
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [hv]; rfl)
  refine ⟨w'.comp ⟨e, e.continuous⟩, fun x => hw1 _, fun x => ?_, fun x => ?_⟩
  · have := hw2 ⟨((e x : Disk n) : Fin n → ℝ), (he x).mpr x.2⟩
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at this ⊢
    rw [toDisk_bdryMap e he x] at this
    rw [this, bdryMap_apply]
  · simp [hw3]

omit he in
include he in
theorem CellularModel.approx_of_homeo (hM : CellularModel f skel) (g : C(K, W))
    (hg : ∀ x ∈ A, g x ∈ skel n) :
    ∃ g' : C(K, W), (∀ x, g' x ∈ skel (n + 1)) ∧
      Nonempty (g.HomotopyRel g' {x | g x ∈ skel (n + 1)}) := by
  obtain ⟨g', hg', ⟨R⟩⟩ := hM.approx n (g.comp ⟨e.symm, e.symm.continuous⟩) (fun b =>
    hg _ (mem_of_bdry e he b))
  refine ⟨g'.comp ⟨e, e.continuous⟩, fun x => hg' _, ⟨?_⟩⟩
  refine
    { toFun := fun p => R (p.1, e p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := fun t x hx => by
        have hx' : e x ∈ {y | (g.comp ⟨e.symm, e.symm.continuous⟩) y ∈ skel (n + 1)} := by
          simpa using hx
        simpa using R.eq_fst t hx' }

omit he in
include he in
theorem hep_of_homeo (τ : C(K, W)) (h : C(A × I, W)) (h0 : ∀ x, h (x, 0) = τ x) :
    ∃ F : C(K × I, W), (∀ x, F (x, 0) = τ x) ∧ ∀ (x : A) t, F (x, t) = h (x, t) := by
  obtain ⟨F, hF0, hF1⟩ := disk_hep n (τ.comp ⟨e.symm, e.symm.continuous⟩)
    (h.comp ((bdryMap e he).prodMap (ContinuousMap.id I))) (fun b => by
      show h (bdryMap e he b, 0) = _
      rw [h0]; rfl)
  refine ⟨F.comp ((⟨e, e.continuous⟩ : C(K, Disk n)).prodMap (ContinuousMap.id I)),
    fun x => by simp [hF0], fun x t => ?_⟩
  have := hF1 ⟨((e x : Disk n) : Fin n → ℝ), (he x).mpr x.2⟩ t
  rw [toDisk_bdryMap e he x] at this
  show F (e x, t) = h (x, t)
  rw [this]
  show h (bdryMap e he _, t) = h (x, t)
  rw [bdryMap_apply]

end Transport

end Submission.Obl.hs304_simply_connected_cw_comparison
