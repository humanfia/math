import Submission.Lib.FixedDisk
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Tactic

namespace Submission.Obl.Disk__framingKernelFromSixthHomotopy

open Set
open scoped unitInterval Topology
open Submission.Lib.FixedDisk

noncomputable section

/-- The homeomorphism from the cube to the Euclidean disk carries its coordinate
faces to the metric sphere. -/
theorem exists_cube_disk (n : ℕ) : ∃ e : (Fin n → I) ≃ₜ ↥(ball n),
    ∀ u, u ∈ Cube.boundary (Fin n) ↔ ‖(e u).val‖ = 1 := by
  let S : Set (Fin n → ℝ) := Icc 0 1
  let coords : (Fin n → ℝ) ≃L[ℝ] V n := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hcompact : IsCompact (coords '' S) := isCompact_Icc.image coords.continuous
  have hconv : Convex ℝ (coords '' S) :=
    (convex_Icc (𝕜 := ℝ) 0 1).linear_image coords.toLinearMap
  have hi : interior S = univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
    rw [show S = univ.pi (fun _ : Fin n ↦ Icc (0 : ℝ) 1) from (pi_univ_Icc 0 1).symm,
      interior_pi_set finite_univ]
    simp [interior_Icc]
  have hne : (interior S).Nonempty := by
    refine ⟨fun _ ↦ 1/2, ?_⟩
    rw [hi, mem_univ_pi]
    intro i
    constructor <;> norm_num
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    hconv (coords.toHomeomorph.image_interior S ▸ hne.image _) hcompact.isBounded
  rw [hcompact.isClosed.closure_eq] at hcl
  let a := coords.toHomeomorph.trans h
  have ha : a '' S = (ball n : Set (V n)) := (image_image h coords S).symm.trans hcl
  have ha' : a '' frontier S = Metric.sphere 0 1 := by
    rw [show a '' frontier S = h '' (coords.toHomeomorph '' frontier S) from (image_image h coords.toHomeomorph (frontier S)).symm,
      coords.toHomeomorph.image_frontier]
    exact hfr
  let cube : (Fin n → I) ≃ₜ S :=
    { toFun := fun u ↦ ⟨fun i ↦ u i, fun i ↦ (u i).2.1, fun i ↦ (u i).2.2⟩
      invFun := fun u i ↦ ⟨u.val i, u.2.1 i, u.2.2 i⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun i ↦ ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }
  refine ⟨cube.trans ((a.image S).trans (Homeomorph.setCongr ha)), fun u ↦ ?_⟩
  change u ∈ Cube.boundary (Fin n) ↔ ‖a (cube u).val‖ = 1
  rw [← mem_sphere_zero_iff_norm, ← ha', a.injective.mem_set_image]
  rw [frontier, (show IsClosed S from isClosed_Icc).closure_eq]
  simp only [mem_sdiff, (cube u).property, true_and, hi, mem_univ_pi, mem_Ioo]
  change (∃ i, u i = 0 ∨ u i = 1) ↔ ¬ ∀ i, 0 < ((u i : I) : ℝ) ∧ ((u i : I) : ℝ) < 1
  constructor
  · rintro ⟨i, hi | hi⟩ hall
    · simpa [hi] using (hall i).1
    · simpa [hi] using (hall i).2
  · intro hnot
    by_contra h
    apply hnot
    intro i
    refine ⟨lt_of_le_of_ne (u i).2.1 (fun hz ↦ h ⟨i, Or.inl (Subtype.ext hz.symm)⟩),
      lt_of_le_of_ne (u i).2.2 (fun ho ↦ h ⟨i, Or.inr (Subtype.ext ho)⟩)⟩

/-- Coordinates left after the loop direction is split off the six-cube. -/
abbrev FrameAxes := {j : Fin 6 // j ≠ 0}

/-- In the remaining five-cube the first coordinate is framing time, and the
four spatial coordinates parametrize the disk. -/
theorem exists_framing_parameters :
    ∃ e : (FrameAxes → I) ≃ₜ I × ↥(ball 4), ∀ u, u ∈ Cube.boundary FrameAxes ↔
      (e u).1 = 0 ∨ (e u).1 = 1 ∨ ‖(e u).2.val‖ = 1 := by
  let k : FrameAxes := ⟨1, by decide⟩
  let J := {j : FrameAxes // j ≠ k}
  let d : J ≃ Fin 4 := Fintype.equivOfCardEq (by decide)
  let reindex : (J → I) ≃ₜ (Fin 4 → I) :=
    { toFun := fun v j ↦ v (d.symm j)
      invFun := fun v j ↦ v (d j)
      left_inv := fun _ ↦ by ext j; simp
      right_inv := fun _ ↦ by ext j; simp
      continuous_toFun := continuous_pi fun j ↦ continuous_apply _
      continuous_invFun := continuous_pi fun j ↦ continuous_apply _ }
  obtain ⟨disk, hdisk⟩ := exists_cube_disk 4
  refine ⟨(Cube.splitAt k).trans ((Homeomorph.refl I).prodCongr (reindex.trans disk)), fun u ↦ ?_⟩
  change u ∈ Cube.boundary FrameAxes ↔ u k = 0 ∨ u k = 1 ∨
    ‖(disk (fun i ↦ u (d.symm i).val)).val‖ = 1
  rw [← hdisk]
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = k
    · subst j
      exact hj.imp_right Or.inl
    · refine Or.inr (Or.inr ⟨d ⟨j, h⟩, ?_⟩)
      simpa using hj
  · rintro (h | h | ⟨j, hj⟩)
    · exact ⟨k, Or.inl h⟩
    · exact ⟨k, Or.inr h⟩
    · exact ⟨(d.symm j).val, hj⟩

end

end Submission.Obl.Disk__framingKernelFromSixthHomotopy
