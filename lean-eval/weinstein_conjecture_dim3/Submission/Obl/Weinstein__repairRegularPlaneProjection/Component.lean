import Submission.Obl.Weinstein__repairRegularPlaneProjection.Projection
import Submission.Lib.RegularPlaneDisk
import Submission.Lib.SurfaceDiskChart

/-! # Applying the disk repair in a connected surface region -/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Submission.Obl.Weinstein__repairRegularPlaneProjection

noncomputable section

open Metric Matrix
open scoped Matrix.Norms.Elementwise
open Submission.Lib.RegularPlaneDisk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X]

theorem coordinate_injective (c : DiskChart X) (A : Field X 3) {z : ℂ} (hz : z ∈ c.target) :
    Injective (coordMatrix c A z).mulVec ↔ Injective (A (c.symm z)) := by
  let T : Plane → TangentSpace J (c.symm z) := (mfderiv C J c.symm z) ∘ complexCoord
  have hT : Bijective T := ((c.symm.isLocalDiffeomorphAt _ _ _ hz).isInvertible_mfderiv
    (by simp)).bijective.comp complexCoord.bijective
  have he : (coordMatrix c A z).mulVec = (A (c.symm z)) ∘ T :=
    funext fun u => coordMatrix_apply c A (z,u)
  rw [he]
  exact Injective.of_comp_iff' _ hT

theorem coordinate_nonzero (c : DiskChart X) (A : Field X 3) {z : ℂ} (hz : z ∈ c.target)
    (hn : A (c.symm z) ≠ 0) : coordMatrix c A z ≠ 0 := by
  let T : Plane → TangentSpace J (c.symm z) := (mfderiv C J c.symm z) ∘ complexCoord
  have hT : Surjective T := ((c.symm.isLocalDiffeomorphAt _ _ _ hz).isInvertible_mfderiv
    (by simp)).bijective.2.comp complexCoord.surjective
  intro he
  apply hn
  ext u i
  obtain ⟨w, rfl⟩ := hT u
  have h := coordMatrix_apply c A (z,w)
  rw [he, Matrix.zero_mulVec] at h
  exact congrFun h.symm i

/-- Gather the defects of a connected region in an inner disk. On the larger
closed disk the repaired matrix agrees with the original one throughout the collar. -/
theorem component_matrix [T2Space X] (A : Field X 3)
    (hs : ContMDiff J.tangent 𝓘(ℝ, Space) ∞ (evalField A))
    (hn : ∀ x, A x ≠ 0) (hreg : RegularAtDefects A)
    {V : Set X} (hV : IsOpen V) (hc : IsPreconnected V) (hne : V.Nonempty)
    (hf : (V ∩ defects A).Finite) (he : Even (V ∩ defects A).ncard) :
    ∃ (c : DiskChart X) (R S : ℝ) (N : ℂ → Pair),
      0 < R ∧ R < S ∧ closedBall 0 S ⊆ c.target ∧
      MapsTo c.symm (closedBall 0 S) V ∧ (V ∩ defects A) ⊆ c.symm '' ball 0 R ∧
      ContinuousOn N (closedBall 0 S) ∧
      (∀ z ∈ closedBall 0 S, Injective (N z).mulVec) ∧
      ∀ z ∈ closedBall 0 S, R ≤ ‖z‖ → N z = coordMatrix c A z := by
  classical
  let F := hf.toFinset
  have hF (x : X) : x ∈ F ↔ x ∈ V ∩ defects A := hf.mem_toFinset
  obtain ⟨c, R, S, hR, hRS, hct, hVdisk, hin⟩ :=
    Submission.Lib.SurfaceDiskChart.FiniteChart.finite_in_disk hV hc hne F
      (fun x hx => ((hF x).mp hx).1)
  let P := F.image c
  have hPR : ∀ z ∈ P, ‖z‖ < R := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact (hin x hx).2
  have hcP : ∀ z ∈ P, z ∈ c.target := by
    intro z hz
    exact hct (mem_closedBall_zero_iff.mpr ((hPR z hz).trans hRS).le)
  have hmem {z : ℂ} (hz : z ∈ closedBall 0 S) : z ∈ P ↔ c.symm z ∈ defects A := by
    constructor
    · intro hp
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      have hl : c.symm (c x) = x := c.left_inv' (hin x hx).1
      rw [hl]
      exact ((hF x).mp hx).2
    · intro hb
      exact Finset.mem_image.mpr ⟨c.symm z, (hF _).mpr ⟨hVdisk hz, hb⟩, c.right_inv' (hct hz)⟩
  have hcard : P.card = F.card := Finset.card_image_of_injOn
    (c.toPartialEquiv.injOn.mono fun x hx => (hin x hx).1)
  have hreg' : ∀ z ∈ P, ∃ u : Plane, (coordMatrix c A z).mulVec u = 0 ∧
      Surjective (fderiv ℝ (fun q : ℂ × Plane => (coordMatrix c A q.1).mulVec q.2) (z,u)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨v,hv,hr⟩ := hreg x ((hF x).mp hx).2
    let p : TX X := ⟨x,v⟩
    have hcx := (hin x hx).1
    refine ⟨(readVelocity c p).2, ?_, coordMatrix_regular c hs p hcx hr⟩
    exact (coordMatrix_apply c A (readVelocity c p)).trans
      ((congrArg (evalField A) (write_read c hcx)).trans hv)
  obtain ⟨N, hN, hNi, hNeq⟩ := FrameDisk.repair_matrix_disk hR hRS (coordMatrix c A) P
    (fun _ hz => coordMatrix_smooth c hs (hct hz)) hPR
    (fun z hz => coordinate_nonzero c A (hcP z hz) (hn _))
    (fun z hz => (hmem hz).trans (not_congr (coordinate_injective c A (hct hz))).symm)
    hreg' (hcard.symm ▸ (show Even F.card by simpa only [Set.ncard_eq_toFinset_card _ hf] using he))
  refine ⟨c,R,S,N,hR,hRS,hct,hVdisk,?_,hN,hNi,hNeq⟩
  intro x hx
  have hx' := hin x ((hF x).mpr hx)
  exact ⟨c x, mem_ball_zero_iff.mpr hx'.2, c.left_inv' hx'.1⟩

end
end Submission.Obl.Weinstein__repairRegularPlaneProjection
