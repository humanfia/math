-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/RoundDiskExtension.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularCells
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularCuts
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularExtension
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularGraph
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.BoundaryGluing
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.CutAnnulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanDisk

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_round_disk_extension, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/RoundDiskExtension.lean:7-87, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies
/-- A plane homeomorphism on the unit disk extends to a self-homeomorphism of
any sufficiently large round closed disk. Its boundary is preserved as a set. -/
theorem exists_round_disk_extension (f : Plane ≃ₜ Plane) (R : ℝ) (hR : 1 < R)
    (hfull : f '' closedBall 0 1 ⊆ ball 0 R) :
    ∃ e : closedBall (0 : Plane) R ≃ₜ closedBall (0 : Plane) R,
      (∀ x (hx : x ∈ closedBall (0 : Plane) 1),
        (e ⟨x, closedBall_subset_closedBall hR.le hx⟩ : Plane) = f x) ∧
      (∀ x : closedBall (0 : Plane) R,
        (x : Plane) ∈ sphere 0 R ↔ (e x : Plane) ∈ sphere 0 R) := by
  let p : Plane := Complex.orthonormalBasisOneI.repr (1 : ℂ)
  let q : Plane := Complex.orthonormalBasisOneI.repr (-1 : ℂ)
  have hp : p ∈ sphere (0 : Plane) 1 := by simp [p]
  have hq : q ∈ sphere (0 : Plane) 1 := by simp [q]
  have hpq : p ≠ q := by
    intro h
    have hh : (1 : ℂ) = -1 := Complex.orthonormalBasisOneI.repr.injective h
    norm_num at hh
  have hRpos : 0 < R := lt_trans zero_lt_one hR
  have hsource : (Homeomorph.refl Plane) '' sphere 0 1 ⊆ ball 0 R := by
    rintro x ⟨y, hy, rfl⟩
    exact mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hy).trans_lt hR)
  have htarget : f '' sphere 0 1 ⊆ ball 0 R :=
    (image_mono sphere_subset_closedBall).trans hfull
  obtain ⟨A, B, hAB⟩ := exists_isCutPair isJordanCurve_sphere hp hq hpq
  obtain ⟨D, hD₀, hD₁⟩ := exists_cutAnnulus_with_inner (Homeomorph.refl Plane)
    p q hp hq hpq R hRpos hsource A B hAB
  obtain ⟨D', hD'₀, hD'₁⟩ := exists_cutAnnulus_with_inner f
    p q hp hq hpq R hRpos htarget A B hAB
  have hi₀ : D'.edge 0 = f '' D.edge 0 := by
    change D'.inner₀ = f '' D.inner₀
    rw [hD'₀, hD₀]
    simp
  have hi₁ : D'.edge 1 = f '' D.edge 1 := by
    change D'.inner₁ = f '' D.inner₁
    rw [hD'₁, hD₁]
    simp
  obtain ⟨b, hb, hbinner⟩ := D.exists_graph_matching_with_inner D' f rfl rfl hi₀ hi₁
  have hDcell : D.cell 0 = closedBall (0 : Plane) 1 := by simpa using D.cell_zero
  let e₀ : D.cell 0 ≃ₜ D'.cell 0 := (Homeomorph.setCongr hDcell).trans
    ((f.image (closedBall 0 1)).trans (Homeomorph.setCongr D'.cell_zero.symm))
  obtain ⟨E, hE₀, hEb⟩ := D.extend_graph_matching D' b hb e₀ (by
    intro x hx
    exact (hbinner x hx).symm)
  have hsrcfull : (Homeomorph.refl Plane) '' closedBall 0 1 ⊆ closedBall 0 R := by
    rintro x ⟨y, hy, rfl⟩
    exact closedBall_subset_closedBall hR.le hy
  have hcov := D.cell_cover hsrcfull
  have hcov' := D'.cell_cover (hfull.trans ball_subset_closedBall)
  let e : closedBall (0 : Plane) R ≃ₜ closedBall (0 : Plane) R :=
    (Homeomorph.setCongr hcov.symm).trans (E.trans (Homeomorph.setCongr hcov'))
  have houter : sphere (0 : Plane) R ⊆ ⋃ i, D.edge i := by
    intro x hx
    rw [← D.outer_cut.union_eq] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨4, hx⟩
    · exact mem_iUnion.mpr ⟨5, hx⟩
  have houter' : sphere (0 : Plane) R ⊆ ⋃ i, D'.edge i := by
    intro x hx
    rw [← D'.outer_cut.union_eq] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.mpr ⟨4, hx⟩
    · exact mem_iUnion.mpr ⟨5, hx⟩
  have hbouter : ∀ x : ⋃ i, D.edge i,
      (x : Plane) ∈ sphere 0 R ↔ (b x : Plane) ∈ sphere 0 R := by
    intro x
    conv_lhs => rw [← D.outer_cut.union_eq]
    conv_rhs => rw [← D'.outer_cut.union_eq]
    exact or_congr (hb 4 x) (hb 5 x)
  let c : sphere (0 : Plane) R ≃ₜ sphere (0 : Plane) R :=
    restrict_subset_homeomorph b houter houter' hbouter
  have hec : ∀ x : sphere (0 : Plane) R,
      (e ⟨x, sphere_subset_closedBall x.property⟩ : Plane) = c x := by
    intro x
    have hx : (x : Plane) ∈ D.outer₀ ∪ D.outer₁ := D.outer_cut.union_eq.symm.subset x.property
    rcases hx with hx | hx
    · exact hEb 1 x (Or.inl hx)
    · exact hEb 2 x (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨e, ?_, ?_⟩
  · intro x hx
    exact hE₀ ⟨x, hDcell.symm ▸ hx⟩
  · exact homeomorph_mem_iff_of_restriction e c sphere_subset_closedBall hec

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

