-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/CutAnnulus.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.AnnularCuts
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Annulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.JordanDisk
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.Theta

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.CutAnnulus, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CutAnnulus.lean:8-36, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies
/-- A cut annulus between the image of a unit circle and a round outer circle.
The two closed Jordan faces meet just along the two joining spokes. -/
structure CutAnnulus (f : Plane ≃ₜ Plane) (p q : Plane) (R : ℝ) where
  p_unit : ‖p‖ = 1
  q_unit : ‖q‖ = 1
  points_ne : p ≠ q
  radius_pos : 0 < R
  inner_subset_ball : f '' sphere 0 1 ⊆ ball 0 R
  spoke₀ : RadialSpoke f p R
  spoke₁ : RadialSpoke f q R
  inner₀ : Set Plane
  inner₁ : Set Plane
  outer₀ : Set Plane
  outer₁ : Set Plane
  inner_cut : IsCutPair (f '' sphere 0 1) (f p) (f q) inner₀ inner₁
  outer_cut : IsCutPair (sphere 0 R) spoke₀.endpoint spoke₁.endpoint outer₀ outer₁
  jordan₀ : IsJordanCurve (outer₀ ∪ (spoke₀.carrier ∪ inner₀ ∪ spoke₁.carrier))
  jordan₁ : IsJordanCurve ((spoke₀.carrier ∪ outer₁ ∪ spoke₁.carrier) ∪ inner₁)
  cover : closedBall 0 R \ (f '' ball 0 1) =
    ((outer₀ ∪ (spoke₀.carrier ∪ inner₀ ∪ spoke₁.carrier)) ∪
      inside (outer₀ ∪ (spoke₀.carrier ∪ inner₀ ∪ spoke₁.carrier))) ∪
    (((spoke₀.carrier ∪ outer₁ ∪ spoke₁.carrier) ∪ inner₁) ∪
      inside ((spoke₀.carrier ∪ outer₁ ∪ spoke₁.carrier) ∪ inner₁))
  intersection :
    ((outer₀ ∪ (spoke₀.carrier ∪ inner₀ ∪ spoke₁.carrier)) ∪
      inside (outer₀ ∪ (spoke₀.carrier ∪ inner₀ ∪ spoke₁.carrier))) ∩
    (((spoke₀.carrier ∪ outer₁ ∪ spoke₁.carrier) ∪ inner₁) ∪
      inside ((spoke₀.carrier ∪ outer₁ ∪ spoke₁.carrier) ∪ inner₁)) =
    spoke₀.carrier ∪ spoke₁.carrier

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_cutAnnulus_with_inner, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/CutAnnulus.lean:38-69, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies
/-- Radial first exits supply the joining arcs required by the annulus theorem.
No regularity of the homeomorphism or transversality of its curves is required. -/
theorem exists_cutAnnulus_with_inner (f : Plane ≃ₜ Plane) (p q : Plane)
    (hp : p ∈ sphere (0 : Plane) 1) (hq : q ∈ sphere (0 : Plane) 1) (hpq : p ≠ q)
    (R : ℝ) (hR : 0 < R) (hJ : f '' sphere 0 1 ⊆ ball 0 R)
    (a b : Set Plane) (hab : IsCutPair (sphere 0 1) p q a b) :
    ∃ D : CutAnnulus f p q R, D.inner₀ = f '' a ∧ D.inner₁ = f '' b := by
  have hpn : ‖p‖ = 1 := mem_sphere_zero_iff_norm.mp hp
  have hqn : ‖q‖ = 1 := mem_sphere_zero_iff_norm.mp hq
  obtain ⟨s⟩ := exists_radial_spoke f p hpn R
    (mem_ball_zero_iff.mp (hJ (mem_image_of_mem f hp)))
  obtain ⟨t⟩ := exists_radial_spoke f q hqn R
    (mem_ball_zero_iff.mp (hJ (mem_image_of_mem f hq)))
  have hinner := isCutPair_image hab f
  obtain ⟨k, l, hkl⟩ := exists_isCutPair (isJordanCurve_sphere_radius hR)
    s.endpoint_mem_sphere t.endpoint_mem_sphere (s.endpoints_ne t hpn hqn hpq)
  have hinside : inside (f '' sphere (0 : Plane) 1) = f '' ball 0 1 := by
    rw [← image_inside, inside_sphere]
  obtain ⟨k₀, k₁, horder, hj₀, hj₁, hcover, hinter⟩ := annulus_decomposition hR hJ
    hinner hkl (s.isArc hpn) (t.isArc hqn)
    (fun _ hx hJ => s.meet_inner hpn hx hJ) (fun _ hx hJ => t.meet_inner hqn hx hJ)
    (fun _ hx hK => s.meet_outer hx hK) (fun _ hx hK => t.meet_outer hx hK)
    (s.disjoint t hpn hqn hpq) s.subset_closedBall t.subset_closedBall
    (by rw [hinside]; exact s.disjoint_inner hpn)
    (by rw [hinside]; exact t.disjoint_inner hqn)
  rw [hinside] at hcover
  have houter : IsCutPair (sphere (0 : Plane) R) s.endpoint t.endpoint k₀ k₁ := by
    rcases horder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hkl
    · exact hkl.symm
  exact ⟨⟨hpn, hqn, hpq, hR, hJ, s, t, f '' a, f '' b, k₀, k₁,
    hinner, houter, hj₀, hj₁, hcover, hinter⟩, rfl, rfl⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

