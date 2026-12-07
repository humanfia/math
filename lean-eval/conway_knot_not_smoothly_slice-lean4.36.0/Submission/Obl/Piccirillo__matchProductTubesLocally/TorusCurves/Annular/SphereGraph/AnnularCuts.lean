-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/AnnularCuts.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph.RadialExit

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:7-12, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies
/-- An image of a radial segment, stopped at its first exit from a round disk. -/
structure RadialSpoke (f : Plane ≃ₜ Plane) (p : Plane) (R : ℝ) where
  radius : ℝ
  radius_gt : 1 < radius
  endpoint_norm : ‖f (radius • p)‖ = R
  before : ∀ s : ℝ, 1 ≤ s → s < radius → ‖f (s • p)‖ < R

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
namespace RadialSpoke
variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.carrier, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:18-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- The trace of the spoke. -/
def carrier (s : RadialSpoke f p R) : Set Plane :=
  f '' ((fun t : ℝ => t • p) '' Icc 1 s.radius)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.endpoint, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:22-23, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
/-- The endpoint on the outer round circle. -/
def endpoint (s : RadialSpoke f p R) : Plane := f (s.radius • p)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.mem_carrier, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:25-27, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem mem_carrier (s : RadialSpoke f p R) {x : Plane} :
    x ∈ s.carrier ↔ ∃ t : ℝ, 1 ≤ t ∧ t ≤ s.radius ∧ f (t • p) = x := by
  simp only [carrier, image_image, mem_image, mem_Icc, and_assoc]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.isArc, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:29-36, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem isArc (s : RadialSpoke f p R) (hp : ‖p‖ = 1) :
    IsArcBetween s.carrier (f p) s.endpoint := by
  obtain ⟨a, hac, hai, ha, ha0, ha1⟩ := isArcBetween_radial_segment p hp s.radius s.radius_gt
  refine ⟨f ∘ a, f.continuous.comp_continuousOn hac, f.injective.comp_injOn hai, ?_, ?_, ?_⟩
  · rw [image_comp, ha]
    rfl
  · simp only [Function.comp_apply, ha0]
  · simp only [Function.comp_apply, ha1, endpoint]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.endpoint_mem_sphere, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:38-39, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem endpoint_mem_sphere (s : RadialSpoke f p R) : s.endpoint ∈ sphere (0 : Plane) R :=
  mem_sphere_zero_iff_norm.mpr s.endpoint_norm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.subset_closedBall, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:41-47, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem subset_closedBall (s : RadialSpoke f p R) : s.carrier ⊆ closedBall 0 R := by
  intro x hx
  obtain ⟨t, ht, htr, rfl⟩ := s.mem_carrier.mp hx
  apply mem_closedBall_zero_iff.mpr
  rcases htr.lt_or_eq with hlt | rfl
  · exact (s.before t ht hlt).le
  · exact s.endpoint_norm.le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.meet_inner, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:49-58, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem meet_inner (s : RadialSpoke f p R) (hp : ‖p‖ = 1)
    {x : Plane} (hx : x ∈ s.carrier) (hxJ : x ∈ f '' sphere 0 1) : x = f p := by
  obtain ⟨t, ht, htr, rfl⟩ := s.mem_carrier.mp hx
  obtain ⟨y, hy, he⟩ := hxJ
  have hy' : y = t • p := f.injective he
  subst y
  have hn : t = 1 := by
    have hn := mem_sphere_zero_iff_norm.mp hy
    rwa [norm_smul, hp, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ t)] at hn
  simp [hn]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.meet_outer, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:60-66, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem meet_outer (s : RadialSpoke f p R)
    {x : Plane} (hx : x ∈ s.carrier) (hxK : x ∈ sphere 0 R) : x = s.endpoint := by
  obtain ⟨t, ht, htr, rfl⟩ := s.mem_carrier.mp hx
  rcases htr.lt_or_eq with hlt | rfl
  · have hn := mem_sphere_zero_iff_norm.mp hxK
    exact False.elim ((s.before t ht hlt).ne hn)
  · rfl

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.disjoint_inner, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:68-78, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem disjoint_inner (s : RadialSpoke f p R) (hp : ‖p‖ = 1) :
    Disjoint s.carrier (f '' ball 0 1) := by
  apply disjoint_left.mpr
  intro x hx hxb
  obtain ⟨t, ht, htr, rfl⟩ := s.mem_carrier.mp hx
  obtain ⟨y, hy, he⟩ := hxb
  have hy' : y = t • p := f.injective he
  subst y
  have hn := mem_ball_zero_iff.mp hy
  rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ t)] at hn
  exact (not_lt_of_ge ht) hn

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.disjoint, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:80-88, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem disjoint (s : RadialSpoke f p R) (t : RadialSpoke f q R)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) : Disjoint s.carrier t.carrier := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, ha, har, he⟩ := s.mem_carrier.mp hx
  obtain ⟨b, hb, hbr, he'⟩ := t.mem_carrier.mp hy
  have hab := f.injective (he.trans he'.symm)
  exact (disjoint_left.mp (outward_rays_disjoint hp hq hpq))
    ⟨a, ha, rfl⟩ ⟨b, hb, hab.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.RadialSpoke.endpoints_ne, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:90-94, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies | namespace RadialSpoke | variable {f : Plane ≃ₜ Plane} {p q : Plane} {R : ℝ}
theorem endpoints_ne (s : RadialSpoke f p R) (t : RadialSpoke f q R)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) : s.endpoint ≠ t.endpoint := by
  intro he
  exact (disjoint_left.mp (s.disjoint t hp hq hpq)) (s.isArc hp).right_mem
    (he ▸ (t.isArc hq).right_mem)

end RadialSpoke
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_radial_spoke, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/AnnularCuts.lean:98-101, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric Schoenflies
theorem exists_radial_spoke (f : Plane ≃ₜ Plane) (p : Plane) (hp : ‖p‖ = 1)
    (R : ℝ) (hR : ‖f p‖ < R) : Nonempty (RadialSpoke f p R) := by
  obtain ⟨T, hT, hend, hbefore⟩ := exists_radial_first_exit f p hp R hR
  exact ⟨⟨T, hT, hend, hbefore⟩⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

