-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/IntervalMonodromy.lean, DifferentialGeometry/Topology/PiecewiseLinear/AnnulusCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/IntervalCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleNeighborhood.lean, DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleBicollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CircleAnnulusIsotopy
import Submission.DG.Topology.PiecewiseLinear.MobiusEmbedding
import Submission.DG.Topology.PiecewiseLinear.RectangleArcPair
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.NeighborhoodCycle
import Submission.DG.Topology.PiecewiseLinear.BallIntersectionBoundary
import Submission.DG.Topology.PiecewiseLinear.Exhaustion
import Submission.DG.Topology.PiecewiseLinear.SubcomplexMesh
import Submission.DG.Topology.PiecewiseLinear.SphericalCircleBicollar
import Submission.DG.Topology.PiecewiseLinear.NeighborhoodEmbedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IntervalMonodromy.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem endpoints_of_continuousOn_bijOn_Icc {u : ℝ → ℝ}
    (hcont : ContinuousOn u (Icc 0 1)) (hbij : BijOn u (Icc 0 1) (Icc 0 1)) :
    (u 0 = 0 ∧ u 1 = 1) ∨ (u 0 = 1 ∧ u 1 = 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hu0 := hbij.mapsTo h0
  have hu1 := hbij.mapsTo h1
  obtain ⟨s, hs, hus⟩ := hbij.surjOn h0
  obtain ⟨t, ht, hut⟩ := hbij.surjOn h1
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hcont hbij.injOn with hm | hm
  · have hleft := hm.monotoneOn h0 hs hs.1
    have hright := hm.monotoneOn ht h1 ht.2
    rw [hus] at hleft
    rw [hut] at hright
    exact Or.inl ⟨le_antisymm hleft hu0.1, le_antisymm hu1.2 hright⟩
  · have hleft := hm.antitoneOn h0 ht ht.1
    have hright := hm.antitoneOn hs h1 hs.2
    rw [hut] at hleft
    rw [hus] at hright
    exact Or.inr ⟨le_antisymm hu0.2 hleft, le_antisymm hright hu1.1⟩

private theorem isPLHomeomorphOn_one_sub :
    IsPLHomeomorphOn (fun x : ℝ => 1 - x) (Icc 0 1) (Icc 0 1) := by
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ 1 - AffineMap.id ℝ ℝ) isHPolytope_Icc) ⟨?_, ?_, ?_⟩
  · intro x hx
    constructor <;> linarith [hx.1, hx.2]
  · intro x _ y _ heq
    linarith
  · intro y hy
    refine ⟨1 - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCylindricalDiagram.exists_isPLHomeomorphOn_mobiusComplex_of_reversing_endMap
    {f : ℝ × ℝ → E} {S : Set E} (hf : IsCylindricalDiagram f (Icc 0 1) S)
    {u : ℝ → ℝ} (hu : IsPLHomeomorphOn u (Icc 0 1) (Icc 0 1))
    (hfu : ∀ x ∈ Icc 0 1, f (x, 0) = f (u x, 1)) (hu0 : u 0 = 1) (hu1 : u 1 = 0) :
    ∃ j : (Fin 5 → ℝ) → E, IsPLHomeomorphOn j mobiusComplex.space S := by
  let w := u ∘ fun x : ℝ => 1 - x
  have hw : IsPLHomeomorphOn w (Icc 0 1) (Icc 0 1) := isPLHomeomorphOn_one_sub.trans hu
  have hw0 : w 0 = 0 := by simpa only [w, Function.comp_apply, sub_zero] using hu1
  have hw1 : w 1 = 1 := by simpa only [w, Function.comp_apply, sub_self] using hu0
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, _, _⟩ :=
    exists_isPLHomeomorphOn_unitSquare_of_fixed_endpoints hw hw0 hw1
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let g := f ∘ Ψ
  have hg : IsCylindricalDiagram g (Icc 0 1) S := hf.comp_of_ends hid hw hΨ hΨ0 hΨ1
  have hflip {x : ℝ} (hx : x ∈ Icc 0 1) : 1 - x ∈ Icc 0 1 :=
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hseam (x : ℝ) (hx : x ∈ Icc 0 1) : g (x, 1) = g (1 - x, 0) := by
    change f (Ψ (x, 1)) = f (Ψ (1 - x, 0))
    rw [hΨ1 x hx, hΨ0 (1 - x) (hflip hx)]
    exact (hfu (1 - x) (hflip hx)).symm
  have hbotinj : InjOn (fun x : ℝ => g (x, 0)) (Icc 0 1) := by
    intro x hx y hy hxy
    exact congrArg Prod.fst ((hg.isPLHomeomorphOn_bottom isHPolytope_Icc.isPolyhedron).bijOn.injOn
      (show (x, (0 : ℝ)) ∈ Icc 0 1 ×ˢ {0} from ⟨hx, rfl⟩)
      (show (y, (0 : ℝ)) ∈ Icc 0 1 ×ˢ {0} from ⟨hy, rfl⟩) hxy)
  have hcross {x y : ℝ × ℝ} (hx : x ∈ Icc 0 1 ×ˢ Icc 0 1)
      (hy : y ∈ Icc 0 1 ×ˢ Icc 0 1) (hxy : g x = g y)
      (hx0 : x.2 = 0) (hy1 : y.2 = 1) : x.1 = 1 - y.1 := by
    apply hbotinj hx.1 (hflip hy.1)
    calc
      g (x.1, 0) = g x := congrArg g (Prod.ext rfl hx0.symm)
      _ = g y := hxy
      _ = g (y.1, 1) := congrArg g (Prod.ext rfl hy1)
      _ = g (1 - y.1, 0) := hseam y.1 hy.1
  obtain ⟨j, hj⟩ := exists_isPLHomeomorphOn_mobiusComplex_of_square
    hg.isPiecewiseAffineOn hseam (fun x hx y hy hxy => by
      rcases hg.eq_or_endpoints x hx y hy hxy with heq | hends | hends
      · exact Or.inl heq
      · exact Or.inr (Or.inl ⟨hends.1, hends.2, hcross hx hy hxy hends.1 hends.2⟩)
      · have hparam := hcross hy hx hxy.symm hends.2 hends.1
        exact Or.inr (Or.inr ⟨hends.1, hends.2, by linarith⟩))
  exact ⟨j, hg.image_eq ▸ hj⟩

theorem IsCylindricalDiagram.endMap_endpoints_of_isOrientable
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {f : ℝ × ℝ → E} {S : Set E} (hf : IsCylindricalDiagram f (Icc 0 1) S) (hSK : S ⊆ K.space)
    {u : ℝ → ℝ} (hu : IsPLHomeomorphOn u (Icc 0 1) (Icc 0 1))
    (hfu : ∀ x ∈ Icc 0 1, f (x, 0) = f (u x, 1)) : u 0 = 0 ∧ u 1 = 1 := by
  rcases endpoints_of_continuousOn_bijOn_Icc hu.isPiecewiseAffineOn.continuousOn hu.bijOn with
    hends | hends
  · exact hends
  · obtain ⟨j, hj⟩ := hf.exists_isPLHomeomorphOn_mobiusComplex_of_reversing_endMap
      hu hfu hends.1 hends.2
    exact (not_isPLHomeomorphOn_mobiusComplex_of_isOrientable K hK hor hSK j hj).elim

theorem IsCylindricalDiagram.exists_endMap_id_of_isOrientable_interval
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {f : ℝ × ℝ → E} {S : Set E} (hf : IsCylindricalDiagram f (Icc 0 1) S) (hSK : S ⊆ K.space) :
    ∃ g : ℝ × ℝ → E, IsCylindricalDiagram g (Icc 0 1) S ∧
      ∀ x ∈ Icc 0 1, g (x, 0) = g (x, 1) := by
  obtain ⟨u, hu, hfu⟩ := hf.exists_isPLHomeomorphOn_endMap isHPolytope_Icc.isPolyhedron
  obtain ⟨hu0, hu1⟩ := hf.endMap_endpoints_of_isOrientable K hK hor hSK hu hfu
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, _, _⟩ :=
    exists_isPLHomeomorphOn_unitSquare_of_fixed_endpoints hu hu0 hu1
  exact hf.exists_endMap_id_of_pseudoIsotopicToId hu hfu ⟨Ψ, hΨ, hΨ0, hΨ1⟩
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id (E := ℝ))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IntervalMonodromy.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/AnnulusCylinder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isCylindricalDiagram_stdTriangleLoop :
    IsCylindricalDiagram (fun z : ℝ × ℝ => (stdTriangleLoop z.2, z.1)) (Icc 0 1)
      (stdSimplexBoundary 2 ×ˢ Icc 0 1) := by
  have hend : stdTriangleLoop 0 = stdTriangleLoop 1 := by norm_num [stdTriangleLoop]
  have hloop {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (hst : stdTriangleLoop s = stdTriangleLoop t) :
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    by_cases hs1 : s = 1
    · by_cases ht1 : t = 1
      · exact Or.inl (hs1.trans ht1.symm)
      · have ht0 : t = 0 := injOn_stdTriangleLoop ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
          ⟨le_rfl, zero_lt_one⟩ (hst.symm.trans (hs1 ▸ hend.symm))
        exact Or.inr (Or.inr ⟨hs1, ht0⟩)
    · by_cases ht1 : t = 1
      · have hs0 : s = 0 := injOn_stdTriangleLoop ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
          ⟨le_rfl, zero_lt_one⟩ (hst.trans (ht1 ▸ hend.symm))
        exact Or.inr (Or.inl ⟨hs0, ht1⟩)
      · exact Or.inl (injOn_stdTriangleLoop ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
          ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩ hst)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hswap : IsPiecewiseAffineOn (Prod.swap : ℝ × ℝ → ℝ × ℝ)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      isPiecewiseAffineOn_of_affine_of_isHPolytope
        (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
        (isHPolytope_Icc.prod isHPolytope_Icc)
    have hid : IsPiecewiseAffineOn (id : ℝ → ℝ) (Icc 0 1) :=
      isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn
    have h := (isPiecewiseAffineOn_stdTriangleLoop.prodMap hid).comp hswap
    have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆
        Prod.swap ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun _ hx => ⟨hx.2, hx.1⟩
    rwa [inter_eq_left.mpr hsub] at h
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨stdTriangleLoop_image.subset ⟨x.2, hx.2, rfl⟩, hx.1⟩
    · rintro ⟨y, s⟩ ⟨hy, hs⟩
      obtain ⟨t, ht, hty⟩ := stdTriangleLoop_image.symm.subset hy
      exact ⟨(s, t), ⟨hs, ht⟩, Prod.ext hty rfl⟩
  · apply Subset.antisymm
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      change t = 1 at ht
      subst t
      exact ⟨(s, 0), ⟨hs, rfl⟩, Prod.ext hend rfl⟩
    · rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
      change t = 0 at ht
      subst t
      exact ⟨(s, 1), ⟨hs, rfl⟩, Prod.ext hend.symm rfl⟩
  · intro x hx y hy hxy
    have hfst := congrArg Prod.snd hxy
    rcases hloop hx.2 hy.2 (congrArg Prod.fst hxy) with htime | hends | hends
    · exact Or.inl (Prod.ext hfst htime)
    · exact Or.inr (Or.inl hends)
    · exact Or.inr (Or.inr hends)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCylindricalDiagram.exists_isPLHomeomorphOn_annulus_of_eq_ends
    {f : ℝ × ℝ → E} {S : Set E} (hf : IsCylindricalDiagram f (Icc 0 1) S)
    (hends : ∀ x ∈ Icc 0 1, f (x, 0) = f (x, 1)) :
    ∃ H : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) S ∧
      ∀ x ∈ Icc 0 1, ∀ t ∈ Icc 0 1, H (stdTriangleLoop t, x) = f (x, t) := by
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  obtain ⟨H, hH, hHf⟩ := exists_isPLHomeomorphOn_of_eq_endMap isHPolytope_Icc.isPolyhedron
    isCylindricalDiagram_stdTriangleLoop hf hid
    (fun x _ => Prod.ext (by norm_num [stdTriangleLoop]) rfl) hends
  exact ⟨H, hH, fun x hx t ht => hHf (x, t) ⟨hx, ht⟩⟩

theorem IsCylindricalDiagram.exists_isPLHomeomorphOn_annulus_of_isOrientable
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {f : ℝ × ℝ → E} {S : Set E} (hf : IsCylindricalDiagram f (Icc 0 1) S) (hSK : S ⊆ K.space) :
    ∃ H : (Fin 3 → ℝ) × ℝ → E, IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) S := by
  obtain ⟨g, hg, hends⟩ := hf.exists_endMap_id_of_isOrientable_interval K hK hor hSK
  obtain ⟨H, hH, _⟩ := hg.exists_isPLHomeomorphOn_annulus_of_eq_ends hends
  exact ⟨H, hH⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/AnnulusCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/IntervalCylinder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_cylindricalDiagram_of_disk_pair {a b : ℝ} (hab : a < b)
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsPLBall 2 K.space) (hL : IsPLBall 2 L.space)
    {D₀ D₁ : Set E} (hD₁ : IsPLBall 1 D₁) (hdis : Disjoint D₀ D₁)
    (hD₀K : D₀ ⊆ (boundaryComplex 2 K).space) (hD₁K : D₁ ⊆ (boundaryComplex 2 K).space)
    (hD₀L : D₀ ⊆ (boundaryComplex 2 L).space) (hD₁L : D₁ ⊆ (boundaryComplex 2 L).space)
    (hinter : K.space ∩ L.space = D₀ ∪ D₁)
    {g₀ : ℝ → E} (hg₀ : IsPLHomeomorphOn g₀ (Icc a b) D₀) :
    ∃ φ : ℝ × ℝ → E, IsCylindricalDiagram φ (Icc a b) (K.space ∪ L.space) ∧
      ∀ x ∈ Icc a b, φ (x, 0) = g₀ x := by
  let _ : DecidableEq E := Classical.decEq _
  have hP := isPLBall_Icc hab
  obtain ⟨f, hf, hf₀, hfm⟩ := exists_isPLHomeomorphOn_rectangle_map_ends hab
    (by norm_num : (0 : ℝ) < 1 / 2) K hK hD₀K hD₁ hD₁K hdis hg₀
  have hmidpoly : IsPolyhedron (Icc a b ×ˢ {(1 / 2 : ℝ)}) :=
    (hP.of_isPLHomeomorphOn (hP.isPolyhedron.isPLHomeomorphOn_prod_const (1 / 2))).isPolyhedron
  have hfmid : IsPLHomeomorphOn f (Icc a b ×ˢ {1 / 2}) D₁ := by
    have h := hf.restrict hmidpoly (fun _ hx => ⟨hx.1, hx.2.symm ▸ ⟨by norm_num, le_rfl⟩⟩)
    rwa [hfm] at h
  let g₁ : ℝ → E := fun x => f (x, 1 / 2)
  have hg₁ : IsPLHomeomorphOn g₁ (Icc a b) D₁ :=
    (hP.isPolyhedron.isPLHomeomorphOn_prod_const (1 / 2)).trans hfmid
  obtain ⟨g, hg, hgm, hg₁⟩ := exists_isPLHomeomorphOn_rectangle_map_ends hab
    (by norm_num : (1 / 2 : ℝ) < 1) L hL hD₁L (hP.of_isPLHomeomorphOn hg₀) hD₀L hdis.symm hg₁
  have hfzero : f '' (Icc a b ×ˢ {0}) = D₀ := by
    have heq : EqOn (f ∘ fun x : ℝ => (x, (0 : ℝ))) g₀ (Icc a b) := hf₀
    rw [← (hP.isPolyhedron.isPLHomeomorphOn_prod_const 0).image_eq, image_image]
    exact heq.image_eq.trans hg₀.image_eq
  have hfg : EqOn f g (Icc a b ×ˢ {1 / 2}) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change t = 1 / 2 at ht
    subst t
    exact (hgm x hx).symm
  refine ⟨_,
    isCylindricalDiagram_piecewise hP.isPolyhedron hf hg hfzero hg₁ hfm hfg hinter, ?_⟩
  intro x hx
  simp only [Set.piecewise,
    ite_eq_left (show (x, (0 : ℝ)) ∈ Icc a b ×ˢ Icc 0 (1 / 2) from ⟨hx, by norm_num⟩)]
  exact hf₀ x hx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/IntervalCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleNeighborhood.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem exists_disk_pair_with_boundary_cover_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ (A B : Geometry.SimplicialComplex ℝ E) (D₀ D₁ : Set E),
      A.faces.Finite ∧ B.faces.Finite ∧ IsPLBall 2 A.space ∧ IsPLBall 2 B.space ∧
      IsPLBall 1 D₀ ∧ IsPLBall 1 D₁ ∧ Disjoint D₀ D₁ ∧
      A.space ∪ B.space = (derivedNeighborhood K L).space ∧ A.space ∩ B.space = D₀ ∪ D₁ ∧
      D₀ ⊆ (boundaryComplex 2 A).space ∧ D₁ ⊆ (boundaryComplex 2 A).space ∧
      D₀ ⊆ (boundaryComplex 2 B).space ∧ D₁ ⊆ (boundaryComplex 2 B).space := by
  let _ : DecidableEq E := Classical.decEq _
  obtain ⟨A, B, D₀, D₁, hA, hB, hD₀, hD₁, hdis, hcover, hinter, Q, hQfin, hQB, hD₀Q, hD₁Q⟩ :=
    exists_isPLBall_two_pair_cover_derivedNeighborhood_circle_with_boundary K L hK hLK hL hconn
  obtain ⟨R, hRfin, hRA⟩ := hA.isPolyhedron.exists_simplicialComplex
  let _ : Finite R.faces := hRfin.to_subtype
  let _ : Finite Q.faces := hQfin.to_subtype
  have hR : IsPLBall 2 R.space := hRA.symm ▸ hA
  have hQ : IsPLBall 2 Q.space := hQB.symm ▸ hB
  have hRK : R.space ⊆ K.space := hRA.subset.trans
    (subset_union_left.trans (hcover.subset.trans (derivedNeighborhood_space_subset K L)))
  have hQK : Q.space ⊆ K.space := hQB.subset.trans
    (subset_union_right.trans (hcover.subset.trans (derivedNeighborhood_space_subset K L)))
  have hmeet : R.space ∩ Q.space = D₀ ∪ D₁ := by rwa [hRA, hQB]
  have hmeetQ : R.space ∩ Q.space ⊆ (boundaryComplex 2 Q).space :=
    hmeet.subset.trans (union_subset hD₀Q hD₁Q)
  have hD₀R := hK.subset_boundaryComplex_of_subset_inter_of_isPLBall R Q hR hQ hRK hQK hmeetQ
    hD₀ (subset_union_left.trans hmeet.symm.subset)
  have hD₁R := hK.subset_boundaryComplex_of_subset_inter_of_isPLBall R Q hR hQ hRK hQK hmeetQ
    hD₁ (subset_union_right.trans hmeet.symm.subset)
  refine ⟨R, Q, D₀, D₁, hRfin, hQfin, hR, hQ, hD₀, hD₁, hdis, ?_, hmeet,
    hD₀R, hD₁R, hD₀Q, hD₁Q⟩
  rwa [hRA, hQB]

open Classical in
theorem exists_cylindricalDiagram_Icc_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) :
    ∃ φ : ℝ × ℝ → E, IsCylindricalDiagram φ (Icc 0 1) (derivedNeighborhood K L).space := by
  classical
  obtain ⟨A, B, D₀, D₁, hAfin, hBfin, hA, hB, hD₀, hD₁, hdis, hcover, hinter,
    hD₀A, hD₁A, hD₀B, hD₁B⟩ :=
    exists_disk_pair_with_boundary_cover_derivedNeighborhood_circle K L hK hLK hL hconn
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite B.faces := hBfin.to_subtype
  obtain ⟨g₀, hg₀⟩ := exists_isPLHomeomorphOn_Icc_of_isPLBall_one hD₀
  obtain ⟨φ, hφ, _⟩ := exists_cylindricalDiagram_of_disk_pair zero_lt_one A B hA hB hD₁ hdis
    hD₀A hD₁A hD₀B hD₁B hinter hg₀
  exact ⟨φ, hcover ▸ hφ⟩

open Classical in
theorem exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite L.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hLK : L.faces ⊆ K.faces)
    (hL : IsCombinatorialManifold 1 L) (hconn : IsConnected L.space) (hor : IsOrientable 2 K) :
    ∃ H : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) (derivedNeighborhood K L).space := by
  obtain ⟨φ, hφ⟩ := exists_cylindricalDiagram_Icc_derivedNeighborhood_circle K L hK hLK hL hconn
  exact hφ.exists_isPLHomeomorphOn_annulus_of_isOrientable K hK hor
    (derivedNeighborhood_space_subset K L)

theorem exists_annular_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {S U : Set E} (hS : IsPLSphere 1 S) (hSK : S ⊆ K.space) (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 2 N ∧ N.space ⊆ K.space ∧ N.space ⊆ U ∧
      (∀ x ∈ S, N.space ∈ 𝓝[K.space] x) ∧
      ∃ H : (Fin 3 → ℝ) × ℝ → E, IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ Icc 0 1) N.space := by
  classical
  obtain ⟨R₀, hR₀, hR₀fin, hS₀⟩ := exists_isSubdivision_restrict_space K hS.isPolyhedron hSK
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  let L₀ := restrict R₀ S
  obtain ⟨δ, hδ, hthick⟩ := hS.isPolyhedron.isCompact.exists_cthickening_subset_open hU hSU
  obtain ⟨R, hR, hRfin, hdiam, hLsub⟩ :=
    exists_isSubdivision_diam_lt_restrict_isSubdivision R₀ L₀ (restrict_faces_subset R₀ S) hδ
  let _ : Finite R.faces := hRfin.to_subtype
  let L := restrict R L₀.space
  let _ : Finite L.faces := (restrict_faces_finite R L₀.space).to_subtype
  have hLspace : L.space = S := hLsub.space_eq.trans hS₀
  have hL : IsPLSphere 1 L.space := hLspace.symm ▸ hS
  have hRK : IsSubdivision R K := hR.trans hR₀
  have hRman := hK.of_isSubdivision hRK
  refine ⟨derivedNeighborhood R L, derivedNeighborhood_faces_finite R L,
    hRman.derivedNeighborhood L,
    (derivedNeighborhood_space_subset R L).trans hRK.space_eq.subset, ?_, ?_,
    exists_isPLHomeomorphOn_annulus_derivedNeighborhood_circle R L hRman
      (restrict_faces_subset R L₀.space) hL.isCombinatorialManifold hL.isConnected
      (hor.subdivision hK hRK)⟩
  · apply derivedNeighborhood_space_subset_of_forall_face
    intro s hs t ht hst z hzt
    apply hthick
    apply Metric.mem_cthickening_of_dist_le z (s.centroid ℝ id) δ S
      (hLspace.subset (L.convexHull_subset_space hs
        (s.centroid_mem_convexHull (L.nonempty_of_mem_faces hs))))
    exact ((Metric.dist_le_diam_of_mem (t.finite_toSet.isCompact_convexHull ℝ).isBounded
      hzt hst).trans_lt (hdiam t ht)).le
  · intro x hx
    rw [← hRK.space_eq]
    exact derivedNeighborhood_mem_nhdsWithin (restrict_faces_subset R L₀.space)
      (hLspace.symm.subset hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleBicollar.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem IsCombinatorialManifoldWithBoundary.exists_bicollar_of_isPLSphere_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space)
    (hBd : Disjoint J (boundaryComplex 2 K).space) (hU : U ∈ 𝓝ˢ[K.space] J) :
    ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧
      W ⊆ K.space \ (boundaryComplex 2 K).space ∧ W ⊆ U ∧ W ∈ 𝓝ˢ[K.space] J ∧
      IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧ ∀ x ∈ J, ρ (x, 0) = x := by
  classical
  let _ : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  obtain ⟨O, hO, hJO, hOU⟩ := mem_nhdsSetWithin.mp hU
  have hJO' : J ⊆ O \ (boundaryComplex 2 K).space := fun x hx =>
    ⟨hJO hx, fun hxB => disjoint_left.mp hBd hx hxB⟩
  obtain ⟨N, _, _, hNK, hNO, hNnhds, H, hH⟩ := exists_annular_neighborhood K hK hor hJ hJK
    (hO.sdiff (isPolyhedron_space (boundaryComplex 2 K)).isClosed) hJO'
  have hJN : J ⊆ N.space := fun x hx => mem_of_mem_nhdsWithin (hJK hx) (hNnhds x hx)
  have hNint : N.space ⊆ K.space \ (boundaryComplex 2 K).space := fun x hx =>
    ⟨hNK hx, (hNO hx).2⟩
  have hNU : N.space ⊆ U := fun x hx => hOU ⟨(hNO hx).1, hNK hx⟩
  let D : Set (Fin 3 → ℝ) := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)
  let C : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
  let A := C ×ˢ Icc (0 : ℝ) 1
  let B := D ×ˢ {(0 : ℝ), 1} ∪ A
  let f := Function.invFunOn H A
  have hf : IsPLHomeomorphOn f N.space A := hH.symm
  have hfJ := hf.restrict hJ.isPolyhedron hJN
  have hJ' : IsPLSphere 1 (f '' J) := hJ.of_isPLHomeomorphOn hfJ
  have hD : IsPLBall 2 D := isPLBall_stdSimplex 2
  have hB : IsPLSphere 2 B := by
    simpa only [image_id] using hD.isPolyhedron.isPLHomeomorphOn_id.isPLSphere_prism_boundary
      (by norm_num : (0 : ℝ) < 1)
  obtain ⟨M, hMfin, hMspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  let _ : Finite M.faces := hMfin.to_subtype
  have hM : IsPLSphere 2 M.space := hMspace.symm ▸ hB
  have hAM : A ⊆ M.space := subset_union_right.trans hMspace.symm.subset
  have hJ'M : f '' J ⊆ M.space :=
    ((image_mono hJN).trans hf.image_eq.subset).trans hAM
  have hApoint : ∀ y ∈ f '' J, A ∈ 𝓝[M.space] y := by
    rintro y ⟨x, hx, rfl⟩
    exact hf.image_mem_nhdsWithin_of_notMem_boundaryComplex K M hK
      hM.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hAM (hJK hx)
      (fun hxB => disjoint_left.mp hBd hx hxB) (hNnhds x hx)
  have hAnhds : A ∈ 𝓝ˢ[M.space] (f '' J) := by
    have hpre : ((↑) : M.space → (Fin 3 → ℝ) × ℝ) ⁻¹' A ∈
        𝓝ˢ (((↑) : M.space → (Fin 3 → ℝ) × ℝ) ⁻¹' (f '' J)) :=
      mem_nhdsSet_iff_forall.mpr fun x hx =>
        preimage_coe_mem_nhds_subtype.mpr (hApoint x hx)
    have h := mem_nhdsSet_subtype_iff_nhdsSetWithin.mp hpre
    rwa [Subtype.image_preimage_coe, Subtype.image_preimage_coe,
      inter_eq_right.mpr hAM, inter_eq_right.mpr hJ'M] at h
  obtain ⟨V, σ, hV, _, hVA, hVnhds, hσ, hσ0⟩ :=
    hM.exists_bicollar_of_isPLSphere_one hJ' hJ'M hAnhds
  have hHV := hH.restrict hV hVA
  let W := H '' V
  let ρ := H ∘ σ ∘ Prod.map f (id : ℝ → ℝ)
  have hWint : W ⊆ K.space \ (boundaryComplex 2 K).space := by
    rintro y ⟨x, hx, rfl⟩
    exact hNint (hH.bijOn.mapsTo (hVA hx))
  have hWU : W ⊆ U := by
    rintro y ⟨x, hx, rfl⟩
    exact hNU (hH.bijOn.mapsTo (hVA hx))
  have hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W :=
    ((hfJ.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hσ).trans hHV
  have hWpoint : ∀ x ∈ J, W ∈ 𝓝[K.space] x := by
    intro x hx
    obtain ⟨O', hO', hJ'O', hO'V⟩ := mem_nhdsSetWithin.mp hVnhds
    have hVpoint : V ∈ 𝓝[M.space] f x :=
      mem_nhdsWithin.mpr ⟨O', hO', hJ'O' (mem_image_of_mem f hx), hO'V⟩
    have h := hHV.image_mem_nhdsWithin_of_isCombinatorialManifold M K
      hM.isCombinatorialManifold hK (hWint.trans sdiff_subset)
      (hJ'M (mem_image_of_mem f hx)) hVpoint
    rwa [hH.bijOn.invOn_invFunOn.2 (hJN hx)] at h
  have hWnhds : W ∈ 𝓝ˢ[K.space] J := by
    have hpre : ((↑) : K.space → E) ⁻¹' W ∈ 𝓝ˢ (((↑) : K.space → E) ⁻¹' J) :=
      mem_nhdsSet_iff_forall.mpr fun x hx => preimage_coe_mem_nhds_subtype.mpr (hWpoint x hx)
    have h := mem_nhdsSet_subtype_iff_nhdsSetWithin.mp hpre
    rwa [Subtype.image_preimage_coe, Subtype.image_preimage_coe,
      inter_eq_right.mpr (hWint.trans sdiff_subset), inter_eq_right.mpr hJK] at h
  refine ⟨W, ρ, hV.image_of_isPiecewiseAffineOn hHV.isPiecewiseAffineOn hHV.bijOn.injOn,
    hWint, hWU, hWnhds, hρ, ?_⟩
  intro x hx
  change H (σ (f x, 0)) = x
  rw [hσ0 _ (mem_image_of_mem f hx)]
  exact hH.bijOn.invOn_invFunOn.2 (hJN hx)

theorem IsCombinatorialManifold.exists_bicollar_of_isPLSphere_one
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hor : IsOrientable 2 K)
    {J U : Set E} (hJ : IsPLSphere 1 J) (hJK : J ⊆ K.space) (hU : U ∈ 𝓝ˢ[K.space] J) :
    ∃ (W : Set E) (ρ : E × ℝ → E), IsPolyhedron W ∧ W ⊆ K.space ∧ W ⊆ U ∧
      W ∈ 𝓝ˢ[K.space] J ∧ IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W ∧
      ∀ x ∈ J, ρ (x, 0) = x := by
  classical
  have hBd : Disjoint J (boundaryComplex 2 K).space := by
    apply disjoint_left.mpr
    intro x _ hxB
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 K).mem_space_iff.mp hxB
    rw [hK.boundaryComplex_faces_eq_empty K] at hs
    exact hs.elim
  obtain ⟨W, ρ, hW, hWK, hWU, hWnhds, hρ, hρ0⟩ :=
    hK.isCombinatorialManifoldWithBoundary.exists_bicollar_of_isPLSphere_one K hor hJ hJK hBd hU
  exact ⟨W, ρ, hW, hWK.trans sdiff_subset, hWU, hWnhds, hρ, hρ0⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SurfaceCircleBicollar.lean ======
