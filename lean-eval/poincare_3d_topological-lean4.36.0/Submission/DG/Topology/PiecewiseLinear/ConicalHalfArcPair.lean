-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/HalfArcRectangle.lean, DifferentialGeometry/Topology/PiecewiseLinear/HalfArcDiskPair.lean, DifferentialGeometry/Topology/PiecewiseLinear/ConicalHalfArcPair.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.HalfArcCrosscut
import Submission.DG.Topology.PiecewiseLinear.RectangleCrosscutCoordinates
import Submission.DG.Topology.PiecewiseLinear.SphericalDiskExtension
import Submission.DG.Topology.PiecewiseLinear.BallPairModel
import Submission.DG.Topology.PiecewiseLinear.BallMarkedExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HalfArcRectangle.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_isPLHomeomorphOn_rectangle_of_boundary_singleton
    {D A : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0}) :
    ∃ g : ℝ × ℝ → E,
      IsPLHomeomorphOn g (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) D ∧
      g (0, 0) = η 0 ∧ g (1 / 2, 0) = η 1 ∧
      g '' (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) = A := by
  classical
  obtain ⟨P, ρ, hP, hρ, hρbd⟩ := hr.exists_planarModel
  let σ := Function.invFunOn ρ P
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hη
  let A' := σ '' A
  have hη' : IsPLHomeomorphOn (σ ∘ η) (Icc 0 1) A' :=
    hη.trans (hρ.symm.restrict hA.isPolyhedron hAD)
  have hA'P : A' ⊆ P := (image_mono hAD).trans hρ.symm.image_eq.subset
  have hbdD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (s := stdSimplexBoundary 2) (t := Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (fun _ hx => hx.1)).trans hr.image_eq.subset
  have hσbd : σ '' (r '' stdSimplexBoundary 2) = frontier P := by
    rw [← hρbd, image_image]
    exact (show EqOn (σ ∘ ρ) id (frontier P) from fun x hx =>
      hρ.bijOn.invOn_invFunOn.1 (hP.isPolyhedron.isClosed.frontier_subset hx)).image_eq.trans
        (image_id _)
  have hmeet' : A' ∩ frontier P = {(σ ∘ η) 0} := by
    rw [← hσbd, ← hρ.symm.bijOn.injOn.image_inter hAD hbdD, hmeet, image_singleton]
    rfl
  obtain ⟨Q, R, γ, hγ, -, hQP, -, hγ0, hγmid, hγA, hγbd⟩ :=
    hη'.exists_crosscut_extension_of_boundary_singleton hP hA'P hmeet'
  obtain ⟨p, hp⟩ := hP
  have hγbd' : Q ∩ (p '' stdSimplexBoundary 2) = {γ 0, γ 1} := by
    rw [hp.image_stdSimplexBoundary]
    exact hγbd
  obtain ⟨f, hf, hfγ⟩ :=
    exists_isPLHomeomorphOn_rectangle_eq_on_crosscut hp hγ hQP hγbd'
  have hη0 : η 0 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have hη1 : η 1 ∈ A := hη.bijOn.mapsTo (by norm_num)
  have hinv : ∀ x ∈ A, ρ (σ x) = x := fun x hx => hρ.bijOn.invOn_invFunOn.2 (hAD hx)
  have hback : ρ '' A' = A := by
    rw [show A' = σ '' A from rfl, image_image]
    exact (show EqOn (ρ ∘ σ) id A from hinv).image_eq.trans (image_id _)
  have hfA : f '' (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) = A' := by
    have heq : EqOn f (γ ∘ Prod.fst) (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) := by
      rintro ⟨x, t⟩ ⟨hx, rfl⟩
      exact hfγ x ⟨hx.1, hx.2.trans (by norm_num)⟩
    rw [heq.image_eq, image_comp, fst_image_prod _ (singleton_nonempty _), hγA]
  refine ⟨ρ ∘ f, hf.trans hρ, ?_, ?_, ?_⟩
  · change ρ (f (0, 0)) = η 0
    rw [hfγ 0 (by norm_num), hγ0]
    exact hinv _ hη0
  · change ρ (f (1 / 2, 0)) = η 1
    rw [hfγ (1 / 2) (by norm_num), hγmid]
    exact hinv _ hη1
  · rw [image_comp, hfA, hback]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HalfArcRectangle.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HalfArcDiskPair.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_disk_arc_pair_of_boundary_singleton
    {D A : Set E} {D' A' : Set F}
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0})
    {r' : (Fin 3 → ℝ) → F} (hr' : IsPLHomeomorphOn r' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D')
    {η' : ℝ → F} (hη' : IsPLHomeomorphOn η' (Icc 0 1) A') (hAD' : A' ⊆ D')
    (hmeet' : A' ∩ (r' '' stdSimplexBoundary 2) = {η' 0}) :
    ∃ f : E → F, IsPLHomeomorphOn f D D' ∧ f '' A = A' ∧
      f (η 0) = η' 0 ∧ f (η 1) = η' 1 := by
  obtain ⟨g, hg, hg0, hg1, hgA⟩ :=
    exists_isPLHomeomorphOn_rectangle_of_boundary_singleton hr hη hAD hmeet
  obtain ⟨g', hg', hg0', hg1', hgA'⟩ :=
    exists_isPLHomeomorphOn_rectangle_of_boundary_singleton hr' hη' hAD' hmeet'
  let P := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let v := Function.invFunOn g P
  have hleft : ∀ z ∈ P, v (g z) = z := fun _ hz => hg.bijOn.invOn_invFunOn.1 hz
  have hAinv : v '' A = Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)} := by
    rw [← hgA, image_image]
    exact (show EqOn (v ∘ g) id (Icc (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) from
      fun z hz => hleft z ⟨⟨hz.1.1, hz.1.2.trans (by norm_num)⟩,
        by rw [show z.2 = 0 from hz.2]; norm_num⟩).image_eq.trans (image_id _)
  refine ⟨g' ∘ v, hg.symm.trans hg', ?_, ?_, ?_⟩
  · rw [image_comp, hAinv, hgA']
  · change g' (v (η 0)) = η' 0
    rw [← hg0, hleft (0, 0) (by norm_num [P]), hg0']
  · change g' (v (η 1)) = η' 1
    rw [← hg1, hleft (1 / 2, 0) (by norm_num [P]), hg1']

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HalfArcDiskPair.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ConicalHalfArcPair.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_isPLHomeomorphOn_cone_disk_arc_pair_of_boundary_singleton
    {p : E} {q : F} {L : Geometry.SimplicialComplex ℝ E}
    {L' : Geometry.SimplicialComplex ℝ F} [Finite L.faces] [Finite L'.faces]
    (hL : IsConeBase p L) (hL' : IsConeBase q L')
    (hS : IsPLSphere 2 L.space) (hS' : IsPLSphere 2 L'.space)
    {D A : Set E} {D' A' : Set F} (hDL : D ⊆ L.space) (hDL' : D' ⊆ L'.space)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    {η : ℝ → E} (hη : IsPLHomeomorphOn η (Icc 0 1) A) (hAD : A ⊆ D)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0})
    {r' : (Fin 3 → ℝ) → F} (hr' : IsPLHomeomorphOn r' (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D')
    {η' : ℝ → F} (hη' : IsPLHomeomorphOn η' (Icc 0 1) A') (hAD' : A' ⊆ D')
    (hmeet' : A' ∩ (r' '' stdSimplexBoundary 2) = {η' 0}) :
    ∃ G : E → F, IsPLHomeomorphOn G (coneSet p L.space) (coneSet q L'.space) ∧
      G p = q ∧ G '' coneSet p D = coneSet q D' ∧
      G '' coneSet p (r '' stdSimplexBoundary 2) =
        coneSet q (r' '' stdSimplexBoundary 2) ∧
      G '' coneSet p A = coneSet q A' ∧
      G '' segment ℝ p (η 0) = segment ℝ q (η' 0) ∧
      G '' segment ℝ p (η 1) = segment ℝ q (η' 1) := by
  classical
  obtain ⟨f, hf, hfA, hf0, hf1⟩ :=
    exists_isPLHomeomorphOn_disk_arc_pair_of_boundary_singleton
      hr hη hAD hmeet hr' hη' hAD' hmeet'
  obtain ⟨g, hg, hgf⟩ :=
    exists_isPLHomeomorphOn_eqOn_disk_of_isPLSphere_two hS hS' ⟨r, hr⟩ hDL hf hDL'
  have hgD : g '' D = D' := hgf.image_eq.trans hf.image_eq
  have hbdD : r '' stdSimplexBoundary 2 ⊆ D :=
    image_subset_iff.mpr fun _ hz => hr.bijOn.mapsTo hz.1
  have hfbd : f '' (r '' stdSimplexBoundary 2) = r' '' stdSimplexBoundary 2 := by
    rw [← image_comp]
    exact (hr.trans hf).image_stdSimplexBoundary_congr hr'
  have hgbd : g '' (r '' stdSimplexBoundary 2) = r' '' stdSimplexBoundary 2 :=
    (hgf.mono hbdD).image_eq.trans hfbd
  have hgA : g '' A = A' := (hgf.mono hAD).image_eq.trans hfA
  have hη0 : η 0 ∈ D := hAD (hη.bijOn.mapsTo (by norm_num))
  have hη1 : η 1 ∈ D := hAD (hη.bijOn.mapsTo (by norm_num))
  have hg0 : g (η 0) = η' 0 := (hgf hη0).trans hf0
  have hg1 : g (η 1) = η' 1 := (hgf hη1).trans hf1
  obtain ⟨G, hG, -, hGp, -, hpair⟩ := exists_isPLHomeomorphOn_coneComplex_pair hL hL' hg
  rw [coneComplex_space_eq_coneSet hL, coneComplex_space_eq_coneSet hL'] at hG
  have hsegment (z : E) (hz : z ∈ L.space) :
      G '' segment ℝ p z = segment ℝ q (g z) := by
    have h := hpair {z} (singleton_subset_iff.mpr hz)
    rw [image_singleton, coneSet_eq_iUnion_segment (singleton_nonempty z),
      coneSet_eq_iUnion_segment (singleton_nonempty (g z)), biUnion_singleton,
      biUnion_singleton] at h
    exact h
  refine ⟨G, hG, hGp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair D hDL, hgD]
  · rw [hpair _ (hbdD.trans hDL), hgbd]
  · rw [hpair A (hAD.trans hDL), hgA]
  · rw [hsegment (η 0) (hDL hη0), hg0]
  · rw [hsegment (η 1) (hDL hη1), hg1]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ConicalHalfArcPair.lean ======
