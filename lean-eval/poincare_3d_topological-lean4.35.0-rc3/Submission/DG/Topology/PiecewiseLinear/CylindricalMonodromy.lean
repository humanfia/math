-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CylindricalBoundary.lean, DifferentialGeometry/Topology/PiecewiseLinear/CylindricalMonodromy.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CylinderCut
import Submission.DG.Topology.PiecewiseLinear.PrismBoundary
import Submission.DG.Topology.PiecewiseLinear.SubcomplexNhdsWithin
import Submission.DG.Topology.PiecewiseLinear.CylinderEndMap
import Submission.DG.Topology.PiecewiseLinear.MobiusEmbedding

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylindricalBoundary.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace IsCylindricalDiagram

variable {f : E × ℝ → F} {P : Set E} {S : Set F}

theorem image_strip_mem_nhdsWithin [FiniteDimensional ℝ E]
    (hf : IsCylindricalDiagram f P S)
    (hP : IsCompact P) {a b t : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hat : a < t) (htb : t < b) {x : E} (hx : x ∈ P) :
    f '' (P ×ˢ Icc a b) ∈ 𝓝[S] f (x, t) := by
  have ht0 : 0 < t := ha.trans_lt hat
  have ht1 : t < 1 := htb.trans_le hb
  have ha1 : a ≤ 1 := (hat.trans ht1).le
  have hb0 : 0 ≤ b := (ht0.trans htb).le
  have hunique : ∀ z ∈ P ×ˢ Icc (0 : ℝ) 1, f z = f (x, t) → z = (x, t) := by
    intro z hz heq
    rcases hf.eq_or_endpoints z hz (x, t) ⟨hx, ht0.le, ht1.le⟩ heq with
      heq | hends | hends
    · exact heq
    · exact (ht1.ne hends.2).elim
    · exact (ht0.ne' hends.2).elim
  let C := f '' (P ×ˢ Icc (0 : ℝ) a) ∪ f '' (P ×ˢ Icc b 1)
  have hC : IsClosed C := by
    apply IsClosed.union
    · exact ((hP.prod isCompact_Icc).image_of_continuousOn
        (hf.isPiecewiseAffineOn.continuousOn.mono
          (fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans ha1⟩))).isClosed
    · exact ((hP.prod isCompact_Icc).image_of_continuousOn
        (hf.isPiecewiseAffineOn.continuousOn.mono
          (fun _ hz => ⟨hz.1, hb0.trans hz.2.1, hz.2.2⟩))).isClosed
  have hnot : f (x, t) ∉ C := by
    rintro (⟨z, hz, heq⟩ | ⟨z, hz, heq⟩)
    · have hzxt := hunique z ⟨hz.1, hz.2.1, hz.2.2.trans ha1⟩ heq
      have hta := hz.2.2
      rw [hzxt] at hta
      exact hat.not_ge hta
    · have hzxt := hunique z ⟨hz.1, hb0.trans hz.2.1, hz.2.2⟩ heq
      have hbt := hz.2.1
      rw [hzxt] at hbt
      exact htb.not_ge hbt
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨Cᶜ, hC.isOpen_compl.mem_nhds hnot, ?_⟩
  rintro y ⟨hyC, hyS⟩
  obtain ⟨z, hz, rfl⟩ := hf.image_eq.symm ▸ hyS
  have haz : a ≤ z.2 := by
    by_contra hn
    exact hyC (Or.inl ⟨z, ⟨hz.1, hz.2.1, (lt_of_not_ge hn).le⟩, rfl⟩)
  have hzb : z.2 ≤ b := by
    by_contra hn
    exact hyC (Or.inr ⟨z, ⟨hz.1, (lt_of_not_ge hn).le, hz.2.2⟩, rfl⟩)
  exact ⟨z, ⟨hz.1, haz, hzb⟩, rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open Classical in
private theorem image_side_Ioo_subset_boundaryComplex
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hf : IsCylindricalDiagram f D.space M.space) :
    f '' ((boundaryComplex 2 D).space ×ˢ Ioo (0 : ℝ) 1) ⊆
      (boundaryComplex 3 M).space := by
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  have hxD := boundaryComplex_space_subset 2 D hx
  let a := t / 2
  let b := (t + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith [ht.1]
  have hb : b < 1 := by dsimp [b]; linarith [ht.2]
  have hat : a < t := by dsimp [a]; linarith [ht.1]
  have htb : t < b := by dsimp [b]; linarith [ht.2]
  have hab : a < b := hat.trans htb
  have hprod := isPLBall_three_prod hD (isPLBall_Icc hab)
  have hstrip := hf.isPLHomeomorphOn_strip hD.isPolyhedron ha.le hb.le (Or.inl ha)
  obtain ⟨Q, hQfin, hQspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hQ : IsPLBall 3 Q.space := hQspace.symm ▸ hprod
  have himage := hprod.of_isPLHomeomorphOn hstrip
  obtain ⟨C, hCfin, hCspace⟩ := himage.isPolyhedron.exists_simplicialComplex
  let _ : Finite C.faces := hCfin.to_subtype
  have hC : IsPLBall 3 C.space := hCspace.symm ▸ himage
  have hmap : IsPLHomeomorphOn f Q.space C.space := by
    rw [hQspace, hCspace]
    exact hstrip
  have hxtQ : (x, t) ∈ Q.space := hQspace.symm ▸ ⟨hxD, hat.le, htb.le⟩
  have hxtBdQ : (x, t) ∈ (boundaryComplex 3 Q).space := by
    rw [boundaryComplex_space_prism D hD hab Q hQspace]
    exact Or.inr ⟨hx, hat.le, htb.le⟩
  have hxtBdC := (mem_boundaryComplex_space_iff_of_isPLHomeomorphOn Q C
    hQ.isCombinatorialManifoldWithBoundary hmap hxtQ).mpr hxtBdQ
  have hCM : C.space ⊆ M.space := by
    rw [hCspace, ← hf.image_eq]
    exact image_mono (fun _ hz => ⟨hz.1, ha.le.trans hz.2.1, hz.2.2.trans hb.le⟩)
  have hnhds : C.space ∈ 𝓝[M.space] f (x, t) := by
    rw [hCspace]
    exact hf.image_strip_mem_nhdsWithin hD.isPolyhedron.isCompact ha.le hb.le hat htb hxD
  exact (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin M C hM
    hC.isCombinatorialManifoldWithBoundary hCM (hmap.bijOn.mapsTo hxtQ) hnhds).mp hxtBdC

open Classical in
theorem image_side_subset_boundaryComplex
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hf : IsCylindricalDiagram f D.space M.space) :
    f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) ⊆
      (boundaryComplex 3 M).space := by
  let _ : Finite (boundaryComplex 2 D).faces := (boundaryComplex_faces_finite 2 D).to_subtype
  let _ : Finite (boundaryComplex 3 M).faces := (boundaryComplex_faces_finite 3 M).to_subtype
  have hcl : closure ((boundaryComplex 2 D).space ×ˢ Ioo (0 : ℝ) 1) =
      (boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, (isPolyhedron_space (boundaryComplex 2 D)).isClosed.closure_eq,
      closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hcont : ContinuousOn f (closure ((boundaryComplex 2 D).space ×ˢ Ioo (0 : ℝ) 1)) := by
    rw [hcl]
    exact hf.isPiecewiseAffineOn.continuousOn.mono
      (prod_mono (boundaryComplex_space_subset 2 D) Subset.rfl)
  have h := hcont.image_closure.trans
    (closure_minimal (image_side_Ioo_subset_boundaryComplex D M hD hM hf)
      (isPolyhedron_space (boundaryComplex 3 M)).isClosed)
  rwa [hcl] at h

end IsCylindricalDiagram

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylindricalBoundary.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylindricalMonodromy.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

namespace IsCylindricalDiagram

variable {f : E × ℝ → F} {S : Set F}

open Classical in
theorem boundary (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces]
    {n : ℕ} (hD : IsCombinatorialManifoldWithBoundary (n + 1) D)
    (hf : IsCylindricalDiagram f D.space S) :
    IsCylindricalDiagram f (boundaryComplex (n + 1) D).space
      (f '' ((boundaryComplex (n + 1) D).space ×ˢ Icc (0 : ℝ) 1)) := by
  let _ : Finite (boundaryComplex (n + 1) D).faces :=
    (boundaryComplex_faces_finite (n + 1) D).to_subtype
  have hBsub := boundaryComplex_space_subset (n + 1) D
  have hBpoly := isPolyhedron_space (boundaryComplex (n + 1) D)
  obtain ⟨u, hu, hfu⟩ := hf.exists_isPLHomeomorphOn_endMap (isPolyhedron_space D)
  have huB : IsPLHomeomorphOn u (boundaryComplex (n + 1) D).space
      (boundaryComplex (n + 1) D).space := by
    have h := hu.restrict hBpoly hBsub
    rwa [← boundaryComplex_space_of_isPLHomeomorphOn D D hD hu] at h
  refine ⟨hf.isPiecewiseAffineOn.mono_of_isPolyhedron
    (hBpoly.prod isHPolytope_Icc.isPolyhedron) (prod_mono hBsub Subset.rfl), rfl, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = 1 := ht
      subst t
      obtain ⟨z, hz, hzx⟩ := huB.bijOn.surjOn hx
      refine ⟨(z, 0), ⟨hz, rfl⟩, ?_⟩
      simpa only [hzx] using hfu z (hBsub hz)
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht' : t = 0 := ht
      subst t
      exact ⟨(u x, 1), ⟨huB.bijOn.mapsTo hx, rfl⟩, (hfu x (hBsub hx)).symm⟩
  · intro x hx y hy hxy
    exact hf.eq_or_endpoints x ⟨hBsub hx.1, hx.2⟩ y ⟨hBsub hy.1, hy.2⟩ hxy

open Classical in
theorem boundary_isPLCirclePositive
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hor : IsOrientable 3 M)
    (hf : IsCylindricalDiagram f D.space M.space) {v : E → E}
    (hv : IsPLHomeomorphOn v D.space D.space)
    (hfv : ∀ x ∈ D.space, f (x, 1) = f (v x, 0)) :
    IsPLCirclePositive (boundaryComplex 2 D).space v := by
  let _ : Finite (boundaryComplex 2 D).faces := (boundaryComplex_faces_finite 2 D).to_subtype
  let _ : Finite (boundaryComplex 3 M).faces := (boundaryComplex_faces_finite 3 M).to_subtype
  have hBsub := boundaryComplex_space_subset 2 D
  have hvB : IsPLHomeomorphOn v (boundaryComplex 2 D).space
      (boundaryComplex 2 D).space := by
    have h := hv.restrict (isPolyhedron_space _) hBsub
    rwa [← boundaryComplex_space_of_isPLHomeomorphOn D D
      hD.isCombinatorialManifoldWithBoundary hv] at h
  exact isPLCirclePositive_of_isOrientable_cylindricalDiagram (boundaryComplex 3 M)
    (isCombinatorialManifold_boundaryComplex M hM).isCombinatorialManifoldWithBoundary
    (IsOrientable.boundary M hM hor) (isPLSphere_boundaryComplex_space_of_isPLBall D hD)
    (hf.boundary D hD.isCombinatorialManifoldWithBoundary)
    (hf.image_side_subset_boundaryComplex D M hD hM) hvB (fun x hx => hfv x (hBsub hx))

open Classical in
theorem boundary_isPLCirclePositive_of_bottom_eq_top
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M) (hor : IsOrientable 3 M)
    (hf : IsCylindricalDiagram f D.space M.space) {u : E → E}
    (hu : IsPLHomeomorphOn u D.space D.space)
    (hfu : ∀ x ∈ D.space, f (x, 0) = f (u x, 1)) :
    IsPLCirclePositive (boundaryComplex 2 D).space u := by
  let _ : Finite (boundaryComplex 2 D).faces := (boundaryComplex_faces_finite 2 D).to_subtype
  have hBsub := boundaryComplex_space_subset 2 D
  have hvB : IsPLHomeomorphOn (Function.invFunOn u D.space) (boundaryComplex 2 D).space
      (boundaryComplex 2 D).space := by
    have h := hu.symm.restrict (isPolyhedron_space _) hBsub
    rwa [← boundaryComplex_space_of_isPLHomeomorphOn D D
      hD.isCombinatorialManifoldWithBoundary hu.symm] at h
  have hfv : ∀ x ∈ D.space, f (x, 1) = f (Function.invFunOn u D.space x, 0) := by
    intro x hx
    have h := hfu (Function.invFunOn u D.space x) (hu.symm.bijOn.mapsTo hx)
    rw [hu.bijOn.invOn_invFunOn.2 hx] at h
    exact h.symm
  have hpos := hf.boundary_isPLCirclePositive D M hD hM hor hu.symm hfv
  have huB : MapsTo u (boundaryComplex 2 D).space (boundaryComplex 2 D).space := by
    intro x hx
    exact (mem_boundaryComplex_space_iff_of_isPLHomeomorphOn D D
      hD.isCombinatorialManifoldWithBoundary hu (hBsub hx)).mpr hx
  exact hpos.of_leftInverse hvB.bijOn huB
    (fun x hx => hu.bijOn.invOn_invFunOn.2 (hBsub hx))

end IsCylindricalDiagram

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylindricalMonodromy.lean ======
