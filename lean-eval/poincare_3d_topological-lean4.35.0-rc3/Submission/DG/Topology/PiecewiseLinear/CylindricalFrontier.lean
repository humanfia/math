-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ManifoldBallInclusion.lean, DifferentialGeometry/Topology/PiecewiseLinear/CylindricalSurface.lean, DifferentialGeometry/Topology/PiecewiseLinear/CylindricalFrontier.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SphereInclusion
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.AnnulusBoundary
import Submission.DG.Topology.PiecewiseLinear.BoundaryGluing
import Submission.DG.Topology.PiecewiseLinear.CylinderCut
import Submission.DG.Topology.PiecewiseLinear.CylindricalCircle
import Submission.DG.Topology.PiecewiseLinear.CylindricalMonodromy
import Submission.DG.Topology.PiecewiseLinear.SurfaceSubcomplexComplement

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ManifoldBallInclusion.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsCombinatorialManifold.not_subset_of_isPLBall {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold (n + 1) K) (hne : K.space.Nonempty)
    {B : Set E} (hB : IsPLBall (n + 1) B) : ¬ K.space ⊆ B := by
  classical
  intro hKB
  obtain ⟨T, hT, hcard, -, -, -⟩ := exists_affineIndependent_openSimplex_subset
    (n := n) (by simp) (0 : EuclideanSpace ℝ (Fin (n + 1))) Filter.univ_mem
  obtain ⟨p, hp⟩ := isPLBall_convexHull_of_affineIndependent T hT hcard
  obtain ⟨q, hq⟩ := hB
  let f := p ∘ Function.invFunOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 2)))
  have hf : IsPLHomeomorphOn f B (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    hq.symm.trans hp
  let _ := combinatorialChartedSpace K hK
  let _ : CompactSpace K.space := isCompact_iff_compactSpace.mp (isPolyhedron_space K).isCompact
  let _ : Nonempty K.space := hne.to_subtype
  let g : K.space → EuclideanSpace ℝ (Fin (n + 1)) := fun x => f x
  have hg : Continuous g := (hf.isPiecewiseAffineOn.continuousOn.mono hKB).domRestrict
  have hinj : Function.Injective g := fun x y hxy =>
    Subtype.ext (hf.bijOn.injOn (hKB x.property) (hKB y.property) hxy)
  have hsurj := surjective_of_continuous_injective (E := EuclideanSpace ℝ (Fin (n + 1))) hg hinj
  exact (isCompact_range hg).ne_univ (Set.range_eq_univ.mpr hsurj)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ManifoldBallInclusion.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylindricalSurface.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.exists_surface_annulus_pair {J : Set E} (hJ : IsPLSphere 1 J)
    {f : E × ℝ → F} {S : Set F} (hf : IsCylindricalDiagram f J S)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ K A R : Geometry.SimplicialComplex ℝ F,
      K.faces.Finite ∧ A.faces.Finite ∧ R.faces.Finite ∧
      IsCombinatorialManifold 2 K ∧ IsConnected K.space ∧ K.space = S ∧
      IsCombinatorialManifoldWithBoundary 2 A ∧ IsConnected A.space ∧
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧
      A.space = f '' (J ×ˢ Icc 0 a) ∧ R.space = f '' (J ×ˢ Icc a 1) ∧
      A.space ∪ R.space = K.space ∧ A.space ∩ R.space = f '' (J ×ˢ {0, a}) ∧
      (boundaryComplex 2 A).space = f '' (J ×ˢ {0, a}) ∧
      (boundaryComplex 2 R).space = f '' (J ×ˢ {0, a}) := by
  have hleft := hf.isPLHomeomorphOn_strip hJ.isPolyhedron le_rfl ha.2.le (Or.inr ha.2)
  have hright := hf.isPLHomeomorphOn_strip hJ.isPolyhedron ha.1.le le_rfl (Or.inl ha.1)
  obtain ⟨A, hAfin, hA, hAc, hAsp, hAbd⟩ := hleft.exists_annulus_complex hJ ha.1
  obtain ⟨R, hRfin, hR, hRc, hRsp, hRbd⟩ := hright.exists_annulus_complex hJ ha.2
  let _ : Finite A.faces := hAfin.to_subtype
  let _ : Finite R.faces := hRfin.to_subtype
  have hpair : f '' (J ×ˢ {0, a}) = f '' (J ×ˢ {0}) ∪ f '' (J ×ˢ {a}) := by
    rw [← image_union, ← prod_union, singleton_union]
  have hRbd' : (boundaryComplex 2 R).space = f '' (J ×ˢ {0, a}) := by
    rw [hRbd, hpair, ← hf.image_top_eq_bottom, union_comm]
    rw [← image_union, ← prod_union, singleton_union]
  have hinter : A.space ∩ R.space = f '' (J ×ˢ {0, a}) := by
    rw [hAsp, hRsp, hf.image_strip_inter ha, hpair]
  obtain ⟨K, hKfin, hK, hKsp⟩ := exists_isCombinatorialManifold_space_union A R hA hR
    (hinter.trans hAbd.symm) (hinter.trans hRbd'.symm)
  have hKc : IsConnected K.space := by
    rw [hKsp]
    apply IsConnected.union ?_ hAc hRc
    obtain ⟨x, hx⟩ := hJ.nonempty
    exact ⟨f (x, a), by rw [hinter]; exact ⟨(x, a), ⟨hx, Or.inr rfl⟩, rfl⟩⟩
  have hKspace : K.space = S := by
    rw [hKsp, hAsp, hRsp, hf.image_strip_union ⟨ha.1.le, ha.2.le⟩]
  exact ⟨K, A, R, hKfin, hAfin, hRfin, hK, hKc, hKspace, hA, hAc, hR, hRc,
    hAsp, hRsp, hKsp.symm, hinter, hAbd, hRbd'⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem IsCylindricalDiagram.image_subcylinder_inter_slice {P J : Set E} {S : Set F}
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f P S) (hJP : J ⊆ P)
    (hends : f '' (J ×ˢ {(1 : ℝ)}) = f '' (J ×ˢ {(0 : ℝ)}))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f '' (J ×ˢ Icc (0 : ℝ) 1) ∩ f '' (P ×ˢ {t}) = f '' (J ×ˢ {t}) := by
  have hinj₀ : InjOn f (P ×ˢ {(0 : ℝ)}) := by
    simpa only [Icc_self] using hf.injOn_strip (a := 0) (b := 0)
      le_rfl zero_le_one (Or.inr zero_lt_one)
  have hinj₁ : InjOn f (P ×ˢ {(1 : ℝ)}) := by
    simpa only [Icc_self] using hf.injOn_strip (a := 1) (b := 1)
      zero_le_one le_rfl (Or.inl zero_lt_one)
  apply Subset.antisymm
  · rintro z ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
    rcases hf.eq_or_endpoints x ⟨hJP hx.1, hx.2⟩ y ⟨hy.1, hy.2.symm ▸ ht⟩
      hyx.symm with hxy | hend | hend
    · exact ⟨y, ⟨(congrArg Prod.fst hxy) ▸ hx.1, hy.2⟩, hyx⟩
    · have hx0 : f x ∈ f '' (J ×ˢ {(0 : ℝ)}) := ⟨x, ⟨hx.1, hend.1⟩, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hends.symm ▸ hx0
      have hwy := hinj₁ ⟨hJP hw.1, hw.2⟩ ⟨hy.1, hend.2⟩ (hwx.trans hyx.symm)
      exact ⟨y, ⟨(congrArg Prod.fst hwy) ▸ hw.1, hy.2⟩, hyx⟩
    · have hx1 : f x ∈ f '' (J ×ˢ {(1 : ℝ)}) := ⟨x, ⟨hx.1, hend.1⟩, rfl⟩
      obtain ⟨w, hw, hwx⟩ := hends ▸ hx1
      have hwy := hinj₀ ⟨hJP hw.1, hw.2⟩ ⟨hy.1, hend.2⟩ (hwx.trans hyx.symm)
      exact ⟨y, ⟨(congrArg Prod.fst hwy) ▸ hw.1, hy.2⟩, hyx⟩
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx.1, hx.2.symm ▸ ht⟩, rfl⟩, ⟨x, ⟨hJP hx.1, hx.2⟩, rfl⟩⟩

omit [FiniteDimensional ℝ F] in
theorem IsCylindricalDiagram.closure_sdiff_image_strip {P : Set E} {S : Set F}
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f P S) (hP : IsCompact P)
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    closure (S \ f '' (P ×ˢ Icc 0 a)) = f '' (P ×ˢ Icc a 1) := by
  have hset : S \ f '' (P ×ˢ Icc 0 a) = f '' (P ×ˢ Ioo a 1) := by
    apply Subset.antisymm
    · rintro z ⟨hz, hn⟩
      obtain ⟨x, hx, rfl⟩ := hf.image_eq.symm ▸ hz
      have hax : a < x.2 := lt_of_not_ge fun h => hn ⟨x, ⟨hx.1, hx.2.1, h⟩, rfl⟩
      have hx1 : x.2 ≠ 1 := by
        intro h
        have hb : f x ∈ f '' (P ×ˢ {0}) := hf.image_top_eq_bottom ▸ ⟨x, ⟨hx.1, h⟩, rfl⟩
        have hsub : P ×ˢ {(0 : ℝ)} ⊆ P ×ˢ Icc 0 a :=
          fun _ hy => ⟨hy.1, hy.2.symm ▸ ⟨le_rfl, ha.1.le⟩⟩
        exact hn (image_mono hsub hb)
      exact ⟨x, ⟨hx.1, hax, lt_of_le_of_ne hx.2.2 hx1⟩, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      have hxI : x ∈ P ×ˢ Icc (0 : ℝ) 1 := ⟨hx.1, ha.1.le.trans hx.2.1.le, hx.2.2.le⟩
      refine ⟨hf.image_eq ▸ ⟨x, hxI, rfl⟩, ?_⟩
      rintro ⟨y, hy, hyx⟩
      rcases hf.eq_or_endpoints x hxI y ⟨hy.1, hy.2.1, hy.2.2.trans ha.2.le⟩
        hyx.symm with hxy | hend | hend
      · have hs := congrArg Prod.snd hxy
        exact hx.2.1.not_ge (hs.symm ▸ hy.2.2)
      · exact (ha.1.trans hx.2.1).ne' hend.1
      · exact hx.2.2.ne hend.1
  rw [hset]
  have hc : ContinuousOn f (P ×ˢ Icc a 1) := hf.isPiecewiseAffineOn.continuousOn.mono
    (fun _ hz => ⟨hz.1, ha.1.le.trans hz.2.1, hz.2.2⟩)
  have hcl : closure (P ×ˢ Ioo a 1) = P ×ˢ Icc a 1 := by
    rw [closure_prod_eq, hP.isClosed.closure_eq, closure_Ioo ha.2.ne]
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono Subset.rfl Ioo_subset_Icc_self))
      ((hP.prod isCompact_Icc).image_of_continuousOn hc).isClosed
  · have h := (hcl.symm ▸ hc).image_closure
    rwa [hcl] at h

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylindricalSurface.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CylindricalFrontier.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Classical in
theorem IsCylindricalDiagram.frontier_subset_image_side_union_bottom
    (D : Geometry.SimplicialComplex ℝ E) [Finite D.faces] (hD : IsPLBall 2 D.space)
    {f : E × ℝ → F} {S : Set F} (hf : IsCylindricalDiagram f D.space S)
    (hdim : Module.finrank ℝ F = 3) :
    frontier S ⊆ f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) ∪
      f '' (D.space ×ˢ {0}) := by
  let _ : DecidableEq (E × ℝ) := Classical.decEq _
  have hSclosed : IsClosed S := hf.image_eq ▸
    ((hD.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
      hf.isPiecewiseAffineOn.continuousOn).isClosed
  intro z hz
  have hzS : z ∈ S := hSclosed.closure_eq ▸ hz.1
  obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hf.image_eq.symm ▸ hzS
  by_cases hxB : x ∈ (boundaryComplex 2 D).space
  · exact Or.inl ⟨(x, t), ⟨hxB, ht⟩, rfl⟩
  by_cases ht0 : t = 0
  · exact Or.inr ⟨(x, t), ⟨hx, ht0⟩, rfl⟩
  by_cases ht1 : t = 1
  · apply Or.inr
    exact hf.image_top_eq_bottom ▸ ⟨(x, t), ⟨hx, ht1⟩, rfl⟩
  exfalso
  have ht0' : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have ht1' : t < 1 := lt_of_le_of_ne ht.2 ht1
  let a := t / 2
  let b := (t + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : b < 1 := by dsimp [b]; linarith
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hab : a < b := hat.trans htb
  have hprism := isPLBall_three_prod hD (isPLBall_Icc hab)
  have hstrip := hf.isPLHomeomorphOn_strip hD.isPolyhedron ha.le hb.le (Or.inl ha)
  obtain ⟨Q, hQfin, hQsp⟩ := hprism.isPolyhedron.exists_simplicialComplex
  let _ : Finite Q.faces := hQfin.to_subtype
  have hQ : IsPLBall 3 Q.space := hQsp.symm ▸ hprism
  have himage := hprism.of_isPLHomeomorphOn hstrip
  obtain ⟨C, hCfin, hCsp⟩ := himage.isPolyhedron.exists_simplicialComplex
  let _ : Finite C.faces := hCfin.to_subtype
  have hC : IsPLBall 3 C.space := hCsp.symm ▸ himage
  have hmap : IsPLHomeomorphOn f Q.space C.space := by rw [hQsp, hCsp]; exact hstrip
  have hxtQ : (x, t) ∈ Q.space := hQsp.symm ▸ ⟨hx, hat.le, htb.le⟩
  have hnotQ : (x, t) ∉ (boundaryComplex 3 Q).space := by
    rw [boundaryComplex_space_prism D hD hab Q hQsp]
    rintro (⟨-, htend⟩ | ⟨hx', -⟩)
    · rcases htend with htend | htend
      · exact hat.ne' htend
      · exact htb.ne htend
    · exact hxB hx'
  have hnotC : f (x, t) ∉ (boundaryComplex 3 C).space := fun h => hnotQ
    ((mem_boundaryComplex_space_iff_of_isPLHomeomorphOn Q C
      hQ.isCombinatorialManifoldWithBoundary hmap hxtQ).mp h)
  have hCfront := frontier_space_eq_boundaryComplex_space_of_finrank hdim C
    hC.isCombinatorialManifoldWithBoundary
  have hintC : f (x, t) ∈ interior C.space := by
    by_contra hnot
    apply hnotC
    rw [← hCfront]
    exact ⟨subset_closure (hmap.bijOn.mapsTo hxtQ), hnot⟩
  have hCS : C.space ⊆ S := by
    rw [hCsp, ← hf.image_eq]
    exact image_mono (fun _ hw => ⟨hw.1, ha.le.trans hw.2.1, hw.2.2.trans hb.le⟩)
  exact hz.2 (interior_mono hCS hintC)

open Classical in
theorem IsCylindricalDiagram.image_side_eq_boundaryComplex
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hdim : Module.finrank ℝ F = 3) :
    f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) = (boundaryComplex 3 M).space := by
  let _ : Finite (boundaryComplex 3 M).faces := (boundaryComplex_faces_finite 3 M).to_subtype
  have hL := isCombinatorialManifold_boundaryComplex M hM
  have hJ := isPLSphere_boundaryComplex_space_of_isPLBall D hD
  have hside := hf.boundary D hD.isCombinatorialManifoldWithBoundary
  obtain ⟨K, _, _, hKfin, -, -, hK, -, hKsp, -⟩ :=
    hside.exists_surface_annulus_pair hJ (a := 1 / 2) (by norm_num)
  let _ : Finite K.faces := hKfin.to_subtype
  have hKL : K.space ⊆ (boundaryComplex 3 M).space :=
    hKsp.subset.trans (hf.image_side_subset_boundaryComplex D M hD hM)
  obtain ⟨R, hRfin, hR, hRsp, hRbd⟩ :=
    hL.exists_isCombinatorialManifoldWithBoundary_closure_sdiff_two
      hK.isCombinatorialManifoldWithBoundary hKL
  let _ : Finite R.faces := hRfin.to_subtype
  have hRemptyBd : (boundaryComplex 2 R).space = ∅ := by
    rw [hRbd, Geometry.SimplicialComplex.space, hK.boundaryComplex_faces_eq_empty K]
    simp
  have hRclosed : IsCombinatorialManifold 2 R := by
    intro v hv
    apply hR.isPLSphere_geometricLink_of_not_mem_boundary R hv
    intro hvB
    have h := (boundaryComplex 2 R).subset_space hvB (Finset.mem_singleton_self v)
    rw [hRemptyBd] at h
    exact h
  have hbottom : IsPLBall 2 (f '' (D.space ×ˢ {0})) :=
    hD.of_isPLHomeomorphOn (hf.isPLHomeomorphOn_slice hD.isPolyhedron (by norm_num))
  have hRbottom : R.space ⊆ f '' (D.space ×ˢ {0}) := by
    rw [hRsp]
    apply closure_minimal ?_ hbottom.isPolyhedron.isClosed
    intro x hx
    have hxfront : x ∈ frontier M.space := by
      rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim M hM]
      exact hx.1
    exact ((hf.frontier_subset_image_side_union_bottom D hD hdim) hxfront).resolve_left
      (fun hxside => hx.2 (hKsp.symm.subset hxside))
  have hRempty : R.space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hRclosed.not_subset_of_isPLBall R ⟨x, hx⟩ hbottom hRbottom
  apply Subset.antisymm (hf.image_side_subset_boundaryComplex D M hD hM)
  intro x hx
  by_contra hxnot
  have hxR : x ∈ R.space := hRsp.symm ▸ subset_closure ⟨hx, fun hxK => hxnot (hKsp.subset hxK)⟩
  rw [hRempty] at hxR
  exact hxR

open Classical in
theorem IsCylindricalDiagram.frontier_eq_image_side
    (D : Geometry.SimplicialComplex ℝ E) (M : Geometry.SimplicialComplex ℝ F)
    [Finite D.faces] [Finite M.faces] (hD : IsPLBall 2 D.space)
    (hM : IsCombinatorialManifoldWithBoundary 3 M)
    {f : E × ℝ → F} (hf : IsCylindricalDiagram f D.space M.space)
    (hdim : Module.finrank ℝ F = 3) :
    frontier M.space = f '' ((boundaryComplex 2 D).space ×ˢ Icc (0 : ℝ) 1) := by
  classical
  rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim M hM]
  exact (hf.image_side_eq_boundaryComplex D M hD hM hdim).symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CylindricalFrontier.lean ======
