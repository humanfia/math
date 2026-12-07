-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierAlignedCylinder.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierFaceAlignedFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterSolidBandFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterMatchedAnnularContacts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterFaceAlignedFilling.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBoundaryCrossings.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentCarrierBandFilling.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AlignedFillingCylinder
import Submission.DG.Topology.PiecewiseLinear.Section34FaceAlignedBandFilling
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularFillingInTubeModel
import Submission.DG.Topology.PiecewiseLinear.Section34FilledPiercingConfiguration
import Submission.DG.Topology.PiecewiseLinear.Section34OuterMatchedAnnularRegion
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularBandNeighborhood
import Submission.DG.Topology.PiecewiseLinear.Section34CrossingPreservation
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularCrossingGerms
import Submission.DG.Topology.PiecewiseLinear.Section34CurrentEmptyBands
import Submission.DG.Topology.PiecewiseLinear.Section34CarrierCancellationDescent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierAlignedCylinder.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

open Classical in
theorem IsPLHomeomorphInto.exists_aligned_cylinder_of_carrying_rims
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite B.faces] [Finite R.faces] (hB : IsPLBall 2 B.space)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {g : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsCylindricalDiagram g B.space R.space)
    (hends : ∀ z ∈ B.space, g (z, 0) = g (z, 1))
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hRP : R.space ⊆ P)
    {S : Set M} (hS : IsTopologicalSolidTorus S) (hRS : u '' R.space ⊆ S)
    (L : Fin 2 → Set M) (hL : ∀ k, IsPolyhedralSphere (n := 3) 1 (L k))
    (hLC : ∀ k, L k ⊆ u '' frontier R.space)
    (hdis : Pairwise fun k l => Disjoint (L k) (L l))
    (hcarry : ∀ k, CarriesFundamentalGroupOnto (L k) S) :
    ∃ (g' : E × ℝ → EuclideanSpace ℝ (Fin 3)) (a : Fin 2 → (boundaryComplex 2 B).space),
      IsCylindricalDiagram g' B.space R.space ∧
      (∀ z ∈ B.space, g' (z, 0) = g' (z, 1)) ∧ Function.Injective a ∧
      ∀ k, (u ∘ g') '' ({(a k : E)} ×ˢ Icc (0 : ℝ) 1) = L k := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  have hC := hg.isCombinatorialSolidTorus hB (by simp)
  obtain ⟨J, Q', f, p, hJ, hQ, hf, hp, hpinj, hLfamily⟩ :=
    hu.exists_boundary_product_coordinates_of_carrying_rims hC hRP hS hRS L (by norm_num)
      hL hLC hdis hcarry
  have hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {p 0})) S :=
    hLfamily 0 ▸ hcarry 0
  obtain ⟨g₀, q, hg₀, he₀, hq, -, -, hmark⟩ :=
    hu.exists_cylinder_with_marked_meridian B R hB hR hg hends hRP hJ hQ hf ⟨p 0, hp 0⟩
      hS hRS hgen
  have hlong (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ Q') :=
    hu.not_nullhomotopic_all_model_product_fibers hC hRP hJ hQ hf
      hS hRS (hp 0) hgen hz
  have hfrontR := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) R hR
  have hfB : IsPLHomeomorphOn f (J ×ˢ Q') (boundaryComplex 3 R).space := hfrontR ▸ hf
  obtain ⟨g', hg', hends', hq', hseam, -⟩ :=
    hg₀.exists_rotation_with_prescribed_meridian B hB he₀ (by norm_num) hq rfl
  have hmark' : ∀ z ∈ Q', ∃ x ∈ J,
      (g' '' ((boundaryComplex 2 B).space ×ˢ ({0} : Set ℝ))) ∩
        (f '' (J ×ˢ {z})) = {f (x, z)} := by
    intro z hz
    obtain ⟨x, hx, heq, -⟩ := hmark z hz
    exact ⟨x, hx, hseam.symm ▸ heq⟩
  obtain ⟨π, γ, hπ, hdis, hcover, hγ⟩ :=
    hg'.exists_full_proper_longitude_family B R hB hR (by simp) hends' hfB
      (fun z hz => (hlong z hz).1) (fun z hz => (hlong z hz).2.2) hmark'
  choose a₀ ha₀ hπa using fun k => hπ.bijOn.surjOn (hp k)
  let a : Fin 2 → (boundaryComplex 2 B).space := fun k => ⟨a₀ k, ha₀ k⟩
  have hainj : Function.Injective a := by
    intro k l hkl
    apply hpinj
    have heq := congrArg (fun z : (boundaryComplex 2 B).space => π (z : E)) hkl
    exact (hπa k).symm.trans (heq.trans (hπa l))
  have himage (k : Fin 2) : (u ∘ g' ∘ γ (a k)) '' Icc 0 1 =
      (u ∘ f) '' (J ×ˢ {p k}) := by
    have hγk := (hγ (a k)).1.image_eq
    change γ (a k) '' Icc 0 1 =
      (B.space ×ˢ Icc (0 : ℝ) 1) ∩ g' ⁻¹' (f '' (J ×ˢ {π (a₀ k)})) at hγk
    rw [hπa k] at hγk
    have hLC : f '' (J ×ˢ {p k}) ⊆ R.space := (hlong (p k) (hp k)).2.1
    have hgL : g' '' ((B.space ×ˢ Icc (0 : ℝ) 1) ∩
        g' ⁻¹' (f '' (J ×ˢ {p k}))) = f '' (J ×ˢ {p k}) := by
      rw [image_inter_preimage, hg'.image_eq, inter_eq_right.mpr hLC]
    simp only [image_comp, hγk, hgL]
  have hxy : a 0 ≠ a 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hainj h)
  obtain ⟨Φ, hΦ, hfix, hmap⟩ :=
    exists_prism_straightening_of_full_arc_family B hB hdis hcover
      (fun x => ⟨(hγ x).1.image_eq.symm ▸ (hγ x).1, (hγ x).2⟩) hxy
  obtain ⟨hg'', hends'', -⟩ := hg'.precomp_fixed_caps_with_ends hends' hΦ hfix
  refine ⟨g' ∘ Φ, a, hg'', hends'', hainj, fun k => ?_⟩
  have heq : (u ∘ (g' ∘ Φ)) '' ({(a k : E)} ×ˢ Icc (0 : ℝ) 1) =
      (u ∘ g' ∘ γ (a k)) '' Icc 0 1 := by
    rw [singleton_prod, image_image]
    apply image_congr
    intro t ht
    apply congrArg (u ∘ g')
    fin_cases k
    · exact (hmap t ht).1
    · exact (hmap t ht).2
  exact heq.trans ((himage k).trans (hLfamily k).symm)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierAlignedCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierFaceAlignedFilling.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem Section34SolidBandFilling.toFaceAlignedBandFilling_of_carrying_rims
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Cc Cp As Bs S T D F J₀ J₁ : Set M}
    (hfill : Section34SolidBandFilling Cc Cp As Bs T D F)
    (hS : IsTopologicalSolidTorus S) (hTS : T ⊆ S)
    (hJ₀ : IsPolyhedralSphere (n := 3) 1 J₀)
    (hJ₁ : IsPolyhedralSphere (n := 3) 1 J₁)
    (hdis : Disjoint J₀ J₁)
    (hcarry₀ : CarriesFundamentalGroupOnto J₀ S)
    (hcarry₁ : CarriesFundamentalGroupOnto J₁ S)
    (hF : IsAnnulusOn F J₀ J₁) (hD : IsClosed D) (hDF : D ∩ F = J₀ ∪ J₁) :
    Section34FaceAlignedBandFilling Cc Cp As Bs T D F J₀ J₁ := by
  classical
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  obtain ⟨P, u, R, g, hP, hu, hCc, hRfin, hR, hRP, hsolid, hg, hends,
    -, hfront, hT, hfirst, hsecond, hcontact, hposition⟩ := hfill
  let _ : Finite R.faces := hRfin.to_subtype
  obtain ⟨B, hBfin, hBspace⟩ := isPLBall_unit_square.isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ isPLBall_unit_square
  have hgB : IsCylindricalDiagram g B.space R.space := hBspace.symm ▸ hg
  have hendsB : ∀ x ∈ B.space, g (x, 0) = g (x, 1) := hBspace.symm ▸ hends
  let L : Fin 2 → Set M := ![J₀, J₁]
  have hL (k : Fin 2) : IsPolyhedralSphere (n := 3) 1 (L k) := by
    fin_cases k
    · exact hJ₀
    · exact hJ₁
  have hLC (k : Fin 2) : L k ⊆ u '' frontier R.space := by
    rw [hfront]
    fin_cases k
    · exact hF.first_subset.trans subset_union_right
    · exact hF.second_subset.trans subset_union_right
  have hpair : Pairwise fun k l => Disjoint (L k) (L l) := by
    intro k l hkl
    fin_cases k <;> fin_cases l
    · exact (hkl rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hkl rfl).elim
  have hcarry (k : Fin 2) : CarriesFundamentalGroupOnto (L k) S := by
    fin_cases k
    · exact hcarry₀
    · exact hcarry₁
  obtain ⟨g', a, hg', hends', hinj, hfiber⟩ :=
    hu.exists_aligned_cylinder_of_carrying_rims B R hB hR hgB hendsB hRP hS
      (hT.trans hTS) L hL hLC hpair hcarry
  have hBd : (boundaryComplex 2 B).space =
      frontier (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [← frontier_space_eq_boundaryComplex_space_of_finrank (by simp [Module.finrank_prod])
      B hB.isCombinatorialManifoldWithBoundary, hBspace]
  have hgfront := hg'.frontier_eq_image_side B R hB hR (by simp)
  rw [hBd] at hgfront
  rw [hBspace] at hg' hends'
  have halign : Section34AlignedBandFilling Cc Cp As Bs T D F J₀ J₁ := by
    refine ⟨P, u, R, g', fun k => (a k : ℝ × ℝ), hP, hu, hCc, hRfin, hR, hRP,
      hsolid, hg', hends', hgfront, hfront, hT, hfirst, hsecond, hcontact, hposition,
      fun k => hBd ▸ (a k).2, ?_, hfiber 0, hfiber 1⟩
    exact fun k l hkl => hinj (Subtype.ext hkl)
  exact halign.toFaceAlignedBandFilling hF hD hDF

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CarrierFaceAlignedFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterSolidBandFilling.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_outer_solid_band_filling_of_region
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {X As Bs : Set M₂} {D F P₀ : Set (EuclideanSpace ℝ (Fin 3))}
    {v w u₀ : EuclideanSpace ℝ (Fin 3) → M₂}
    (hv : IsPLHomeomorphInto 3 v D) (hw : IsPLHomeomorphInto 3 w F)
    {φ ψ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D)
    (hψ : IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) F)
    (hDF : v '' D ∩ w '' F = (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}))
    (hends : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) =
      (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}))
    (hcarry : CarriesFundamentalGroupOnto
      ((v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0})) (Sp e))
    (hu₀ : IsPLHomeomorphInto 3 u₀ P₀)
    (R₀ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R₀.faces]
    (hR₀ : IsCombinatorialManifoldWithBoundary 3 R₀) (hR₀P : R₀.space ⊆ P₀)
    (hfront₀ : u₀ '' frontier R₀.space = v '' D ∪ w '' F)
    (hR₀S : u₀ '' R₀.space ⊆ interior (Sp e))
    (hfirst₀ : As ∩ u₀ '' R₀.space = w '' F)
    (hsecond₀ : Bs ∩ u₀ '' R₀.space = v '' D)
    (hside₀ : u₀ '' R₀.space ⊆ X ∨ u₀ '' R₀.space ∩ X = w '' F) :
    Section34SolidBandFilling (G (ends e).1 '' Cc (ends e).1) X As Bs
      (interior (Sp e)) (v '' D) (w '' F) := by
  obtain ⟨P, u, S, f, hP, hu, hcell, hSfin, hSP, hSimage, hS, hf, hendsS⟩ :=
    exists_section34_outer_tube_cylindrical_model hprep hpack e
  let _ : Finite S.faces := hSfin.to_subtype
  have huS : IsPLHomeomorphInto 3 u S.space :=
    (hu.isPLOn.mono_of_isPolyhedron (isPolyhedron_space S) hSP).isPLHomeomorphInto_model
      (isPolyhedron_space S).isCompact (hu.injOn.mono hSP)
  have huR₀ : IsPLHomeomorphInto 3 u₀ R₀.space :=
    (hu₀.isPLOn.mono_of_isPolyhedron (isPolyhedron_space R₀) hR₀P).isPLHomeomorphInto_model
      (isPolyhedron_space R₀).isCompact (hu₀.injOn.mono hR₀P)
  obtain ⟨R, hRfin, hR, hRS, hRimage, hfrontimage⟩ :=
    huS.exists_recharted_manifold_interior S R₀ huR₀ hR₀ (hSimage.symm ▸ hR₀S)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRP : R.space ⊆ P := hRS.trans (interior_subset.trans hSP)
  have hfront := hfrontimage.trans hfront₀
  have hclosed : IsClosed R.space := (isPolyhedron_space R).isClosed
  have htor := hu.isPLTorus_of_image_eq_annulus_pair hv hw hφ hψ
    (hclosed.frontier_subset.trans hRP) hfront hDF hends
  have hφfull : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = v '' D := by
    rw [image_comp, hφ.image_eq]
  have hann := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (hv.continuousOn.comp hφ.isPiecewiseAffineOn.continuousOn hφ.bijOn.mapsTo)
    (hv.injOn.comp hφ.bijOn.injOn hφ.bijOn.mapsTo)
  rw [hφfull] at hann
  have hJF := hann.first_subset.trans (subset_union_left.trans hfront.symm.subset)
  have hFS : u '' frontier R.space ⊆ Sp e :=
    (image_mono hclosed.frontier_subset).trans ((hRimage ▸ hR₀S).trans interior_subset)
  have hgen := hcarry.mono_of_isPathConnected hann.ends_nonempty.1 hJF hFS
    (htor.isPathConnected.image' (hu.continuousOn.mono (hclosed.frontier_subset.trans hRP)))
  rw [← hSimage] at hgen
  have hgenmodel := huS.carriesFundamentalGroupOnto_of_image_of_subset (isPolyhedron_space S).isCompact
    (hclosed.frontier_subset.trans (hRS.trans interior_subset)) hgen
  obtain ⟨B, hBfin, hBspace⟩ := (isPLBall_stdSimplex 2).isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ isPLBall_stdSimplex 2
  have hfB : IsCylindricalDiagram f B.space S.space := hBspace.symm ▸ hf
  have hendsB : ∀ x ∈ B.space, f (x, 0) = f (x, 1) := hBspace.symm ▸ hendsS
  obtain ⟨-, g, hg, hgend, hgfront⟩ :=
    hfB.exists_cylindrical_model_of_interior_torus_carrier B S R hB hS hendsB hR hRS htor
      hgenmodel isPLBall_unit_square (by simp [Module.finrank_prod])
  have hRT : u '' R.space ⊆ interior (Sp e) := hRimage ▸ hR₀S
  have hfirst : As ∩ u '' R.space = w '' F := hRimage ▸ hfirst₀
  have hcontact : u '' R.space ∩ frontier (interior (Sp e)) =
      w '' F ∩ frontier (interior (Sp e)) := by
    have hdis := disjoint_interior_frontier (s := interior (Sp e))
    rw [interior_interior] at hdis
    rw [Disjoint.inter_eq (hdis.mono_left hRT),
      Disjoint.inter_eq (hdis.mono_left ((hfirst.symm.subset.trans inter_subset_right).trans hRT))]
  exact ⟨P, u, R, g, hP, hu, hcell, hRfin, hR, hRP,
    hg.isCombinatorialSolidTorus isPLBall_unit_square (by simp), hg, hgend, hgfront,
    hfront, hRT, hfirst, hRimage ▸ hsecond₀, hcontact, hRimage ▸ hside₀⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterSolidBandFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterMatchedAnnularContacts.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}



theorem exists_section34_outer_region_of_empty_annular_bands
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {X As A A₀ A₁ Y Bs B B₀ B₁ J L : Set M₂} (hX : IsPLCellOn 3 X As)
    (hA : IsAnnulusOn A A₀ A₁) (hAAs : A ⊆ As) (hAS : A ⊆ interior (Sp e))
    (hY : IsPLCellOn 3 Y Bs) (hB : IsAnnulusOn B B₀ B₁)
    (hBBs : B ⊆ Bs) (hBS : B ⊆ interior (Sp e))
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hL : IsPolyhedralSphere (n := 3) 1 L)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hJendB : Disjoint J (B₀ ∪ B₁)) (hLendB : Disjoint L (B₀ ∪ B₁))
    (hJcarry : CarriesFundamentalGroupOnto J (Sp e))
    (hLcarry : CarriesFundamentalGroupOnto L (Sp e))
    {D F : Set (EuclideanSpace ℝ (Fin 3))}
    {v w : EuclideanSpace ℝ (Fin 3) → M₂}
    (hv : IsPLHomeomorphInto 3 v D) (hw : IsPLHomeomorphInto 3 w F)
    {φ ψ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D)
    (hψ : IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) F)
    (hDB : v '' D ⊆ B) (hFA : w '' F ⊆ A)
    (hφ₀ : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hφ₁ : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    (hψ₀ : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hψ₁ : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    (hempty : Disjoint ((v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) As)
    (hFempty : Disjoint ((w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) Bs) :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u : EuclideanSpace ℝ (Fin 3) → M₂)
      (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      IsPLBall 3 P ∧ IsPLHomeomorphInto 3 u P ∧ u '' P = G (ends e).1 '' Cc (ends e).1 ∧
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 R ∧
      u '' frontier R.space = v '' D ∪ w '' F ∧ closure (interior R.space) = R.space ∧
      IsConnected (interior R.space) ∧ IsConnected R.spaceᶜ ∧ R.space ⊆ P ∧
      u '' R.space ⊆ interior (Sp e) ∧ IsCompact (u '' R.space) ∧
      closure (interior (u '' R.space)) = u '' R.space ∧
      IsConnected (interior (u '' R.space)) ∧
      frontier (u '' R.space) = v '' D ∪ w '' F ∧ As ∩ u '' R.space = w '' F ∧
      Bs ∩ u '' R.space = v '' D ∧
      (u '' R.space ⊆ X ∨ u '' R.space ∩ X = w '' F) := by
  obtain ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRS,
    hcompact, hreg', hint', htarget, hfirst, hside⟩ :=
    exists_section34_outer_region_of_empty_second_band hprep hpack e hX hA hAAs hAS
      hJ hL hJL hJend hLend hJcarry hLcarry hv hw hφ hψ (hDB.trans hBS) hFA
      hφ₀ hφ₁ hψ₀ hψ₁ hempty
  have hφfull : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = v '' D := by
    rw [image_comp, hφ.image_eq]
  have hψfull : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = w '' F := by
    rw [image_comp, hψ.image_eq]
  have hannD := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (hv.continuousOn.comp hφ.isPiecewiseAffineOn.continuousOn hφ.bijOn.mapsTo)
    (hv.injOn.comp hφ.bijOn.injOn hφ.bijOn.mapsTo)
  rw [hφfull, hφ₀, hφ₁] at hannD
  have hopen := image_lateral_open_eq_sdiff_ends
    (hw.injOn.comp hψ.bijOn.injOn hψ.bijOn.mapsTo)
  rw [hψfull, hψ₀, hψ₁] at hopen
  have hDC : v '' D ⊆ u '' R.space :=
    subset_union_left.trans (htarget ▸ hcompact.isClosed.frontier_subset)
  have hfrontBs : frontier (u '' R.space) ∩ Bs ⊆ v '' D := by
    rw [htarget]
    rintro x ⟨hxD | hxF, hxBs⟩
    · exact hxD
    · have hxends : x ∈ J ∪ L := by
        by_contra hn
        exact disjoint_left.mp hFempty (hopen.symm ▸ And.intro hxF hn) hxBs
      exact union_subset hannD.first_subset hannD.second_subset hxends
  have hsecond := hY.inter_eq_annulus_of_carrier_ends hB hBBs hJ hL hJL hJendB hLendB
    (section34_tubes_are_topological_solid_tori hprep hpack e).1
    (hBS.trans interior_subset) hJcarry hLcarry hannD hDB hDC hfrontBs
    (hRS.trans interior_subset)
  exact ⟨P, u, R, hP, hu, hCc, hRfin, hR, hfront, hreg, hint, hext, hRP, hRS,
    hcompact, hreg', hint', htarget, hfirst, hsecond, hside⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterMatchedAnnularContacts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterFaceAlignedFilling.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}



theorem exists_section34_outer_face_aligned_filling_of_empty_bands
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {X As A A₀ A₁ Y Bs B B₀ B₁ J L : Set M₂} (hX : IsPLCellOn 3 X As)
    (hA : IsAnnulusOn A A₀ A₁) (hAAs : A ⊆ As) (hAS : A ⊆ interior (Sp e))
    (hY : IsPLCellOn 3 Y Bs) (hB : IsAnnulusOn B B₀ B₁)
    (hBBs : B ⊆ Bs) (hBS : B ⊆ interior (Sp e))
    (hJ : IsPolyhedralSphere (n := 3) 1 J) (hL : IsPolyhedralSphere (n := 3) 1 L)
    (hJL : Disjoint J L) (hJend : Disjoint J (A₀ ∪ A₁))
    (hLend : Disjoint L (A₀ ∪ A₁))
    (hJendB : Disjoint J (B₀ ∪ B₁)) (hLendB : Disjoint L (B₀ ∪ B₁))
    (hJcarry : CarriesFundamentalGroupOnto J (Sp e))
    (hLcarry : CarriesFundamentalGroupOnto L (Sp e))
    {D F : Set (EuclideanSpace ℝ (Fin 3))}
    {v w : EuclideanSpace ℝ (Fin 3) → M₂}
    (hv : IsPLHomeomorphInto 3 v D) (hw : IsPLHomeomorphInto 3 w F)
    {φ ψ : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) D)
    (hψ : IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) F)
    (hDB : v '' D ⊆ B) (hFA : w '' F ⊆ A)
    (hφ₀ : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hφ₁ : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    (hψ₀ : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {0}) = J)
    (hψ₁ : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {1}) = L)
    (hempty : Disjoint ((v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) As)
    (hFempty : Disjoint ((w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ Ioo (0 : ℝ) 1)) Bs) :
    Section34FaceAlignedBandFilling (G (ends e).1 '' Cc (ends e).1) X As Bs
      (interior (Sp e)) (v '' D) (w '' F) J L := by
  have hφfull : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = v '' D := by
    rw [image_comp, hφ.image_eq]
  have hψfull : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) = w '' F := by
    rw [image_comp, hψ.image_eq]
  have hφmap := hφ.bijOn.mapsTo
  have hψmap := hψ.bijOn.mapsTo
  have hannD := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (hv.continuousOn.comp hφ.isPiecewiseAffineOn.continuousOn hφmap)
    (hv.injOn.comp hφ.bijOn.injOn hφmap)
  have hannF := isAnnulusOn_stdSimplex_lateral.image_of_continuousOn_injOn
    (hw.continuousOn.comp hψ.isPiecewiseAffineOn.continuousOn hψmap)
    (hw.injOn.comp hψ.bijOn.injOn hψmap)
  rw [hφfull, hφ₀, hφ₁] at hannD
  rw [hψfull, hψ₀, hψ₁] at hannF
  have hopen := image_lateral_open_eq_sdiff_ends (hv.injOn.comp hφ.bijOn.injOn hφmap)
  rw [hφfull, hφ₀, hφ₁] at hopen
  have hJF : J ∪ L ⊆ w '' F := union_subset hannF.first_subset hannF.second_subset
  have hJD : J ∪ L ⊆ v '' D := union_subset hannD.first_subset hannD.second_subset
  have htrace : v '' D ∩ As = J ∪ L := by
    apply Subset.antisymm
    · intro x hx
      by_contra hn
      exact disjoint_left.mp hempty (hopen.symm ▸ And.intro hx.1 hn) hx.2
    · exact fun x hx => ⟨hJD hx, hAAs (hFA (hJF hx))⟩
  have hDF : v '' D ∩ w '' F = J ∪ L :=
    Subset.antisymm (fun x hx => htrace.subset ⟨hx.1, hAAs (hFA hx.2)⟩)
      (fun x hx => ⟨hJD hx, hJF hx⟩)
  have hφends : (v ∘ φ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) = J ∪ L := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl,
      prod_union, image_union, hφ₀, hφ₁]
  have hψends : (w ∘ ψ) '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ), 1}) = J ∪ L := by
    rw [show ({(0 : ℝ), 1} : Set ℝ) = {0} ∪ {1} from rfl,
      prod_union, image_union, hψ₀, hψ₁]
  obtain ⟨P₀, u₀, R₀, -, hu₀, -, hR₀fin, hR₀, hfront₀, -, -, -, hR₀P, hR₀S,
    -, -, -, -, hfirst₀, hsecond₀, hside₀⟩ :=
    exists_section34_outer_region_of_empty_annular_bands hprep hpack e hX hA hAAs hAS
      hY hB hBBs hBS hJ hL hJL hJend hLend hJendB hLendB hJcarry hLcarry
      hv hw hφ hψ hDB hFA hφ₀ hφ₁ hψ₀ hψ₁ hempty hFempty
  let _ : Finite R₀.faces := hR₀fin.to_subtype
  have hsolid := exists_section34_outer_solid_band_filling_of_region hprep hpack e hv hw
    hφ hψ (hDF.trans hφends.symm) (hφends.trans hψends.symm) (hφ₀.symm ▸ hJcarry)
    hu₀ R₀ hR₀ hR₀P hfront₀ hR₀S hfirst₀ hsecond₀ hside₀
  exact hsolid.toFaceAlignedBandFilling_of_carrying_rims
    (section34_tubes_are_topological_solid_tori hprep hpack e).1 interior_subset
    hJ hL hJL hJcarry hLcarry hannF hannD.isCompact.isClosed hDF

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34OuterFaceAlignedFilling.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBoundaryCrossings.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem chart_images_eventually_iff_of_relative_neighborhood
    {M E : Type*} [TopologicalSpace M] [TopologicalSpace E]
    (c : OpenPartialHomeomorph M E) {x : M} (hxc : x ∈ c.source)
    {A S : Set M} (hAS : A ⊆ S) (hA : A ∈ 𝓝[S] x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c '' (A ∩ c.source) ↔ z ∈ c '' (S ∩ c.source) := by
  obtain ⟨V, hV, hVA⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hA
  obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.mp hV
  filter_upwards [(c.isOpen_image_source_inter hO).mem_nhds
    ⟨x, ⟨hxc, hxO⟩, rfl⟩] with z hz
  obtain ⟨y, ⟨hyc, hyO⟩, rfl⟩ := hz
  have hmem (T : Set M) : c y ∈ c '' (T ∩ c.source) ↔ y ∈ T := by
    constructor
    · rintro ⟨w, ⟨hw, hwc⟩, hwy⟩
      exact c.injOn hwc hyc hwy ▸ hw
    · exact fun hy => ⟨y, ⟨hy, hyc⟩, rfl⟩
  rw [hmem, hmem]
  exact ⟨fun hy => hAS hy, fun hy => hVA ⟨hOV hyO, hy⟩⟩

theorem HasPLCrossingAt.of_relative_neighborhoods
    {M : Type*} [TopologicalSpace M]
    {c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {x : M}
    {A B S T : Set M}
    (hcross : HasPLCrossingAt (c '' (A ∩ c.source)) (c '' (B ∩ c.source)) (c x))
    (hxc : x ∈ c.source) (hAS : A ⊆ S) (hBT : B ⊆ T)
    (hA : A ∈ 𝓝[S] x) (hB : B ∈ 𝓝[T] x) :
    HasPLCrossingAt (c '' (S ∩ c.source)) (c '' (T ∩ c.source)) (c x) :=
  hcross.congr (chart_images_eventually_iff_of_relative_neighborhood c hxc hAS hA)
    (chart_images_eventually_iff_of_relative_neighborhood c hxc hBT hB)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}


theorem section34_current_boundary_chart_crossing
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (Ψ : M₂ ≃ₜ M₂) {x : M₂}
    (hx : x ∈ G (ends e).1 '' CpBd (ends e).1 ∩ G (ends e).2 '' CpBd (ends e).2)
    (hfix : Ψ =ᶠ[𝓝 x] id) :
    ∃ c ∈ (plGroupoid 3).maximalAtlas M₂, x ∈ c.source ∧
      HasPLCrossingAt (c '' (Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ c.source))
        (c '' (G (ends e).1 '' CpBd (ends e).1 ∩ c.source)) (c x) := by
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, -, -, -, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, -, -, -, hmeet, -, hBdis, -, hGp, -, -, -, -, -, -, -, -, hcross, -⟩ :=
    id hpack
  have hm := hmeet e hx
  have hxtrace : x ∈ G (ends e).1 '' Aa e ∩ G (ends e).2 '' Bb e :=
    ⟨image_mono sdiff_subset hm.1.1, image_mono sdiff_subset hm.1.2⟩
  obtain ⟨c, hc, hxc, hcross⟩ := hcross e x hxtrace
  have hAeq := section34_first_annulus_eq_boundary_inter_tube hprep hpack e
  have hAn : G (ends e).1 '' Aa e ∈ 𝓝[G (ends e).1 '' CpBd (ends e).1] x := by
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨interior (Tp e), isOpen_interior.mem_nhds hm.2, ?_⟩
    intro y hy
    rw [hAeq]
    exact ⟨hy.2, interior_subset hy.1⟩
  have hAsub : G (ends e).1 '' Aa e ⊆ G (ends e).1 '' CpBd (ends e).1 := by
    rw [hAeq]
    exact inter_subset_left
  have hcellB := (hCp (ends e).2).image (hGp (ends e).2)
  have hBn := hcellB.annulus_mem_nhdsWithin_of_not_mem_ends
    (section34_piercing_annuli hprep hpack e).2 (image_mono (hBb e).1) hxtrace.2
      (by
        intro hxends
        rw [← image_union] at hxends
        exact disjoint_left.mp (hBdis e).2 hxends (interior_subset hm.2))
  have hwhole := hcross.of_relative_neighborhoods hxc hAsub (image_mono (hBb e).1) hAn hBn
  obtain ⟨O, hOsub, hO, hxO⟩ := mem_nhds_iff.mp hfix
  have hOeq : EqOn Ψ id O := fun _ hy => hOsub hy
  exact ⟨c, hc, hxc, (hwhole.image_right_of_fixed_neighborhood Ψ hO hOeq hxO hxc).symm⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentBoundaryCrossings.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentCarrierBandFilling.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂] {U : Set M₁} {h : M₁ → M₂}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src : Section34CutLabelOf 𝒦 𝒦' → Set M₁}
  {Q : Section34VertexIndex 𝒦 𝒦' → Set M₂}
  {Cp CpBd Cc CcBd Kcore : Section34VertexIndex 𝒦 𝒦' → Set M₁}
  {ε : Section34VertexIndex 𝒦 𝒦' → ℝ}
  {ends : Section34EdgeIndex 𝒦 𝒦' →
    Section34VertexIndex 𝒦 𝒦' × Section34VertexIndex 𝒦 𝒦'}
  {Sn Tn Aa Ab₀ Ab₁ Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ : Section34EdgeIndex 𝒦 𝒦' → Set M₁}
  {Sp Tp : Section34EdgeIndex 𝒦 𝒦' → Set M₂} {cnt : Section34EdgeIndex 𝒦 𝒦' → ℕ}
  {Pg : Section34EdgeIndex 𝒦 𝒦' → ℕ → Set M₂}
  {G : Section34VertexIndex 𝒦 𝒦' → M₁ → M₂}

theorem exists_section34_current_carrier_band_filling
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') (I : Set (Fin (cnt e)))
    (hlt : 1 < Nat.card I) (Ψ : M₂ ≃ₜ M₂) {K : Set M₂}
    (hK : IsCompact K) (hKS : K ⊆ interior (Sp e)) (hfix : EqOn Ψ id Kᶜ)
    (hΨ : IsPLOn 3 3 Ψ (interior (G (ends e).1 '' Cc (ends e).1)))
    (hrim : Disjoint K (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)))
    (hkeep : ∀ i : I, Disjoint K (Pg e i.1.val))
    (hcarry : ∀ i : I, CarriesFundamentalGroupOnto (Pg e i.1.val) (Sp e))
    (htrace : G (ends e).1 '' CpBd (ends e).1 ∩ Ψ '' (G (ends e).2 '' CpBd (ends e).2) =
      ⋃ i : I, Pg e i.1.val) :
    ∃ i j : I, i ≠ j ∧ ∃ D F : Set M₂,
      F ⊆ G (ends e).1 '' Aa e ∧ D ⊆ Ψ '' (G (ends e).2 '' Bb e) ∧
      Section34FaceAlignedBandFilling
        (G (ends e).1 '' Cc (ends e).1) (G (ends e).1 '' Cp (ends e).1)
        (G (ends e).1 '' CpBd (ends e).1) (Ψ '' (G (ends e).2 '' CpBd (ends e).2))
        (interior (Sp e)) D F (Pg e i.1.val) (Pg e j.1.val) := by
  classical
  obtain ⟨-, -, -, -, hCp, -, -, -, -, -, -, -, hSnCc, -, hAa, hBb, -⟩ := id hprep
  obtain ⟨-, -, -, htube, -, -, -, -, hBaS, -, hGp, -, -, -, -, -, -, hPg, hdis, -⟩ :=
    id hpack
  have hcellA := (hCp (ends e).1).image (hGp (ends e).1)
  have hcellB := (hCp (ends e).2).image (hGp (ends e).2)
  have hAB : Aa e ⊆ CpBd (ends e).1 := (hAa e).1 ▸ inter_subset_left
  have hBB := (hBb e).1
  have hAaB := image_mono (f := G (ends e).1) hAB
  have hBaB := image_mono (f := G (ends e).2) hBB
  have hSpCc : Sp e ⊆ G (ends e).1 '' Cc (ends e).1 := by
    rw [(htube e).1]
    exact image_mono (hSnCc e _ (Or.inl rfl))
  have hKP := hKS.trans (interior_mono hSpCc)
  have hcellB' := hcellB.image_of_supported_isPLOn Ψ hΨ isOpen_interior
    hK.isClosed hKP hfix
  have hAT : G (ends e).1 '' Aa e ⊆ interior (Sp e) := by
    apply Subset.trans _ (section34_inner_tube_subset_interior_outer hprep hpack e)
    rw [(htube e).2]
    exact image_mono ((hAa e).1 ▸ inter_subset_right)
  have himageS : Ψ '' interior (Sp e) = interior (Sp e) :=
    image_eq_of_homeomorph_eqOn_compl_of_subset Ψ hfix hKS
  have hBT : Ψ '' (G (ends e).2 '' Bb e) ⊆ interior (Sp e) :=
    himageS ▸ image_mono (hBaS e).1
  obtain ⟨hannA, hannB⟩ := section34_piercing_annuli hprep hpack e
  have hfixB : EqOn Ψ id (G (ends e).2 '' (Bb₀ e ∪ Bb₁ e)) :=
    fun _ hx => hfix (disjoint_right.mp hrim hx)
  have hB₀ : Ψ '' (G (ends e).2 '' Bb₀ e) = G (ends e).2 '' Bb₀ e :=
    (image_congr (hfixB.mono (image_mono subset_union_left))).trans (image_id' _)
  have hB₁ : Ψ '' (G (ends e).2 '' Bb₁ e) = G (ends e).2 '' Bb₁ e :=
    (image_congr (hfixB.mono (image_mono subset_union_right))).trans (image_id' _)
  have hannB' := hannB.image_of_continuousOn_injOn Ψ.continuous.continuousOn Ψ.injective.injOn
  rw [hB₀, hB₁] at hannB'
  have hJA (j : Fin (cnt e)) : Pg e j.val ⊆ G (ends e).1 '' Aa e :=
    fun _ hx => image_mono sdiff_subset ((hPg e j.val j.isLt).2 hx).1
  have hJB (j : Fin (cnt e)) : Pg e j.val ⊆ G (ends e).2 '' Bb e :=
    fun _ hx => image_mono sdiff_subset ((hPg e j.val j.isLt).2 hx).2
  have hArim (j : Fin (cnt e)) : Disjoint (Pg e j.val)
      (G (ends e).1 '' Ab₀ e ∪ G (ends e).1 '' Ab₁ e) := by
    rw [← image_union]
    have hsub : Pg e j.val ⊆
        G (ends e).1 '' Aa e \ G (ends e).1 '' (Ab₀ e ∪ Ab₁ e) := by
      rw [← ((hGp _).injOn.mono (hAB.trans (hCp _).boundary_subset)).image_sdiff_subset
        (union_subset (hAa e).2.first_subset (hAa e).2.second_subset)]
      exact fun _ hx => ((hPg e j.val j.isLt).2 hx).1
    exact disjoint_left.mpr fun _ hx hy => (hsub hx).2 hy
  have hBrim (j : Fin (cnt e)) : Disjoint (Pg e j.val)
      (G (ends e).2 '' Bb₀ e ∪ G (ends e).2 '' Bb₁ e) := by
    rw [← image_union]
    have hsub : Pg e j.val ⊆
        G (ends e).2 '' Bb e \ G (ends e).2 '' (Bb₀ e ∪ Bb₁ e) := by
      rw [← ((hGp _).injOn.mono (hBB.trans (hCp _).boundary_subset)).image_sdiff_subset
        (union_subset (hBb e).2.first_subset (hBb e).2.second_subset)]
      exact fun _ hx => ((hPg e j.val j.isLt).2 hx).2
    exact disjoint_left.mpr fun _ hx hy => (hsub hx).2 hy
  have hpair : Pairwise fun j l : Fin (cnt e) => Disjoint (Pg e j.val) (Pg e l.val) :=
    fun j l hjl => hdis e j.val j.isLt l.val l.isLt (fun heq => hjl (Fin.ext heq))
  have hJB' (i : I) : Pg e i.1.val ⊆ Ψ '' (G (ends e).2 '' Bb e) :=
    fun x hx => ⟨x, hJB i.1 hx, hfix (disjoint_right.mp (hkeep i) hx)⟩
  have hcross : ∀ x ∈ G (ends e).1 '' CpBd (ends e).1 ∩
      Ψ '' (G (ends e).2 '' CpBd (ends e).2),
      ∃ c : OpenPartialHomeomorph M₂ (EuclideanSpace ℝ (Fin 3)), x ∈ c.source ∧
        HasPLCrossingAt
          (c '' (Ψ '' (G (ends e).2 '' CpBd (ends e).2) ∩ c.source))
          (c '' (G (ends e).1 '' CpBd (ends e).1 ∩ c.source)) (c x) := by
    intro x hx
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (htrace.subset hx)
    have hnear : Ψ =ᶠ[𝓝 x] id := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
        (disjoint_right.mp (hkeep i) hxi)] with y hy
      exact hfix hy
    obtain ⟨c, -, hxc, hc⟩ := section34_current_boundary_chart_crossing hprep hpack e Ψ
      ⟨hAaB (hJA i.1 hxi), hBaB (hJB i.1 hxi)⟩ hnear
    exact ⟨c, hxc, hc⟩
  let r : I ≃ Fin (Nat.card I) := Nat.equivFinOfCardPos (by omega)
  let Γ : Fin (Nat.card I) → Set M₂ := fun k => Pg e (r.symm k).1.val
  have hΓtrace : G (ends e).1 '' CpBd (ends e).1 ∩
      Ψ '' (G (ends e).2 '' CpBd (ends e).2) = ⋃ k, Γ k :=
    htrace.trans (r.symm.surjective.iUnion_comp (fun i : I => Pg e i.1.val)).symm
  obtain ⟨i, j, hij, P, Q', u, v, f, g, -, hu, -, hf, hfP, hFA, hf₀, hf₁, hFempty,
      -, hv, -, hg, hgQ, hDB, hg₀, hg₁, hDempty⟩ :=
    exists_section34_current_simultaneous_empty_bands hprep hpack e hcellA hcellB'
      hannA hannB' hAaB (image_mono hBaB) hAT hBT hlt Γ
      (fun k => (hPg e (r.symm k).1.val (r.symm k).1.isLt).1)
      (fun k => hJA (r.symm k).1) (fun k => hJB' (r.symm k))
      (fun k => hArim (r.symm k).1) (fun k => hBrim (r.symm k).1)
      (fun k l hkl => hpair (fun heq => hkl (r.symm.injective (Subtype.ext heq))))
      (fun k => hcarry (r.symm k)) hΓtrace hcross
  have hfp := hf.isPiecewiseAffineOn.isPolyhedron_image
    (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron)
  have hgp := hg.isPiecewiseAffineOn.isPolyhedron_image
    (isPolyhedron_stdSimplexBoundary_two.prod isHPolytope_Icc.isPolyhedron)
  have huf := (hu.isPLOn.mono_of_isPolyhedron hfp hfP).isPLHomeomorphInto_model
    hfp.isCompact (hu.injOn.mono hfP)
  have hvg := (hv.isPLOn.mono_of_isPolyhedron hgp hgQ).isPLHomeomorphInto_model
    hgp.isCompact (hv.injOn.mono hgQ)
  have hFA' : u '' (f '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ⊆
      G (ends e).1 '' Aa e := by rwa [← image_comp]
  have hDB' : v '' (g '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)) ⊆
      Ψ '' (G (ends e).2 '' Bb e) := by rwa [← image_comp]
  have hfill := exists_section34_outer_face_aligned_filling_of_empty_bands hprep hpack e
    hcellA hannA hAaB hAT hcellB' hannB' (image_mono hBaB) hBT
    ((hPg e (r.symm i).1.val (r.symm i).1.isLt).1)
    ((hPg e (r.symm j).1.val (r.symm j).1.isLt).1)
    (hpair (fun heq => hij (r.symm.injective (Subtype.ext heq))))
    (hArim (r.symm i).1) (hArim (r.symm j).1)
    (hBrim (r.symm i).1) (hBrim (r.symm j).1)
    (hcarry (r.symm i)) (hcarry (r.symm j)) hvg huf hg hf hDB' hFA'
    hg₀ hg₁ hf₀ hf₁ hDempty hFempty
  exact ⟨r.symm i, r.symm j, fun heq => hij (r.symm.injective heq), _, _, hFA', hDB', hfill⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CurrentCarrierBandFilling.lean ======
