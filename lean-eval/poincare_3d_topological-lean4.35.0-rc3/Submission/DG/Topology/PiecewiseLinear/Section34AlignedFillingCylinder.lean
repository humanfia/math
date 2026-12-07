-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalReparametrization.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34LongitudeClass.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34ProductFiberCarriers.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedFillingFoliation.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34AlignedFillingCylinder.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.Section34MarkedMeridianDisk
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularFillingInTubeModel
import Submission.DG.Topology.FundamentalGroup.Nullhomotopy
import Submission.DG.Topology.PiecewiseLinear.Section34PiercingEssentialGenerator
import Submission.DG.Topology.PiecewiseLinear.SurfaceSplitLocalTrace
import Submission.DG.Topology.PiecewiseLinear.Section34LongitudeFoliation
import Submission.DG.Topology.PiecewiseLinear.Section34FullLongitudeStraightening

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalReparametrization.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.precomp_fixed_caps
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {S : Set F}
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g P S) {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hfix : EqOn H id (P ×ˢ ({0, 1} : Set ℝ))) :
    IsCylindricalDiagram (g ∘ H) P S := by
  have himage (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) :
      H '' (P ×ˢ {a}) = P ×ˢ {a} := by
    have heq : EqOn H id (P ×ˢ {a}) := fun x hx => hfix ⟨hx.1, hx.2.symm ▸ ha⟩
    exact heq.image_eq.trans (image_id _)
  have hlevel (a : ℝ) (ha : a ∈ ({0, 1} : Set ℝ)) {x : E × ℝ}
      (hx : x ∈ P ×ˢ Icc (0 : ℝ) 1) (hxa : (H x).2 = a) : x.2 = a := by
    have hmem := hH.bijOn.mapsTo hx
    have hfx : H (H x) = H x := hfix ⟨hmem.1, hxa.symm ▸ ha⟩
    exact (congrArg Prod.snd (hH.bijOn.injOn hx hmem hfx.symm)).trans hxa
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hg.isPiecewiseAffineOn.comp hH.isPiecewiseAffineOn
    rwa [inter_eq_left.mpr (show P ×ˢ Icc (0 : ℝ) 1 ⊆ H ⁻¹' (P ×ˢ Icc 0 1) from
      hH.bijOn.mapsTo)] at h
  · rw [image_comp, hH.image_eq, hg.image_eq]
  · rw [image_comp, image_comp, himage 0 (by simp), himage 1 (by simp)]
    exact hg.image_top_eq_bottom
  · intro x hx y hy hxy
    rcases hg.eq_or_endpoints (H x) (hH.bijOn.mapsTo hx) (H y) (hH.bijOn.mapsTo hy) hxy
      with heq | hends | hends
    · exact Or.inl (hH.bijOn.injOn hx hy heq)
    · exact Or.inr (Or.inl
        ⟨hlevel 0 (by simp) hx hends.1, hlevel 1 (by simp) hy hends.2⟩)
    · exact Or.inr (Or.inr
        ⟨hlevel 1 (by simp) hx hends.1, hlevel 0 (by simp) hy hends.2⟩)

theorem IsCylindricalDiagram.precomp_fixed_caps_with_ends
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Set E} {S : Set F}
    {g : E × ℝ → F} (hg : IsCylindricalDiagram g P S)
    (hends : ∀ x ∈ P, g (x, 0) = g (x, 1)) {H : E × ℝ → E × ℝ}
    (hH : IsPLHomeomorphOn H (P ×ˢ Icc (0 : ℝ) 1) (P ×ˢ Icc (0 : ℝ) 1))
    (hfix : EqOn H id (P ×ˢ ({0, 1} : Set ℝ))) :
    IsCylindricalDiagram (g ∘ H) P S ∧
      (∀ x ∈ P, (g ∘ H) (x, 0) = (g ∘ H) (x, 1)) ∧
      (g ∘ H) '' (P ×ˢ ({0} : Set ℝ)) = g '' (P ×ˢ ({0} : Set ℝ)) := by
  have heq : EqOn (g ∘ H) g (P ×ˢ ({0, 1} : Set ℝ)) :=
    fun x hx => congrArg g (hfix hx)
  refine ⟨hg.precomp_fixed_caps hH hfix, ?_, ?_⟩
  · intro x hx
    have h0 : (x, (0 : ℝ)) ∈ P ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inl rfl⟩
    have h1 : (x, (1 : ℝ)) ∈ P ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inr rfl⟩
    exact (heq h0).trans ((hends x hx).trans (heq h1).symm)
  · have hsub : P ×ˢ ({0} : Set ℝ) ⊆ P ×ˢ ({0, 1} : Set ℝ) :=
      fun x hx => ⟨hx.1, Or.inl hx.2⟩
    exact (heq.mono hsub).image_eq

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34CylindricalReparametrization.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34LongitudeClass.lean ======
section


open Set DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem CarriesFundamentalGroupOnto.not_nullhomotopic_inclusion_in_solid_torus
    {X : Type*} [TopologicalSpace X] {J S : Set X}
    (hcarry : CarriesFundamentalGroupOnto J S) (hJ : J.Nonempty)
    (hS : IsTopologicalSolidTorus S) (hJS : J ⊆ S) :
    ¬ (⟨inclusion hJS, continuous_inclusion hJS⟩ : C(J, S)).Nullhomotopic := by
  intro hn
  obtain ⟨x, hx⟩ := hJ
  let i : C(J, S) := ⟨inclusion hJS, continuous_inclusion hJS⟩
  let e := hS.fundamentalGroupEquivInt (i ⟨x, hx⟩)
  obtain ⟨a, ha⟩ := hcarry.2 hJS ⟨x, hx⟩ (e.symm (Multiplicative.ofAdd (1 : ℤ)))
  have hone := fundamentalGroup_map_eq_one_of_nullhomotopic i hn ⟨x, hx⟩ a
  have hbad := congrArg (fun z => (e z).toAdd) (ha.symm.trans hone)
  rw [MulEquiv.apply_symm_apply, e.map_one] at hbad
  exact (one_ne_zero : (1 : ℤ) ≠ 0) hbad

theorem IsPLHomeomorphInto.not_nullhomotopic_model_longitude_of_carrying_image
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J : Set (EuclideanSpace ℝ (Fin 3))} {S : Set M}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P) (hJ : J.Nonempty) (hJC : J ⊆ C)
    (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    (hcarry : CarriesFundamentalGroupOnto (u '' J) S) :
    ¬ (⟨inclusion hJC, continuous_inclusion hJC⟩ : C(J, C)).Nullhomotopic := by
  have huC := (hu.isPLOn.mono_of_isPolyhedron hC.isPolyhedron hCP).isPLHomeomorphInto_model
    hC.isPolyhedron.isCompact (hu.injOn.mono hCP)
  have himage : IsTopologicalSolidTorus (u '' C) :=
    hC.1.image_of_continuousOn_injOn huC.continuousOn huC.injOn
  have hcarry' := hcarry.of_intermediate_solid_torus himage hS (image_mono hJC) hCS
  have hmodel := huC.carriesFundamentalGroupOnto_of_image_of_subset hC.isPolyhedron.isCompact hJC hcarry'
  exact hmodel.not_nullhomotopic_inclusion_in_solid_torus hJ hC.1 hJC

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34LongitudeClass.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34ProductFiberCarriers.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem carriesFundamentalGroupOnto_prod_fiber_of_isPathConnected
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Z] {J : Set X} {Q : Set Y} {S : Set Z}
    (hJ : IsCompact J) (hQ : IsPathConnected Q) {f : X × Y → Z}
    (hf : ContinuousOn f (J ×ˢ Q)) (hfS : MapsTo f (J ×ˢ Q) S)
    {q₀ : Y} (hq₀ : q₀ ∈ Q) (hinj : InjOn (fun x => f (x, q₀)) J)
    (hgen : CarriesFundamentalGroupOnto (f '' (J ×ˢ {q₀})) S)
    {q : Y} (hq : q ∈ Q) : CarriesFundamentalGroupOnto (f '' (J ×ˢ {q})) S := by
  obtain ⟨γ, hγ⟩ := hQ.joinedIn q hq q₀ hq₀
  let F : X × ℝ → Z := fun p => f (p.1, γ (projIcc 0 1 zero_le_one p.2))
  have hF : ContinuousOn F (J ×ˢ Icc 0 1) := by
    apply hf.comp
      (continuous_fst.prodMk
        (γ.continuous.comp (continuous_projIcc.comp continuous_snd))).continuousOn
    exact fun p hp => ⟨hp.1, hγ _⟩
  have hFS : MapsTo F (J ×ˢ Icc 0 1) S := fun p hp => hfS ⟨hp.1, hγ _⟩
  have hzero : (fun x => F (x, (0 : ℝ))) = fun x => f (x, q) := by
    funext x
    change f (x, γ (projIcc 0 1 zero_le_one 0)) = f (x, q)
    rw [projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩]
    exact congrArg (fun y => f (x, y)) γ.source
  have hone : (fun x => F (x, (1 : ℝ))) = fun x => f (x, q₀) := by
    funext x
    change f (x, γ (projIcc 0 1 zero_le_one 1)) = f (x, q₀)
    rw [projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩]
    exact congrArg (fun y => f (x, y)) γ.target
  have h := carriesFundamentalGroupOnto_image_zero_of_image_one hJ hF hFS
    (hone.symm ▸ hinj) (by simpa only [hone, prod_singleton, image_image] using hgen)
  simpa only [hzero, prod_singleton, image_image] using h

theorem IsPLHomeomorphInto.carriesFundamentalGroupOnto_all_product_fibers
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P B J Q : Set (EuclideanSpace ℝ (Fin 3))} {S : Set M}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hBP : B ⊆ P) (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3)} (hf : IsPLHomeomorphOn f (J ×ˢ Q) B)
    (hBS : u '' B ⊆ S) {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ Q)
    (hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {q₀})) S)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Q) :
    CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {q})) S := by
  apply carriesFundamentalGroupOnto_prod_fiber_of_isPathConnected hJ.isPolyhedron.isCompact
    hQ.isPathConnected_one
    (hu.continuousOn.comp hf.isPiecewiseAffineOn.continuousOn
      fun x hx => hBP (hf.bijOn.mapsTo hx))
    (fun x hx => hBS ⟨f x, hf.bijOn.mapsTo hx, rfl⟩) hq₀ ?_ hgen hq
  intro x hx y hy hxy
  exact congrArg Prod.fst (hf.bijOn.injOn ⟨hx, hq₀⟩ ⟨hy, hq₀⟩
    (hu.injOn (hBP (hf.bijOn.mapsTo ⟨hx, hq₀⟩))
      (hBP (hf.bijOn.mapsTo ⟨hy, hq₀⟩)) hxy))

theorem IsPLHomeomorphInto.not_nullhomotopic_all_model_product_fibers
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J Q : Set (EuclideanSpace ℝ (Fin 3))} {S : Set M}
    {u : EuclideanSpace ℝ (Fin 3) → M} (hu : IsPLHomeomorphInto 3 u P)
    (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3)} (hf : IsPLHomeomorphOn f (J ×ˢ Q) (frontier C))
    (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    {q₀ : EuclideanSpace ℝ (Fin 3)} (hq₀ : q₀ ∈ Q)
    (hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {q₀})) S)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ Q) :
    IsPLSphere 1 (f '' (J ×ˢ {q})) ∧ f '' (J ×ˢ {q}) ⊆ C ∧
      ∀ hLC : f '' (J ×ˢ {q}) ⊆ C,
        ¬ (⟨inclusion hLC, continuous_inclusion hLC⟩ : C(f '' (J ×ˢ {q}), C)).Nullhomotopic := by
  have hfront : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have hsub : J ×ˢ {q} ⊆ J ×ˢ Q := prod_mono_right (singleton_subset_iff.mpr hq)
  have hprod : IsPLHomeomorphOn (fun x => (x, q)) J (J ×ˢ {q}) := by
    let ι := (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
      (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) q)
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hJ.isPolyhedron
      ((isPiecewiseAffineOn_of_affine ι isOpen_univ).mono_of_isPolyhedron
        hJ.isPolyhedron (subset_univ _))
    exact ⟨fun _ hx => ⟨hx, rfl⟩, fun _ _ _ _ heq => congrArg Prod.fst heq,
      fun y hy => ⟨y.1, hy.1, Prod.ext rfl hy.2.symm⟩⟩
  have hL : IsPLSphere 1 (f '' (J ×ˢ {q})) :=
    (hJ.of_isPLHomeomorphOn hprod).of_isPLHomeomorphOn
      (hf.restrict (hJ.isPolyhedron.prod (isHPolytope_singleton q).isPolyhedron) hsub)
  have hLC : f '' (J ×ˢ {q}) ⊆ C :=
    (image_mono hsub).trans (hf.image_eq ▸ hfront)
  have hcarry := hu.carriesFundamentalGroupOnto_all_product_fibers
    (hfront.trans hCP) hJ hQ hf ((image_mono hfront).trans hCS) hq₀ hgen hq
  rw [image_comp] at hcarry
  exact ⟨hL, hLC, fun hLC' =>
    hu.not_nullhomotopic_model_longitude_of_carrying_image hC hCP hL.nonempty hLC' hS hCS
      hcarry⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34ProductFiberCarriers.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedFillingFoliation.lean ======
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

open Classical in
theorem exists_section34_marked_filling_longitude_family
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite B.faces] [Finite R.faces] (hB : IsPLBall 2 B.space)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hu : IsPLHomeomorphInto 3 u P) (hRP : R.space ⊆ P)
    {g : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsCylindricalDiagram g B.space R.space)
    (hends : ∀ z ∈ B.space, g (z, 0) = g (z, 1))
    {D F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    (hRT : u '' R.space ⊆ Tp e) (hfront : u '' frontier R.space = D ∪ F) :
    ∃ (g' : E × ℝ → EuclideanSpace ℝ (Fin 3))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      (a : Fin 2 → (boundaryComplex 2 B).space)
      (γ : (boundaryComplex 2 B).space → ℝ → E × ℝ),
      IsCylindricalDiagram g' B.space R.space ∧
      (∀ z ∈ B.space, g' (z, 0) = g' (z, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g' '' (B.space ×ˢ {0})) ∧
      q '' stdSimplexBoundary 2 ⊆ frontier R.space ∧ Function.Injective a ∧
      (u ∘ g' ∘ γ (a 0)) '' Icc 0 1 = Pg e i ∧
      (u ∘ g' ∘ γ (a 1)) '' Icc 0 1 = Pg e j ∧
      Pairwise (fun x y => Disjoint (γ x '' Icc 0 1) (γ y '' Icc 0 1)) ∧
      (⋃ x, γ x '' Icc 0 1) = (boundaryComplex 2 B).space ×ˢ Icc (0 : ℝ) 1 ∧
      ∀ x, IsPLHomeomorphOn (γ x) (Icc 0 1) (γ x '' Icc 0 1) ∧
        γ x 0 = ((x : E), 0) ∧ γ x 1 = ((x : E), 1) ∧
        γ x '' Icc 0 1 ⊆ (boundaryComplex 2 B).space ×ˢ Icc (0 : ℝ) 1 ∧
        (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 B).space ×ˢ ({0} : Set ℝ)) =
          {((x : E), 0)} ∧
        (γ x '' Icc 0 1) ∩ ((boundaryComplex 2 B).space ×ˢ ({1} : Set ℝ)) =
          {((x : E), 1)} := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  obtain ⟨J, Q', f, p, g₀, q, hJ, hQ, hf, hp, hpinj, hPg₀, hPg₁,
      hg₀, he₀, hq, hqfront, -, hmark⟩ :=
    exists_section34_marked_filling_meridian_disk hprep hpack e hi hj hij hiess hjess
      hB R hR hu hRP hg hends hF hRT hfront
  have hC := hg.isCombinatorialSolidTorus hB (by simp)
  have hRS := hRT.trans
    ((section34_inner_tube_subset_interior_outer hprep hpack e).trans interior_subset)
  have hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {p 0})) (Sp e) := by
    rw [← hPg₀]
    exact (section34_piercing_generators_of_essential_second hprep hpack e hi hiess).1
  have hlong (z : EuclideanSpace ℝ (Fin 3)) (hz : z ∈ Q') :=
    hu.not_nullhomotopic_all_model_product_fibers hC hRP hJ hQ hf
      (section34_tubes_are_topological_solid_tori hprep hpack e).1 hRS (hp 0) hgen hz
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
  refine ⟨g', q, a, γ, hg', hends', hq', hqfront, hainj,
    (himage 0).trans hPg₀.symm, (himage 1).trans hPg₁.symm, hdis, hcover, ?_⟩
  intro x
  exact ⟨(hγ x).1.image_eq.symm ▸ (hγ x).1, (hγ x).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedFillingFoliation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34AlignedFillingCylinder.lean ======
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

open Classical in
theorem exists_section34_aligned_filling_cylinder
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : Geometry.SimplicialComplex ℝ E)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)))
    [Finite B.faces] [Finite R.faces] (hB : IsPLBall 2 B.space)
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hu : IsPLHomeomorphInto 3 u P) (hRP : R.space ⊆ P)
    {g : E × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg : IsCylindricalDiagram g B.space R.space)
    (hends : ∀ z ∈ B.space, g (z, 0) = g (z, 1))
    {D F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    (hRT : u '' R.space ⊆ Tp e) (hfront : u '' frontier R.space = D ∪ F) :
    ∃ (g' : E × ℝ → EuclideanSpace ℝ (Fin 3))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3))
      (a : Fin 2 → (boundaryComplex 2 B).space),
      IsCylindricalDiagram g' B.space R.space ∧
      (∀ z ∈ B.space, g' (z, 0) = g' (z, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g' '' (B.space ×ˢ {0})) ∧
      q '' stdSimplexBoundary 2 ⊆ frontier R.space ∧ Function.Injective a ∧
      (u ∘ g') '' ({(a 0 : E)} ×ˢ Icc (0 : ℝ) 1) = Pg e i ∧
      (u ∘ g') '' ({(a 1 : E)} ×ˢ Icc (0 : ℝ) 1) = Pg e j := by
  obtain ⟨g₀, q, a, γ, hg₀, hends₀, hq, hqfront, hinj, hPg₀, hPg₁,
    hdis, hcover, hγ⟩ :=
    exists_section34_marked_filling_longitude_family hprep hpack e hi hj hij hiess hjess
      B R hB hR hu hRP hg hends hF hRT hfront
  have hxy : a 0 ≠ a 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (hinj h)
  obtain ⟨Φ, hΦ, hfix, hmap⟩ :=
    exists_prism_straightening_of_full_arc_family B hB hdis hcover hγ hxy
  obtain ⟨hg', hends', hcap⟩ := hg₀.precomp_fixed_caps_with_ends hends₀ hΦ hfix
  have himage (k : Fin 2) : (u ∘ (g₀ ∘ Φ)) '' ({(a k : E)} ×ˢ Icc (0 : ℝ) 1) =
      (u ∘ g₀ ∘ γ (a k)) '' Icc 0 1 := by
    rw [singleton_prod, image_image]
    apply image_congr
    intro t ht
    apply congrArg (u ∘ g₀)
    fin_cases k
    · exact (hmap t ht).1
    · exact (hmap t ht).2
  exact ⟨g₀ ∘ Φ, q, a, hg', hends', hcap.symm ▸ hq, hqfront, hinj,
    (himage 0).trans hPg₀, (himage 1).trans hPg₁⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34AlignedFillingCylinder.lean ======
