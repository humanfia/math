-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingLongitudes.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedFillingCoordinates.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryMeridianClass.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34PLMeridianGraph.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianGraphClass.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedMeridianDisk.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34AnnularFillingGenerators
import Submission.DG.Topology.PiecewiseLinear.SolidTorusFundamentalGroup
import Submission.DG.Topology.PiecewiseLinear.EssentialPolygonProductCoordinates
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization
import Submission.DG.Topology.FundamentalGroup.Circle
import Submission.DG.Topology.PiecewiseLinear.MoiseChain
import Submission.DG.Topology.PiecewiseLinear.CircleHomotopy
import Submission.DG.Topology.FundamentalGroup.Nullhomotopy
import Submission.DG.Topology.PiecewiseLinear.Section34MeridianDiskNormalization
import Submission.DG.Topology.PiecewiseLinear.CombinatorialSolidTorusOfCylindricalDiagram

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingLongitudes.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem int_endomorphism_injective_of_surjective (f : ℤ →+ ℤ)
    (hf : Function.Surjective f) : Function.Injective f := by
  have heq (z : ℤ) : f z = z * f 1 := by
    conv_lhs => rw [show z = z • (1 : ℤ) by simp]
    rw [map_zsmul]
    simp
  obtain ⟨n, hn⟩ := hf 1
  have hne : f 1 ≠ 0 := by
    intro h
    rw [heq, h, mul_zero] at hn
    exact zero_ne_one hn
  intro a b hab
  rw [heq a, heq b] at hab
  exact mul_right_cancel₀ hne hab

theorem IsTopologicalSolidTorus.fundamentalGroup_map_bijective_of_surjective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set X} {T : Set Y}
    (hS : IsTopologicalSolidTorus S) (hT : IsTopologicalSolidTorus T)
    (f : C(S, T)) (x : S) (hf : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f x) := by
  let eS := hS.fundamentalGroupEquivInt x
  let eT := hT.fundamentalGroupEquivInt (f x)
  let g := eT.toMonoidHom.comp ((FundamentalGroup.map f x).comp eS.symm.toMonoidHom)
  have hg : Function.Surjective g := eT.surjective.comp (hf.comp eS.symm.surjective)
  let ga : ℤ →+ ℤ := MonoidHom.toAdditiveRight g
  have hga : Function.Surjective ga := by
    intro z
    obtain ⟨w, hw⟩ := hg (Multiplicative.ofAdd z)
    exact ⟨w.toAdd, congrArg Multiplicative.toAdd hw⟩
  have hgi : Function.Injective g := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    exact int_endomorphism_injective_of_surjective ga hga
      (congrArg Multiplicative.toAdd hab)
  refine ⟨fun a b hab => eS.injective (hgi ?_), hf⟩
  simpa [g] using congrArg eT hab

theorem IsTopologicalSolidTorus.fundamentalGroup_inclusion_bijective
    {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hS : IsTopologicalSolidTorus S) (hT : IsTopologicalSolidTorus T)
    (hcarry : CarriesFundamentalGroupOnto S T) (hST : S ⊆ T) (x : S) :
    Function.Bijective (FundamentalGroup.map
      (⟨inclusion hST, continuous_inclusion hST⟩ : C(S, T)) x) :=
  hS.fundamentalGroup_map_bijective_of_surjective hT _ x (hcarry.2 hST x)

theorem CarriesFundamentalGroupOnto.of_intermediate_solid_torus
    {X : Type*} [TopologicalSpace X] {J S T : Set X}
    (hcarry : CarriesFundamentalGroupOnto J T)
    (hS : IsTopologicalSolidTorus S) (hT : IsTopologicalSolidTorus T)
    (hJS : J ⊆ S) (hST : S ⊆ T) : CarriesFundamentalGroupOnto J S := by
  refine ⟨hJS, fun hJS' x => ?_⟩
  let iJS : C(J, S) := ⟨inclusion hJS', continuous_inclusion hJS'⟩
  let iST : C(S, T) := ⟨inclusion hST, continuous_inclusion hST⟩
  have hcomp : Function.Surjective (FundamentalGroup.map (iST.comp iJS) x) :=
    hcarry.2 (hJS'.trans hST) x
  have hs : Function.Surjective (FundamentalGroup.map iST (iJS x)) := by
    intro z
    obtain ⟨w, hw⟩ := hcomp z
    refine ⟨FundamentalGroup.map iJS x w, ?_⟩
    exact (DFunLike.congr_fun (fundamentalGroup_map_continuousMap_comp iJS iST x) w).symm.trans hw
  have hi := (hS.fundamentalGroup_map_bijective_of_surjective hT iST (iJS x) hs).1
  intro z
  obtain ⟨w, hw⟩ := hcomp (FundamentalGroup.map iST (iJS x) z)
  refine ⟨w, hi ?_⟩
  exact (DFunLike.congr_fun (fundamentalGroup_map_continuousMap_comp iJS iST x) w).symm.trans hw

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


theorem section34_essential_trace_generates_solid_filling
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦') {i : ℕ} (hi : i < cnt e)
    (hess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    {C : Set M₂} (hC : IsTopologicalSolidTorus C) (hCT : C ⊆ Tp e) (hJC : Pg e i ⊆ C) :
    CarriesFundamentalGroupOnto (Pg e i) C ∧
      (∀ hCT' : C ⊆ Tp e, ∀ x : C, Function.Bijective (FundamentalGroup.map
        (⟨inclusion hCT', continuous_inclusion hCT'⟩ : C(C, Tp e)) x)) ∧
      ∀ hCS : C ⊆ Sp e, ∀ x : C, Function.Bijective (FundamentalGroup.map
        (⟨inclusion hCS, continuous_inclusion hCS⟩ : C(C, Sp e)) x) := by
  have hgen := section34_piercing_generators_of_essential_second hprep hpack e hi hess
  obtain ⟨hS, hT⟩ := section34_tubes_are_topological_solid_tori hprep hpack e
  have hCS := hCT.trans
    ((section34_inner_tube_subset_interior_outer hprep hpack e).trans interior_subset)
  have hne : (Pg e i).Nonempty := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPg, -⟩ := hpack
    obtain ⟨P, hP⟩ := (hPg e i hi).1
    obtain ⟨x, hx⟩ := hP.nonempty
    exact ⟨P.piece.map x, P.piece.bijOn.mapsTo hx⟩
  have hcarryT := hgen.2.1.mono_of_isPathConnected hne hJC hCT hC.isPathConnected
  have hcarryS := hgen.1.mono_of_isPathConnected hne hJC hCS hC.isPathConnected
  exact ⟨hgen.2.1.of_intermediate_solid_torus hC hT hJC hCT,
    fun hCT' x => hC.fundamentalGroup_inclusion_bijective hT hcarryT hCT' x,
    fun hCS' x => hC.fundamentalGroup_inclusion_bijective hS hcarryS hCS' x⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34FillingLongitudes.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedFillingCoordinates.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_boundary_product_coordinates_of_carrying_rims
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    {S : Set M} (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    {n : ℕ} (L : Fin n → Set M) (hn : 1 < n)
    (hL : ∀ i, IsPolyhedralSphere (n := 3) 1 (L i))
    (hLC : ∀ i, L i ⊆ u '' frontier C) (hdis : Pairwise fun i j => Disjoint (L i) (L j))
    (hgen : ∀ i, CarriesFundamentalGroupOnto (L i) S) :
    ∃ (J Q : Set (EuclideanSpace ℝ (Fin 3)))
      (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (q : Fin n → EuclideanSpace ℝ (Fin 3)),
      IsPLSphere 1 J ∧ IsPLSphere 1 Q ∧ IsPLHomeomorphOn f (J ×ˢ Q) (frontier C) ∧
      (∀ i, q i ∈ Q) ∧ Function.Injective q ∧
      ∀ i, L i = (u ∘ f) '' (J ×ˢ {q i}) := by
  let τ := Function.invFunOn u P
  have hfront : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have hLP (i : Fin n) : L i ⊆ u '' P :=
    (hLC i).trans (image_mono (hfront.trans hCP))
  have hleft : LeftInvOn τ u P := hu.injOn.leftInvOn_invFunOn
  have hright : RightInvOn τ u (u '' P) := hu.injOn.bijOn_image.invOn_invFunOn.2
  have hback (i : Fin n) : u '' (τ '' L i) = L i := by
    rw [image_image]
    exact (image_congr fun x hx => hright (hLP i hx)).trans (image_id' _)
  have hsphere (i : Fin n) : IsPLSphere 1 (τ '' L i) :=
    hu.isPLSphere_invFunOn_image (hL i) (hLP i)
  have hsub (i : Fin n) : τ '' L i ⊆ frontier C := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hLC i hx
    rw [hleft (hCP (hfront hy))]
    exact hy
  have hdis' : Pairwise fun i j => Disjoint (τ '' L i) (τ '' L j) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have heq : y = x := by
      rw [← hright (hLP j hy), ← hright (hLP i hx), hyx]
    exact disjoint_left.mp (hdis hij) hx (heq ▸ hy)
  have hess (i : Fin n) :
      ¬ ∃ (D : Set (EuclideanSpace ℝ (Fin 3)))
        (r : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
        IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ frontier C ∧
          τ '' L i = r '' stdSimplexBoundary 2 := by
    rintro ⟨D, r, hr, hDC, hbd⟩
    have hD : IsPLBall 2 D := ⟨r, hr⟩
    have hDP := hDC.trans (hfront.trans hCP)
    have huD : IsPLHomeomorphInto 3 u D :=
      (hu.isPLOn.mono_of_isPolyhedron hD.isPolyhedron hDP).isPLHomeomorphInto_model
        hD.isPolyhedron.isCompact (hu.injOn.mono hDP)
    have hcell : IsPLCellOn 2 (u '' D) (L i) := by
      refine ⟨D, r, u, hr, huD, rfl, ?_⟩
      rw [← hbd, hback]
    have hne : (L i).Nonempty := by
      rw [← hback i]
      exact (hsphere i).nonempty.image u
    exact hS.not_carriesFundamentalGroupOnto_of_subset_isPLCellOn hcell
      ((image_mono (hDC.trans hfront)).trans hCS) hne hcell.boundary_subset (hgen i)
  obtain ⟨J, Q, f, q, hJ, hQ, hf, hq, hi, hfamily⟩ :=
    exists_product_coordinates_for_disjoint_essential_polygons hC (fun i => τ '' L i)
      hn hsphere hsub hdis' hess
  refine ⟨J, Q, f, q, hJ, hQ, hf, hq, hi, fun i => ?_⟩
  rw [image_comp, ← hfamily i, hback]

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


theorem exists_section34_marked_filling_boundary_coordinates
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {D F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    {P C : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hu : IsPLHomeomorphInto 3 u P) (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    (hCT : u '' C ⊆ Tp e) (hfront : u '' frontier C = D ∪ F) :
    ∃ (J Q : Set (EuclideanSpace ℝ (Fin 3)))
      (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (q : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      IsPLSphere 1 J ∧ IsPLSphere 1 Q ∧ IsPLHomeomorphOn f (J ×ˢ Q) (frontier C) ∧
      (∀ k, q k ∈ Q) ∧ Function.Injective q ∧
      Pg e i = (u ∘ f) '' (J ×ˢ {q 0}) ∧ Pg e j = (u ∘ f) '' (J ×ˢ {q 1}) := by
  let L : Fin 2 → Set M₂ := ![Pg e i, Pg e j]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPg, hdis, -⟩ := id hpack
  have hL : ∀ k, IsPolyhedralSphere (n := 3) 1 (L k) := by
    intro k
    fin_cases k
    · exact (hPg e i hi).1
    · exact (hPg e j hj).1
  have hLC : ∀ k, L k ⊆ u '' frontier C := by
    intro k
    rw [hfront]
    fin_cases k
    · exact hF.first_subset.trans subset_union_right
    · exact hF.second_subset.trans subset_union_right
  have hdisL : Pairwise fun k l => Disjoint (L k) (L l) := by
    intro k l hkl
    fin_cases k <;> fin_cases l
    · exact (hkl rfl).elim
    · exact hdis e i hi j hj hij
    · exact (hdis e i hi j hj hij).symm
    · exact (hkl rfl).elim
  have hgen : ∀ k, CarriesFundamentalGroupOnto (L k) (Sp e) := by
    intro k
    fin_cases k
    · exact (section34_piercing_generators_of_essential_second hprep hpack e hi hiess).1
    · exact (section34_piercing_generators_of_essential_second hprep hpack e hj hjess).1
  have hCS := hCT.trans
    ((section34_inner_tube_subset_interior_outer hprep hpack e).trans interior_subset)
  obtain ⟨J, Q, f, q, hJ, hQ, hf, hq, hinj, hfamily⟩ :=
    hu.exists_boundary_product_coordinates_of_carrying_rims hC hCP
      (section34_tubes_are_topological_solid_tori hprep hpack e).1 hCS L (by norm_num)
      hL hLC hdisL hgen
  exact ⟨J, Q, f, q, hJ, hQ, hf, hq, hinj, hfamily 0, hfamily 1⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedFillingCoordinates.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryMeridianClass.lean ======
section


open Set DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def IsPLSphere.fundamentalGroupEquivInt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) (x : J) :
    FundamentalGroup J x ≃* Multiplicative ℤ := by
  let e := (Classical.choice (nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ)).symm.trans
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero)
  let q : Path (e x) (1 : Circle) := PathConnectedSpace.somePath _ _
  exact (fundamentalGroupMulEquivOfHomotopyEquiv e.toHomotopyEquiv x (e x) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath q).trans fundamentalGroupCircleEquivInt)

private theorem exists_cyclic_generator {G : Type*} [Group G] (e : G ≃* Multiplicative ℤ) :
    ∃ g : G, g ≠ 1 ∧ ∀ a : G, ∃ n : ℤ, g ^ n = a := by
  let g := e.symm (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨g, ?_, fun a => ⟨(e a).toAdd, e.injective ?_⟩⟩
  · intro h
    have hbad := congrArg (fun a => (e a).toAdd) h
    simp [g] at hbad
  · rw [map_zpow]
    apply Multiplicative.toAdd.injective
    simp [g]

private theorem fundamentalGroup_map_first_factor
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x : X) (y : Y) (a : FundamentalGroup X x) :
    FundamentalGroup.map
      (⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩ : C(X, X × Y)) x a =
      (fundamentalGroupProdEquiv x y).symm (a, 1) := by
  rw [fundamentalGroupProdEquiv_symm_apply]
  obtain ⟨a⟩ := a
  induction a using Path.Homotopic.Quotient.ind with
  | mk p =>
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.mk (p.map (continuous_id.prodMk continuous_const)) =
      Path.Homotopic.prod (Path.Homotopic.Quotient.mk p)
        (Path.Homotopic.Quotient.mk (Path.refl y))
    rw [Path.Homotopic.prod_lift]
    rfl

theorem exists_meridian_class_of_surjective_longitude
    {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace X]
    {J : Set E} {Q : Set F} (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (f : C(J × Q, X)) (x : J) (y : Q)
    (hsurj : Function.Surjective (FundamentalGroup.map
      (f.comp (⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩ : C(J, J × Q))) x)) :
    ∃ (l : FundamentalGroup J x) (m : FundamentalGroup Q y) (k : ℤ),
      (∀ a : FundamentalGroup J x, ∃ n : ℤ, l ^ n = a) ∧
      (∀ b : FundamentalGroup Q y, ∃ n : ℤ, m ^ n = b) ∧
      let long := (fundamentalGroupProdEquiv x y).symm (l, 1)
      let transverse := (fundamentalGroupProdEquiv x y).symm (1, m)
      (∀ a : FundamentalGroup X (f (x, y)),
        ∃ n : ℤ, (FundamentalGroup.map f (x, y) long) ^ n = a) ∧
      FundamentalGroup.map f (x, y) (transverse * long ^ k) = 1 ∧ transverse * long ^ k ≠ 1 := by
  obtain ⟨l, -, hl⟩ := exists_cyclic_generator (hJ.fundamentalGroupEquivInt x)
  obtain ⟨m, hm, hmgen⟩ := exists_cyclic_generator (hQ.fundamentalGroupEquivInt y)
  let long := (fundamentalGroupProdEquiv x y).symm (l, 1)
  let transverse := (fundamentalGroupProdEquiv x y).symm (1, m)
  have hgen : ∀ a : FundamentalGroup X (f (x, y)),
      ∃ n : ℤ, (FundamentalGroup.map f (x, y) long) ^ n = a := by
    intro a
    obtain ⟨b, hb⟩ := hsurj a
    obtain ⟨n, rfl⟩ := hl b
    refine ⟨n, ?_⟩
    rw [fundamentalGroup_map_continuousMap_comp, MonoidHom.comp_apply,
      map_zpow, map_zpow, fundamentalGroup_map_first_factor] at hb
    exact hb
  obtain ⟨k, hk⟩ := hgen ((FundamentalGroup.map f (x, y) transverse)⁻¹)
  refine ⟨l, m, k, hl, hmgen, hgen, ?_, ?_⟩
  · change FundamentalGroup.map f (x, y) (transverse * long ^ k) = 1
    rw [map_mul, map_zpow, hk, mul_inv_cancel]
  · intro h
    have hp := congrArg (fun a => ((fundamentalGroupProdEquiv x y) a).2) h
    apply hm
    simp only [map_mul, map_zpow, MulEquiv.apply_symm_apply, map_one] at hp
    change m * (1 : FundamentalGroup Q y) ^ k = 1 at hp
    rw [one_zpow, mul_one] at hp
    exact hp

theorem IsPLHomeomorphInto.exists_meridian_class_of_marked_boundary_product
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J Q : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) (frontier C)) (x : J) (y : Q)
    {S : Set M} (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    (hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {(y : EuclideanSpace ℝ (Fin 3))})) S) :
    ∃ F : C(J × Q, u '' C), (∀ z, (F z : M) = u (f (z.1, z.2))) ∧
      ∃ (l : FundamentalGroup J x) (m : FundamentalGroup Q y) (k : ℤ),
        (∀ a : FundamentalGroup J x, ∃ n : ℤ, l ^ n = a) ∧
        (∀ b : FundamentalGroup Q y, ∃ n : ℤ, m ^ n = b) ∧
        let long := (fundamentalGroupProdEquiv x y).symm (l, 1)
        let transverse := (fundamentalGroupProdEquiv x y).symm (1, m)
        (∀ a : FundamentalGroup (u '' C) (F (x, y)),
          ∃ n : ℤ, (FundamentalGroup.map F (x, y) long) ^ n = a) ∧
        FundamentalGroup.map F (x, y) (transverse * long ^ k) = 1 ∧ transverse * long ^ k ≠ 1 := by
  have hfront : frontier C ⊆ C := hC.isPolyhedron.isClosed.frontier_subset
  have hmap (z : J × Q) : f (z.1, z.2) ∈ C :=
    hfront (hf.bijOn.mapsTo ⟨z.1.2, z.2.2⟩)
  have hcont : Continuous (fun z : J × Q => u (f (z.1, z.2))) :=
    hu.continuousOn.comp_continuous
      (hf.isPiecewiseAffineOn.continuousOn.comp_continuous
        (continuous_subtype_val.prodMap continuous_subtype_val) fun z => ⟨z.1.2, z.2.2⟩)
      fun z => hCP (hmap z)
  let F : C(J × Q, u '' C) :=
    ⟨fun z => ⟨u (f (z.1, z.2)), ⟨f (z.1, z.2), hmap z, rfl⟩⟩, hcont.subtype_mk _⟩
  let L := (u ∘ f) '' (J ×ˢ {(y : EuclideanSpace ℝ (Fin 3))})
  have hLC : L ⊆ u '' C := by
    rintro _ ⟨⟨j, q⟩, ⟨hj, hq⟩, rfl⟩
    have hqy : q = y := hq
    subst q
    exact (F (⟨j, hj⟩, y)).2
  have hsolid := hC.1.image_of_continuousOn_injOn
    (hu.continuousOn.mono hCP) (hu.injOn.mono hCP)
  have hcarry := hgen.of_intermediate_solid_torus hsolid hS hLC hCS
  let g : J → L := fun j => ⟨u (f (j, y)), ⟨(j, y), ⟨j.2, rfl⟩, rfl⟩⟩
  have hgc : Continuous g :=
    (hcont.comp (continuous_id.prodMk continuous_const)).subtype_mk _
  have hgb : Function.Bijective g := by
    constructor
    · intro a b hab
      have heq := hu.injOn (hCP (hmap (a, y))) (hCP (hmap (b, y)))
        (congrArg Subtype.val hab)
      have hp := hf.bijOn.injOn ⟨a.2, y.2⟩ ⟨b.2, y.2⟩ heq
      exact Subtype.ext (congrArg Prod.fst hp)
    · rintro ⟨z, ⟨⟨j, q⟩, ⟨hj, hq⟩, rfl⟩⟩
      have hqy : q = y := hq
      subst q
      exact ⟨⟨j, hj⟩, rfl⟩
  let _ : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isPolyhedron.isCompact
  let e₀ : J ≃ L := Equiv.ofBijective g hgb
  have he₀ : Continuous e₀ := hgc
  let e : J ≃ₜ L := he₀.homeoOfEquivCompactToT2
  let gc : C(J, L) := ⟨g, hgc⟩
  let iLC : C(L, u '' C) := ⟨inclusion hLC, continuous_inclusion hLC⟩
  have hgs : Function.Surjective (FundamentalGroup.map gc x) :=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse e.symm.toHomotopyEquiv gc
      (fun a => e.symm_apply_apply a) x).2
  have hs : Function.Surjective (FundamentalGroup.map
      (F.comp (⟨fun z => (z, y), continuous_id.prodMk continuous_const⟩ : C(J, J × Q))) x) := by
    change Function.Surjective (FundamentalGroup.map (iLC.comp gc) x)
    rw [fundamentalGroup_map_continuousMap_comp]
    exact (hcarry.2 hLC (gc x)).comp hgs
  exact ⟨F, fun _ => rfl, exists_meridian_class_of_surjective_longitude hJ hQ F x y hs⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34BoundaryMeridianClass.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34PLMeridianGraph.lean ======
section


open Set DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem exists_nullhomotopic_graph
    {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (f : C(A × B, X)) (x : A) (e : loopCircle ≃ₜ B)
    (hs : Function.Surjective (fun a : FundamentalGroup A x =>
      FundamentalGroup.map f (x, e 0)
        ((fundamentalGroupProdEquiv x (e 0)).symm (a, 1)))) :
    ∃ g : C(B, A), (f.comp (g.prodMk (ContinuousMap.id B))).Nullhomotopic := by
  let q := circleGeneratorPath.map e.continuous
  let b : FundamentalGroup B (e 0) := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)
  let φ := fundamentalGroupProdEquiv x (e 0)
  let T := φ.symm (1, b)
  obtain ⟨a, ha⟩ := hs ((FundamentalGroup.map f (x, e 0) T)⁻¹)
  obtain ⟨a⟩ := a
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  have hprod : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.prod q)) =
      φ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p), 1) * T := by
    apply φ.injective
    rw [map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    change (fundamentalGroupProdEquiv x (e 0))
      (FundamentalGroup.fromPath (Path.Homotopic.prod (Path.Homotopic.Quotient.mk p) b.toPath)) = _
    rw [fundamentalGroupProdEquiv_apply, Path.Homotopic.projLeft_prod,
      Path.Homotopic.projRight_prod]
    refine Prod.ext ?_ ?_
    · change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) * 1
      exact (mul_one _).symm
    · change b = (1 : FundamentalGroup B (e 0)) * b
      exact (one_mul b).symm
  have hnull : (pathToCircle ((p.prod q).map f.continuous)).Nullhomotopic := by
    apply (pathToCircle_nullhomotopic_iff _).mpr
    apply Path.Homotopic.Quotient.eq.mp
    change (FundamentalGroup.map f (x, e 0)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.prod q)))).toPath =
      (1 : FundamentalGroup X (f (x, e 0))).toPath
    change FundamentalGroup.map f (x, e 0)
      (φ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p), 1)) = _ at ha
    rw [hprod, map_mul, ha, inv_mul_cancel]
  let g := (pathToCircle p).comp (e.symm : C(B, loopCircle))
  let G := g.prodMk (ContinuousMap.id B)
  have heq : pathToCircle ((p.prod q).map f.continuous) =
      (f.comp G).comp (e : C(loopCircle, B)) := by
    ext θ
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective θ
    rw [pathToCircle_coe]
    change f (p t, e (circleGeneratorPath t)) =
      f (pathToCircle p (e.symm (e ((t : ℝ) : loopCircle))), e ((t : ℝ) : loopCircle))
    rw [e.symm_apply_apply, pathToCircle_coe]
    rfl
  rw [heq] at hnull
  refine ⟨g, ?_⟩
  have h := hnull.comp_left (e.symm : C(B, loopCircle))
  convert h using 1
  ext z
  exact congrArg (f.comp G) (e.apply_symm_apply z).symm


theorem exists_PL_meridian_graph_of_surjective_longitudes
    {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace X]
    {J : Set E} {Q : Set F} (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (f : C(J × Q, X)) (x : J) (y : Q)
    (hs : Function.Surjective (fun a : FundamentalGroup J x =>
      FundamentalGroup.map f (x, y) ((fundamentalGroupProdEquiv x y).symm (a, 1)))) :
    ∃ (g : F → E) (G : C(Q, J × Q)), IsPiecewiseAffineOn g Q ∧ MapsTo g Q J ∧
      (∀ q, ((G q).1 : E) = g q ∧ (G q).2 = q) ∧
      IsPLHomeomorphOn (fun q => (g q, q)) Q ((fun q => (g q, q)) '' Q) ∧
      IsPLSphere 1 ((fun q => (g q, q)) '' Q) ∧
      (∀ q ∈ Q, ((fun q => (g q, q)) '' Q) ∩ (J ×ˢ {q}) = {(g q, q)}) ∧
      ¬ G.Nullhomotopic ∧ (f.comp G).Nullhomotopic := by
  classical
  obtain ⟨K, hKfin, rfl⟩ := hQ.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, rfl⟩ := hJ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  obtain ⟨e₀⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hQ
  let e := (Homeomorph.addLeft (e₀.symm y)).trans e₀
  have he : e 0 = y := by simp [e]
  obtain ⟨a, ha⟩ := exists_nullhomotopic_graph f x e (by rw [he]; exact hs)
  let a' : F → E := fun q => if h : q ∈ K.space then (a ⟨q, h⟩ : E) else 0
  have ha' (q : K.space) : a' q = (a q : E) := dite_eq_left q.2
  have hcont : ContinuousOn a' K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp a.continuous).congr fun q => (ha' q).symm
  have hmap : MapsTo a' K.space L.space := by
    intro q hq
    rw [ha' ⟨q, hq⟩]
    exact (a ⟨q, hq⟩).2
  obtain ⟨g, hg, hgmap, -, hhom⟩ :=
    exists_isPiecewiseAffineOn_mapsTo_dist_lt_homotopic K L hcont hmap zero_lt_one
  let ag : C(K.space, L.space) :=
    ⟨fun q => ⟨g q, hgmap q.2⟩, hg.continuousOn.domRestrict.subtype_mk _⟩
  have hahom : a.Homotopic ag := by
    convert hhom using 1
    exact ContinuousMap.ext fun q => Subtype.ext (ha' q).symm
  let G := ag.prodMk (ContinuousMap.id K.space)
  have hinj : InjOn (fun q => (g q, q)) K.space :=
    fun _ _ _ _ heq => congrArg Prod.snd heq
  have hgraph : IsPLHomeomorphOn (fun q => (g q, q)) K.space
      ((fun q => (g q, q)) '' K.space) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ.isPolyhedron
      (hg.prod_mk hQ.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn)
      hinj.bijOn_image
  refine ⟨g, G, hg, hgmap, fun _ => ⟨rfl, rfl⟩, hgraph,
    hQ.of_isPLHomeomorphOn hgraph, ?_, ?_⟩
  · intro q hq
    ext z
    constructor
    · rintro ⟨⟨r, -, rfl⟩, -, hrq⟩
      have hr : r = q := hrq
      subst r
      rfl
    · rintro rfl
      exact ⟨⟨q, hq, rfl⟩, hgmap hq, rfl⟩
  · constructor
    · intro hh
      have hid : (ContinuousMap.id K.space).Nullhomotopic := hh.comp_right ContinuousMap.snd
      let _ := (contractible_iff_id_nullhomotopic K.space).mpr hid
      exact hQ.not_simplyConnectedSpace_one inferInstance
    · obtain ⟨z, hz⟩ := ha
      refine ⟨z, ?_⟩
      exact ((ContinuousMap.Homotopic.refl f).comp
        (hahom.prodMk (ContinuousMap.Homotopic.refl _))).symm.trans hz


theorem IsPLHomeomorphInto.exists_PL_meridian_of_marked_boundary_product
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J Q : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) (frontier C)) (x : J) (y : Q)
    {S : Set M} (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    (hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {(y : EuclideanSpace ℝ (Fin 3))})) S) :
    ∃ (r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (B : C(Q, frontier C)) (H : C(Q, u '' C)),
      IsPLHomeomorphOn r Q (r '' Q) ∧ IsPLSphere 1 (r '' Q) ∧ r '' Q ⊆ frontier C ∧
      (∀ q, (B q : EuclideanSpace ℝ (Fin 3)) = r q) ∧
      (∀ q, (H q : M) = u (r q)) ∧ ¬ B.Nullhomotopic ∧ H.Nullhomotopic ∧
      ∀ q ∈ Q, ∃ p ∈ J, (r '' Q) ∩ (f '' (J ×ˢ {q})) = {f (p, q)} := by
  obtain ⟨F, hF, l, -, -, -, -, hlgen, -, -⟩ :=
    hu.exists_meridian_class_of_marked_boundary_product hC hCP hJ hQ hf x y hS hCS hgen
  have hs : Function.Surjective (fun a : FundamentalGroup J x =>
      FundamentalGroup.map F (x, y) ((fundamentalGroupProdEquiv x y).symm (a, 1))) := by
    intro a
    obtain ⟨n, hn⟩ := hlgen a
    refine ⟨l ^ n, ?_⟩
    have hp : (l ^ n, (1 : FundamentalGroup Q y)) = (l, (1 : FundamentalGroup Q y)) ^ n := by
      refine Prod.ext rfl ?_
      change (1 : FundamentalGroup Q y) = 1 ^ n
      exact (one_zpow n).symm
    change FundamentalGroup.map F (x, y)
      ((fundamentalGroupProdEquiv x y).symm (l ^ n, 1)) = a
    rw [hp, map_zpow, map_zpow]
    exact hn
  obtain ⟨g, G, -, hgmap, hG, hgraph, hgraphS, -, hnon, hnull⟩ :=
    exists_PL_meridian_graph_of_surjective_longitudes hJ hQ F x y hs
  let r := f ∘ (fun q => (g q, q))
  have hsub : (fun q => (g q, q)) '' Q ⊆ J ×ˢ Q := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hgmap hq, hq⟩
  have hr : IsPLHomeomorphOn r Q (r '' Q) := by
    have h := hgraph.trans (hf.restrict hgraphS.isPolyhedron hsub)
    rwa [← image_comp] at h
  have hrsub : r '' Q ⊆ frontier C := by
    rintro _ ⟨q, hq, rfl⟩
    exact hf.bijOn.mapsTo ⟨hgmap hq, hq⟩
  let B : C(Q, frontier C) :=
    ⟨fun q => ⟨r q, hrsub ⟨q, q.2, rfl⟩⟩,
      hr.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _⟩
  let v := Function.invFunOn f (J ×ˢ Q)
  have hv (z : frontier C) : v z ∈ J ×ˢ Q := hf.symm.bijOn.mapsTo z.2
  have hvc : Continuous (fun z : frontier C => v z) :=
    hf.symm.isPiecewiseAffineOn.continuousOn.domRestrict
  let V : C(frontier C, J × Q) :=
    ⟨fun z => (⟨(v z).1, (hv z).1⟩, ⟨(v z).2, (hv z).2⟩),
      ((continuous_fst.comp hvc).subtype_mk _).prodMk
        ((continuous_snd.comp hvc).subtype_mk _)⟩
  have hVB : V.comp B = G := by
    apply ContinuousMap.ext
    intro q
    apply Prod.ext <;> apply Subtype.ext
    · have hi := hf.bijOn.invOn_invFunOn.1
        (show (g q, (q : EuclideanSpace ℝ (Fin 3))) ∈ J ×ˢ Q from ⟨hgmap q.2, q.2⟩)
      change (v (r q)).1 = ((G q).1 : EuclideanSpace ℝ (Fin 3))
      exact (congrArg Prod.fst hi).trans (hG q).1.symm
    · have hi := hf.bijOn.invOn_invFunOn.1
        (show (g q, (q : EuclideanSpace ℝ (Fin 3))) ∈ J ×ˢ Q from ⟨hgmap q.2, q.2⟩)
      change (v (r q)).2 = ((G q).2 : EuclideanSpace ℝ (Fin 3))
      exact (congrArg Prod.snd hi).trans (congrArg Subtype.val (hG q).2).symm
  refine ⟨r, B, F.comp G, hr, hQ.of_isPLHomeomorphOn hr, hrsub, fun _ => rfl,
    ?_, ?_, hnull, ?_⟩
  · intro q
    rw [ContinuousMap.comp_apply, hF]
    change u (f (((G q).1 : EuclideanSpace ℝ (Fin 3)), (G q).2)) = u (f (g q, q))
    rw [(hG q).1, (hG q).2]
  · intro hh
    apply hnon
    rw [← hVB]
    exact hh.comp_right V
  · intro q hq
    refine ⟨g q, hgmap hq, ?_⟩
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, ⟨⟨p, s⟩, ⟨hp, hs⟩, heq⟩⟩
      have hs' : s = q := hs
      subst s
      have hpair := hf.bijOn.injOn ⟨hp, hq⟩ ⟨hgmap ht, ht⟩ heq
      have htq : t = q := (congrArg Prod.snd hpair).symm
      subst t
      rfl
    · rintro rfl
      exact ⟨⟨q, hq, rfl⟩, ⟨(g q, q), ⟨hgmap hq, rfl⟩, rfl⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34PLMeridianGraph.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianGraphClass.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_PL_meridian_inclusions_of_marked_boundary_product
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {P C J Q : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P) (hC : IsCombinatorialSolidTorus C) (hCP : C ⊆ P)
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) (frontier C)) (x : J) (y : Q)
    {S : Set M} (hS : IsTopologicalSolidTorus S) (hCS : u '' C ⊆ S)
    (hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {(y : EuclideanSpace ℝ (Fin 3))})) S) :
    ∃ r : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn r Q (r '' Q) ∧ IsPLSphere 1 (r '' Q) ∧
      ∃ (hKC : r '' Q ⊆ C) (hKF : r '' Q ⊆ frontier C),
        (⟨inclusion hKC, continuous_inclusion hKC⟩ : C(r '' Q, C)).Nullhomotopic ∧
        ¬ (⟨inclusion hKF, continuous_inclusion hKF⟩ : C(r '' Q, frontier C)).Nullhomotopic ∧
        ∀ q ∈ Q, ∃ p ∈ J, (r '' Q) ∩ (f '' (J ×ˢ {q})) = {f (p, q)} := by
  classical
  obtain ⟨r, B, H, hr, hK, hKF, hB, hH, hnon, hnull, hmark⟩ :=
    hu.exists_PL_meridian_of_marked_boundary_product hC hCP hJ hQ hf x y hS hCS hgen
  have hKC : r '' Q ⊆ C := hKF.trans hC.isPolyhedron.isClosed.frontier_subset
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC.isPolyhedron.isCompact
  let v : C → u '' C := fun z => ⟨u z, z, z.2, rfl⟩
  have hv : Continuous v :=
    ((hu.continuousOn.mono hCP).domRestrict).subtype_mk _
  have hvbij : Function.Bijective v := by
    constructor
    · intro a b hab
      exact Subtype.ext (hu.injOn (hCP a.2) (hCP b.2) (congrArg Subtype.val hab))
    · rintro ⟨z, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  let V₀ : C ≃ u '' C := Equiv.ofBijective v hvbij
  have hV₀ : Continuous V₀ := hv
  let V : C ≃ₜ u '' C := hV₀.homeoOfEquivCompactToT2
  let e := hr.homeomorph
  let iC : C(r '' Q, C) := ⟨inclusion hKC, continuous_inclusion hKC⟩
  let iF : C(r '' Q, frontier C) := ⟨inclusion hKF, continuous_inclusion hKF⟩
  have hVeq : (V : C(C, u '' C)).comp (iC.comp (e : C(Q, r '' Q))) = H := by
    ext q
    change u (r q) = (H q : M)
    exact (hH q).symm
  have hmodel : ((V.symm : C(u '' C, C)).comp H).comp
      (e.symm : C(r '' Q, Q)) = iC := by
    rw [← hVeq]
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (V.symm (V (iC (e (e.symm z)))) : EuclideanSpace ℝ (Fin 3)) = (iC z : _)
    rw [e.apply_symm_apply, V.symm_apply_apply]
  have hBmodel : iF.comp (e : C(Q, r '' Q)) = B := by
    apply ContinuousMap.ext
    intro q
    apply Subtype.ext
    exact (hB q).symm
  refine ⟨r, hr, hK, hKC, hKF, ?_, ?_, hmark⟩
  · change iC.Nullhomotopic
    rw [← hmodel]
    exact (hnull.comp_right (V.symm : C(u '' C, C))).comp_left (e.symm : C(r '' Q, Q))
  · intro h
    apply hnon
    rw [← hBmodel]
    exact h.comp_left (e : C(Q, r '' Q))

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MeridianGraphClass.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedMeridianDisk.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLHomeomorphInto.exists_cylinder_with_marked_meridian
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
    {P J Q : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M}
    (hu : IsPLHomeomorphInto 3 u P)
    (hRP : R.space ⊆ P) (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    {f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsPLHomeomorphOn f (J ×ˢ Q) (frontier R.space)) (y : Q)
    {S : Set M} (hS : IsTopologicalSolidTorus S) (hRS : u '' R.space ⊆ S)
    (hgen : CarriesFundamentalGroupOnto
      ((u ∘ f) '' (J ×ˢ {(y : EuclideanSpace ℝ (Fin 3))})) S) :
    ∃ (g' : E × ℝ → EuclideanSpace ℝ (Fin 3))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsCylindricalDiagram g' B.space R.space ∧
      (∀ z ∈ B.space, g' (z, 0) = g' (z, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g' '' (B.space ×ˢ {1 / 2})) ∧
      q '' stdSimplexBoundary 2 ⊆ frontier R.space ∧
      g' '' (B.space ×ˢ {1 / 2}) ⊆ R.space ∧
      ∀ z ∈ Q, ∃ x ∈ J,
        (q '' stdSimplexBoundary 2) ∩ (f '' (J ×ˢ {z})) = {f (x, z)} ∧
        (u '' (q '' stdSimplexBoundary 2)) ∩ ((u ∘ f) '' (J ×ˢ {z})) = {u (f (x, z))} := by
  classical
  let _ : DecidableEq (EuclideanSpace ℝ (Fin 3)) := Classical.decEq _
  have hC := hg.isCombinatorialSolidTorus hB (by simp)
  obtain ⟨x, hx⟩ := hJ.nonempty
  obtain ⟨r, -, hK, hKC, hKF, hnull, hess, hmark⟩ :=
    hu.exists_PL_meridian_inclusions_of_marked_boundary_product hC hRP hJ hQ hf
      ⟨x, hx⟩ y hS hRS hgen
  have hfront := frontier_space_eq_boundaryComplex_space_of_finrank
    (d := Classical.decEq _) (by simp) R hR
  have hKB : r '' Q ⊆ (boundaryComplex 3 R).space := by
    rw [← hfront]
    exact hKF
  have hnull' : (⟨inclusion (hKB.trans (boundaryComplex_space_subset 3 R)),
      continuous_inclusion _⟩ : C(r '' Q, R.space)).Nullhomotopic := hnull
  have hess' : ¬ (⟨inclusion hKB, continuous_inclusion hKB⟩ :
      C(r '' Q, (boundaryComplex 3 R).space)).Nullhomotopic := by
    intro hn
    apply hess
    let e : C((boundaryComplex 3 R).space, frontier R.space) :=
      Homeomorph.setCongr hfront.symm
    convert hn.comp_right e using 1
    apply ContinuousMap.ext
    intro z
    rfl
  obtain ⟨g', q, hg', hends', hq, hqK, hsub⟩ :=
    hg.exists_cylinder_with_meridian B R hB hR hends (by simp) hK hKB hnull' hess'
  refine ⟨g', q, hg', hends', hq, hqK.symm ▸ hKF, hsub, ?_⟩
  intro z hz
  obtain ⟨w, hw, hmeet⟩ := hmark z hz
  refine ⟨w, hw, hqK.symm ▸ hmeet, ?_⟩
  have hFP : f '' (J ×ˢ {z}) ⊆ P := by
    calc
      f '' (J ×ˢ {z}) ⊆ f '' (J ×ˢ Q) :=
        image_mono (prod_mono_right (singleton_subset_iff.mpr hz))
      _ = frontier R.space := hf.image_eq
      _ ⊆ P := hC.isPolyhedron.isClosed.frontier_subset.trans hRP
  rw [hqK, image_comp, ← hu.injOn.image_inter (hKC.trans hRP) hFP,
    hmeet, image_singleton]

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


theorem exists_section34_marked_filling_meridian_disk
    (hprep : Section34VertexPreparation U 𝒦 𝒦' h src Q ends Cp CpBd Cc CcBd Kcore Sn Tn Aa Ab₀ Ab₁
      Bb Bb₀ Bb₁ Bc Bc₀ Bc₁ ε)
    (hpack : Section34PiercingConditions U 𝒦 𝒦' h Q ends Cp CpBd Cc Sn Tn Aa Ab₀ Ab₁ Bb Bb₀
      Bb₁ Sp Tp cnt Pg G) (e : Section34EdgeIndex 𝒦 𝒦')
    {i j : ℕ} (hi : i < cnt e) (hj : j < cnt e) (hij : i ≠ j)
    (hiess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e i) ∧ D ⊆ G (ends e).2 '' Bb e)
    (hjess : ¬ ∃ D : Set M₂, IsPLCellOn 2 D (Pg e j) ∧ D ⊆ G (ends e).2 '' Bb e)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : IsPLBall 2 V)
    (R : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite R.faces]
    (hR : IsCombinatorialManifoldWithBoundary 3 R)
    {P : Set (EuclideanSpace ℝ (Fin 3))} {u : EuclideanSpace ℝ (Fin 3) → M₂}
    (hu : IsPLHomeomorphInto 3 u P) (hRP : R.space ⊆ P)
    {g : E × ℝ → EuclideanSpace ℝ (Fin 3)} (hg : IsCylindricalDiagram g V R.space)
    (hends : ∀ z ∈ V, g (z, 0) = g (z, 1))
    {D F : Set M₂} (hF : IsAnnulusOn F (Pg e i) (Pg e j))
    (hRT : u '' R.space ⊆ Tp e) (hfront : u '' frontier R.space = D ∪ F) :
    ∃ (J Q : Set (EuclideanSpace ℝ (Fin 3)))
      (f : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (p : Fin 2 → EuclideanSpace ℝ (Fin 3))
      (g' : E × ℝ → EuclideanSpace ℝ (Fin 3))
      (q : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)),
      IsPLSphere 1 J ∧ IsPLSphere 1 Q ∧ IsPLHomeomorphOn f (J ×ˢ Q) (frontier R.space) ∧
      (∀ k, p k ∈ Q) ∧ Function.Injective p ∧
      Pg e i = (u ∘ f) '' (J ×ˢ {p 0}) ∧ Pg e j = (u ∘ f) '' (J ×ˢ {p 1}) ∧
      IsCylindricalDiagram g' V R.space ∧
      (∀ z ∈ V, g' (z, 0) = g' (z, 1)) ∧
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (g' '' (V ×ˢ {1 / 2})) ∧
      q '' stdSimplexBoundary 2 ⊆ frontier R.space ∧
      g' '' (V ×ˢ {1 / 2}) ⊆ R.space ∧
      ∀ z ∈ Q, ∃ x ∈ J,
        (q '' stdSimplexBoundary 2) ∩ (f '' (J ×ˢ {z})) = {f (x, z)} ∧
        (u '' (q '' stdSimplexBoundary 2)) ∩ ((u ∘ f) '' (J ×ˢ {z})) = {u (f (x, z))} := by
  classical
  have hC := hg.isCombinatorialSolidTorus hV (by simp)
  obtain ⟨J, Q', f, p, hJ, hQ, hf, hp, hinj, hPg₀, hPg₁⟩ :=
    exists_section34_marked_filling_boundary_coordinates hprep hpack e hi hj hij hiess hjess
      hF hu hC hRP hRT hfront
  have hgen : CarriesFundamentalGroupOnto ((u ∘ f) '' (J ×ˢ {p 0})) (Sp e) := by
    rw [← hPg₀]
    exact (section34_piercing_generators_of_essential_second hprep hpack e hi hiess).1
  have hRS := hRT.trans
    ((section34_inner_tube_subset_interior_outer hprep hpack e).trans interior_subset)
  obtain ⟨B, hBfin, hBspace⟩ := hV.isPolyhedron.exists_simplicialComplex
  let _ : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ hV
  have hgB : IsCylindricalDiagram g B.space R.space := hBspace.symm ▸ hg
  have hendsB : ∀ z ∈ B.space, g (z, 0) = g (z, 1) := hBspace.symm ▸ hends
  obtain ⟨g', q, hg', hends', hq, hqfront, hqsub, hmark⟩ :=
    hu.exists_cylinder_with_marked_meridian B R hB hR hgB hendsB hRP hJ hQ hf ⟨p 0, hp 0⟩
      (section34_tubes_are_topological_solid_tori hprep hpack e).1 hRS hgen
  rw [hBspace] at hg' hends' hq hqsub
  exact ⟨J, Q', f, p, g', q, hJ, hQ, hf, hp, hinj, hPg₀, hPg₁,
    hg', hends', hq, hqfront, hqsub, hmark⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34MarkedMeridianDisk.lean ======
