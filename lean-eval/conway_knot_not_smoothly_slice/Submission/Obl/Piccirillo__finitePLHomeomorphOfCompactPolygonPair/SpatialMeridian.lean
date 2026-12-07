import Submission.Lib.PolyhedralPairs
import Submission.Lib.PolyhedralTorus
import Submission.Lib.RelativeDiskApproximation
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts
import LeanPool.ClassificationOfSurfaces.Moise.PlaneComplex

open Set Function Topology Filter Geometry LeanEval.KnotTheory
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane IsTriangle)
open Submission.Lib.PolyhedralPairs (solid)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (ChartFormulas compactImageChart)
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskModel.Meridian
noncomputable section

-- Plane version of the midsection coordinates from same-tree o022, x0075,
-- x0048 commit 6d2d550, MeridianParameters.lean.
def interpolateVertices {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : AffineBasis ι ℝ E) (v : ι → F) : E →ᵃ[ℝ] F :=
  ∑ i, ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (v i)).toAffineMap.comp (a.coord i)

theorem interpolate_vertex {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : AffineBasis ι ℝ E) (v : ι → F) (j : ι) : interpolateVertices a v (a j) = v j := by
  classical
  simp [interpolateVertices,AffineBasis.coord_apply,ite_smul]

private def sectionVertex (b : AffineBasis (Fin 4) ℝ R3) : Fin 3 → R3 :=
  ![midpoint ℝ (b 0) (b 1),b 2,b 3]

private def sectionWeight (a : AffineBasis (Fin 3) ℝ Plane) : Fin 4 → Plane →ᵃ[ℝ] ℝ :=
  ![(1 / 2 : ℝ) • a.coord 0,(1 / 2 : ℝ) • a.coord 0,a.coord 1,a.coord 2]

private theorem section_coordinate (a : AffineBasis (Fin 3) ℝ Plane) (b : AffineBasis (Fin 4) ℝ R3)
    (i : Fin 4) : (b.coord i).comp (interpolateVertices a (sectionVertex b)) = sectionWeight a i := by
  classical
  apply AffineMap.ext_on a.tot
  rintro _ ⟨j,rfl⟩
  rw [AffineMap.comp_apply,interpolate_vertex]
  fin_cases i <;> fin_cases j <;>
    simp [sectionVertex,sectionWeight,AffineMap.map_midpoint] <;>
    norm_num [midpoint_eq_smul_add]

/-- Affine plane coordinates for the midsection of a tetrahedron.
The frontier in the plane corresponds to the three edges on the boundary of the solid. -/
theorem marked_midsection_coordinates (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) :
    ∃ (a : AffineBasis (Fin 3) ℝ Plane) (m : Plane →ᵃ[ℝ] R3), Injective m ∧ (∀ i : Fin 3, m (a i) = (![midpoint ℝ (t 0) (t 1),t 2,t 3] : Fin 3 → R3) i) ∧
      m '' convexHull ℝ (range a) = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) ∧
      ∀ z ∈ convexHull ℝ (range a),
        (m z ∈ interior (solid t) ↔ z ∈ interior (convexHull ℝ (range a))) ∧
        (m z ∈ frontier (solid t) ↔ z ∈ frontier (convexHull ℝ (range a))) := by
  classical
  let b : AffineBasis (Fin 4) ℝ R3 :=
    ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨a⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin 3) (k := ℝ) (P := Plane) (by simp)
  let m := interpolateVertices a (sectionVertex b)
  have coord (i : Fin 4) (z : Plane) : b.coord i (m z) = sectionWeight a i z :=
    DFunLike.congr_fun (section_coordinate a b i) z
  have inject : Injective m := by
    intro x y he
    apply a.ext_elem
    intro j
    have h (i : Fin 4) := (coord i x).symm.trans ((congrArg (b.coord i) he).trans (coord i y))
    fin_cases j
    · have h₀ := h 0
      change (1 / 2 : ℝ) * a.coord 0 x = (1 / 2 : ℝ) * a.coord 0 y at h₀
      change a.coord 0 x = a.coord 0 y
      linarith
    · exact h 2
    · exact h 3
  have img : m '' range a = {midpoint ℝ (t 0) (t 1),t 2,t 3} := by
    rw [← range_comp]
    have h : m ∘ a = sectionVertex b := funext (interpolate_vertex a _)
    rw [h]
    change range ![midpoint ℝ (t 0) (t 1),t 2,t 3] = _
    ext x
    simp [Matrix.range_cons,or_comm,or_left_comm,or_assoc]
  have inside (z : Plane) : m z ∈ interior (solid t) ↔ z ∈ interior (convexHull ℝ (range a)) := by
    change m z ∈ interior (convexHull ℝ (range b)) ↔ _
    rw [b.interior_convexHull,a.interior_convexHull]
    change (∀ i, 0 < b.coord i (m z)) ↔ ∀ j, 0 < a.coord j z
    simp_rw [coord]
    simp [Fin.forall_fin_succ,sectionWeight]
  refine ⟨a,m,inject,interpolate_vertex a (sectionVertex b),(m.image_convexHull _).trans (congrArg (convexHull ℝ) img),fun z hz => ⟨inside z,?_⟩⟩
  have mt : m z ∈ solid t := by
    change m z ∈ convexHull ℝ (range b)
    rw [b.convexHull_eq_nonneg_coord]
    have ha : ∀ j, 0 ≤ a.coord j z := (congrArg (z ∈ ·) a.convexHull_eq_nonneg_coord).mp hz
    change ∀ i, 0 ≤ b.coord i (m z)
    intro i
    rw [coord]
    fin_cases i
    · exact mul_nonneg (by norm_num) (ha 0)
    · exact mul_nonneg (by norm_num) (ha 0)
    · exact ha 1
    · exact ha 2
  have ct := ((finite_range t).isCompact_convexHull ℝ).isClosed
  have ca := ((finite_range a).isCompact_convexHull ℝ).isClosed
  change m z ∈ frontier (convexHull ℝ (range t)) ↔ _
  rw [ct.frontier_eq, ca.frontier_eq]
  change (m z ∈ solid t ∧ m z ∉ interior (solid t)) ↔
    z ∈ convexHull ℝ (range a) ∧ z ∉ interior (convexHull ℝ (range a))
  rw [inside]
  simp [mt,hz]


theorem tetrahedron_meridian_chart (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) :
    ∃ (a : AffineBasis (Fin 3) ℝ Plane) (m : Plane →ᵃ[ℝ] R3), Injective m ∧
      m '' convexHull ℝ (range a) = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3) ∧
      ∀ z ∈ convexHull ℝ (range a),
        (m z ∈ interior (solid t) ↔ z ∈ interior (convexHull ℝ (range a))) ∧
        (m z ∈ frontier (solid t) ↔ z ∈ frontier (convexHull ℝ (range a))) := by
  obtain ⟨b,m,im,_,h,sides⟩ := marked_midsection_coordinates t ind
  exact ⟨b,m,im,h,sides⟩


theorem affine_retraction (m : Plane →ᵃ[ℝ] R3) (im : Injective m) :
    ∃ n : R3 →ᵃ[ℝ] Plane, LeftInverse n m := by
  let L := m.linear.leftInverse
  let n := L.toAffineMap - AffineMap.const ℝ R3 (L (m 0))
  refine ⟨n,fun z => ?_⟩
  change L (m z) - L (m 0) = z
  have hz := m.linear_apply_vsub z 0
  simp only [vsub_eq_sub,sub_zero] at hz
  rw [← map_sub,← hz]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (m.linear_injective_iff.mpr im)) z

/-- Intrinsic triangulated disks with a finite affine marking on their rims. -/
abbrev PlanarRepair := ∀ (K : SimplicialComplex ℝ R3), K.faces.Finite →
  ∀ {C : Set Plane}, IsTriangle C → ∀ (e : C ≃ₜ K.space) (F : Finset (Plane →ᵃ[ℝ] R3)),
  (∀ x : C, x.val ∈ frontier C → ∃ A ∈ F, (e x).val = A x.val) →
  ∃ d : C ≃ₜ K.space, (∀ x : C, x.val ∈ frontier C → (d x).val = (e x).val) ∧ ChartFormulas d

/-- Transfer a relative planar chart through affine coordinates on any
flat triangle in three-space. -/
theorem repair_affine_chart (straighten : PlanarRepair) (b : AffineBasis (Fin 3) ℝ Plane)
    (m : Plane →ᵃ[ℝ] R3) (im : Injective m) {D R : Set R3}
    (cells : m '' convexHull ℝ (range b) = D) (rim : m '' frontier (convexHull ℝ (range b)) = R)
    (K : SimplicialComplex ℝ R3) (finite : K.faces.Finite) (e : D ≃ₜ K.space)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (form : ∀ x : D, x.val ∈ R → ∃ A ∈ F, (e x).val = A x.val) :
    ∃ d : D ≃ₜ K.space, Submission.Lib.PolyhedralTorus.HasAffineFormulas d D ∧
      ∀ x : D, x.val ∈ R → d x = e x := by
  classical
  let C := convexHull ℝ (range b)
  have cc : IsCompact C := (finite_range b).isCompact_convexHull ℝ
  let p := compactImageChart cc m m.continuous_of_finiteDimensional.continuousOn im.injOn cells
  have value (z : C) : (p z).val = m z := rfl
  have side (z : C) : (p z).val ∈ R ↔ z.val ∈ frontier C := by
    rw [value,← rim,im.mem_set_image]
  obtain ⟨d,agree,formulas⟩ := straighten K finite ⟨b,b.ind,rfl⟩ (p.trans e)
    (F.image (fun A => A.comp m)) (fun z hz => by
      obtain ⟨A,memA,eq⟩ := form (p z) ((side z).mpr hz)
      exact ⟨A.comp m,Finset.mem_image_of_mem _ memA,eq⟩)
  obtain ⟨n,left⟩ := affine_retraction m im
  have inv (x : D) : n x.val = (p.symm x).val := by
    rw [← left (p.symm x).val,← value,p.apply_symm_apply]
  obtain ⟨G,chooseG⟩ := formulas
  refine ⟨p.symm.trans d,⟨G.image (fun A => A.comp n),?_⟩,?_⟩
  · intro x _
    obtain ⟨A,memA,eq⟩ := chooseG (p.symm x)
    exact ⟨A.comp n,Finset.mem_image_of_mem _ memA,eq.trans (congrArg A (inv x).symm)⟩
  · intro x hx
    apply Subtype.ext
    have hp := (side (p.symm x)).mp (by simpa using hx)
    exact (agree _ hp).trans (congrArg (fun y : D => (e y).val) (p.apply_symm_apply x))

/-- Turning a finite triangulation of the proper marked disk into an ambient
affine disk chart preserves both the parametrized rim and the open side. -/
theorem mark_spatial_meridian
    (straighten : PlanarRepair)
    (t : Fin 4 → R3) (ind : AffineIndependent ℝ t) (h : R3 ≃ₜ R3) (D : Set R3)
    (mid : D = convexHull ℝ ({midpoint ℝ (t 0) (t 1),t 2,t 3} : Set R3))
    (localMaps : ∀ x ∈ D ∩ frontier (solid t), ∃ F : Finset (R3 →ᵃ[ℝ] R3),
      ∀ᶠ y in 𝓝 x, ∃ A ∈ F, h y = A y) (K : SimplicialComplex ℝ R3) (finite : K.faces.Finite)
    (e : D ≃ₜ K.space) (edge : ∀ x : D, x.val ∈ frontier (solid t) → (e x).val = h x.val)
    (inside : ∀ x : D, x.val ∉ frontier (solid t) → (e x).val ∈ h '' interior (solid t)) :
    ∃ d : D ≃ₜ K.space, Submission.Lib.PolyhedralTorus.HasAffineFormulas d D ∧
      (∀ x : D, x.val ∈ frontier (solid t) → (d x).val = h x.val) ∧
      ∀ x : D, x.val ∉ frontier (solid t) → (d x).val ∈ h '' interior (solid t) := by
  classical
  obtain ⟨b,m,im,image,position⟩ := tetrahedron_meridian_chart t ind
  let C := convexHull ℝ (range b)
  have mc : m '' C = D := image.trans mid.symm
  have cc : IsCompact C := (finite_range b).isCompact_convexHull ℝ
  have rim : m '' frontier C = D ∩ frontier (solid t) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      have zs := cc.isClosed.frontier_subset hz
      exact ⟨mc ▸ mem_image_of_mem m zs,(position z zs).2.mpr hz⟩
    · rintro ⟨hd,hs⟩
      obtain ⟨z,hz,rfl⟩ := mc.symm ▸ hd
      exact ⟨z,(position z hz).2.mp hs,rfl⟩
  have cd : IsCompact D := mc ▸ cc.image m.continuous_of_finiteDimensional
  obtain ⟨F,chooseF⟩ := Submission.Lib.RelativeDiskApproximation.formulas_of_compact_germs
    (cd.inter_right isClosed_frontier) localMaps
  obtain ⟨r,pl,fixed⟩ := repair_affine_chart straighten b m im mc rim K finite e F (fun x hx => by
    obtain ⟨A,memA,eq⟩ := chooseF _ hx
    exact ⟨A,memA,(edge x hx.2).trans eq⟩)
  have onRim (x : D) (hx : x.val ∈ frontier (solid t)) := fixed x ⟨x.property,hx⟩
  refine ⟨r,pl,fun x hx => (congrArg Subtype.val (onRim x hx)).trans (edge x hx),?_⟩
  intro x hx
  let y := e.symm (r x)
  have hy : y.val ∉ frontier (solid t) := by
    intro byRim
    have ry : r y = r x := (onRim y byRim).trans (e.apply_symm_apply _)
    exact hx (r.injective ry ▸ byRim)
  exact (e.apply_symm_apply (r x)) ▸ inside y hy

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskModel.Meridian
