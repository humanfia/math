-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/CarrierInvariance.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightStability.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightRotation.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.SphereInclusion
import Submission.DG.Topology.PiecewiseLinear.Cone
import Submission.DG.Topology.PiecewiseLinear.HeightProjection
import Submission.DG.Topology.PiecewiseLinear.HeightPerturbation
import Submission.DG.Topology.PiecewiseLinear.HeightFiber
import Submission.DG.Topology.PiecewiseLinear.HeightSubdivision
import Submission.DG.Topology.PiecewiseLinear.HeightChange

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CarrierInvariance.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Carrier

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem mapsTo_convexHull_of_mem_carrierFace
    (K L : Geometry.SimplicialComplex ℝ V) (hLK : IsSubdivision L K) {f : V → V}
    (hf : ∀ s ∈ L.faces, ∃ a : V →ᵃ[ℝ] V, EqOn f a (convexHull ℝ (s : Set V)))
    (hcarrier : ∀ v ∈ L.vertices, f v ∈ convexHull ℝ (carrierFace K v : Set V))
    {t : Finset V} (ht : t ∈ K.faces) :
    MapsTo f (convexHull ℝ (t : Set V)) (convexHull ℝ (t : Set V)) := by
  intro x hx
  obtain ⟨s, hs, hxs, hst⟩ := hLK.exists_face_subset_of_mem ht hx
  obtain ⟨a, ha⟩ := hf s hs
  have hverts : ∀ v ∈ s, a v ∈ convexHull ℝ (t : Set V) := by
    intro v hv
    have hvL : v ∈ L.vertices :=
      L.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have hvK : v ∈ K.space := hLK.space_eq.subset (L.vertices_subset_space hvL)
    have hvt := hst (subset_convexHull ℝ (s : Set V) hv)
    rw [← ha (subset_convexHull ℝ (s : Set V) hv)]
    exact convexHull_mono (Finset.coe_subset.mpr (carrierFace_subset hvK ht hvt)) (hcarrier v hvL)
  rw [ha hxs]
  exact convexHull_min (s := (s : Set V)) (t := a ⁻¹' convexHull ℝ (t : Set V)) hverts
    ((convex_convexHull ℝ (t : Set V)).affine_preimage a) hxs

theorem mapsTo_space_of_mem_carrierFace
    (K L : Geometry.SimplicialComplex ℝ V) (hLK : IsSubdivision L K) {f : V → V}
    (hf : ∀ s ∈ L.faces, ∃ a : V →ᵃ[ℝ] V, EqOn f a (convexHull ℝ (s : Set V)))
    (hcarrier : ∀ v ∈ L.vertices, f v ∈ convexHull ℝ (carrierFace K v : Set V)) :
    MapsTo f K.space K.space := by
  intro x hx
  obtain ⟨t, ht, hxt⟩ := K.mem_space_iff.mp hx
  exact K.convexHull_subset_space ht (mapsTo_convexHull_of_mem_carrierFace K L hLK hf hcarrier ht
      hxt)

end Carrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem image_space_eq_of_mem_carrierFace {n : ℕ}
    (K L : Geometry.SimplicialComplex ℝ E) (hK : IsPLSphere (n + 1) K.space)
    (hLK : IsSubdivision L K) {f : E → E} (hfcont : ContinuousOn f K.space) (hfinj : InjOn f
        K.space)
    (hf : ∀ s ∈ L.faces, ∃ a : E →ᵃ[ℝ] E, EqOn f a (convexHull ℝ (s : Set E)))
    (hcarrier : ∀ v ∈ L.vertices, f v ∈ convexHull ℝ (carrierFace K v : Set E)) :
    f '' K.space = K.space :=
  hK.image_eq_of_mapsTo hfcont hfinj (mapsTo_space_of_mem_carrierFace K L hLK hf hcarrier)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CarrierInvariance.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightStability.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem eventually_exists_isPLHomeomorphOn_preserving_sphere_move_vertices_of_unique_vertex_in_fiber
    {n : ℕ}
    (K L R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hK : IsPLSphere (n + 1) K.space) (hLK : IsSubdivision L K) (hLR : L ≤ R)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {p : E} (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p)
    {U : Set E} (hU : IsOpen U) (hRU : R.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E → E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      EqOn h id (R.vertices ∩ {x | ℓ x ≠ ℓ p}) ∧
      (∀ v ∈ R.vertices, ℓ v = ℓ p → f (h v) = f p) ∧
      ∀ s ∈ R.faces, ∃ a : E →ᵃ[ℝ] E, EqOn h a (convexHull ℝ (s : Set E)) := by
  filter_upwards [eventually_exists_isPLHomeomorphOn_move_fiber_vertices_of_unique_vertex_in_fiber K
      R ℓ hℓ hunique hU hRU hε]
    with f hf
  obtain ⟨h, hh, hclose, hfix, hfixK, hfixLevel, hlevel, hcarrier, hfaces⟩ := hf
  have hcarL : ∀ v ∈ L.vertices, h v ∈ convexHull ℝ (carrierFace K v : Set E) := by
    intro v hv
    exact openSimplex_subset_convexHull _ (hcarrier v
      ⟨hLR hv, hLK.space_eq.subset (L.vertices_subset_space hv)⟩)
  have himage : h '' K.space = K.space := image_space_eq_of_mem_carrierFace K L hK hLK
    (hh.isPiecewiseAffineOn.continuousOn.mono (subset_univ _))
    (hh.bijOn.injOn.mono (subset_univ _)) (fun s hs => hfaces s (hLR hs)) hcarL
  exact ⟨h, hh, hclose, hfix, fun v hv => hfixK ⟨hLR (hLK.singleton_mem hv), hv⟩,
    himage, hfixLevel, hlevel, hfaces⟩

theorem eventually_exists_isPLHomeomorphOn_preserving_sphere_move_vertices {n : ℕ}
    (K L R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hK : IsPLSphere (n + 1) K.space) (hLK : IsSubdivision L K) (hLR : L ≤ R)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {U : Set E} (hU : IsOpen U) (hRU : R.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E → E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      EqOn h id (R.vertices ∩ {x | ℓ x ≠ ℓ p}) ∧
      (∀ v ∈ R.vertices, ℓ v = ℓ p → f (h v) = f p) ∧
      ∀ s ∈ R.faces, ∃ a : E →ᵃ[ℝ] E, EqOn h a (convexHull ℝ (s : Set E)) :=
  eventually_exists_isPLHomeomorphOn_preserving_sphere_move_vertices_of_unique_vertex_in_fiber
    K L R hK hLK hLR ℓ hℓ (fun _ hv h => hinj hv hp h) hU hRU hε

theorem eventually_exists_isPLHomeomorphOn_preserving_sphere_move_fiber {n : ℕ}
    (K L R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hK : IsPLSphere (n + 1) K.space) (hLK : IsSubdivision L K) (hLR : L ≤ R)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {U : Set E} (hU : IsOpen U) (hRU : R.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E → E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      (∀ s ∈ R.faces, (∀ v ∈ s, ℓ v = ℓ p) →
        MapsTo h (convexHull ℝ (s : Set E)) {x | f x = f p}) ∧
      ∀ s ∈ R.faces, ∃ a : E →ᵃ[ℝ] E, EqOn h a (convexHull ℝ (s : Set E)) := by
  filter_upwards [eventually_exists_isPLHomeomorphOn_preserving_sphere_move_vertices
    K L R hK hLK hLR ℓ hℓ hinj hp hU hRU hε] with f hf
  obtain ⟨h, hh, hclose, hfix, hfixK, himage, -, hlevel, hfaces⟩ := hf
  refine ⟨h, hh, hclose, hfix, hfixK, himage, ?_, hfaces⟩
  intro s hs hslevel x hx
  obtain ⟨a, ha⟩ := hfaces s hs
  rw [ha hx]
  have hverts : (s : Set E) ⊆ a ⁻¹' {y | f y = f p} := by
    intro v hv
    change f (a v) = f p
    rw [← ha (subset_convexHull ℝ _ hv)]
    exact hlevel v (R.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty
        v))
      (hslevel v hv)
  exact convexHull_min hverts
    (((convex_singleton (f p)).linear_preimage f.toLinearMap).affine_preimage a) hx

theorem
    eventually_exists_isPLHomeomorphOn_sphere_height_of_subdivision {n : ℕ}
    (K L R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hK : IsPLSphere (n + 1) K.space) (hLK : IsSubdivision L K) (hLR : L ≤ R)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {p : E} (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) (hp : p ∈
        K.vertices)
    (hside : ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x})
    {U : Set E} (hU : IsOpen U) (hRU : R.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E → E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      ∀ x ∈ R.space, ℓ x = ℓ p ↔ f (h x) = f p := by
  have hRfin : R.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite R.faces)
  have hpR : p ∈ R.vertices := hLR (hLK.singleton_mem hp)
  filter_upwards
      [eventually_exists_isPLHomeomorphOn_preserving_sphere_move_vertices_of_unique_vertex_in_fiber
    K L R hK hLK hLR ℓ hℓ hunique hU hRU hε, eventually_preserves_strict_order hRfin ℓ]
    with f hf horder
  obtain ⟨h, hh, hclose, hfix, hfixK, himage, hfixLevel, hlevel, hfaces⟩ := hf
  refine ⟨h, hh, hclose, hfix, hfixK, himage, ?_⟩
  have hverts : ∀ v ∈ R.vertices, (ℓ v ≤ ℓ p → f (h v) ≤ f p) ∧
      (ℓ p ≤ ℓ v → f p ≤ f (h v)) ∧ (ℓ v = ℓ p ↔ f (h v) = f p) := by
    intro v hv
    rcases lt_trichotomy (ℓ v) (ℓ p) with hlt | heq | hgt
    · have hfv : f (h v) < f p := by
        rw [hfixLevel ⟨hv, hlt.ne⟩]
        exact horder v hv p hpR hlt
      exact ⟨fun _ => hfv.le, fun hle => (not_le_of_gt hlt hle).elim,
        iff_of_false hlt.ne hfv.ne⟩
    · have hfv := hlevel v hv heq
      exact ⟨fun _ => hfv.le, fun _ => hfv.ge, iff_of_true heq hfv⟩
    · have hfv : f p < f (h v) := by
        rw [hfixLevel ⟨hv, hgt.ne'⟩]
        exact horder p hpR v hv hgt
      exact ⟨fun hle => (not_le_of_gt hgt hle).elim, fun _ => hfv.le,
        iff_of_false hgt.ne' hfv.ne'⟩
  exact fun x hx => eq_height_iff_of_affine_on_faces R ℓ.toLinearMap.toAffineMap
    f.toLinearMap.toAffineMap (ℓ p) (f p) hfaces hside hverts hx

theorem eventually_exists_isPLHomeomorphOn_preserving_sphere_eq_height_of_subdivision {n : ℕ}
    (K L R : Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (hK : IsPLSphere (n + 1) K.space) (hLK : IsSubdivision L K) (hLR : L ≤ R)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    (hside : ∀ s ∈ R.faces, convexHull ℝ (s : Set E) ⊆ {x | ℓ x ≤ ℓ p} ∨
      convexHull ℝ (s : Set E) ⊆ {x | ℓ p ≤ ℓ x})
    {U : Set E} (hU : IsOpen U) (hRU : R.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E → E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      ∀ x ∈ R.space, ℓ x = ℓ p ↔ f (h x) = f p :=
  eventually_exists_isPLHomeomorphOn_sphere_height_of_subdivision
    K L R hK hLK hLR ℓ hℓ (fun _ hv h => hinj hv hp h) hp hside hU hRU hε

theorem
    eventually_exists_isPLHomeomorphOn_sphere_height_on_polyhedron {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {p : E} (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) (hp : p ∈
        K.vertices)
    {D U : Set E} (hD : IsPolyhedron D) (hU : IsOpen U) (hKU : K.space ⊆ U) (hDU : D ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E → E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      ∀ x ∈ K.space ∪ D, ℓ x = ℓ p ↔ f (h x) = f p := by
  obtain ⟨R, hRfin, hRspace, hRK, -, hside⟩ :=
    exists_triangulation_union_with_halfSpace_faces K hD ℓ.toLinearMap.toAffineMap (ℓ p)
  let _ : Finite R.faces := hRfin.to_subtype
  have hRU : R.space ⊆ U := hRspace.subset.trans (union_subset hKU hDU)
  simpa only [hRspace] using
    eventually_exists_isPLHomeomorphOn_sphere_height_of_subdivision
      K (restrict R K.space) R hK hRK (restrict_faces_subset R K.space)
      ℓ hℓ hunique hp hside hU hRU hε

theorem eventually_exists_isPLHomeomorphOn_preserving_sphere_eq_height_on_polyhedron {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {D U : Set E} (hD : IsPolyhedron D) (hU : IsOpen U) (hKU : K.space ⊆ U) (hDU : D ⊆ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E → E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      ∀ x ∈ K.space ∪ D, ℓ x = ℓ p ↔ f (h x) = f p :=
  eventually_exists_isPLHomeomorphOn_sphere_height_on_polyhedron
    K hK ℓ hℓ (fun _ hv h => hinj hv hp h) hp hD hU hKU hDU hε

theorem eventually_exists_homeomorph_preserving_sphere_image_fiber_of_unique_vertex_in_fiber {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {p : E} (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) (hp : p ∈
        K.vertices)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E ≃ₜ E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      h '' (K.space ∩ {x | ℓ x = ℓ p}) = K.space ∩ {x | f x = f p} ∧
      ∀ᶠ y in 𝓝 p, y ∈ h '' {x | ℓ x = ℓ p} ↔ f y = f p := by
  obtain ⟨D, hD, hDU, hDp⟩ :=
    exists_isHPolytope_subset_mem_nhds (hU.mem_nhds (hKU (K.vertices_subset_space hp)))
  filter_upwards
      [eventually_exists_isPLHomeomorphOn_sphere_height_on_polyhedron
    K hK ℓ hℓ hunique hp hD.isPolyhedron hU hKU hDU hε] with f hf
  obtain ⟨g, hg, hclose, hfix, hfixK, himage, hlevel⟩ := hf
  let h := (Homeomorph.Set.univ E).symm.trans (hg.homeomorph.trans (Homeomorph.Set.univ E))
  have hhp : h p = p := hfixK hp
  have hsp : h.symm p = p := h.injective ((h.apply_symm_apply p).trans hhp.symm)
  have hfiber : h '' (K.space ∩ {x | ℓ x = ℓ p}) = K.space ∩ {x | f x = f p} := by
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hxK, hxlevel⟩, rfl⟩
      exact ⟨himage.subset (mem_image_of_mem g hxK), (hlevel x (Or.inl hxK)).mp hxlevel⟩
    · rintro y ⟨hyK, hylevel⟩
      obtain ⟨x, hxK, hxy⟩ := himage.symm.subset hyK
      exact ⟨x, ⟨hxK, (hlevel x (Or.inl hxK)).mpr (by rwa [hxy])⟩, hxy⟩
  refine ⟨h, hg, hclose, hfix, hfixK, himage, hfiber, ?_⟩
  have hnear : ∀ᶠ y in 𝓝 p, h.symm y ∈ D :=
    h.symm.continuous.continuousAt.tendsto.eventually (by rwa [hsp])
  filter_upwards [hnear] with y hy
  have himageplane : y ∈ h '' {x | ℓ x = ℓ p} ↔ ℓ (h.symm y) = ℓ p := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [h.symm_apply_apply, mem_ofPred_eq] using hx
    · intro hy'
      exact ⟨h.symm y, hy', h.apply_symm_apply y⟩
  rw [himageplane, hlevel (h.symm y) (Or.inr hy)]
  change f (h (h.symm y)) = f p ↔ f y = f p
  rw [h.apply_symm_apply]

theorem eventually_exists_homeomorph_preserving_sphere_image_fiber {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices)
    {U : Set E} (hU : IsOpen U) (hKU : K.space ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∃ h : E ≃ₜ E,
      IsPLHomeomorphOn h univ univ ∧ (∀ x, dist (h x) x < ε) ∧ EqOn h id Uᶜ ∧
      EqOn h id K.vertices ∧ h '' K.space = K.space ∧
      h '' (K.space ∩ {x | ℓ x = ℓ p}) = K.space ∩ {x | f x = f p} ∧
      ∀ᶠ y in 𝓝 p, y ∈ h '' {x | ℓ x = ℓ p} ↔ f y = f p :=
  eventually_exists_homeomorph_preserving_sphere_image_fiber_of_unique_vertex_in_fiber
    K hK ℓ hℓ (fun _ hv h => hinj hv hp h) hp hU hKU hε

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightStability.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightRotation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem
    eventually_mem_heightSingularPoints_iff_and_encard_levelPolygons_eq_of_unique_vertex_in_fiber {n
    : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {p : E} (hunique : ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) (hp : p ∈
        K.vertices) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      (p ∈ heightSingularPoints K.space f ↔ p ∈ heightSingularPoints K.space ℓ) ∧
      (levelPolygons K.space f (f p)).encard = (levelPolygons K.space ℓ (ℓ p)).encard := by
  filter_upwards
      [eventually_exists_homeomorph_preserving_sphere_image_fiber_of_unique_vertex_in_fiber
    K hK ℓ hℓ hunique hp isOpen_univ (subset_univ _) zero_lt_one] with f hf
  obtain ⟨h, hh, -, -, hfix, himage, hfiber, hplane⟩ := hf
  have hhp : h p = p := hfix hp
  have hcross : HasPLCrossingAt K.space {x | ℓ x = ℓ p} p ↔
      HasPLCrossingAt K.space {x | f x = f p} p := by
    have htransport := hasPLCrossingAt_image_homeomorph_iff
      (A := K.space) (B := {x | ℓ x = ℓ p}) (x := p) h hh
    rw [himage, hhp] at htransport
    refine htransport.symm.trans ⟨fun hc => ?_, fun hc => ?_⟩
    · exact hc.congr (Filter.Eventually.of_forall fun _ => Iff.rfl) hplane
    · exact hc.congr (Filter.Eventually.of_forall fun _ => Iff.rfl)
        (hplane.mono fun _ hy => hy.symm)
  have hisolated : {p} ∈ 𝓝[K.space ∩ {x | f x = f p}] p ↔
      {p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p := by
    have htransport : {h p} ∈ 𝓝[h '' (K.space ∩ {x | ℓ x = ℓ p})] (h p) ↔
        {p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p := by
      rw [← h.isEmbedding.map_nhdsWithin_eq]
      change h ⁻¹' {h p} ∈ 𝓝[K.space ∩ {x | ℓ x = ℓ p}] p ↔ _
      have hpre : h ⁻¹' {h p} = {p} := by
        ext x
        exact h.injective.eq_iff
      rw [hpre]
    simpa only [hfiber, hhp] using htransport
  refine ⟨?_, encard_levelPolygons_eq_of_image_fiber h hh hfiber⟩
  change (p ∈ K.space ∧ ¬ HasPLCrossingAt K.space {x | f x = f p} p ∧ _) ↔
    (p ∈ K.space ∧ ¬ HasPLCrossingAt K.space {x | ℓ x = ℓ p} p ∧ _)
  rw [← hcross, hisolated]

theorem eventually_mem_heightSingularPoints_iff_and_encard_levelPolygons_eq {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ K.vertices) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      (p ∈ heightSingularPoints K.space f ↔ p ∈ heightSingularPoints K.space ℓ) ∧
      (levelPolygons K.space f (f p)).encard = (levelPolygons K.space ℓ (ℓ p)).encard :=
  eventually_mem_heightSingularPoints_iff_and_encard_levelPolygons_eq_of_unique_vertex_in_fiber
    K hK ℓ hℓ (fun _ hv h => hinj hv hp h) hp

theorem eventually_heightSingularPoints_inter_eq_and_levelPolygons_encard_eq {n : ℕ}
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere (n + 1) K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {A : Set E} (hA : A ⊆ K.vertices)
    (hunique : ∀ p ∈ A, ∀ v ∈ K.vertices, ℓ v = ℓ p → v = p) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ,
      heightSingularPoints K.space f ∩ A = heightSingularPoints K.space ℓ ∩ A ∧
      ∀ p ∈ A, (levelPolygons K.space f (f p)).encard = (levelPolygons K.space ℓ (ℓ p)).encard := by
  have hAfin : A.Finite :=
    (Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)).subset hA
  have hall : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ p ∈ A,
      (p ∈ heightSingularPoints K.space f ↔ p ∈ heightSingularPoints K.space ℓ) ∧
      (levelPolygons K.space f (f p)).encard = (levelPolygons K.space ℓ (ℓ p)).encard := by
    rw [hAfin.eventually_all]
    exact fun p hp =>
      eventually_mem_heightSingularPoints_iff_and_encard_levelPolygons_eq_of_unique_vertex_in_fiber
        K hK ℓ hℓ (hunique p hp) (hA hp)
  filter_upwards [hall] with f hf
  refine ⟨?_, fun p hp => (hf p hp).2⟩
  ext p
  exact ⟨fun hp => ⟨(hf p hp.2).1.mp hp.1, hp.2⟩,
    fun hp => ⟨(hf p hp.2).1.mpr hp.1, hp.2⟩⟩

theorem eventually_heightSingularPoints_eq_and_levelPolygons_encard_eq
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, heightSingularPoints K.space f = heightSingularPoints K.space ℓ ∧
      ∀ p ∈ K.vertices,
        (levelPolygons K.space f (f p)).encard = (levelPolygons K.space ℓ (ℓ p)).encard := by
  have hV : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  have hvertices : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, ∀ p ∈ K.vertices,
      (p ∈ heightSingularPoints K.space f ↔ p ∈ heightSingularPoints K.space ℓ) ∧
      (levelPolygons K.space f (f p)).encard = (levelPolygons K.space ℓ (ℓ p)).encard := by
    rw [hV.eventually_all]
    exact fun p hp => eventually_mem_heightSingularPoints_iff_and_encard_levelPolygons_eq K hK ℓ hℓ
        hinj hp
  have hne : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f ≠ 0 := isOpen_compl_singleton.mem_nhds hℓ
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hKman := hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
  have hsing := heightSingularPoints_subset_vertices K hKman hdimE ℓ.toLinearMap hlinear hinj
  filter_upwards [hvertices, hne, eventually_preserves_strict_order hV ℓ] with f hf hfne horder
  have hfinj : InjOn f K.vertices := by
    intro x hx y hy hxy
    rcases lt_trichotomy (ℓ x) (ℓ y) with hlt | heq | hgt
    · exact ((horder x hx y hy hlt).ne hxy).elim
    · exact hinj hx hy heq
    · exact ((horder y hy x hx hgt).ne hxy.symm).elim
  have hflinear : f.toLinearMap ≠ 0 := by
    intro hz
    apply hfne
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hfsing := heightSingularPoints_subset_vertices K hKman hdimE f.toLinearMap hflinear hfinj
  refine ⟨?_, fun p hp => (hf p hp).2⟩
  ext p
  by_cases hp : p ∈ K.vertices
  · exact (hf p hp).1
  · exact iff_of_false (fun hs => hp (hfsing hs)) (fun hs => hp (hsing hs))

theorem eventually_heightIndex_eq (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLSphere 2 K.space) (hdimE : Module.finrank ℝ E = 3)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices) :
    ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, heightIndex K.space f = heightIndex K.space ℓ := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hsing := heightSingularPoints_subset_vertices K
    hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hdimE ℓ.toLinearMap hlinear hinj
  filter_upwards [eventually_heightSingularPoints_eq_and_levelPolygons_encard_eq K hK hdimE ℓ hℓ
      hinj]
    with f hf
  let e : heightSingularPoints K.space ℓ ≃ heightSingularPoints K.space f := Set.equivOfEq
      hf.1.symm
  unfold heightIndex
  rw [← e.tsum_eq]
  apply tsum_congr
  intro p
  change (levelPolygons K.space f (f p)).encard - 1 = (levelPolygons K.space ℓ (ℓ p)).encard - 1
  rw [hf.2 p (hsing p.property)]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightRotation.lean ======
