-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ConvexLevelSet.lean, DifferentialGeometry/Topology/PiecewiseLinear/PolytopeSection.lean, DifferentialGeometry/Topology/PiecewiseLinear/SimplexSection.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.PiecewiseLinear.ConvexPolytope
import Submission.DG.Topology.PiecewiseLinear.FiberCoordinates
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.SimplexAffine
import Submission.DG.Topology.PiecewiseLinear.GeneralPosition
import Submission.DG.Topology.PiecewiseLinear.HeightIndex

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ConvexLevelSet.lean ======
section


open Set

namespace DifferentialGeometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_mem_interior_fiber_of_convex {C : Set E} (hC : Convex ℝ C)
    (hinter : (interior C).Nonempty) {f : E → ℝ} (hf : Continuous f) {r : ℝ}
    (hbelow : ∃ x ∈ C, f x < r) (habove : ∃ y ∈ C, r < f y) :
    ∃ x ∈ interior C, f x = r := by
  have hdense : C ⊆ closure (interior C) := by
    rw [hC.closure_interior_eq_closure_of_nonempty_interior hinter]
    exact subset_closure
  obtain ⟨x, hx, hxr⟩ := hbelow
  obtain ⟨y, hy, hry⟩ := habove
  obtain ⟨u, hu, hur⟩ :=
    (closure_inter_open_nonempty_iff (isOpen_lt hf continuous_const)).mp ⟨x, hdense hx, hxr⟩
  obtain ⟨v, hv, hrv⟩ :=
    (closure_inter_open_nonempty_iff (isOpen_lt continuous_const hf)).mp ⟨y, hdense hy, hry⟩
  exact hC.interior.isPreconnected.intermediate_value hu hv hf.continuousOn ⟨hur.le, hrv.le⟩

theorem exists_mem_interior_preimage_Ioo_of_convex {C : Set E} (hC : Convex ℝ C)
    (hinter : (interior C).Nonempty) {f : E → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hbelow : ∃ x ∈ C, f x < b) (habove : ∃ y ∈ C, a < f y) :
    ∃ x ∈ interior C, f x ∈ Ioo a b := by
  have hpoint : (C ∩ f ⁻¹' Ioo a b).Nonempty := by
    obtain ⟨x, hx, hxb⟩ := hbelow
    by_cases hax : a < f x
    · exact ⟨x, hx, hax, hxb⟩
    obtain ⟨y, hy, hay⟩ := habove
    by_cases hyb : f y < b
    · exact ⟨y, hy, hay, hyb⟩
    obtain ⟨z, hz, hzm⟩ := hC.isPreconnected.intermediate_value hx hy hf.continuousOn
      (show (a + b) / 2 ∈ Icc (f x) (f y) by constructor <;> linarith)
    exact ⟨z, hz, by change a < f z ∧ f z < b; rw [hzm]; constructor <;> linarith⟩
  have hdense : C ⊆ closure (interior C) := by
    rw [hC.closure_interior_eq_closure_of_nonempty_interior hinter]
    exact subset_closure
  exact (closure_inter_open_nonempty_iff (isOpen_Ioo.preimage hf)).mp
    (hpoint.mono (inter_subset_inter_left _ hdense))
end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/ConvexLevelSet.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PolytopeSection.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem IsHPolytope.preimage_affineMap_of_injective {P : Set F} (hP : IsHPolytope P)
    (A : E →ᵃ[ℝ] F) (hA : Function.Injective A) : IsHPolytope (A ⁻¹' P) := by
  obtain ⟨ι, hι, l, c, hrepr⟩ := hP.2
  let _ : Finite ι := hι
  have hlinear : Function.Injective A.linear := A.linear_injective_iff.mpr hA
  have hemb : IsClosedEmbedding A := by
    have h := (Homeomorph.addRight (A 0)).isClosedEmbedding.comp
      (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hlinear))
    convert h using 1
    ext x
    change A x = A.linear x + A 0
    simpa using A.map_vadd 0 x
  refine ⟨hemb.isCompact_preimage hP.isCompact, ι, inferInstance,
    fun i => (l i).comp A.linear, fun i => c i - l i (A 0), ?_⟩
  ext x
  have hAx : A x = A.linear x + A 0 := by simpa using A.map_vadd 0 x
  simp only [mem_preimage, hrepr, mem_ofPred_eq, LinearMap.comp_apply, hAx, map_add]
  exact forall_congr' fun i => le_sub_iff_add_le.symm

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_fiber {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {C : Set E} (hC : IsHPolytope C)
    (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hinter : (interior C ∩ {x | ℓ x = r}).Nonempty) :
    IsPLBall n (C ∩ {x | ℓ x = r}) := by
  obtain ⟨e, π, hleft, hfixed, hheight⟩ := exists_affine_coordinates_of_linear_fiber hn ℓ hℓ r
  have hQ : IsHPolytope (e ⁻¹' C) := hC.preimage_affineMap_of_injective e hleft.injective
  obtain ⟨x, hx, hxr⟩ := hinter
  have hxQ : π x ∈ interior (e ⁻¹' C) :=
    preimage_interior_subset_interior_preimage e.continuous_of_finiteDimensional
      (by change e (π x) ∈ interior C; rwa [(hfixed x).mpr hxr])
  have hball : IsPLBall n (e ⁻¹' C) := by simpa using hQ.isPLBall ⟨π x, hxQ⟩
  apply hball.of_isPLHomeomorphOn
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ.isPolyhedron
    ((isPiecewiseAffineOn_of_affine e isOpen_univ).mono_of_isPolyhedron hQ.isPolyhedron
      (subset_univ _))
  refine ⟨fun y hy => ⟨hy, hheight y⟩, hleft.injective.injOn, ?_⟩
  rintro y ⟨hy, hyr⟩
  exact ⟨π y, by change e (π y) ∈ C; rwa [(hfixed y).mpr hyr], (hfixed y).mpr hyr⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_slab {C : Set E} (hC : IsHPolytope C)
    (a : E →ᵃ[ℝ] ℝ) {r s : ℝ}
    (hinter : (interior C ∩ {x | r < a x ∧ a x < s}).Nonempty) :
    IsPLBall (Module.finrank ℝ E) (C ∩ {x | r ≤ a x ∧ a x ≤ s}) := by
  have hpoly : IsHPolytope (C ∩ {x | r ≤ a x ∧ a x ≤ s}) :=
    hC.inter_preimage isHPolytope_Icc a
  apply hpoly.isPLBall
  obtain ⟨x, hx, hr, hs⟩ := hinter
  refine ⟨x, ?_⟩
  rw [interior_inter]
  refine ⟨hx, ?_⟩
  have ho : IsOpen {y | r < a y ∧ a y < s} :=
    (isOpen_lt continuous_const a.continuous_of_finiteDimensional).inter
      (isOpen_lt a.continuous_of_finiteDimensional continuous_const)
  have hsub : {y | r < a y ∧ a y < s} ⊆ {y | r ≤ a y ∧ a y ≤ s} :=
    fun _ hy => ⟨hy.1.le, hy.2.le⟩
  apply interior_mono hsub
  rw [ho.interior_eq]
  exact ⟨hr, hs⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_fiber_of_lt_of_lt {n : ℕ}
    (hn : Module.finrank ℝ E = n + 1) {C : Set E} (hC : IsHPolytope C)
    (hinter : (interior C).Nonempty) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hbelow : ∃ x ∈ C, ℓ x < r) (habove : ∃ y ∈ C, r < ℓ y) :
    IsPLBall n (C ∩ {x | ℓ x = r}) := by
  obtain ⟨x, hx, hxr⟩ := Topology.exists_mem_interior_fiber_of_convex hC.convex hinter
    ℓ.continuous_of_finiteDimensional hbelow habove
  exact hC.isPLBall_inter_fiber hn ℓ hℓ ⟨x, hx, hxr⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem IsHPolytope.isPLBall_inter_slab_of_le_of_le {C : Set E} (hC : IsHPolytope C)
    (hinter : (interior C).Nonempty) (a : E →ᵃ[ℝ] ℝ) {r s : ℝ} (hrs : r < s)
    (hbelow : ∃ x ∈ C, a x ≤ r) (habove : ∃ y ∈ C, s ≤ a y) :
    IsPLBall (Module.finrank ℝ E) (C ∩ {x | r ≤ a x ∧ a x ≤ s}) := by
  obtain ⟨x, hx, hxr⟩ := hbelow
  obtain ⟨y, hy, hsy⟩ := habove
  obtain ⟨z, hz, hzm⟩ := Topology.exists_mem_interior_fiber_of_convex hC.convex hinter
    a.continuous_of_finiteDimensional
    (r := (r + s) / 2) ⟨x, hx, by linarith⟩ ⟨y, hy, by linarith⟩
  exact hC.isPLBall_inter_slab a ⟨z, hz, by rw [hzm]; linarith, by rw [hzm]; linarith⟩

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem isPLBall_convexHull_inter_fiber {n : ℕ} (hn : Module.finrank ℝ E = n + 1)
    (T : Finset E) (hT : AffineIndependent ℝ ((↑) : T → E))
    (hcard : T.card = n + 2) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hbelow : ∃ x ∈ T, ℓ x < r) (habove : ∃ y ∈ T, r < ℓ y) :
    IsPLBall n (convexHull ℝ (T : Set E) ∩ {x | ℓ x = r}) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hinter : (interior (convexHull ℝ (T : Set E))).Nonempty := by
    rw [interior_convexHull_eq_openSimplex hT (by omega)]
    exact ⟨T.centroid ℝ id, centroid_mem_openSimplex hne⟩
  exact (isHPolytope_convexHull_of_affineIndependent T hT).isPLBall_inter_fiber_of_lt_of_lt
    hn hinter ℓ hℓ
    (by obtain ⟨x, hx, hxr⟩ := hbelow; exact ⟨x, subset_convexHull ℝ _ hx, hxr⟩)
    (by obtain ⟨y, hy, hry⟩ := habove; exact ⟨y, subset_convexHull ℝ _ hy, hry⟩)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem isPLBall_convexHull_inter_slab (T : Finset E)
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hcard : T.card = Module.finrank ℝ E + 1)
    (a : E →ᵃ[ℝ] ℝ) {r s : ℝ} (hrs : r < s)
    (hbelow : ∃ x ∈ T, a x ≤ r) (habove : ∃ y ∈ T, s ≤ a y) :
    IsPLBall (Module.finrank ℝ E) (convexHull ℝ (T : Set E) ∩ {x | r ≤ a x ∧ a x ≤ s}) := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hinter : (interior (convexHull ℝ (T : Set E))).Nonempty := by
    rw [interior_convexHull_eq_openSimplex hT hcard]
    exact ⟨T.centroid ℝ id, centroid_mem_openSimplex hne⟩
  exact (isHPolytope_convexHull_of_affineIndependent T hT).isPLBall_inter_slab_of_le_of_le
    hinter a hrs
    (by obtain ⟨x, hx, hxr⟩ := hbelow; exact ⟨x, subset_convexHull ℝ _ hx, hxr⟩)
    (by obtain ⟨y, hy, hsy⟩ := habove; exact ⟨y, subset_convexHull ℝ _ hy, hsy⟩)
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PolytopeSection.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SimplexSection.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_lt_and_gt_of_mem_convexHull_fiber {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset E) (a : E →ᵃ[ℝ] ℝ) {r : ℝ}
    (havoid : ∀ v ∈ s, a v ≠ r)
    (hne : (convexHull ℝ (s : Set E) ∩ {x | a x = r}).Nonempty) :
    (∃ x ∈ s, a x < r) ∧ ∃ y ∈ s, r < a y := by
  obtain ⟨p, hp, hpr⟩ := hne
  constructor
  · by_contra hno
    push Not at hno
    have hsub : (s : Set E) ⊆ a ⁻¹' Ioi r := by
      intro v hv
      exact lt_of_le_of_ne (hno v hv) (havoid v hv).symm
    have hpgt := convexHull_min hsub ((convex_Ioi r).affine_preimage a) hp
    exact (show r < a p from hpgt).ne hpr.symm
  · by_contra hno
    push Not at hno
    have hsub : (s : Set E) ⊆ a ⁻¹' Iio r := by
      intro v hv
      exact lt_of_le_of_ne (hno v hv) (havoid v hv)
    have hplt := convexHull_min hsub ((convex_Iio r).affine_preimage a) hp
    exact (show a p < r from hplt).ne hpr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLBall_convexHull_inter_fiber_of_affineIndependent {n : ℕ}
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = n + 2)
    (a : E →ᵃ[ℝ] ℝ) {r : ℝ}
    (hbelow : ∃ x ∈ s, a x < r) (habove : ∃ y ∈ s, r < a y) :
    IsPLBall n (convexHull ℝ (s : Set E) ∩ {x | a x = r}) := by
  obtain ⟨T, hT, hTcard, -⟩ := exists_affineIndependent_openSimplex_superset (n + 1)
    (show Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 by simp)
    (show Bornology.IsBounded (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))) from
        Bornology.isBounded_empty)
  obtain ⟨A, hA⟩ := exists_isPLHomeomorphOn_affine_of_card_eq hT hs (by omega)
  let g := (a.comp A).linear
  let c := a (A 0)
  have hheight (x : EuclideanSpace ℝ (Fin (n + 1))) : a (A x) = g x + c := by
    simpa only [vadd_eq_add, add_zero, AffineMap.comp_apply] using (a.comp A).map_vadd 0 x
  have hlow : ∃ x ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))), g x < r - c := by
    obtain ⟨x, hx, hxr⟩ := hbelow
    obtain ⟨y, hy, hyx⟩ := hA.bijOn.surjOn (subset_convexHull ℝ _ hx)
    refine ⟨y, hy, ?_⟩
    rw [← hyx, hheight] at hxr
    linarith
  have hhigh : ∃ y ∈ convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))), r - c < g y := by
    obtain ⟨x, hx, hrx⟩ := habove
    obtain ⟨y, hy, hyx⟩ := hA.bijOn.surjOn (subset_convexHull ℝ _ hx)
    refine ⟨y, hy, ?_⟩
    rw [← hyx, hheight] at hrx
    linarith
  have hg : g ≠ 0 := by
    intro hz
    obtain ⟨x, -, hx⟩ := hlow
    obtain ⟨y, -, hy⟩ := hhigh
    rw [hz, LinearMap.zero_apply] at hx hy
    exact (hx.trans hy).false
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hinter : (interior (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))))).Nonempty := by
    rw [interior_convexHull_eq_openSimplex hT (by simpa using hTcard)]
    exact ⟨T.centroid ℝ id, centroid_mem_openSimplex hTne⟩
  have hball := (isHPolytope_convexHull_of_affineIndependent T hT).isPLBall_inter_fiber_of_lt_of_lt
    (n := n) (by simp) hinter g hg hlow hhigh
  have himage : A '' (convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩
      {x | g x = r - c}) = convexHull ℝ (s : Set E) ∩ {x | a x = r} := by
    ext x
    constructor
    · rintro ⟨y, ⟨hy, hyr⟩, rfl⟩
      refine ⟨hA.bijOn.mapsTo hy, ?_⟩
      change a (A y) = r
      rw [hheight, hyr, sub_add_cancel]
    · rintro ⟨hx, hxr⟩
      obtain ⟨y, hy, hyx⟩ := hA.bijOn.surjOn hx
      refine ⟨y, ⟨hy, ?_⟩, hyx⟩
      change g y = r - c
      have hh := hheight y
      rw [hyx, hxr] at hh
      linarith
  exact himage ▸ hball.of_isPLHomeomorphOn (hA.restrict hball.isPolyhedron inter_subset_left)

theorem isPLBall_convexHull_inter_fiber_of_ne_vertex_heights {n : ℕ}
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) (hcard : s.card = n + 2)
    (a : E →ᵃ[ℝ] ℝ) {r : ℝ} (havoid : ∀ v ∈ s, a v ≠ r)
    (hne : (convexHull ℝ (s : Set E) ∩ {x | a x = r}).Nonempty) :
    IsPLBall n (convexHull ℝ (s : Set E) ∩ {x | a x = r}) := by
  obtain ⟨hbelow, habove⟩ := exists_lt_and_gt_of_mem_convexHull_fiber s a havoid hne
  exact isPLBall_convexHull_inter_fiber_of_affineIndependent s hs hcard a hbelow habove

omit [FiniteDimensional ℝ E] in
theorem convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E))
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ (s : Set E)) {r : ℝ}
    (hne : (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}).Nonempty) :
    (∃ v ∈ s, convexHull ℝ (s : Set E) ∩ {x | ℓ x = r} = {v}) ∨
      ((∃ v ∈ s, ℓ v < r) ∧ ∃ w ∈ s, r < ℓ w) := by
  let K := simplexComplex s hs
  let _ : Finite K.faces := (simplexComplex_faces_finite s hs).to_subtype
  have hsne : s.Nonempty := by
    by_contra hno
    have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hno
    simp only [he, Finset.coe_empty, convexHull_empty, empty_inter, Set.not_nonempty_empty] at hne
  have hspace : K.space = convexHull ℝ (s : Set E) := simplexComplex_space s hs hsne
  have hverts : K.vertices ⊆ (s : Set E) :=
    fun v hv => hv.2 (Finset.mem_singleton_self v)
  obtain ⟨p, hp, hpr⟩ := hne
  have hpK : p ∈ K.space := hspace.symm.subset hp
  obtain ⟨v, hv, w, hw, hbounds, hmin, hmax⟩ :=
    exists_extreme_height_fibers K ⟨p, hpK⟩ ℓ (hinj.mono hverts)
  by_cases hvr : ℓ v = r
  · refine Or.inl ⟨v, hverts hv, ?_⟩
    rwa [hspace, hvr] at hmin
  by_cases hwr : ℓ w = r
  · refine Or.inl ⟨w, hverts hw, ?_⟩
    rwa [hspace, hwr] at hmax
  have hbd := hbounds p hpK
  rw [show ℓ p = r from hpr] at hbd
  exact Or.inr ⟨⟨v, hverts hv, lt_of_le_of_ne hbd.1 hvr⟩,
    ⟨w, hverts hw, lt_of_le_of_ne hbd.2 (Ne.symm hwr)⟩⟩

theorem isPLBall_zero_or_isPLBall_convexHull_inter_fiber
    (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E))
    (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ (s : Set E)) {r : ℝ}
    (hne : (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}).Nonempty) :
    IsPLBall 0 (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∨
      IsPLBall (s.card - 2) (convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) := by
  rcases convexHull_inter_fiber_eq_singleton_or_exists_lt_and_gt s hs ℓ hinj hne with
    ⟨v, -, heq⟩ | ⟨hbelow, habove⟩
  · exact Or.inl (isPLBall_zero_iff.mpr ⟨v, heq⟩)
  · have hcard : 2 ≤ s.card := by
      obtain ⟨v, hv, hvr⟩ := hbelow
      obtain ⟨w, hw, hrw⟩ := habove
      by_contra hno
      have hle : s.card ≤ 1 := by omega
      have hvw := Finset.card_le_one.mp hle v hv w hw
      exact (hvr.trans hrw).ne (congrArg ℓ hvw)
    exact Or.inr (isPLBall_convexHull_inter_fiber_of_affineIndependent s hs
      (Nat.sub_add_cancel hcard).symm ℓ.toAffineMap hbelow habove)

open Classical in
theorem isPLBall_zero_or_one_inter_face_fibers
    (K : Geometry.SimplicialComplex ℝ E) {s t : Finset E}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hscard : s.card ≤ 4) (htcard : t.card ≤ 4)
    (hne : s ≠ t) (ℓ : E →ₗ[ℝ] ℝ) (hinj : InjOn ℓ K.vertices) (r : ℝ)
    (hinter : ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})).Nonempty) :
    IsPLBall 0 ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})) ∨
    IsPLBall 1 ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})) := by
  have hcard : (s ∩ t).card ≤ 3 := by
    by_contra! hbig
    have hsEq : s ∩ t = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have htEq : s ∩ t = t := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hne (hsEq.symm.trans htEq)
  have heq : ((convexHull ℝ (s : Set E) ∩ {x | ℓ x = r}) ∩
      (convexHull ℝ (t : Set E) ∩ {x | ℓ x = r})) =
      convexHull ℝ ((s ∩ t : Finset E) : Set E) ∩ {x | ℓ x = r} := by
    ext x
    constructor
    · rintro ⟨⟨hxs, hxr⟩, hxt, -⟩
      exact ⟨by simpa only [Finset.coe_inter] using K.inter_subset_convexHull hs ht ⟨hxs, hxt⟩, hxr⟩
    · rintro ⟨hx, hxr⟩
      exact ⟨⟨convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left) hx, hxr⟩,
        convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) hx, hxr⟩
  have hverts : ((s ∩ t : Finset E) : Set E) ⊆ K.vertices := fun v hv =>
    K.down_closed hs (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hv).1)
      (Finset.singleton_nonempty v)
  rw [heq] at hinter ⊢
  rcases isPLBall_zero_or_isPLBall_convexHull_inter_fiber (s ∩ t)
    (affineIndependent_of_subset (K.indep hs) Finset.inter_subset_left) ℓ (hinj.mono hverts) hinter
        with h | h
  · exact Or.inl h
  · have hdim : (s ∩ t).card - 2 = 0 ∨ (s ∩ t).card - 2 = 1 := by omega
    exact hdim.elim (fun hz => Or.inl (hz ▸ h)) (fun hz => Or.inr (hz ▸ h))
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SimplexSection.lean ======
