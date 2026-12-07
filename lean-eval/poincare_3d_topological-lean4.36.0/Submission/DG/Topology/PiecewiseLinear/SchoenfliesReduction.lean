-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSingularComparison.lean, DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSingularComparisonSymmetry.lean, DifferentialGeometry/Topology/PiecewiseLinear/ParametricTriangleHeightSides.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightPerturbationSymmetry.lean, DifferentialGeometry/Topology/PiecewiseLinear/OppositeTriangleCapPerturbation.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightIndexComparison.lean, DifferentialGeometry/Topology/PiecewiseLinear/HeightIndexReduction.lean, DifferentialGeometry/Topology/PiecewiseLinear/SchoenfliesReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.TriangleCapSideSymmetry
import Submission.DG.Topology.PiecewiseLinear.FiberInterior
import Submission.DG.Topology.PiecewiseLinear.RelativeHeightDeletion
import Submission.DG.Topology.PiecewiseLinear.HeightPerturbation
import Submission.DG.Topology.PiecewiseLinear.CurveInclusion
import Submission.DG.Topology.PiecewiseLinear.SchoenfliesInput

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSingularComparison.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem mem_vertices_of_faces_subset_of_mem_space
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K L : Geometry.SimplicialComplex ℝ E) (hLK : L.faces ⊆ K.faces)
    {q : E} (hqK : q ∈ K.vertices) (hqL : q ∈ L.space) : q ∈ L.vertices := by
  obtain ⟨s, hs, hqs⟩ := L.mem_space_iff.mp hqL
  have hsub : {q} ⊆ s := face_subset_of_mem_openSimplex_of_mem_convexHull K hqK
    (hLK hs) (mem_openSimplex_singleton q) hqs
  exact L.down_closed hs hsub (Finset.singleton_nonempty q)

theorem exists_triangle_cap_with_singular_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} {Q Q' D J C : Set E}
    {u v : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q)
    (hv : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (huJ : u '' stdSimplexBoundary 2 = J) (hvJ : v '' stdSimplexBoundary 2 = J)
    (hQD : IsPLSphere 2 (Q ∪ D)) (hunion : Q ∪ Q' = K.space)
    (hQ' : IsClosed Q') (hinter : Q ∩ Q' ⊆ D) (hQDinter : Q ∩ D ⊆ J)
    (hDlevel : D ⊆ {x | ℓ x = ℓ p}) (hDC : D ⊆ C) (hC : IsCompact C)
    (hsep : ∀ q ∈ K.vertices \ {p}, Disjoint C {x | ℓ x = ℓ q})
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (hfix : EqOn H id Cᶜ)
    (hfixV : EqOn H id (K.vertices \ {p})) (hheight : ∀ x, ℓ (H x) = ℓ x)
    (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)))
    (hcard : T.card = 3) (he : Function.Injective e)
    (htriangle : H '' D = e '' convexHull ℝ (T : Set _))
    (hhalf : (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ x ≤ ℓ q) ∨
      (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ q ≤ ℓ x))
    (hboundary : ∀ q ∈ J \ {p},
      ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ ℓ x = ℓ q) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      R.space = H '' (Q ∪ D) ∧ IsPLSphere 2 R.space ∧
      ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f ≠ 0 →
        InjOn f (R.vertices ∪ ((T.image e : Finset E) : Set E)) →
        (∀ x ∈ H '' D \ {H p}, f (H p) < f x) →
        heightSingularPoints R.space f \ {H p} ⊆
            heightSingularPoints K.space ℓ \ {p} ∧
        ∀ q ∈ K.vertices \ {p},
          (q ∈ heightSingularPoints R.space f ↔
            q ∈ heightSingularPoints K.space ℓ ∧ q ∈ Q) ∧
          (levelPolygons R.space f (f q)).encard ≤
            (levelPolygons K.space ℓ (ℓ q)).encard := by
  classical
  cases Subsingleton.elim dE (Classical.decEq E)
  obtain ⟨R, hRfin, hRspace, hR, hRQ, -, hRQboundary, -, -, hregular⟩ :=
    hhalf.elim
      (fun hle => exists_triangulation_triangle_cap_with_nonsingular_boundary hdimE hu hv
        huJ hvJ hQD H hH ℓ hheight e T hT hcard he htriangle hle hboundary)
      (fun hge => exists_triangulation_triangle_cap_with_nonsingular_boundary_of_ge hdimE hu hv
        huJ hvJ hQD H hH ℓ hheight e T hT hcard he htriangle hge hboundary)
  let _ : Finite R.faces := hRfin.to_subtype
  let M := restrict R (H '' Q)
  let _ : Finite M.faces := (restrict_faces_finite R (H '' Q)).to_subtype
  have hQ : IsPLBall 2 Q := ⟨u, hu⟩
  have hD : IsPLBall 2 D := ⟨v, hv⟩
  have hABimage : H '' Q ∩ H '' D ⊆ (H ∘ v) '' stdSimplexBoundary 2 := by
    rintro _ ⟨⟨x, hxQ, rfl⟩, y, hyD, heq⟩
    have hyx : y = x := H.injective heq
    have hxJ : x ∈ J := hQDinter ⟨hxQ, hyx ▸ hyD⟩
    rw [image_comp, hvJ]
    exact mem_image_of_mem H hxJ
  have hlevel : H '' D ⊆ {x | ℓ x = ℓ p} := by
    rintro _ ⟨x, hxD, rfl⟩
    exact (hheight x).trans (hDlevel hxD)
  have hvH : IsPLHomeomorphOn (H ∘ v) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H '' D) :=
    hv.trans (hH.restrict hD.isPolyhedron (subset_univ D))
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hlocal :=
    eventually_heightSingularPoints_image_cap_sdiff_subset_and_encard_levelPolygons_le
      K R hK hR.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ hℓ hinj p hunion hQ' hD.isPolyhedron.isClosed hinter hDC hC hsep
      H hH hfix hheight hRspace
  have hvertices := eventually_heightSingularPoints_image_cap_sdiff_subset_vertices
    K R hK.isCombinatorialManifold
      hR.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ hinj hunion hQ' hD.isPolyhedron.isClosed hinter H hH hheight hRspace
  refine ⟨R, hRfin, hRspace, hR, ?_⟩
  filter_upwards [hregular, hlocal, hvertices] with f hfregular hflocal hfvertices
  intro hfne hfinj hnewsep
  have hfinjR : InjOn f R.vertices := hfinj.mono subset_union_left
  obtain ⟨houtside, hpoints⟩ := hflocal hfne hfinjR
  have hvertexImage := hfvertices hfne hfinjR
  have hflinear : f.toLinearMap ≠ 0 := by
    intro hz
    apply hfne
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hinner := heightSingularPoints_cap_inter_subset_image_boundary
    hdimE ℓ.toLinearMap hlinear (H.isClosedMap Q hQ.isPolyhedron.isClosed)
      hvH hlevel hABimage (hheight p) f.toLinearMap
      (fun x hx heq => (ne_of_lt (hnewsep x hx)) heq.symm)
  rw [← image_union, ← hRspace, image_comp] at hinner
  refine ⟨?_, hpoints⟩
  rintro q ⟨hqsing, hqHp⟩
  by_cases hqD : q ∈ H '' D
  · rcases hinner ⟨hqsing, hqD⟩ with hqJ | hqHp'
    · have hqR : q ∈ R.vertices := heightSingularPoints_subset_vertices R
        hR.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
        hdimE f.toLinearMap hflinear hfinjR hqsing
      have hqJ' : q ∈ H '' J := by
        rw [← hvJ]
        exact hqJ
      have hqBoundarySpace : q ∈ (boundaryComplex 2 M).space := by
        simpa only [M, hRQboundary] using hqJ'
      have hqBoundary : q ∈ (boundaryComplex 2 M).vertices :=
        mem_vertices_of_faces_subset_of_mem_space R (boundaryComplex 2 M)
          (fun s hs => restrict_faces_subset R (H '' Q)
            (boundaryComplex_faces_subset 2 M hs)) hqR hqBoundarySpace
      exact (hfregular hfinj q ⟨hqBoundary, hqHp⟩ hqsing).elim
    · exact (hqHp hqHp').elim
  · have hqoutside : q ∈ heightSingularPoints R.space f \ (H '' D ∪ {H p}) :=
      ⟨hqsing, fun h => h.elim hqD hqHp⟩
    have hqold : q ∈ heightSingularPoints K.space ℓ := houtside hqoutside
    obtain ⟨v, hv, hvq⟩ := hvertexImage ⟨hqsing, hqD⟩
    have hvp : v ≠ p := by
      intro hvp
      apply hqHp
      rw [mem_singleton_iff, ← hvq, hvp]
    have hvfixed : H v = v := hfixV ⟨hv, by simpa only [mem_singleton_iff] using hvp⟩
    have hvq' : v = q := hvfixed.symm.trans hvq
    have hqp : q ≠ p := fun hqp => hvp (hvq'.trans hqp)
    exact ⟨hqold, by simpa only [mem_singleton_iff] using hqp⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSingularComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSingularComparisonSymmetry.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_triangle_cap_with_singular_comparison_of_cap_below
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [dE : DecidableEq E] (hdimE : Module.finrank ℝ E = 3)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} {Q Q' D J C : Set E}
    {u v : (Fin 3 → ℝ) → E}
    (hu : IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) Q)
    (hv : IsPLHomeomorphOn v (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (huJ : u '' stdSimplexBoundary 2 = J) (hvJ : v '' stdSimplexBoundary 2 = J)
    (hQD : IsPLSphere 2 (Q ∪ D)) (hunion : Q ∪ Q' = K.space)
    (hQ' : IsClosed Q') (hinter : Q ∩ Q' ⊆ D) (hQDinter : Q ∩ D ⊆ J)
    (hDlevel : D ⊆ {x | ℓ x = ℓ p}) (hDC : D ⊆ C) (hC : IsCompact C)
    (hsep : ∀ q ∈ K.vertices \ {p}, Disjoint C {x | ℓ x = ℓ q})
    (H : E ≃ₜ E) (hH : IsPLHomeomorphOn H univ univ) (hfix : EqOn H id Cᶜ)
    (hfixV : EqOn H id (K.vertices \ {p})) (hheight : ∀ x, ℓ (H x) = ℓ x)
    (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E)
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (hT : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)))
    (hcard : T.card = 3) (he : Function.Injective e)
    (htriangle : H '' D = e '' convexHull ℝ (T : Set _))
    (hhalf : (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ x ≤ ℓ q) ∨
      (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → ℓ q ≤ ℓ x))
    (hboundary : ∀ q ∈ J \ {p},
      ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ ℓ x = ℓ q) :
    ∃ R : Geometry.SimplicialComplex ℝ E, R.faces.Finite ∧
      R.space = H '' (Q ∪ D) ∧ IsPLSphere 2 R.space ∧
      ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, f ≠ 0 →
        InjOn f (R.vertices ∪ ((T.image e : Finset E) : Set E)) →
        (∀ x ∈ H '' D \ {H p}, f x < f (H p)) →
        heightSingularPoints R.space f \ {H p} ⊆
            heightSingularPoints K.space ℓ \ {p} ∧
        ∀ q ∈ K.vertices \ {p},
          (q ∈ heightSingularPoints R.space f ↔
            q ∈ heightSingularPoints K.space ℓ ∧ q ∈ Q) ∧
          (levelPolygons R.space f (f q)).encard ≤
            (levelPolygons K.space ℓ (ℓ q)).encard := by
  have hℓNeg : -ℓ ≠ 0 := neg_ne_zero.mpr hℓ
  have hinjNeg : InjOn (-ℓ) K.vertices := by
    intro x hx y hy hxy
    exact hinj hx hy (neg_injective hxy)
  have hDlevelNeg : D ⊆ {x | (-ℓ) x = (-ℓ) p} := by
    intro x hx
    simpa only [Set.mem_ofPred_eq, neg_apply, neg_inj] using hDlevel hx
  have hsepNeg : ∀ q ∈ K.vertices \ {p}, Disjoint C {x | (-ℓ) x = (-ℓ) q} := by
    intro q hq
    simpa only [neg_apply, neg_inj] using hsep q hq
  have hheightNeg : ∀ x, (-ℓ) (H x) = (-ℓ) x := by
    intro x
    simp only [neg_apply, hheight]
  have hhalfNeg :
      (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → (-ℓ) x ≤ (-ℓ) q) ∨
      (∀ q ∈ J \ {p}, ∀ᶠ x in 𝓝 q, x ∈ Q → (-ℓ) q ≤ (-ℓ) x) := by
    rcases hhalf with hhalf | hhalf
    · right
      intro q hq
      filter_upwards [hhalf q hq] with x hx
      intro hxQ
      simpa only [neg_apply, neg_le_neg_iff] using hx hxQ
    · left
      intro q hq
      filter_upwards [hhalf q hq] with x hx
      intro hxQ
      simpa only [neg_apply, neg_le_neg_iff] using hx hxQ
  have hboundaryNeg : ∀ q ∈ J \ {p},
      ∀ᶠ x in 𝓝 q, x ∈ J ↔ x ∈ Q ∧ (-ℓ) x = (-ℓ) q := by
    intro q hq
    simpa only [neg_apply, neg_inj] using hboundary q hq
  obtain ⟨R, hRfin, hRspace, hR, hcompare⟩ :=
    exists_triangle_cap_with_singular_comparison hdimE K hK (-ℓ) hℓNeg hinjNeg
      hu hv huJ hvJ hQD hunion hQ' hinter hQDinter hDlevelNeg hDC hC hsepNeg
      H hH hfix hfixV hheightNeg e T hT hcard he htriangle hhalfNeg hboundaryNeg
  have ht : Filter.Tendsto (fun f : E →L[ℝ] ℝ => -f) (𝓝 ℓ) (𝓝 (-ℓ)) :=
    continuous_neg.continuousAt
  have hcompare' := ht.eventually hcompare
  refine ⟨R, hRfin, hRspace, hR, ?_⟩
  filter_upwards [hcompare'] with f hf
  intro hfne hfinj hbelow
  have hfneNeg : -f ≠ 0 := neg_ne_zero.mpr hfne
  have hfinjNeg : InjOn (-f) (R.vertices ∪ ((T.image e : Finset E) : Set E)) := by
    intro x hx y hy hxy
    exact hfinj hx hy (neg_injective hxy)
  have haboveNeg : ∀ x ∈ H '' D \ {H p}, (-f) (H p) < (-f) x := by
    intro x hx
    simpa only [neg_apply, neg_lt_neg_iff] using hbelow x hx
  obtain ⟨hsubset, hpoints⟩ := hf hfneNeg hfinjNeg haboveNeg
  have hnegf : (fun x => (-f) x) = fun x => -f x := by
    funext x
    exact neg_apply f x
  have hnegℓ : (fun x => (-ℓ) x) = fun x => -ℓ x := by
    funext x
    exact neg_apply ℓ x
  have hsubset' : heightSingularPoints R.space f \ {H p} ⊆
      heightSingularPoints K.space ℓ \ {p} := by
    simpa only [hnegf, hnegℓ, heightSingularPoints_neg] using hsubset
  refine ⟨hsubset', ?_⟩
  intro q hq
  have hpoint := hpoints q hq
  simpa only [hnegf, hnegℓ, heightSingularPoints_neg, neg_apply, levelPolygons_neg]
    using hpoint

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TriangleCapSingularComparisonSymmetry.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ParametricTriangleHeightSides.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_parameterized_triangle_cut_with_opposite_height_sides
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (A B D C : Set E) (g fA fB : (Fin 3 → ℝ) → E) (H : E ≃ₜ E)
      (m : E →ₗ[ℝ] ℝ) (e : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] E)
      (T : Finset (EuclideanSpace ℝ (Fin 2))),
      A ∪ B = K.space ∧ A ∩ B = g '' stdSimplexBoundary 2 ∧
      (g '' stdSimplexBoundary 2) ∈ levelPolygons K.space ℓ (ℓ p) ∧
      IsPLHomeomorphOn fA (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) A ∧
      fA '' stdSimplexBoundary 2 = g '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn fB (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) B ∧
      fB '' stdSimplexBoundary 2 = g '' stdSimplexBoundary 2 ∧
      K.space ∩ D = g '' stdSimplexBoundary 2 ∧
      IsPLHomeomorphOn g (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
      D ⊆ W ∩ {x | ℓ x = ℓ p} ∧ D ∉ 𝓝[{x | ℓ x = ℓ p}] p ∧
      IsPLSphere 2 (A ∪ D) ∧ IsPLSphere 2 (B ∪ D) ∧ (A ∪ D) ∩ (B ∪ D) = D ∧
      ((A ∪ D) ∪ (B ∪ D)) \ (D \ (g '' stdSimplexBoundary 2)) = K.space ∧
      (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
        (levelPolygons K.space ℓ (ℓ p)).encard + 1 ∧
      IsCompact C ∧ D ⊆ C ∧ IsPLHomeomorphOn H univ univ ∧ EqOn H id Cᶜ ∧
      EqOn H id Wᶜ ∧ EqOn H id (K.vertices \ {p}) ∧
      (∀ x, ℓ (H x) = ℓ x) ∧ Convex ℝ (H '' D) ∧
      T.card = 3 ∧ AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin 2)) ∧
      Function.Injective e ∧ H '' D = e '' convexHull ℝ (T : Set _) ∧
      m ≠ 0 ∧ (∀ q ∈ K.vertices \ {p}, Disjoint C {x | ℓ x = ℓ q}) ∧
      (∀ x ∈ H '' D \ {H p}, m (H p) < m x) ∧
      ((∀ q ∈ g '' stdSimplexBoundary 2 \ {p}, ∀ᶠ x in 𝓝 q,
          (x ∈ A ↔ x ∈ K.space ∧ ℓ p ≤ ℓ x) ∧
          (x ∈ B ↔ x ∈ K.space ∧ ℓ x ≤ ℓ p)) ∨
        (∀ q ∈ g '' stdSimplexBoundary 2 \ {p}, ∀ᶠ x in 𝓝 q,
          (x ∈ A ↔ x ∈ K.space ∧ ℓ x ≤ ℓ p) ∧
          (x ∈ B ↔ x ∈ K.space ∧ ℓ p ≤ ℓ x))) ∧
      ∀ S : Set E, heightIndex (H '' S) ℓ = heightIndex S ℓ := by
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hman := hK.isCombinatorialManifold
  have hpv := heightSingularPoints_subset_vertices K
    hman.isCombinatorialManifoldWithBoundary hdimE ℓ.toLinearMap hlinear hinj hp
  obtain ⟨D, g, hg, hJ, hSD, hDW, hpD⟩ :=
    exists_spanning_disk_of_mem_heightSingularPoints K hman hdimE ℓ.toLinearMap
      hlinear hinj hp hW hWconv hKW
  obtain ⟨A, B, hunion, hinter, ⟨fA, fB, hfA, hfB, hfAJ, hfBJ⟩,
      hAD, hBD, hcap, hrecover⟩ :=
    exists_isPLSphere_pair_of_spanning_disk hK hg hSD
  have hA : IsPLBall 2 A := ⟨fA, hfA⟩
  have hB : IsPLBall 2 B := ⟨fB, hfB⟩
  have hD : IsPLBall 2 D := ⟨g, hg⟩
  have hcount := encard_levelPolygons_add_of_cut_at_vertex K hman hdimE ℓ.toLinearMap
    hlinear hinj hpv hA.isPolyhedron.isClosed hB.isPolyhedron.isClosed hunion hinter hJ
  have hsides := eventually_mem_opposite_halfSpaces_along_levelPolygon_disk_partition
    K hman hdimE ℓ hℓ hinj hpv hJ hfA hfB hunion hinter hfAJ hfBJ
  have hV : (K.vertices \ {p}).Finite :=
    (Set.Finite.preimage Finset.singleton_injective.injOn
      (Set.toFinite K.faces)).subset sdiff_subset
  have havoid : ℓ p ∉ ℓ '' (K.vertices \ {p}) := by
    rintro ⟨q, hq, heq⟩
    exact hq.2 (hinj hq.1 hpv heq)
  obtain ⟨U, C, hU, hUconv, hDU, hUW, hUC, hC, hsep⟩ :=
    exists_convex_open_neighborhood_disjoint_fibers hD.isPolyhedron.isCompact ℓ
      (hDW.trans inter_subset_right) hV havoid hW hWconv
      (hDW.trans inter_subset_left)
  obtain ⟨H, m, e, T, hH, hfixU, hheight, hTcard, hT, heinj, htriangle,
      hm, hmsep, hindex⟩ :=
    exists_isPLHomeomorphOn_triangle_image_strict_separation_of_subset_fiber
      hdimE ℓ.toLinearMap hlinear hD (hDW.trans inter_subset_right) rfl hpD
      hUconv hU hDU
  have hconvex : Convex ℝ (H '' D) := by
    rw [htriangle]
    exact (convex_convexHull ℝ (T : Set _)).affine_image e
  have hfixC : EqOn H id Cᶜ := hfixU.mono (compl_subset_compl.mpr hUC)
  have hfixV : EqOn H id (K.vertices \ {p}) := by
    intro q hq
    exact hfixC (fun hqC => Set.disjoint_left.mp (hsep q hq) hqC rfl)
  exact ⟨A, B, D, C, g, fA, fB, H, m, e, T, hunion, hinter, hJ, hfA, hfAJ, hfB,
    hfBJ, hSD, hg, hDW, hpD, hAD, hBD, hcap, hrecover, hcount, hC,
    hDU.trans hUC, hH, hfixC, hfixU.mono (compl_subset_compl.mpr hUW), hfixV,
    hheight, hconvex, hTcard, hT, heinj, htriangle, hm, hsep, hmsep, hsides, hindex⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ParametricTriangleHeightSides.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightPerturbationSymmetry.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_below_of_isPolyhedron
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Set E} (hA : A.Finite) (hB : B.Finite)
    (ℓ m : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {D : Set E} (hD : IsPolyhedron D) (p : E)
    (hlevel : ∀ x ∈ D, ℓ x = ℓ p) (hside : ∀ x ∈ D \ {p}, m p < m x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : E →L[ℝ] ℝ, dist f ℓ < ε ∧ f ≠ 0 ∧ InjOn f A ∧
      (∀ x ∈ B, ∀ y ∈ B, ℓ x < ℓ y → f x < f y) ∧
      ∀ x ∈ D \ {p}, f x < f p := by
  have hℓNeg : -ℓ ≠ 0 := neg_ne_zero.mpr hℓ
  have hlevelNeg : ∀ x ∈ D, (-ℓ) x = (-ℓ) p := by
    intro x hx
    simpa only [neg_apply, neg_inj] using hlevel x hx
  obtain ⟨g, hgε, hgne, hginj, hgorder, hgside⟩ :=
    exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_of_isPolyhedron
      hA hB (-ℓ) m hℓNeg hD p hlevelNeg hside hε
  refine ⟨-g, ?_, neg_ne_zero.mpr hgne, ?_, ?_, ?_⟩
  · calc
      dist (-g) ℓ = dist (-g) (-(-ℓ)) := congrArg (dist (-g)) (neg_neg ℓ).symm
      _ = dist g (-ℓ) := dist_neg_neg g (-ℓ)
      _ < ε := hgε
  · intro x hx y hy hxy
    exact hginj hx hy (neg_injective hxy)
  · intro x hx y hy hxy
    have hneg : (-ℓ) y < (-ℓ) x := by
      simpa only [neg_apply, neg_lt_neg_iff] using hxy
    have hgyx := hgorder y hy x hx hneg
    simpa only [neg_apply, neg_lt_neg_iff] using hgyx
  · intro x hx
    have hgpx := hgside x hx
    simpa only [neg_apply, neg_lt_neg_iff] using hgpx

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightPerturbationSymmetry.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/OppositeTriangleCapPerturbation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_small_opposite_triangle_cap_pair_with_level_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdimE : Module.finrank ℝ E = 3)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A B D J : Set E) (H : E ≃ₜ E) (R₁ R₂ : Geometry.SimplicialComplex ℝ E)
      (f₁ f₂ : E →L[ℝ] ℝ),
      A ∪ B = K.space ∧ A ∩ B = J ∧ J ∈ levelPolygons K.space ℓ (ℓ p) ∧
      (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
        (levelPolygons K.space ℓ (ℓ p)).encard + 1 ∧
      J ⊆ D ∧ IsPLBall 2 (H '' D) ∧ (∀ x ∈ H '' D, ℓ x = ℓ (H p)) ∧
      IsPLHomeomorphOn H univ univ ∧
      R₁.faces.Finite ∧ R₁.space = H '' (A ∪ D) ∧ IsPLSphere 2 R₁.space ∧
      R₂.faces.Finite ∧ R₂.space = H '' (B ∪ D) ∧ IsPLSphere 2 R₂.space ∧
      dist f₁ ℓ < ε ∧ f₁ ≠ 0 ∧ InjOn f₁ R₁.vertices ∧
      dist f₂ ℓ < ε ∧ f₂ ≠ 0 ∧ InjOn f₂ R₂.vertices ∧
      (∀ x ∈ K.vertices, ∀ y ∈ K.vertices, ℓ x < ℓ y → f₁ x < f₁ y) ∧
      (∀ x ∈ K.vertices, ∀ y ∈ K.vertices, ℓ x < ℓ y → f₂ x < f₂ y) ∧
      (((∀ x ∈ H '' D \ {H p}, f₁ (H p) < f₁ x) ∧
          (∀ x ∈ H '' D \ {H p}, f₂ x < f₂ (H p))) ∨
        ((∀ x ∈ H '' D \ {H p}, f₁ x < f₁ (H p)) ∧
          (∀ x ∈ H '' D \ {H p}, f₂ (H p) < f₂ x))) ∧
      (heightSingularPoints R₁.space f₁ \ {H p} ⊆
          heightSingularPoints K.space ℓ \ {p} ∧
        ∀ q ∈ K.vertices \ {p},
          (q ∈ heightSingularPoints R₁.space f₁ ↔
            q ∈ heightSingularPoints K.space ℓ ∧ q ∈ A) ∧
          (levelPolygons R₁.space f₁ (f₁ q)).encard ≤
            (levelPolygons K.space ℓ (ℓ q)).encard) ∧
      (heightSingularPoints R₂.space f₂ \ {H p} ⊆
          heightSingularPoints K.space ℓ \ {p} ∧
        ∀ q ∈ K.vertices \ {p},
          (q ∈ heightSingularPoints R₂.space f₂ ↔
            q ∈ heightSingularPoints K.space ℓ ∧ q ∈ B) ∧
          (levelPolygons R₂.space f₂ (f₂ q)).encard ≤
            (levelPolygons K.space ℓ (ℓ q)).encard) ∧
      EqOn H id (K.vertices \ {p}) ∧ EqOn H id Wᶜ ∧
      (levelPolygons R₁.space f₁ (f₁ (H p))).encard + 1 ≤ (levelPolygons A ℓ (ℓ p)).encard ∧
      (levelPolygons R₂.space f₂ (f₂ (H p))).encard + 1 ≤ (levelPolygons B ℓ (ℓ p)).encard ∧
      (A ∪ D) ∩ (B ∪ D) = D ∧ ((A ∪ D) ∪ (B ∪ D)) \ (D \ J) = K.space ∧
      ∃ u : (Fin 3 → ℝ) → E, IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧
        u '' stdSimplexBoundary 2 = J := by
  classical
  obtain ⟨A, B, D, C, g, fA, fB, H, m, e, T, hunion, hinter, hJ, hfA, hfAJ,
      hfB, hfBJ, hSD, hg, hDW, -, hAD, hBD, hcap, hrecover, hcount, hC, hDC, hH, hfixC,
      hfixW, hfixV, hheight, -, hTcard, hT, he, htriangle, -, hsep, hmsep, hsides, -⟩ :=
    exists_parameterized_triangle_cut_with_opposite_height_sides K hK hdimE ℓ hℓ
      hinj hp hW hWconv hKW
  have hD : IsPLBall 2 D := ⟨g, hg⟩
  have hHD : IsPLBall 2 (H '' D) :=
    hD.of_isPLHomeomorphOn (hH.restrict hD.isPolyhedron (subset_univ D))
  have hlevelHD : ∀ x ∈ H '' D, ℓ x = ℓ (H p) := by
    rintro _ ⟨x, hxD, rfl⟩
    exact (hheight x).trans ((hDW hxD).2.trans (hheight p).symm)
  have hAB : A ∩ B ⊆ D := by
    intro x hx
    exact (hSD.symm.subset (hinter.subset hx)).2
  have hADinter : A ∩ D ⊆ g '' stdSimplexBoundary 2 := by
    intro x hx
    have hxK : x ∈ K.space := hunion ▸ (show x ∈ A ∪ B from Or.inl hx.1)
    exact hSD.subset ⟨hxK, hx.2⟩
  have hBDinter : B ∩ D ⊆ g '' stdSimplexBoundary 2 := by
    intro x hx
    have hxK : x ∈ K.space := hunion ▸ (show x ∈ A ∪ B from Or.inr hx.1)
    exact hSD.subset ⟨hxK, hx.2⟩
  have hJsubD : g '' stdSimplexBoundary 2 ⊆ D := by
    rw [← hSD]
    exact inter_subset_right
  have hKvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn (Set.toFinite K.faces)
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hpv := heightSingularPoints_subset_vertices K
    hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hdimE ℓ.toLinearMap
    hlinear hinj hp
  have hAK : A ⊆ K.space := subset_union_left.trans_eq hunion
  have hBK : B ⊆ K.space := subset_union_right.trans_eq hunion
  have hJA : g '' stdSimplexBoundary 2 ∈ levelPolygons A ℓ (ℓ p) :=
    ⟨hJ.1, fun x hx => ⟨(hinter.symm.subset hx).1, (hJ.2 hx).2⟩⟩
  have hJB : g '' stdSimplexBoundary 2 ∈ levelPolygons B ℓ (ℓ p) :=
    ⟨hJ.1, fun x hx => ⟨(hinter.symm.subset hx).2, (hJ.2 hx).2⟩⟩
  rcases hsides with hsides | hsides
  · have hhalfA : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p}, ∀ᶠ x in 𝓝 q,
        x ∈ A → ℓ q ≤ ℓ x := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      filter_upwards [hsides q hq] with x hx
      intro hxA
      rw [hqlevel]
      exact (hx.1.mp hxA).2
    have hhalfB : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p}, ∀ᶠ x in 𝓝 q,
        x ∈ B → ℓ x ≤ ℓ q := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      filter_upwards [hsides q hq] with x hx
      intro hxB
      rw [hqlevel]
      exact (hx.2.mp hxB).2
    have hboundaryA : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p},
        ∀ᶠ x in 𝓝 q,
          x ∈ g '' stdSimplexBoundary 2 ↔ x ∈ A ∧ ℓ x = ℓ q := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      have hsideA := (hsides q hq).mono fun _ hx => hx.1
      have hsideB := (hsides q hq).mono fun _ hx => hx.2
      have h := eventually_mem_inter_iff_left_and_eq_of_opposite_halfSpaces
        hinter ℓ (ℓ p) hsideA hsideB
      simpa only [hqlevel] using h
    have hboundaryB : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p},
        ∀ᶠ x in 𝓝 q,
          x ∈ g '' stdSimplexBoundary 2 ↔ x ∈ B ∧ ℓ x = ℓ q := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      have hsideA := (hsides q hq).mono fun _ hx => hx.1
      have hsideB := (hsides q hq).mono fun _ hx => hx.2
      have h := eventually_mem_inter_iff_right_and_eq_of_opposite_halfSpaces
        hinter ℓ (ℓ p) hsideA hsideB
      simpa only [hqlevel] using h
    obtain ⟨R₁, hR₁fin, hR₁space, hR₁, hR₁event⟩ :=
      exists_triangle_cap_with_singular_comparison hdimE K hK ℓ hℓ hinj hfA hg
        hfAJ rfl hAD hunion (IsPLBall.isPolyhedron ⟨fB, hfB⟩ |>.isClosed) hAB
        hADinter (hDW.trans inter_subset_right) hDC hC hsep H hH hfixC hfixV
        hheight e T hT hTcard he htriangle (Or.inr hhalfA) hboundaryA
    obtain ⟨R₂, hR₂fin, hR₂space, hR₂, hR₂event⟩ :=
      exists_triangle_cap_with_singular_comparison_of_cap_below hdimE K hK ℓ hℓ
        hinj hfB hg hfBJ rfl hBD ((union_comm B A).trans hunion)
        (IsPLBall.isPolyhedron ⟨fA, hfA⟩ |>.isClosed)
        ((inter_comm B A).trans_le hAB) hBDinter (hDW.trans inter_subset_right)
        hDC hC hsep H hH hfixC hfixV hheight e T hT hTcard he htriangle
        (Or.inl hhalfB) hboundaryB
    have hdelete₁ := eventually_encard_levelPolygons_cap_add_one_le_of_upper_side K
      hK.isCombinatorialManifold hdimE ℓ hℓ hinj hpv H hH hheight
      (IsPLBall.isPolyhedron ⟨fA, hfA⟩ |>.isClosed) hAK hJA hJsubD (by
        intro q hq
        have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
        rw [← hqlevel]
        exact hhalfA q hq)
    have hdelete₂ := eventually_encard_levelPolygons_cap_add_one_le_of_lower_side K
      hK.isCombinatorialManifold hdimE ℓ hℓ hinj hpv H hH hheight
      (IsPLBall.isPolyhedron ⟨fB, hfB⟩ |>.isClosed) hBK hJB hJsubD (by
        intro q hq
        have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
        rw [← hqlevel]
        exact hhalfB q hq)
    have hR₁vertices : R₁.vertices.Finite :=
      Set.Finite.preimage Finset.singleton_injective.injOn hR₁fin
    have hR₂vertices : R₂.vertices.Finite :=
      Set.Finite.preimage Finset.singleton_injective.injOn hR₂fin
    have hgeneral₁ : (R₁.vertices ∪ ((T.image e : Finset E) : Set E)).Finite :=
      hR₁vertices.union (T.image e).finite_toSet
    have hgeneral₂ : (R₂.vertices ∪ ((T.image e : Finset E) : Set E)).Finite :=
      hR₂vertices.union (T.image e).finite_toSet
    have hclose : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, dist f ℓ < ε :=
      Metric.ball_mem_nhds ℓ hε
    obtain ⟨δ₁, hδ₁, hδgood₁⟩ := Metric.mem_nhds_iff.mp (hR₁event.and (hdelete₁.and hclose))
    obtain ⟨f₁, hfδ₁, hf₁ne, hf₁inj, hf₁order, hf₁cap⟩ :=
      exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_of_isPolyhedron
        hgeneral₁ hKvertices ℓ (LinearMap.toContinuousLinearMap m) hℓ hHD.isPolyhedron
        (H p) hlevelHD hmsep hδ₁
    obtain ⟨hf₁comparison, hf₁delete, hf₁ε⟩ := hδgood₁ hfδ₁
    have hcomparison₁ := hf₁comparison hf₁ne hf₁inj hf₁cap
    have hdecrease₁ := hf₁delete hf₁cap
    rw [← hR₁space] at hdecrease₁
    obtain ⟨δ₂, hδ₂, hδgood₂⟩ := Metric.mem_nhds_iff.mp (hR₂event.and (hdelete₂.and hclose))
    obtain ⟨f₂, hfδ₂, hf₂ne, hf₂inj, hf₂order, hf₂cap⟩ :=
      exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_below_of_isPolyhedron
        hgeneral₂ hKvertices ℓ (LinearMap.toContinuousLinearMap m) hℓ hHD.isPolyhedron
        (H p) hlevelHD hmsep hδ₂
    obtain ⟨hf₂comparison, hf₂delete, hf₂ε⟩ := hδgood₂ hfδ₂
    have hcomparison₂ := hf₂comparison hf₂ne hf₂inj hf₂cap
    have hdecrease₂ := hf₂delete hf₂cap
    rw [← hR₂space] at hdecrease₂
    exact ⟨A, B, D, g '' stdSimplexBoundary 2, H, R₁, R₂, f₁, f₂, hunion,
      hinter, hJ, hcount, hJsubD, hHD, hlevelHD, hH, hR₁fin, hR₁space, hR₁,
      hR₂fin, hR₂space, hR₂, hf₁ε, hf₁ne, hf₁inj.mono subset_union_left,
      hf₂ε, hf₂ne, hf₂inj.mono subset_union_left, hf₁order, hf₂order,
      Or.inl ⟨hf₁cap, hf₂cap⟩, hcomparison₁, hcomparison₂, hfixV, hfixW, hdecrease₁, hdecrease₂,
      hcap, hrecover, g, hg, rfl⟩
  · have hhalfA : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p}, ∀ᶠ x in 𝓝 q,
        x ∈ A → ℓ x ≤ ℓ q := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      filter_upwards [hsides q hq] with x hx
      intro hxA
      rw [hqlevel]
      exact (hx.1.mp hxA).2
    have hhalfB : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p}, ∀ᶠ x in 𝓝 q,
        x ∈ B → ℓ q ≤ ℓ x := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      filter_upwards [hsides q hq] with x hx
      intro hxB
      rw [hqlevel]
      exact (hx.2.mp hxB).2
    have hboundaryA : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p},
        ∀ᶠ x in 𝓝 q,
          x ∈ g '' stdSimplexBoundary 2 ↔ x ∈ A ∧ ℓ x = ℓ q := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      have hsideA := (hsides q hq).mono fun _ hx => hx.1
      have hsideB := (hsides q hq).mono fun _ hx => hx.2
      have h := eventually_mem_inter_iff_right_and_eq_of_opposite_halfSpaces
        ((inter_comm B A).trans hinter) ℓ (ℓ p) hsideB hsideA
      simpa only [hqlevel] using h
    have hboundaryB : ∀ q ∈ g '' stdSimplexBoundary 2 \ {p},
        ∀ᶠ x in 𝓝 q,
          x ∈ g '' stdSimplexBoundary 2 ↔ x ∈ B ∧ ℓ x = ℓ q := by
      intro q hq
      have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
      have hsideA := (hsides q hq).mono fun _ hx => hx.1
      have hsideB := (hsides q hq).mono fun _ hx => hx.2
      have h := eventually_mem_inter_iff_left_and_eq_of_opposite_halfSpaces
        ((inter_comm B A).trans hinter) ℓ (ℓ p) hsideB hsideA
      simpa only [hqlevel] using h
    obtain ⟨R₁, hR₁fin, hR₁space, hR₁, hR₁event⟩ :=
      exists_triangle_cap_with_singular_comparison_of_cap_below hdimE K hK ℓ hℓ
        hinj hfA hg hfAJ rfl hAD hunion
        (IsPLBall.isPolyhedron ⟨fB, hfB⟩ |>.isClosed) hAB hADinter
        (hDW.trans inter_subset_right) hDC hC hsep H hH hfixC hfixV hheight e T hT
        hTcard he htriangle (Or.inl hhalfA) hboundaryA
    obtain ⟨R₂, hR₂fin, hR₂space, hR₂, hR₂event⟩ :=
      exists_triangle_cap_with_singular_comparison hdimE K hK ℓ hℓ hinj hfB hg
        hfBJ rfl hBD ((union_comm B A).trans hunion)
        (IsPLBall.isPolyhedron ⟨fA, hfA⟩ |>.isClosed)
        ((inter_comm B A).trans_le hAB) hBDinter (hDW.trans inter_subset_right)
        hDC hC hsep H hH hfixC hfixV hheight e T hT hTcard he htriangle
        (Or.inr hhalfB) hboundaryB
    have hdelete₁ := eventually_encard_levelPolygons_cap_add_one_le_of_lower_side K
      hK.isCombinatorialManifold hdimE ℓ hℓ hinj hpv H hH hheight
      (IsPLBall.isPolyhedron ⟨fA, hfA⟩ |>.isClosed) hAK hJA hJsubD (by
        intro q hq
        have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
        rw [← hqlevel]
        exact hhalfA q hq)
    have hdelete₂ := eventually_encard_levelPolygons_cap_add_one_le_of_upper_side K
      hK.isCombinatorialManifold hdimE ℓ hℓ hinj hpv H hH hheight
      (IsPLBall.isPolyhedron ⟨fB, hfB⟩ |>.isClosed) hBK hJB hJsubD (by
        intro q hq
        have hqlevel : ℓ q = ℓ p := (hJ.2 hq.1).2
        rw [← hqlevel]
        exact hhalfB q hq)
    have hR₁vertices : R₁.vertices.Finite :=
      Set.Finite.preimage Finset.singleton_injective.injOn hR₁fin
    have hR₂vertices : R₂.vertices.Finite :=
      Set.Finite.preimage Finset.singleton_injective.injOn hR₂fin
    have hgeneral₁ : (R₁.vertices ∪ ((T.image e : Finset E) : Set E)).Finite :=
      hR₁vertices.union (T.image e).finite_toSet
    have hgeneral₂ : (R₂.vertices ∪ ((T.image e : Finset E) : Set E)).Finite :=
      hR₂vertices.union (T.image e).finite_toSet
    have hclose : ∀ᶠ f : E →L[ℝ] ℝ in 𝓝 ℓ, dist f ℓ < ε :=
      Metric.ball_mem_nhds ℓ hε
    obtain ⟨δ₁, hδ₁, hδgood₁⟩ := Metric.mem_nhds_iff.mp (hR₁event.and (hdelete₁.and hclose))
    obtain ⟨f₁, hfδ₁, hf₁ne, hf₁inj, hf₁order, hf₁cap⟩ :=
      exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_below_of_isPolyhedron
        hgeneral₁ hKvertices ℓ (LinearMap.toContinuousLinearMap m) hℓ hHD.isPolyhedron
        (H p) hlevelHD hmsep hδ₁
    obtain ⟨hf₁comparison, hf₁delete, hf₁ε⟩ := hδgood₁ hfδ₁
    have hcomparison₁ := hf₁comparison hf₁ne hf₁inj hf₁cap
    have hdecrease₁ := hf₁delete hf₁cap
    rw [← hR₁space] at hdecrease₁
    obtain ⟨δ₂, hδ₂, hδgood₂⟩ := Metric.mem_nhds_iff.mp (hR₂event.and (hdelete₂.and hclose))
    obtain ⟨f₂, hfδ₂, hf₂ne, hf₂inj, hf₂order, hf₂cap⟩ :=
      exists_continuousLinearMap_injOn_preserving_strict_order_and_halfSpace_of_isPolyhedron
        hgeneral₂ hKvertices ℓ (LinearMap.toContinuousLinearMap m) hℓ hHD.isPolyhedron
        (H p) hlevelHD hmsep hδ₂
    obtain ⟨hf₂comparison, hf₂delete, hf₂ε⟩ := hδgood₂ hfδ₂
    have hcomparison₂ := hf₂comparison hf₂ne hf₂inj hf₂cap
    have hdecrease₂ := hf₂delete hf₂cap
    rw [← hR₂space] at hdecrease₂
    exact ⟨A, B, D, g '' stdSimplexBoundary 2, H, R₁, R₂, f₁, f₂, hunion,
      hinter, hJ, hcount, hJsubD, hHD, hlevelHD, hH, hR₁fin, hR₁space, hR₁,
      hR₂fin, hR₂space, hR₂, hf₁ε, hf₁ne, hf₁inj.mono subset_union_left,
      hf₂ε, hf₂ne, hf₂inj.mono subset_union_left, hf₁order, hf₂order,
      Or.inr ⟨hf₁cap, hf₂cap⟩, hcomparison₁, hcomparison₂, hfixV, hfixW, hdecrease₁, hdecrease₂,
      hcap, hrecover, g, hg, rfl⟩

theorem exists_small_opposite_triangle_cap_pair_with_singular_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdimE : Module.finrank ℝ E = 3)
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K.vertices)
    {p : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (A B D J : Set E) (H : E ≃ₜ E) (R₁ R₂ : Geometry.SimplicialComplex ℝ E)
      (f₁ f₂ : E →L[ℝ] ℝ),
      A ∪ B = K.space ∧ A ∩ B = J ∧ J ∈ levelPolygons K.space ℓ (ℓ p) ∧
      (levelPolygons A ℓ (ℓ p)).encard + (levelPolygons B ℓ (ℓ p)).encard =
        (levelPolygons K.space ℓ (ℓ p)).encard + 1 ∧
      J ⊆ D ∧ IsPLBall 2 (H '' D) ∧ (∀ x ∈ H '' D, ℓ x = ℓ (H p)) ∧
      IsPLHomeomorphOn H univ univ ∧
      R₁.faces.Finite ∧ R₁.space = H '' (A ∪ D) ∧ IsPLSphere 2 R₁.space ∧
      R₂.faces.Finite ∧ R₂.space = H '' (B ∪ D) ∧ IsPLSphere 2 R₂.space ∧
      dist f₁ ℓ < ε ∧ f₁ ≠ 0 ∧ InjOn f₁ R₁.vertices ∧
      dist f₂ ℓ < ε ∧ f₂ ≠ 0 ∧ InjOn f₂ R₂.vertices ∧
      (∀ x ∈ K.vertices, ∀ y ∈ K.vertices, ℓ x < ℓ y → f₁ x < f₁ y) ∧
      (∀ x ∈ K.vertices, ∀ y ∈ K.vertices, ℓ x < ℓ y → f₂ x < f₂ y) ∧
      (((∀ x ∈ H '' D \ {H p}, f₁ (H p) < f₁ x) ∧
          (∀ x ∈ H '' D \ {H p}, f₂ x < f₂ (H p))) ∨
        ((∀ x ∈ H '' D \ {H p}, f₁ x < f₁ (H p)) ∧
          (∀ x ∈ H '' D \ {H p}, f₂ (H p) < f₂ x))) ∧
      (heightSingularPoints R₁.space f₁ \ {H p} ⊆
          heightSingularPoints K.space ℓ \ {p} ∧
        ∀ q ∈ K.vertices \ {p},
          (q ∈ heightSingularPoints R₁.space f₁ ↔
            q ∈ heightSingularPoints K.space ℓ ∧ q ∈ A) ∧
          (levelPolygons R₁.space f₁ (f₁ q)).encard ≤
            (levelPolygons K.space ℓ (ℓ q)).encard) ∧
      (heightSingularPoints R₂.space f₂ \ {H p} ⊆
          heightSingularPoints K.space ℓ \ {p} ∧
        ∀ q ∈ K.vertices \ {p},
          (q ∈ heightSingularPoints R₂.space f₂ ↔
            q ∈ heightSingularPoints K.space ℓ ∧ q ∈ B) ∧
          (levelPolygons R₂.space f₂ (f₂ q)).encard ≤
            (levelPolygons K.space ℓ (ℓ q)).encard) := by
  obtain ⟨A, B, D, J, H, R₁, R₂, f₁, f₂, hAB, hAJ, hJ, hcount, hJD, hD, hlevel,
    hH, hR₁fin, hR₁space, hR₁, hR₂fin, hR₂space, hR₂, hf₁close, hf₁ne, hf₁inj,
    hf₂close, hf₂ne, hf₂inj, hf₁order, hf₂order, hpush, hcomparison₁, hcomparison₂,
    -, -, -, -, -, -, -⟩ :=
    exists_small_opposite_triangle_cap_pair_with_level_comparison hdimE K hK ℓ hℓ hinj hp
      hW hWconv hKW hε
  exact ⟨A, B, D, J, H, R₁, R₂, f₁, f₂, hAB, hAJ, hJ, hcount, hJD, hD, hlevel,
    hH, hR₁fin, hR₁space, hR₁, hR₂fin, hR₂space, hR₂, hf₁close, hf₁ne, hf₁inj,
    hf₂close, hf₂ne, hf₂inj, hf₁order, hf₂order, hpush, hcomparison₁, hcomparison₂⟩
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/OppositeTriangleCapPerturbation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightIndexComparison.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem tsum_lt_tsum_enat_of_embedding
    {α β : Type*} [Finite α] [Finite β] (f : α → ℕ∞) (g : β → ℕ∞)
    (e : α ↪ β) (hf : ∀ a, f a ≠ ⊤) (hg : ∀ b, g b ≠ ⊤)
    (hle : ∀ a, f a ≤ g (e a))
    (hstrict : (∃ a, f a < g (e a)) ∨ ∃ b, b ∉ Set.range e ∧ 0 < g b) :
    ∑' a, f a < ∑' b, g b := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  let F : α → ℕ := fun a => (f a).toNat
  let G : β → ℕ := fun b => (g b).toNat
  have hleNat : ∀ a, F a ≤ G (e a) := by
    intro a
    exact ENat.toNat_le_toNat (hle a) (hg (e a))
  have hsumImage : ∑ b ∈ Finset.univ.image e, G b = ∑ a, G (e a) := by
    exact Finset.sum_image e.injective.injOn
  have hNat : ∑ a, F a < ∑ b, G b := by
    rcases hstrict with ⟨a, ha⟩ | ⟨b, hb, hbpos⟩
    · have haNat : F a < G (e a) := by
        rw [← ENat.natCast_lt_natCast]
        rwa [ENat.natCast_toNat (hf a), ENat.natCast_toNat (hg (e a))]
      have hlt : ∑ a, F a < ∑ a, G (e a) :=
        Finset.sum_lt_sum (fun a _ => hleNat a)
          ⟨a, Finset.mem_univ a, haNat⟩
      apply hlt.trans_le
      rw [← hsumImage]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · have hbnot : b ∉ Finset.univ.image e := by
        intro hmem
        obtain ⟨a, -, hab⟩ := Finset.mem_image.mp hmem
        exact hb ⟨a, hab⟩
      have hbposNat : 0 < G b := by
        apply ENat.natCast_lt_natCast.mp
        rw [Nat.cast_zero, ENat.natCast_toNat (hg b)]
        exact hbpos
      have hleSum : ∑ a, F a ≤ ∑ a, G (e a) :=
        Finset.sum_le_sum fun a _ => hleNat a
      apply hleSum.trans_lt
      rw [← hsumImage]
      exact Finset.sum_lt_sum_of_subset (Finset.subset_univ _)
        (Finset.mem_univ b) hbnot hbposNat (fun _ _ _ => Nat.zero_le _)
  have hsumf : ∑' a, f a = (↑(∑ a, F a) : ℕ∞) := by
    rw [tsum_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun a _ => (ENat.natCast_toNat (hf a)).symm
  have hsumg : ∑' b, g b = (↑(∑ b, G b) : ℕ∞) := by
    rw [tsum_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ => (ENat.natCast_toNat (hg b)).symm
  rw [hsumf, hsumg, ENat.natCast_lt_natCast]
  exact hNat

theorem heightIndex_lt_of_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLSphere 2 K.space) (hR : IsPLSphere 2 R.space)
    (hdimE : Module.finrank ℝ E = 3)
    (ℓ f : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hf : f ≠ 0)
    (hinj : InjOn ℓ K.vertices) (hfinj : InjOn f R.vertices)
    (e : heightSingularPoints R.space f ↪ heightSingularPoints K.space ℓ)
    (hle : ∀ q : heightSingularPoints R.space f,
      (levelPolygons R.space f (f q)).encard - 1 ≤
        (levelPolygons K.space ℓ (ℓ (e q))).encard - 1)
    (hstrict :
      (∃ q : heightSingularPoints R.space f,
        (levelPolygons R.space f (f q)).encard - 1 <
        (levelPolygons K.space ℓ (ℓ (e q))).encard - 1) ∨
      ∃ q : heightSingularPoints K.space ℓ, q ∉ Set.range e ∧
        0 < (levelPolygons K.space ℓ (ℓ q)).encard - 1) :
    heightIndex R.space f < heightIndex K.space ℓ := by
  have hℓlin : ℓ.toLinearMap ≠ 0 := by
    intro hz
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  have hflin : f.toLinearMap ≠ 0 := by
    intro hz
    apply hf
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) hz
  let _ : Finite (heightSingularPoints R.space f) :=
    (finite_heightSingularPoints R
      hR.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE f.toLinearMap hflin hfinj).to_subtype
  let _ : Finite (heightSingularPoints K.space ℓ) :=
    (finite_heightSingularPoints K
      hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ.toLinearMap hℓlin hinj).to_subtype
  apply tsum_lt_tsum_enat_of_embedding
    (fun q : heightSingularPoints R.space f =>
      (levelPolygons R.space f (f q)).encard - 1)
    (fun q : heightSingularPoints K.space ℓ =>
      (levelPolygons K.space ℓ (ℓ q)).encard - 1) e
  · intro q
    exact (lt_of_le_of_lt tsub_le_self
      (finite_levelPolygons R
        (fun s hs => hR.isCombinatorialManifold.card_le R hs)
        hdimE f.toLinearMap hflin hfinj (f q)).encard_lt_top).ne
  · intro q
    exact (lt_of_le_of_lt tsub_le_self
      (finite_levelPolygons K
        (fun s hs => hK.isCombinatorialManifold.card_le K hs)
        hdimE ℓ.toLinearMap hℓlin hinj (ℓ q)).encard_lt_top).ne
  · exact hle
  · exact hstrict

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightIndexComparison.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HeightIndexReduction.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem enat_sub_one_lt_of_add_one_le {a b : ℕ∞} (hb : b ≠ ⊤)
    (hpos : 0 < b - 1) (hle : a + 1 ≤ b) : a - 1 < b - 1 := by
  have hab : a ≤ b := (le_add_of_nonneg_right (show (0 : ℕ∞) ≤ 1 from zero_le)).trans hle
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb hab
  lift a to ℕ using ha
  lift b to ℕ using hb
  norm_cast at *
  omega

theorem heightIndex_lt_of_singular_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K R : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite R.faces]
    (hK : IsPLSphere 2 K.space) (hR : IsPLSphere 2 R.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ f : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hf : f ≠ 0)
    (hinj : InjOn ℓ K.vertices) (hfinj : InjOn f R.vertices)
    {p q : E} (hp : p ∈ heightSingularPoints K.space ℓ)
    (hpos : 0 < (levelPolygons K.space ℓ (ℓ p)).encard - 1)
    (hother : heightSingularPoints R.space f \ {q} ⊆ heightSingularPoints K.space ℓ \ {p})
    (hcount : ∀ x ∈ K.vertices \ {p}, (levelPolygons R.space f (f x)).encard ≤
      (levelPolygons K.space ℓ (ℓ x)).encard)
    (hqcount : (levelPolygons R.space f (f q)).encard + 1 ≤
      (levelPolygons K.space ℓ (ℓ p)).encard) :
    heightIndex R.space f < heightIndex K.space ℓ := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  have hfinite : (levelPolygons K.space ℓ (ℓ p)).encard ≠ ⊤ :=
    (finite_levelPolygons K (fun s hs => hK.isCombinatorialManifold.card_le K hs)
      hdimE ℓ.toLinearMap hlinear hinj (ℓ p)).encard_lt_top.ne
  have hpointlt := enat_sub_one_lt_of_add_one_le hfinite hpos hqcount
  let e : heightSingularPoints R.space f → heightSingularPoints K.space ℓ := fun x =>
    if hx : (x : E) = q then ⟨p, hp⟩ else ⟨x, (hother ⟨x.property, hx⟩).1⟩
  have heq : ∀ x : heightSingularPoints R.space f, (x : E) = q → (e x : E) = p := by
    intro x hx
    simp only [e, dite_eq_left hx]
  have hne : ∀ x : heightSingularPoints R.space f, (x : E) ≠ q → (e x : E) = x := by
    intro x hx
    simp only [e, dite_eq_right hx]
  have heinj : Function.Injective e := by
    intro x y hxy
    have hval := congrArg Subtype.val hxy
    by_cases hx : (x : E) = q
    · by_cases hy : (y : E) = q
      · exact Subtype.ext (hx.trans hy.symm)
      · rw [heq x hx, hne y hy] at hval
        exact ((hother ⟨y.property, hy⟩).2 hval.symm).elim
    · by_cases hy : (y : E) = q
      · rw [hne x hx, heq y hy] at hval
        exact ((hother ⟨x.property, hx⟩).2 hval).elim
      · exact Subtype.ext ((hne x hx).symm.trans (hval.trans (hne y hy)))
  apply heightIndex_lt_of_embedding K R hK hR hdimE ℓ f hℓ hf hinj hfinj ⟨e, heinj⟩
  · intro x
    by_cases hx : (x : E) = q
    · change _ ≤ (levelPolygons K.space ℓ (ℓ (e x))).encard - 1
      rw [heq x hx, hx]
      exact hpointlt.le
    · change _ ≤ (levelPolygons K.space ℓ (ℓ (e x))).encard - 1
      rw [hne x hx]
      have hxold := hother ⟨x.property, hx⟩
      have hxv := heightSingularPoints_subset_vertices K
        hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary hdimE ℓ.toLinearMap
        hlinear hinj hxold.1
      exact tsub_le_tsub_right (hcount x ⟨hxv, hxold.2⟩) 1
  · by_cases hq : q ∈ heightSingularPoints R.space f
    · refine Or.inl ⟨⟨q, hq⟩, ?_⟩
      change _ < (levelPolygons K.space ℓ (ℓ (e ⟨q, hq⟩))).encard - 1
      rw [heq ⟨q, hq⟩ rfl]
      exact hpointlt
    · refine Or.inr ⟨⟨p, hp⟩, ?_, hpos⟩
      rintro ⟨x, hx⟩
      have hxq : (x : E) ≠ q := fun h => hq (h ▸ x.property)
      have hval := congrArg Subtype.val hx
      change (e x : E) = p at hval
      rw [hne x hxq] at hval
      exact (hother ⟨x.property, hxq⟩).2 hval

theorem exists_cap_pair_heightIndex_lt_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (hK : IsPLSphere 2 K.space)
    (hdimE : Module.finrank ℝ E = 3) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K.vertices) (hindex : 0 < heightIndex K.space ℓ)
    {W : Set E} (hW : IsOpen W) (hWconv : Convex ℝ W) (hKW : K.space ⊆ W) :
    ∃ (R₁ R₂ : Geometry.SimplicialComplex ℝ E) (H : E ≃ₜ E)
      (f₁ f₂ : E →L[ℝ] ℝ) (D : Set E) (u : (Fin 3 → ℝ) → E) (r : ℝ),
      R₁.faces.Finite ∧ R₂.faces.Finite ∧ IsPLSphere 2 R₁.space ∧ IsPLSphere 2 R₂.space ∧
      f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ InjOn f₁ R₁.vertices ∧ InjOn f₂ R₂.vertices ∧
      heightIndex R₁.space f₁ < heightIndex K.space ℓ ∧
      heightIndex R₂.space f₂ < heightIndex K.space ℓ ∧
      IsPLHomeomorphOn H univ univ ∧ EqOn H id Wᶜ ∧ H '' K.space ⊆ W ∧
      IsPLHomeomorphOn u (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ D ⊆ {x | ℓ x = r} ∧
      R₁.space ∩ R₂.space = D ∧
      (R₁.space ∪ R₂.space) \ (D \ (u '' stdSimplexBoundary 2)) = H '' K.space := by
  classical
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : E →ₗ[ℝ] ℝ => a x) h
  let _ : Fintype (heightSingularPoints K.space ℓ) :=
    (finite_heightSingularPoints K hK.isCombinatorialManifold.isCombinatorialManifoldWithBoundary
      hdimE ℓ.toLinearMap hlinear hinj).fintype
  have hsum : 0 < ∑ p : heightSingularPoints K.space ℓ,
      ((levelPolygons K.space ℓ (ℓ p)).encard - 1) := by
    simpa only [heightIndex, tsum_fintype] using hindex
  obtain ⟨p, -, hppos⟩ := Finset.sum_pos_iff.mp hsum
  obtain ⟨A, B, D, J, H, R₁, R₂, f₁, f₂, hunion, -, -, -, -, -, hlevel, hH,
    hR₁fin, hR₁space, hR₁, hR₂fin, hR₂space, hR₂, -, hf₁ne, hf₁inj, -, hf₂ne,
    hf₂inj, -, -, -, hcomparison₁, hcomparison₂, -, hfixW, hdecrease₁, hdecrease₂,
    hcap, hrecover, g, hg, hgJ⟩ :=
    exists_small_opposite_triangle_cap_pair_with_level_comparison hdimE K hK ℓ hℓ hinj
      p.property hW hWconv hKW (show (0 : ℝ) < 1 by norm_num)
  let _ : Finite R₁.faces := hR₁fin.to_subtype
  let _ : Finite R₂.faces := hR₂fin.to_subtype
  have hAK : A ⊆ K.space := subset_union_left.trans_eq hunion
  have hBK : B ⊆ K.space := subset_union_right.trans_eq hunion
  have hAcount : (levelPolygons A ℓ (ℓ p)).encard ≤
      (levelPolygons K.space ℓ (ℓ p)).encard := Set.encard_le_encard (by
    intro C hC
    exact ⟨hC.1, fun x hx => ⟨hAK (hC.2 hx).1, (hC.2 hx).2⟩⟩)
  have hBcount : (levelPolygons B ℓ (ℓ p)).encard ≤
      (levelPolygons K.space ℓ (ℓ p)).encard := Set.encard_le_encard (by
    intro C hC
    exact ⟨hC.1, fun x hx => ⟨hBK (hC.2 hx).1, (hC.2 hx).2⟩⟩)
  have hlt₁ := heightIndex_lt_of_singular_comparison K R₁ hK hR₁ hdimE ℓ f₁ hℓ hf₁ne
    hinj hf₁inj p.property hppos hcomparison₁.1 (fun x hx => (hcomparison₁.2 x hx).2)
    (hdecrease₁.trans hAcount)
  have hlt₂ := heightIndex_lt_of_singular_comparison K R₂ hK hR₂ hdimE ℓ f₂ hℓ hf₂ne
    hinj hf₂inj p.property hppos hcomparison₂.1 (fun x hx => (hcomparison₂.2 x hx).2)
    (hdecrease₂.trans hBcount)
  have hHKW : H '' K.space ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hnot
    have heq : H x = x := H.injective (hfixW hnot)
    exact hnot (heq.symm ▸ hKW hx)
  have hu : IsPLHomeomorphOn (H ∘ g) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (H '' D) :=
    hg.trans (hH.restrict (IsPLBall.isPolyhedron ⟨g, hg⟩) (subset_univ D))
  have hub : (H ∘ g) '' stdSimplexBoundary 2 = H '' J := by rw [image_comp, hgJ]
  refine ⟨R₁, R₂, H, f₁, f₂, H '' D, H ∘ g, ℓ (H p), hR₁fin, hR₂fin, hR₁, hR₂,
    hf₁ne, hf₂ne, hf₁inj, hf₂inj, hlt₁, hlt₂, hH, hfixW, hHKW, hu, hlevel, ?_, ?_⟩
  · rw [hR₁space, hR₂space, ← image_inter H.injective, hcap]
  · rw [hR₁space, hR₂space, hub, ← image_union, ← image_sdiff H.injective,
      ← image_sdiff H.injective, hrecover]
end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HeightIndexReduction.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SchoenfliesReduction.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem isSimplyEmbedded_of_heightIndex_zero_case (I : SchoenfliesInput)
    (hzero : ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      Finite K.faces → IsPLSphere 2 K.space →
      ∀ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ ≠ 0 → InjOn ℓ K.vertices →
        heightIndex K.space ℓ = 0 → IsSimplyEmbedded K.space)
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : IsPLSphere 2 S) : IsSimplyEmbedded S := by
  classical
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hrec : ∀ n : ℕ, ∀ (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))),
      Finite K.faces → IsPLSphere 2 K.space →
      ∀ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ ≠ 0 → InjOn ℓ K.vertices →
        heightIndex K.space ℓ = n → IsSimplyEmbedded K.space := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hKfin hK ℓ hℓ hinj hindex
      let _ : Finite K.faces := hKfin
      by_cases hz : heightIndex K.space ℓ = 0
      · exact hzero K hKfin hK ℓ hℓ hinj hz
      have hpos : 0 < heightIndex K.space ℓ := lt_of_le_of_ne zero_le (Ne.symm hz)
      refine ⟨hK, ?_⟩
      intro W hWconv hW hKW
      obtain ⟨R₁, R₂, H, f₁, f₂, D, u, r, hR₁fin, hR₂fin, hR₁, hR₂, hf₁ne, hf₂ne,
        hf₁inj, hf₂inj, hlt₁, hlt₂, hH, hfixW, hHKW, hu, hDlevel, hinter, hrecover⟩ :=
        exists_cap_pair_heightIndex_lt_of_pos K hK hdim ℓ hℓ hinj hpos hW hWconv hKW
      let _ : Finite R₁.faces := hR₁fin.to_subtype
      let _ : Finite R₂.faces := hR₂fin.to_subtype
      have hf₁linear : f₁.toLinearMap ≠ 0 := by
        intro h
        apply hf₁ne
        ext x
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
      have hf₂linear : f₂.toLinearMap ≠ 0 := by
        intro h
        apply hf₂ne
        ext x
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
      have hcast₁ : ((heightIndex R₁.space f₁).toNat : ℕ∞) = heightIndex R₁.space f₁ :=
        natCast_toNat_heightIndex R₁ hR₁.isCombinatorialManifold hdim
        f₁.toLinearMap hf₁linear hf₁inj
      have hcast₂ : ((heightIndex R₂.space f₂).toNat : ℕ∞) = heightIndex R₂.space f₂ :=
        natCast_toNat_heightIndex R₂ hR₂.isCombinatorialManifold hdim
        f₂.toLinearMap hf₂linear hf₂inj
      have hnat₁ : (heightIndex R₁.space f₁).toNat < n := by
        rw [← ENat.natCast_lt_natCast, hcast₁, ← hindex]
        exact hlt₁
      have hnat₂ : (heightIndex R₂.space f₂).toNat < n := by
        rw [← ENat.natCast_lt_natCast, hcast₂, ← hindex]
        exact hlt₂
      have hsimple₁ := ih _ hnat₁ R₁ inferInstance hR₁ f₁ hf₁ne hf₁inj hcast₁.symm
      have hsimple₂ := ih _ hnat₂ R₂ inferInstance hR₂ f₂ hf₂ne hf₂inj hcast₂.symm
      have hlinear : ℓ.toLinearMap ≠ 0 := by
        intro h
        apply hℓ
        ext x
        exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
      have hsimple := I.isSimplyEmbedded_union_sdiff_diskInterior R₁.space R₂.space D u
        ℓ.toLinearMap r hsimple₁ hsimple₂ hu hlinear hDlevel hinter
      rw [hrecover] at hsimple
      obtain ⟨T, G, hT, hcard, hG, hGS, hGfix⟩ := hsimple.2 W hWconv hW hHKW
      refine ⟨T, H.trans G, hT, hcard, hH.trans hG, ?_, ?_⟩
      · change (G ∘ H) '' K.space = _
        rwa [image_comp]
      · intro x hx
        change G (H x) = x
        rw [hfixW hx]
        exact hGfix hx
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLSphere 2 K.space := hKS.symm ▸ hS
  have hvertices : K.vertices.Finite :=
    Set.Finite.preimage Finset.singleton_injective.injOn hKfin
  obtain ⟨ℓ, -, hℓ, hinj⟩ := exists_continuousLinearMap_ne_zero_injOn hvertices 0
    (show (0 : ℝ) < 1 by norm_num)
  have hlinear : ℓ.toLinearMap ≠ 0 := by
    intro h
    apply hℓ
    ext x
    exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ => a x) h
  have hcast := natCast_toNat_heightIndex K hK.isCombinatorialManifold hdim
    ℓ.toLinearMap hlinear hinj
  rw [← hKS]
  exact hrec _ K inferInstance hK ℓ hℓ hinj hcast.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SchoenfliesReduction.lean ======
