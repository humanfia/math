-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionVolume.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionCharts.lean, DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionFromSides.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.Section34SeamVolumeExtension
import Submission.DG.Topology.PiecewiseLinear.Section34SeamCorrectionShortening

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionVolume.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_volume_extension_preserving_annulus_rims
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1))
    {u : E → E}
    (hu : IsPLHomeomorphOn u (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1))
      (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)))
    (hurim : ∀ r ∈ ({0, 1} : Set ℝ), u '' (f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1)) =
      f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E) (H : E → E)
      (ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ) (ν : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      IsPLHomeomorphOn σ ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        σ ((stdTriangleLoop t, a), b) = f ((a, b), t)) ∧
      IsPLHomeomorphOn H R R ∧
      IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      EqOn H u (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        H (σ (z, v)) = σ (ψ z, v)) ∧
      ∀ r ∈ ({0, 1} : Set ℝ), IsPLHomeomorphOn (ν r) (stdSimplexBoundary 2)
        (stdSimplexBoundary 2) ∧
        (∀ z ∈ stdSimplexBoundary 2, ψ (z, r) = (ν r z, r)) ∧
        ∀ z ∈ stdSimplexBoundary 2, ∀ v ∈ Icc (0 : ℝ) 1,
          H (σ ((z, r), v)) = σ ((ν r z, r), v) := by
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  have hS : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  obtain ⟨ρ, hρ, hρf, hρlevels⟩ := hf.exists_annulus_chart_of_base_arc_with_levels hends
    (hI.isPLHomeomorphOn_prod_const (0 : ℝ))
    (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1))
  let A := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1
  let ψ := Function.invFunOn ρ A ∘ u ∘ ρ
  have hψ : IsPLHomeomorphOn ψ A A := (hρ.trans hu).trans hρ.symm
  have hψrim (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) :
      ψ '' (stdSimplexBoundary 2 ×ˢ {r}) = stdSimplexBoundary 2 ×ˢ {r} := by
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hlevel : ρ '' (stdSimplexBoundary 2 ×ˢ {r}) =
        f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1) := by
      simpa only [image_singleton] using hρlevels {r} (singleton_subset_iff.mpr hrI)
    change (Function.invFunOn ρ A ∘ (u ∘ ρ)) '' _ = _
    rw [image_comp, image_comp, hlevel, hurim r hr, ← hlevel, ← image_comp]
    have heq : EqOn (Function.invFunOn ρ A ∘ ρ) id
        (stdSimplexBoundary 2 ×ˢ {r}) := by
      intro z hz
      exact hρ.bijOn.invOn_invFunOn.1 ⟨hz.1, hz.2.symm ▸ hrI⟩
    exact heq.image_eq.trans (image_id _)
  let ν := fun r z => (ψ (z, r)).1
  have hν (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) :
      IsPLHomeomorphOn (ν r) (stdSimplexBoundary 2) (stdSimplexBoundary 2) ∧
        ∀ z ∈ stdSimplexBoundary 2, ψ (z, r) = (ν r z, r) := by
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    have hrim := hψ.restrict (hS.prod (isHPolytope_singleton r).isPolyhedron)
      (prod_mono_right (singleton_subset_iff.mpr hrI))
    rw [hψrim r hr] at hrim
    refine ⟨((hS.isPLHomeomorphOn_prod_const r).trans hrim).trans
      (hS.isPLHomeomorphOn_fst_prod_const r), ?_⟩
    intro z hz
    have hm : ψ (z, r) ∈ stdSimplexBoundary 2 ×ˢ {r} :=
      hrim.bijOn.mapsTo (show (z, r) ∈ stdSimplexBoundary 2 ×ˢ {r} from ⟨hz, rfl⟩)
    exact Prod.ext rfl hm.2
  obtain ⟨σ, H, hσ, hσf, hH, hconj⟩ := hf.exists_product_extension_of_annulus_map hends hψ
  have hσρ (z : (Fin 3 → ℝ) × ℝ) (hz : z ∈ A) : σ (z, 0) = ρ z := by
    obtain ⟨t, ht, heq⟩ := stdTriangleLoop_image.symm.subset hz.1
    have hz' : z = (stdTriangleLoop t, z.2) := Prod.ext heq.symm rfl
    rw [hz', hσf z.2 hz.2 0 (by norm_num) t ht, hρf z.2 hz.2 t ht]
  refine ⟨σ, H, ψ, ν, hσ, hσf, hH, hψ, ?_, hconj, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := hρ.bijOn.surjOn hy
    rw [← hσρ z hz, hconj z hz 0 (by norm_num),
      hσρ (ψ z) (hψ.bijOn.mapsTo hz), hσρ z hz]
    exact hρ.bijOn.invOn_invFunOn.2 (hu.bijOn.mapsTo (hρ.bijOn.mapsTo hz))
  · intro r hr
    refine ⟨(hν r hr).1, (hν r hr).2, ?_⟩
    intro z hz v hv
    have hrI : r ∈ Icc (0 : ℝ) 1 := by rcases hr with rfl | rfl <;> norm_num
    rw [hconj (z, r) ⟨hz, hrI⟩ v hv, (hν r hr).2 z hz]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionVolume.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionCharts.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_square_annulus_seam_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1)) :
    ∃ φ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1)
        (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
        φ (stdTriangleLoop s, t) = f ((t / 2 + 1 / 2, 0), s)) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 0) =
        f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ∧
      φ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) =
        f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1,
        φ '' (stdSimplexBoundary 2 ×ˢ {t}) =
          f '' ({(t / 2 + 1 / 2, 0)} ×ˢ Icc (0 : ℝ) 1) := by
  have hI : IsPolyhedron (Icc (0 : ℝ) 1) := isHPolytope_Icc.isPolyhedron
  have hS : IsPolyhedron (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using
      (isPLSphere_simplexBoundary_std 1).isPolyhedron
  obtain ⟨ρ, hρ, hρf, hρlevels⟩ := hf.exists_annulus_chart_of_base_arc_with_levels hends
    (hI.isPLHomeomorphOn_prod_const (0 : ℝ))
    (prod_mono_right (by norm_num : ({0} : Set ℝ) ⊆ Icc 0 1))
  let η : ℝ → ℝ := fun t => t / 2 + 1 / 2
  have hη {a b c d : ℝ} (ha : a / 2 + 1 / 2 = c) (hb : b / 2 + 1 / 2 = d) :
      IsPLHomeomorphOn η (Icc a b) (Icc c d) := by
    simpa only [η, div_eq_mul_inv, mul_comm, one_mul] using
      isPLHomeomorphOn_mul_add_Icc (by norm_num : (0 : ℝ) < 1 / 2)
        (show (1 / 2 : ℝ) * a + 1 / 2 = c by linarith)
        (show (1 / 2 : ℝ) * b + 1 / 2 = d by linarith)
  have hηfull := hη (by norm_num : (-1 : ℝ) / 2 + 1 / 2 = 0)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  let φ := ρ ∘ Prod.map id η
  have hφ := (hS.isPLHomeomorphOn_id.prodMap hηfull).trans hρ
  have hlevel (I : Set ℝ) (hI' : I ⊆ Icc (-1 : ℝ) 1) :
      φ '' (stdSimplexBoundary 2 ×ˢ I) =
        f '' (((fun t => (η t, (0 : ℝ))) '' I) ×ˢ Icc (0 : ℝ) 1) := by
    change (ρ ∘ Prod.map id η) '' _ = _
    rw [image_comp, prodMap_image_prod, image_id,
      hρlevels (η '' I) ((image_mono hI').trans hηfull.image_eq.subset), image_image]
  refine ⟨φ, hφ, ?_, ?_, ?_, ?_⟩
  · intro t ht s hs
    exact hρf (η t) (hηfull.bijOn.mapsTo ht) s hs
  · rw [hlevel _ (Icc_subset_Icc le_rfl (by norm_num))]
    have hn := hη (by norm_num : (-1 : ℝ) / 2 + 1 / 2 = 0)
      (by norm_num : (0 : ℝ) / 2 + 1 / 2 = 1 / 2)
    rw [show (fun t => (η t, (0 : ℝ))) = (fun t => (t, (0 : ℝ))) ∘ η from rfl,
      image_comp, hn.image_eq, ← prod_singleton]
  · rw [hlevel _ (Icc_subset_Icc (by norm_num) le_rfl)]
    have hp := hη (by norm_num : (0 : ℝ) / 2 + 1 / 2 = 1 / 2)
      (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
    rw [show (fun t => (η t, (0 : ℝ))) = (fun t => (t, (0 : ℝ))) ∘ η from rfl,
      image_comp, hp.image_eq, ← prod_singleton]
  · intro t ht
    rw [hlevel {t} (singleton_subset_iff.mpr ht), image_singleton]

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionCharts.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionFromSides.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsCylindricalDiagram.exists_seam_volume_correction_of_surface_sides
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : (ℝ × ℝ) × ℝ → E} {R P N W : Set E}
    (hf : IsCylindricalDiagram f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) R)
    (hends : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f (p, 0) = f (p, 1))
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifoldWithBoundary 2 L)
    (hAL : f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆ L.space)
    {d : ℝ} (hd : 0 < d) {ρ : (Fin 3 → ℝ) × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (stdSimplexBoundary 2 ×ˢ Icc (-d) d) W)
    (hWL : W ⊆ L.space)
    (hzero : ∀ s ∈ Icc (0 : ℝ) 1, ρ (stdTriangleLoop s, 0) = f ((1 / 2, 0), s))
    (hpos : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) d) ⊆ P)
    (hneg : ρ '' (stdSimplexBoundary 2 ×ˢ Icc (-d) 0) ⊆ N)
    (hAP : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩ P =
      f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1))
    (hAN : (f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∩ N =
      f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) :
    ∃ (e : ℝ) (H : E → E) (σ : ((Fin 3 → ℝ) × ℝ) × ℝ → E)
      (ψ : (Fin 3 → ℝ) × ℝ → (Fin 3 → ℝ) × ℝ) (ν : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)),
      0 < e ∧ e ≤ d ∧ e ≤ 1 ∧ IsPLHomeomorphOn H R R ∧
      IsPLHomeomorphOn σ ((stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1) R ∧
      (∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        σ ((stdTriangleLoop t, a), b) = f ((a, b), t)) ∧
      IsPLHomeomorphOn ψ (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1)
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        H (σ (z, v)) = σ (ψ z, v)) ∧
      (H '' (f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (H '' (f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) =
        f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1)) ∧
      (∀ t ∈ Icc (-e) e, ∀ s ∈ Icc (0 : ℝ) 1,
        H (f ((t / 2 + 1 / 2, 0), s)) = ρ (stdTriangleLoop s, t)) ∧
      ∀ r ∈ ({0, 1} : Set ℝ), IsPLHomeomorphOn (ν r) (stdSimplexBoundary 2)
        (stdSimplexBoundary 2) ∧
        (∀ z ∈ stdSimplexBoundary 2, ψ (z, r) = (ν r z, r)) ∧
        ∀ z ∈ stdSimplexBoundary 2, ∀ v ∈ Icc (0 : ℝ) 1,
          H (σ ((z, r), v)) = σ ((ν r z, r), v) := by
  obtain ⟨φ, hφ, hφf, hφneg, hφpos, hφlevel⟩ :=
    hf.exists_square_annulus_seam_chart hends
  have hcore (z) (hz : z ∈ stdSimplexBoundary 2) : ρ (z, 0) = φ (z, 0) := by
    obtain ⟨s, hs, rfl⟩ := stdTriangleLoop_image.symm.subset hz
    have hh := hφf 0 (by norm_num) s hs
    norm_num at hh
    exact (hzero s hs).trans hh.symm
  obtain ⟨e, F, he, hed, he1, hF, -, hFrim, hFN, hFP, hmatch⟩ :=
    hφ.exists_bicollar_matching_from_surface_sides L hL hAL hd hρ hWL hcore hpos hneg
      (hAP.trans hφpos.symm) (hAN.trans hφneg.symm)
  have hFrim' (r : ℝ) (hr : r ∈ ({0, 1} : Set ℝ)) :
      F '' (f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1)) =
        f '' ({(r, 0)} ×ˢ Icc (0 : ℝ) 1) := by
    rcases hr with rfl | rfl
    · have hh := hFrim (-1) (by simp)
      rw [hφlevel (-1) (by norm_num)] at hh
      norm_num at hh ⊢
      exact hh
    · have hh := hFrim 1 (by simp)
      rw [hφlevel 1 (by norm_num)] at hh
      norm_num at hh ⊢
      exact hh
  obtain ⟨σ, H, ψ, ν, hσ, hσf, hH, hψ, hHF, hconj, hν⟩ :=
    hf.exists_volume_extension_preserving_annulus_rims hends hF hFrim'
  refine ⟨e, H, σ, ψ, ν, he, hed, he1, hH, hσ, hσf, hψ, hconj, ?_, ?_, ?_, hν⟩
  · have hsub : f '' ((Icc (0 : ℝ) (1 / 2) ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆
        f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) :=
      image_mono (prod_mono_left (prod_mono_left
        (Icc_subset_Icc le_rfl (by norm_num))))
    exact (hHF.mono hsub).image_eq.trans (hAN ▸ hFN)
  · have hsub : f '' ((Icc (1 / 2 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) ⊆
        f '' ((Icc (0 : ℝ) 1 ×ˢ {0}) ×ˢ Icc (0 : ℝ) 1) :=
      image_mono (prod_mono_left (prod_mono_left
        (Icc_subset_Icc (by norm_num) le_rfl)))
    exact (hHF.mono hsub).image_eq.trans (hAP ▸ hFP)
  · intro t ht s hs
    have htI : t ∈ Icc (-1 : ℝ) 1 :=
      Icc_subset_Icc (neg_le_neg he1) he1 ht
    have hloop := stdTriangleLoop_image.subset (mem_image_of_mem stdTriangleLoop hs)
    rw [← hφf t htI s hs]
    exact (hHF (hφ.bijOn.mapsTo ⟨hloop, htI⟩)).trans
      (hmatch (stdTriangleLoop s) hloop t ht)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Section34SeamCorrectionFromSides.lean ======
