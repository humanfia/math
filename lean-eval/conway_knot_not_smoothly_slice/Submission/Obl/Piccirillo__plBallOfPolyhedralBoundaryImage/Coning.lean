-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/Coning.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CompactRegion
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pasting

open LeanEval.KnotTheory Set Topology AffineMap
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every ray ending on the frontier stays in the interior up to its endpoint. -/
def IsRadialCenter (a : E) (K : Set E) : Prop :=
  a ∈ interior K ∧ ∀ y ∈ frontier K, openSegment ℝ a y ⊆ interior K

theorem radialCenter_of_convex {a : E} {K : Set E} (hK : Convex ℝ K) (ha : a ∈ interior K) :
    IsRadialCenter a K :=
  ⟨ha, fun _ hy => hK.openSegment_interior_closure_subset_interior ha hy.1⟩

private theorem lineMap_mem_interior_of_center {a y : E} {K : Set E} (ha : IsRadialCenter a K)
    (hy : y ∈ frontier K) {r : ℝ} (hr : r ∈ Ico 0 1) : lineMap a y r ∈ interior K := by
  rcases hr.1.eq_or_lt with he | hp
  · simpa [← he] using ha.1
  · exact ha.2 y hy (lineMap_mem_openSegment ℝ a y ⟨hp, hr.2⟩)

private noncomputable def radialProjection {K : Set E} (hK : IsCompact K)
    {a : E} (ha : IsRadialCenter a K) : C(unitInterval × frontier K, K) where
  toFun p := ⟨lineMap a p.2.val p.1.val, by
    rcases p.1.2.2.eq_or_lt with he | hl
    · simpa only [he, lineMap_apply_one] using hK.isClosed.frontier_subset p.2.2
    · exact interior_subset (lineMap_mem_interior_of_center ha p.2.2 ⟨p.1.2.1, hl⟩)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [lineMap_apply_module]
    fun_prop

/-- Beyond any point of a compact set on a ray, there is a last point on the frontier. -/
private theorem last_on_ray {K : Set E} (hK : IsCompact K) {a x : E} (hx : x ∈ K) (hne : a ≠ x) :
    ∃ m : ℝ, 1 ≤ m ∧ lineMap a x m ∈ frontier K := by
  let S : Set ℝ := Ici (1 : ℝ) ∩ (lineMap a x) ⁻¹' K
  have hcont : Continuous (lineMap a x : ℝ → E) := (lineMap (k := ℝ) a x).continuous_of_finiteDimensional
  have hS : IsClosed S := isClosed_Ici.inter (hK.isClosed.preimage hcont)
  have hone : (1 : ℝ) ∈ S := ⟨(le_refl (1 : ℝ)), by simpa [S] using hx⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall a
  have hb : BddAbove S := by
    refine ⟨R / dist a x, fun r hr => (le_div_iff₀ (dist_pos.mpr hne)).mpr ?_⟩
    have he := Metric.mem_closedBall.mp (hR hr.2)
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hr.1)] at he
    exact he
  have hm := hS.csSup_mem ⟨1, hone⟩ hb
  refine ⟨sSup S, hm.1, subset_closure hm.2, fun h => ?_⟩
  have hn := (isOpen_interior.preimage hcont).mem_nhds h
  obtain ⟨l,u,hlu,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨v,hmv,hv⟩ := exists_between hlu.2
  have hvS : v ∈ S := ⟨hm.1.trans hmv.le, (interior_subset (s := K) (hu ⟨hlu.1.trans hmv, hv⟩))⟩
  exact hmv.not_ge (le_csSup hb hvS)

/-- A compact set is contained in every convex set containing its frontier. On a
line through any point of the compact set, take the last point in each direction. -/
theorem compact_subset_convex_of_frontier [Nontrivial E] {K W : Set E} (hK : IsCompact K)
    (hW : Convex ℝ W) (hf : frontier K ⊆ W) : K ⊆ W := by
  intro x hx
  obtain ⟨a,ha⟩ := exists_ne x
  obtain ⟨r,_,hz⟩ := last_on_ray hK hx ha
  let z := lineMap a x r
  by_cases he : z = x
  · exact he ▸ hf hz
  obtain ⟨m,hm,hy⟩ := last_on_ray hK hx he
  have hpos : 0 < m := zero_lt_one.trans_le hm
  have hp := hW.segment_subset (hf hz) (hf hy)
    (lineMap_mem_segment ℝ z (lineMap z x m) (show m⁻¹ ∈ Icc 0 1 from
      ⟨inv_nonneg.mpr hpos.le,inv_le_one_of_one_le₀ hm⟩))
  simpa only [lineMap_lineMap_right,inv_mul_cancel₀ hpos.ne',lineMap_apply_one] using hp

/-- A compact region with a radial center is the quotient of the radial cylinder by
its zero end. A shorter ray meeting a longer one would put its endpoint in the interior. -/
private theorem radial_projection_properties {K : Set E} (hK : IsCompact K)
    {a : E} (ha : IsRadialCenter a K) (hne : (frontier K).Nonempty) :
    Function.Surjective (radialProjection hK ha) ∧
    ∀ p q : unitInterval × frontier K,
      radialProjection hK ha p = radialProjection hK ha q ↔
        p.1 = q.1 ∧ (p.1 = 0 ∨ p.2 = q.2) := by
  have order {p q : unitInterval × frontier K}
      (h : lineMap a p.2.val p.1.val = lineMap a q.2.val q.1.val) : q.1.val ≤ p.1.val := by
    by_contra! hlt
    have hpos : 0 < q.1.val := p.1.2.1.trans_lt hlt
    have he := congrArg (fun z : E => lineMap a z q.1.val⁻¹) h
    simp only [lineMap_lineMap_right, inv_mul_cancel₀ hpos.ne', lineMap_apply_one] at he
    have hr : q.1.val⁻¹ * p.1.val ∈ Ico (0 : ℝ) 1 := by
      refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) p.1.2.1, ?_⟩
      rw [mul_comm, ← div_eq_mul_inv, div_lt_one hpos]
      exact hlt
    exact q.2.2.2 (he ▸ lineMap_mem_interior_of_center ha p.2.2 hr)
  constructor
  · intro x
    by_cases hx : a = x.val
    · obtain ⟨z,hz⟩ := hne
      exact ⟨(0, ⟨z,hz⟩), Subtype.ext ((lineMap_apply_zero a z).trans hx)⟩
    obtain ⟨m,hm,hz⟩ := last_on_ray hK x.2 hx
    have hpos : 0 < m := zero_lt_one.trans_le hm
    refine ⟨(⟨m⁻¹, inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ hm⟩, ⟨_, hz⟩), Subtype.ext ?_⟩
    change lineMap a (lineMap a x.val m) m⁻¹ = x.val
    rw [lineMap_lineMap_right, inv_mul_cancel₀ hpos.ne', lineMap_apply_one]
  · intro p q
    constructor
    · intro h
      have he := congrArg Subtype.val h
      have hr : p.1 = q.1 := Subtype.ext (le_antisymm (order (p := q) (q := p) he.symm) (order he))
      refine ⟨hr, or_iff_not_imp_left.mpr fun hn => Subtype.ext ?_⟩
      have hn' : (p.1 : ℝ) ≠ 0 := fun hz => hn (Subtype.ext hz)
      have he' : lineMap a p.2.val p.1.val = lineMap a q.2.val p.1.val := by
        nth_rw 2 [hr]
        exact he
      simpa only [lineMap_lineMap_right, inv_mul_cancel₀ hn', lineMap_apply_one] using
        congrArg (fun z : E => lineMap a z p.1.val⁻¹) he'
    · rintro ⟨hr, hz | hz⟩
      · apply Subtype.ext
        change lineMap a p.2.val p.1.val = lineMap a q.2.val q.1.val
        rw [← hr, hz]
        simp
      · exact congrArg _ (Prod.ext hr hz)

/-- Cone a homeomorphism of frontiers between two compact regions with radial centers. The
description on each ray also determines its affine formula on the cone over a facet. -/
private theorem cone_frontiers {K Q : Set E} (hK : IsCompact K) (hQ : IsCompact Q)
    {a b : E} (ha : IsRadialCenter a K) (hb : IsRadialCenter b Q) (hn : (frontier K).Nonempty) (f : frontier K ≃ₜ frontier Q) :
    ∃ d : K ≃ₜ Q, ∀ p : unitInterval × frontier K,
      (d (radialProjection hK ha p)).val = lineMap b (f p.2).val p.1.val := by
  let P := radialProjection hK ha
  let Q' := radialProjection hQ hb
  let u := (Homeomorph.refl unitInterval).prodCongr f
  let R := Q'.comp ⟨u, u.continuous⟩
  obtain ⟨hp, hP⟩ := radial_projection_properties hK ha hn
  let w := f ⟨_, hn.choose_spec⟩
  obtain ⟨hq, hQ'⟩ := radial_projection_properties hQ hb ⟨w.val, w.2⟩
  let _ : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp
    (hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset)
  have hquot : IsQuotientMap P := .of_surjective_continuous hp P.continuous
  have hR : Function.Surjective R := hq.comp u.surjective
  have hrel (p q : unitInterval × frontier K) : P p = P q ↔ R p = R q := by
    change radialProjection _ _ _ = _ ↔ Q' (u p) = Q' (u q)
    rw [hP, hQ']
    change _ ↔ p.1 = q.1 ∧ (p.1 = 0 ∨ f p.2 = f q.2)
    rw [f.injective.eq_iff]
  obtain ⟨g,hg⟩ := homeomorph_of_fibers P R hquot (.of_surjective_continuous hR R.continuous) hrel
  exact ⟨g, fun p => congrArg Subtype.val (hg p)⟩

end Radial

/-- Extend a topological reparametrization of the boundary of a tetrahedron.
This extension can change the parametrization on faces shared by other cells. -/
theorem extend_tetrahedron_frontier {t : Fin 4 → R3} (ht : AffineIndependent ℝ t)
    (f : frontier (solid t) ≃ₜ frontier (solid t)) :
    ∃ d : solid t ≃ₜ solid t, ∀ (x : solid t) (hx : x.val ∈ frontier (solid t)),
      (d x).val = (f ⟨x.val,hx⟩).val := by
  let B : AffineBasis (Fin 4) ℝ R3 := ⟨t, ht,
    ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  let a := Finset.univ.centroid ℝ B
  have ha : a ∈ interior (solid t) := B.centroid_mem_interior_convexHull
  have hc := (finite_range t).isCompact_convexHull ℝ
  have hn : (frontier (solid t)).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨a,interior_subset ha⟩, hc.ne_univ⟩
  have hrad := radialCenter_of_convex (K := solid t) (convex_convexHull ℝ _) ha
  obtain ⟨d,hd⟩ := cone_frontiers hc hc hrad hrad hn f
  refine ⟨d,fun x hx => ?_⟩
  let y : frontier (solid t) := ⟨x.val,hx⟩
  have h := hd (1,y)
  have hp : radialProjection hc hrad (1,y) = x := Subtype.ext (lineMap_apply_one a y.val)
  rw [hp] at h
  exact h.trans (lineMap_apply_one a _)

/-- Cone a finitely affine boundary marking from a full simplex. The correction to
each affine formula is a multiple of the coordinate vanishing on its source facet. -/
theorem cone_basis_of_star_center {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [Fintype ι] [Nonempty ι]
    (B : AffineBasis ι ℝ E) {Q : Set E} (hQ : IsCompact Q) {b : E} (hb : IsRadialCenter b Q)
    (f : frontier (convexHull ℝ (range B)) ≃ₜ frontier Q) (F : Finset (E →ᵃ[ℝ] E))
    (hF : ∀ x : frontier (convexHull ℝ (range B)), ∃ L ∈ F, (f x).val = L x.val) :
    ∃ d : (convexHull ℝ (range B)) ≃ₜ Q,
      (∀ (x : convexHull ℝ (range B)) (hx : x.val ∈ frontier (convexHull ℝ (range B))),
        (d x).val = (f ⟨x.val,hx⟩).val) ∧
      ∃ G : Finset (E →ᵃ[ℝ] E), ∀ x, ∃ L ∈ G, (d x).val = L x.val := by
  classical
  let a := Finset.univ.centroid ℝ B
  have hK : IsCompact (convexHull ℝ (range B)) := (finite_range B).isCompact_convexHull ℝ
  have ha : a ∈ interior (convexHull ℝ (range B)) := B.centroid_mem_interior_convexHull
  have hposa (i) : 0 < B.coord i a := by
    exact (B.interior_convexHull ▸ ha : a ∈ {x | ∀ j, 0 < B.coord j x}) i
  have hz (y : frontier (convexHull ℝ (range B))) : ∃ i, B.coord i y.val = 0 := by
    have hmem : y.val ∈ convexHull ℝ (range B) := hK.isClosed.frontier_subset y.2
    have hn : y.val ∉ interior (convexHull ℝ (range B)) := y.2.2
    rw [B.interior_convexHull] at hn
    have hnonneg : ∀ i, 0 ≤ B.coord i y.val :=
      (congrArg (y.val ∈ ·) B.convexHull_eq_nonneg_coord).mp hmem
    exact Classical.byContradiction fun h => hn (fun i => lt_of_le_of_ne (hnonneg i)
      (fun he => h ⟨i, he.symm⟩))
  have hn : (frontier (convexHull ℝ (range B))).Nonempty :=
    nonempty_frontier_iff.mpr ⟨⟨a,interior_subset ha⟩, hK.ne_univ⟩
  have hrad := radialCenter_of_convex (K := convexHull ℝ (range B)) (convex_convexHull ℝ _) ha
  obtain ⟨d, hcone⟩ := cone_frontiers hK hQ hrad hb hn f
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    let y : frontier (convexHull ℝ (range B)) := ⟨x.val, hx⟩
    have h := hcone (1, y)
    have hp : radialProjection hK hrad (1,y) = x :=
      Subtype.ext (lineMap_apply_one a y.val)
    rw [hp] at h
    exact h.trans (lineMap_apply_one b _)
  · let corr (i : ι) (L : E →ᵃ[ℝ] E) :=
      (B.coord i a)⁻¹ • (b - L a)
    let M (i : ι) (L : E →ᵃ[ℝ] E) := L +
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (corr i L)).toAffineMap.comp (B.coord i)
    refine ⟨(Finset.univ ×ˢ F).image (fun z => M z.1 z.2), ?_⟩
    intro x
    obtain ⟨⟨r,y⟩, rfl⟩ := (radial_projection_properties hK hrad hn).1 x
    obtain ⟨i, hi⟩ := hz y
    obtain ⟨L, hL, he⟩ := hF y
    refine ⟨M i L, Finset.mem_image.mpr ⟨(i,L), Finset.mem_product.mpr ⟨Finset.mem_univ i, hL⟩, rfl⟩, ?_⟩
    rw [hcone]
    change lineMap b (f y).val r.val =
      L (lineMap a y.val r.val) + B.coord i (lineMap a y.val r.val) • corr i L
    rw [he, L.apply_lineMap, (B.coord i).apply_lineMap, hi]
    simp only [lineMap_apply_module, smul_eq_mul, mul_zero, add_zero, corr, smul_smul,
      mul_assoc, mul_inv_cancel₀ (hposa i).ne', mul_one, smul_sub]
    abel

/-- A finitely affine boundary homeomorphism from a tetrahedron to the frontier of any
compact region with a radial center extends over the solid with finitely many affine formulas. -/
theorem cone_tetrahedron_of_star_center {t : Fin 4 → R3} (ht : AffineIndependent ℝ t)
    {Q : Set R3} (hQ : IsCompact Q) {b : R3} (hb : IsRadialCenter b Q)
    (f : frontier (solid t) ≃ₜ frontier Q) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x : frontier (solid t), ∃ L ∈ F, (f x).val = L x.val) :
    ∃ d : solid t ≃ₜ Q, (∀ x : solid t, ∀ hx : x.val ∈ frontier (solid t),
      (d x).val = (f ⟨x.val, hx⟩).val) ∧ HasAffineFormulas d (solid t) := by
  let B : AffineBasis (Fin 4) ℝ R3 := ⟨t, ht,
    ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  obtain ⟨d,hd,G,hG⟩ := cone_basis_of_star_center B hQ hb f F hF
  exact ⟨d,hd,G,fun x _ => hG x⟩

/-- Every interior point of a compact convex body is a radial center for a relative
tetrahedron filling. -/
theorem cone_tetrahedron {t : Fin 4 → R3} (ht : AffineIndependent ℝ t)
    {Q : Set R3} (hQ : IsCompact Q) (hvQ : Convex ℝ Q) {b : R3} (hb : b ∈ interior Q)
    (f : frontier (solid t) ≃ₜ frontier Q) (F : Finset (R3 →ᵃ[ℝ] R3))
    (hF : ∀ x : frontier (solid t), ∃ L ∈ F, (f x).val = L x.val) :
    ∃ d : solid t ≃ₜ Q, (∀ x : solid t, ∀ hx : x.val ∈ frontier (solid t),
      (d x).val = (f ⟨x.val, hx⟩).val) ∧ HasAffineFormulas d (solid t) :=
  cone_tetrahedron_of_star_center ht hQ (radialCenter_of_convex hvQ hb) f F hF

/-- The one-cell filling when its image is convex. -/
theorem fill_convex_tetrahedron_image (t : Fin 4 → R3) (h : R3 ≃ₜ R3)
    (ht : AffineIndependent ℝ t) (hv : Convex ℝ (h '' solid t))
    (hF : ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier (solid t), ∃ L ∈ F, h x = L x) :
    ∃ d : solid t ≃ₜ (h '' solid t),
      (∀ x : solid t, x.val ∈ frontier (solid t) → (d x).val = h x) ∧
      HasAffineFormulas d (solid t) := by
  let B : AffineBasis (Fin 4) ℝ R3 := ⟨t, ht,
    ht.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  have hb : h (Finset.univ.centroid ℝ B) ∈ interior (h '' solid t) :=
    h.image_interior (solid t) ▸ mem_image_of_mem h B.centroid_mem_interior_convexHull
  let f := (h.image (frontier (solid t))).trans (Homeomorph.setCongr (h.image_frontier (solid t)))
  obtain ⟨F, hf⟩ := hF
  exact cone_tetrahedron ht (((finite_range t).isCompact_convexHull ℝ).image h.continuous)
    hv hb f F (fun x => hf x x.2)

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
