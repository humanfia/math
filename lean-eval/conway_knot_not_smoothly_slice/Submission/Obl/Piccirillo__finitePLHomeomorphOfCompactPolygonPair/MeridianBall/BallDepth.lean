-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/BallDepth.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.WallCaps
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

private def minWeight (b : AffineBasis (Fin 4) ℝ R3) (x : R3) :=
  min (b.coord 0 x) (min (b.coord 1 x) (min (b.coord 2 x) (b.coord 3 x)))

private theorem weight_le_iff (b : AffineBasis (Fin 4) ℝ R3) (x : R3) (r : ℝ) :
    r ≤ minWeight b x ↔ ∀ i, r ≤ b.coord i x := by simp [minWeight,Fin.forall_fin_succ]

private theorem weight_lt_iff (b : AffineBasis (Fin 4) ℝ R3) (x : R3) (r : ℝ) :
    r < minWeight b x ↔ ∀ i, r < b.coord i x := by simp [minWeight,Fin.forall_fin_succ]

private theorem weight_solid (b : AffineBasis (Fin 4) ℝ R3) (x : R3) :
    0 ≤ minWeight b x ↔ x ∈ solid b :=
  (weight_le_iff b x 0).trans ((congrArg (x ∈ ·) b.convexHull_eq_nonneg_coord).symm.to_iff)

private theorem weight_interior (b : AffineBasis (Fin 4) ℝ R3) (x : R3) :
    0 < minWeight b x ↔ x ∈ interior (solid b) :=
  (weight_lt_iff b x 0).trans ((congrArg (x ∈ ·) b.interior_convexHull).symm.to_iff)

private theorem weight_bound (b : AffineBasis (Fin 4) ℝ R3) (x : R3) : minWeight b x ≤ 1/4 := by
  have h := (weight_le_iff b x _).mp le_rfl
  have s := b.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_four] at s
  linarith only [h 0,h 1,h 2,h 3,s]

/-- Every positive superlevel of the distance from the wall in barycentric
coordinates is bounded by an affine copy of the original tetrahedral wall. -/
private theorem weight_superlevel (b : AffineBasis (Fin 4) ℝ R3) {r : ℝ} (hr : r < 1/4) :
    ∃ e : R3 ≃ᵃ[ℝ] R3,
      (∀ x, r ≤ minWeight b (e x) ↔ x ∈ solid b) ∧
      ∀ x, r < minWeight b (e x) ↔ x ∈ interior (solid b) := by
  let c := Finset.univ.centroid ℝ b
  have hp : 0 < 1-4*r := by linarith
  let e := AffineEquiv.homothetyUnitsMulHom c (Units.mk0 (1-4*r) hp.ne')
  have co (i : Fin 4) (x : R3) : b.coord i (e x) = r+(1-4*r)*b.coord i x := by
    change b.coord i (AffineMap.homothety c (1-4*r) x) = _
    rw [AffineMap.homothety_eq_lineMap,AffineMap.apply_lineMap]
    have val : b.coord i c = (1/4:ℝ) := by
      rw [show b.coord i c = _ from b.coord_apply_centroid (Finset.mem_univ i)]
      norm_num
    rw [AffineMap.lineMap_apply_ring,val]
    ring
  refine ⟨e,fun x => ?_,fun x => ?_⟩
  · rw [weight_le_iff,← weight_solid,weight_le_iff]
    exact forall_congr' fun i => by rw [co,le_add_iff_nonneg_right,mul_nonneg_iff_of_pos_left hp]
  · rw [weight_lt_iff,← weight_interior,weight_lt_iff]
    exact forall_congr' fun i => by rw [co,lt_add_iff_pos_right,mul_pos_iff_of_pos_left hp]

theorem inverse_ball_chart_formulas (b : AffineBasis (Fin 4) ℝ R3) {N : Set R3}
    (d : solid b ≃ₜ N) (df : ChartFormulas d) : ChartFormulas d.symm := by
  have hc := (finite_range b).isCompact_convexHull ℝ
  have regular := ((convex_convexHull ℝ (range b)).closure_interior_eq_closure_of_nonempty_interior
    ⟨_,b.centroid_mem_interior_convexHull⟩).trans hc.isClosed.closure_eq
  obtain ⟨F,hF⟩ := df
  exact inverse_formulas_of_regular_source d hc regular F hF

/-- A compact PL ball carries a global finite-affine nonnegative depth,
positive exactly in its interior. Every positive superlevel below the central
height is another PL ball and its frontier is the corresponding level. -/
theorem ball_depth (b : AffineBasis (Fin 4) ℝ R3) {N : Set R3}
    (d : solid b ≃ₜ N) (df : ChartFormulas d) :
    ∃ w : R3 → ℝ, Continuous w ∧ Formulas w ∧ (∀ y, w y ∈ Icc 0 (1/4 : ℝ)) ∧
      (∀ y, 0 < w y ↔ y ∈ interior N) ∧
      ∀ r ∈ Ioo (0:ℝ) (1/4), ∃ (P : Set R3) (k : solid b ≃ₜ P),
        ChartFormulas k ∧ P ⊆ N ∧ P = {y | r ≤ w y} ∧
        interior P = {y | r < w y} ∧ frontier P = {y | w y = r} := by
  classical
  have cs := (finite_range b).isCompact_convexHull ℝ
  let : CompactSpace (solid b) := isCompact_iff_compactSpace.mp cs
  have cn : IsCompact N := isCompact_iff_compactSpace.mpr d.compactSpace
  let w (y : R3) := if h : y ∈ N then minWeight b (d.symm ⟨y,h⟩).val else 0
  have win (y : N) : w y.val = minWeight b (d.symm y).val := dite_eq_left y.2
  have pos (y : R3) : 0 < w y ↔ y ∈ interior N := by
    by_cases h : y ∈ N
    · let z : N := ⟨y,h⟩
      rw [show w y = minWeight b (d.symm z).val from win z,weight_interior]
      exact ⟨fun hy => by simpa [z] using map_interior d (d.symm z) hy,fun hy => map_interior d.symm z hy⟩
    · rw [show w y = 0 from dite_eq_right h]
      exact iff_of_false (lt_irrefl _) (fun hi => h (interior_subset hi))
  have bd (y : R3) : w y ∈ Icc 0 (1/4 : ℝ) := by
    by_cases h : y ∈ N
    · rw [show w y = minWeight b (d.symm ⟨y,h⟩).val from dite_eq_left h]
      exact ⟨(weight_solid b _).mpr (d.symm ⟨y,h⟩).2,weight_bound b _⟩
    · simp [w,h]
  have cW : Continuous (minWeight b) := (b.coord 0).continuous_of_finiteDimensional.min
    ((b.coord 1).continuous_of_finiteDimensional.min ((b.coord 2).continuous_of_finiteDimensional.min
      (b.coord 3).continuous_of_finiteDimensional))
  have fW : Formulas (minWeight b) := (Formulas.affine (b.coord 0)).min
    ((Formulas.affine (b.coord 1)).min ((Formulas.affine (b.coord 2)).min (Formulas.affine (b.coord 3))))
  have wc : Continuous w := by
    have inC : ContinuousOn w N := continuousOn_iff_continuous_domRestrict.mpr
      ((cW.comp (continuous_subtype_val.comp d.symm.continuous)).congr (fun y => (win y).symm))
    have outC : ContinuousOn w (interior N)ᶜ := continuousOn_const.congr
      (fun y hy => le_antisymm (not_lt.mp ((pos y).not.mpr hy)) (bd y).1)
    apply continuousOn_univ.mp
    exact (inC.union_of_isClosed outC cn.isClosed isOpen_interior.isClosed_compl).mono
      (fun y _ => by by_cases hy : y ∈ interior N; exact Or.inl (interior_subset hy); exact Or.inr hy)
  obtain ⟨B,hB⟩ := inverse_ball_chart_formulas b d df
  obtain ⟨V,hV⟩ := fW
  have wf : Formulas w := by
    refine ⟨insert (AffineMap.const ℝ R3 0) (Finset.image₂ AffineMap.comp V B),fun y => ?_⟩
    by_cases hy : y ∈ N
    · let z : N := ⟨y,hy⟩
      obtain ⟨A,hA,he⟩ := hB z
      obtain ⟨C,hC,hv⟩ := hV (d.symm z).val
      exact ⟨C.comp A,Finset.mem_insert_of_mem (Finset.mem_image₂.mpr ⟨C,hC,A,hA,rfl⟩),
        (win z).trans (hv.trans (congrArg C he))⟩
    · exact ⟨_,Finset.mem_insert_self ..,dite_eq_right hy⟩
  refine ⟨w,wc,wf,bd,pos,fun r hr => ?_⟩
  obtain ⟨a,m,aI⟩ := weight_superlevel b hr.2
  have into : MapsTo a (solid b) (solid b) := fun x hx =>
    (weight_solid b _).mp (hr.1.le.trans ((m x).2 hx))
  let k' (x : solid b) := (d ⟨a x.val,into x.2⟩).val
  have ki : Injective k' := by
    intro x y eq
    exact Subtype.ext (a.injective (congrArg Subtype.val (d.injective (Subtype.ext eq))))
  let P := range k'
  have kc : Continuous k' := continuous_subtype_val.comp (d.continuous.comp
    ((a.toContinuousAffineEquiv.continuous.comp continuous_subtype_val).subtype_mk _))
  let k : solid b ≃ₜ P := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective k' ki) (kc.subtype_mk _)
  have win' (x : solid b) : w (k' x) = minWeight b (a x.val) := by
    change w (d ⟨a x.val,into x.2⟩).val = _
    rw [win,d.symm_apply_apply]
  have level : P = {y | r ≤ w y} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      change r ≤ w (k' x)
      rw [win']
      exact (m x.val).2 x.2
    · intro hy
      have hpos := hr.1.trans_le hy
      let z : N := ⟨y,interior_subset ((pos y).mp hpos)⟩
      let x := a.symm (d.symm z).val
      have ex : a x = (d.symm z).val := a.apply_symm_apply _
      have xs : x ∈ solid b := (m x).mp (by rw [ex,← win]; exact hy)
      refine ⟨⟨x,xs⟩,?_⟩
      exact (congrArg (fun t : solid b => (d t).val) (Subtype.ext ex)).trans (congrArg Subtype.val (d.apply_symm_apply z))
  have interior_eq : interior P = {y | r < w y} := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,ex⟩ := (interior_subset hy : y ∈ P)
      rw [← ex] at hy ⊢
      have h := map_interior k.symm (k x) hy
      rw [k.symm_apply_apply] at h
      change r < w (k' x)
      rw [win']
      exact (aI _).2 h
    · intro hy
      exact interior_maximal (s := P) (t := {x | r < w x}) (fun _ hm => level.symm.subset (show r < _ from hm).le)
        (isOpen_lt continuous_const wc) hy
  have hf : frontier P = {y | w y = r} := by
    have cp : IsClosed P := (isCompact_range kc).isClosed
    rw [frontier,cp.closure_eq,interior_eq,level]
    ext y
    exact ⟨fun h => le_antisymm (not_lt.mp h.2) h.1,fun h => ⟨h.ge,not_lt.mpr h.le⟩⟩
  obtain ⟨F,hF⟩ := df
  refine ⟨P,k,⟨F.image (fun L => L.comp a.toAffineMap),fun x => ?_⟩,?_,level,interior_eq,hf⟩
  · obtain ⟨L,hL,he⟩ := hF ⟨a x.val,into x.2⟩
    exact ⟨L.comp a.toAffineMap,Finset.mem_image_of_mem _ hL,he⟩
  · rintro _ ⟨x,rfl⟩
    exact (d ⟨a x.val,into x.2⟩).2

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
