import Submission.Lib.KirbyIsotopy

namespace Submission.Lib.KirbyMeridians

open Set Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.MarkedHandles
open Submission.Lib.KirbyIsotopy

noncomputable section

private theorem exists_real_height (h : Point →ᵃ[ℚ] ℚ) :
    ∃ H : R3 →ᵃ[ℝ] ℝ, ∀ x : Point, H (realPoint x) = (h x : ℝ) := by
  let e (i : Fin 3) : Point := Pi.single i 1
  let L : R3 →L[ℝ] ℝ := ∑ i, (h.linear (e i) : ℝ) • EuclideanSpace.proj i
  let H := L.toLinearMap.toAffineMap + AffineMap.const ℝ R3 (h 0 : ℝ)
  refine ⟨H, fun x => ?_⟩
  have dec : ∑ i, x i • e i = x := by
    ext j
    simp [Finset.sum_apply, e, Pi.single_apply]
  have hl : h.linear x = ∑ i, x i * h.linear (e i) := by
    conv_lhs => rw [← dec]
    simp
  have he := congrFun h.decomp x
  change h x = h.linear x + h 0 at he
  change L (realPoint x) + (h 0 : ℝ) = (h x : ℝ)
  rw [he,hl]
  delta realPoint
  simp [L, mul_comm]

private theorem cast_mem_hull {A : Set Point} {p : Point} (h : p ∈ convexHull ℚ A) :
    realPoint p ∈ convexHull ℝ (realPoint '' A) := by
  let F := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toLinearEquiv.toAffineEquiv.toAffineMap
  have h' := mem_image_of_mem F (Submission.Lib.KirbyRealization.cast_mem_convexHull h)
  rw [F.image_convexHull, image_image] at h'
  exact h'

private theorem disjoint_real_edge {A : Set Point} {e : Edge}
    (h : Disjoint (convexHull ℚ A) (segment ℚ e.1 e.2)) :
    Disjoint (convexHull ℝ (realPoint '' A)) (segment ℝ (realPoint e.1) (realPoint e.2)) := by
  apply Set.disjoint_left.mpr
  intro x hx he
  obtain ⟨y,hy,hA,_⟩ := rational_intersection (S := ∅) he hx (by simp)
  exact Set.disjoint_left.mp h hA hy

private theorem disjoint_real_carrier {A : Set Point} {es : List Edge}
    (h : Disjoint (convexHull ℚ A) (carrier es)) :
    Disjoint (convexHull ℝ (realPoint '' A)) (realCarrier es) := by
  apply Set.disjoint_left.mpr
  rintro x hx ⟨e,he,hx'⟩
  have sub : segment ℚ e.1 e.2 ⊆ carrier es := fun _ hy => ⟨e,he,hy⟩
  exact Set.disjoint_left.mp (disjoint_real_edge (h.mono_right sub)) hx hx'

theorem disjoint_loopImage {p q : Loop} (h : Disjoint (locus p) (locus q)) :
    Disjoint (loopImage p) (loopImage q) := by
  rw [loopImage_carrier,loopImage_carrier]
  apply Set.disjoint_left.mpr
  rintro x ⟨e,he,hx⟩ hq
  have h' : Disjoint (convexHull ℚ ({e.1,e.2} : Set Point)) (carrier (edges q)) := by
    rw [convexHull_pair]
    have sub : segment ℚ e.1 e.2 ⊆ locus p := fun _ hy => ⟨e,he,hy⟩
    exact h.mono_left sub
  have hh := disjoint_real_carrier h'
  have hx' : x ∈ convexHull ℝ (realPoint '' ({e.1,e.2} : Set Point)) := by
    simpa [convexHull_pair] using hx
  exact Set.disjoint_left.mp hh hx' hq

private theorem independent_real_triangle {a b c : Point} (h : AffineIndependent ℚ ![a,b,c]) :
    AffineIndependent ℝ ![realPoint a,realPoint b,realPoint c] := by
  obtain ⟨K,H,hk,hb,hc⟩ := triangle_coordinates h
  rw [affineIndependent_iff_of_fintype]
  intro w hw hz i
  rw [Finset.weightedVSub_eq_linear_combination _ hw,Fin.sum_univ_three] at hz
  rw [Fin.sum_univ_three] at hw
  change w 0 • realPoint a + w 1 • realPoint b + w 2 • realPoint c = 0 at hz
  have he : w 1 • (realPoint b-realPoint a) + w 2 • (realPoint c-realPoint a) = 0 := by
    rw [← hz, show w 0 = -(w 1+w 2) by linarith]
    module
  have hw2 : w 2 = 0 := by simpa only [map_add,map_smul,map_zero,smul_eq_mul,hb,hc,mul_zero,mul_one,zero_add] using congrArg H he
  have hw1 : w 1 = 0 := by simpa [hk,hw2] using congrArg K he
  fin_cases i <;> simp_all

/-- Geometric data of the red disk, the distinguished crossing edge and the closed
remainder of the killed polygon. The center is an interior point of both the disk
and the crossing edge. -/
structure MeridianDisk (dot killed survivor : Loop) where
  a : R3
  b : R3
  c : R3
  u : R3
  v : R3
  center : R3
  height : R3 →ᵃ[ℝ] ℝ
  rest : Set R3
  independent : AffineIndependent ℝ ![a,b,c]
  closed_rest : IsClosed rest
  red : loopImage dot = segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c a
  killed_eq : loopImage killed = segment ℝ u v ∪ rest
  height_zero : ∀ x ∈ convexHull ℝ ({a,b,c} : Set R3), height x = 0
  transverse : height u * height v < 0
  center_in_edge : center ∈ openSegment ℝ u v
  center_off_rim : center ∉ loopImage dot
  disk_inter_killed : convexHull ℝ ({a,b,c} : Set R3) ∩ loopImage killed = {center}
  clearance : Disjoint (convexHull ℝ ({a,b,c} : Set R3)) (rest ∪ loopImage survivor)

/-- The rational cancellation test gives a genuine transverse single piercing
of a triangular disk in real three-space. All of the other edges clear the disk. -/
theorem meridianDisk_of_cancels {dot killed survivor : Loop}
    (hd : Diagram.Valid ⟨dot,killed,survivor⟩) (hc : Cancels dot killed survivor) :
    Nonempty (MeridianDisk dot killed survivor) := by
  classical
  obtain ⟨a,b,c,h,i,hi,hr,ha,hb,hc',hprod,hmeet,hothers,hs⟩ := hc
  let A : Set Point := {a,b,c}
  let D := convexHull ℝ (realPoint '' A)
  let e : Edge := (edges killed)[i]
  let rest := (edges killed).filter fun f => f ≠ e
  have em : e ∈ edges killed := List.getElem_mem i.isLt
  have eqD : D = convexHull ℝ ({realPoint a,realPoint b,realPoint c} : Set R3) := by simp [D,A]
  obtain ⟨H,hH⟩ := exists_real_height h
  have hp : H (realPoint e.1) * H (realPoint e.2) < 0 := by
    rw [hH,hH]
    exact_mod_cast hprod
  have hD : ∀ x ∈ D, H x = 0 := by
    apply convexHull_min (t := H ⁻¹' {0}) _ (Convex.affine_preimage H (convex_singleton 0))
    rintro _ ⟨x,(rfl | rfl | rfl),rfl⟩ <;> simp [hH,ha,hb,hc']
  obtain ⟨p,hpD,hpe⟩ := hmeet
  let center := realPoint p
  have hcen : center ∈ D := cast_mem_hull hpD
  have hseg : center ∈ segment ℝ (realPoint e.1) (realPoint e.2) := by
    rw [← closure_cast_segment]
    exact subset_closure (mem_image_of_mem _ hpe)
  have hext {x : R3} (hx : x ∈ segment ℝ (realPoint e.1) (realPoint e.2)) (hz : H x = 0) :
      x = center ∧ x ∈ openSegment ℝ (realPoint e.1) (realPoint e.2) := by
    rw [segment_eq_image_lineMap] at hx hseg
    obtain ⟨t,ht,rfl⟩ := hx
    obtain ⟨s,_,hs⟩ := hseg
    have hz' := hD center hcen
    rw [← hs,H.apply_lineMap,AffineMap.lineMap_apply_module,smul_eq_mul,smul_eq_mul] at hz'
    rw [H.apply_lineMap,AffineMap.lineMap_apply_module,smul_eq_mul,smul_eq_mul] at hz
    have diff : H (realPoint e.2) - H (realPoint e.1) ≠ 0 := by
      rintro h
      rw [sub_eq_zero.mp h] at hp
      linarith [sq_nonneg (H (realPoint e.1))]
    have heq : t = s := sub_eq_zero.mp ((mul_eq_zero.mp (show (t-s) * (H (realPoint e.2)-H (realPoint e.1)) = 0 by linarith)).resolve_right diff)
    refine ⟨heq ▸ hs, ?_⟩
    rw [openSegment_eq_image_lineMap]
    refine ⟨t, ⟨ht.1.lt_of_ne ?_,ht.2.lt_of_ne ?_⟩,rfl⟩
    · intro ht0
      rw [← ht0] at hz
      simp only [sub_zero,one_mul,zero_mul,add_zero] at hz
      rw [hz,zero_mul] at hp
      exact lt_irrefl _ hp
    · intro ht1
      rw [ht1] at hz
      simp only [sub_self,zero_mul,one_mul,zero_add] at hz
      rw [hz,mul_zero] at hp
      exact lt_irrefl _ hp
  have hrest : Disjoint D (realCarrier rest) := by
    apply disjoint_real_carrier
    apply Set.disjoint_left.mpr
    rintro x hx ⟨f,hf,hxf⟩
    obtain ⟨hfk,hne⟩ := List.mem_filter.mp hf
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hfk
    let j' : Fin (edges killed).length := ⟨j,hj⟩
    have hne' : j' ≠ i := by
      rintro he
      apply (of_decide_eq_true hne : f ≠ e)
      exact eq.symm.trans (congrArg (fun k : Fin (edges killed).length => (edges killed)[k]) he)
    exact Set.disjoint_left.mp (hothers j' hne') hx (eq ▸ hxf)
  have kill : loopImage killed = segment ℝ (realPoint e.1) (realPoint e.2) ∪ realCarrier rest := by
    rw [loopImage_carrier]
    ext x
    constructor
    · rintro ⟨f,hf,hx⟩
      by_cases heq : f = e
      · exact Or.inl (heq ▸ hx)
      · exact Or.inr ⟨f,List.mem_filter.mpr ⟨hf,decide_eq_true heq⟩,hx⟩
    · rintro (hx | ⟨f,hf,hx⟩)
      · exact ⟨e,em,hx⟩
      · exact ⟨f,(List.mem_filter.mp hf).1,hx⟩
  have center_in : center ∈ loopImage killed := kill ▸ Or.inl hseg
  refine ⟨⟨realPoint a,realPoint b,realPoint c,realPoint e.1,realPoint e.2,center,H,realCarrier rest,
    independent_real_triangle hi, ?_,?_,kill,eqD ▸ hD,hp,(hext hseg (hD _ hcen)).2,
    (fun h => Set.disjoint_left.mp (disjoint_loopImage hd.2.2.2.1) h center_in),?_,?_⟩⟩
  · rw [← closure_cast_carrier]
    exact isClosed_closure
  · rw [loopImage_closure, hr, ← loopImage_closure,loopImage_carrier]
    have er : edges [a,b,c] = [(a,b),(b,c),(c,a)] := rfl
    ext x
    simp [er,realCarrier, or_and_right,exists_or,or_assoc]
  · rw [← eqD]
    ext x
    constructor
    · rintro ⟨hx,hk⟩
      rw [kill] at hk
      exact hk.elim (fun h => (hext h (hD _ hx)).1) (fun h => (Set.disjoint_left.mp hrest hx h).elim)
    · rintro rfl
      exact ⟨hcen,center_in⟩
  · rw [← eqD,loopImage_carrier]
    exact disjoint_union_right.mpr ⟨hrest,disjoint_real_carrier hs⟩

end
end Submission.Lib.KirbyMeridians
