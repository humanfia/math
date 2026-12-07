import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.Radial
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar

namespace Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.MarkedHandles (floorPoint redCircle)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped Topology

noncomputable section

def horizontal : R3 →L[ℝ] Plane := (EuclideanSpace.proj 0).prod (EuclideanSpace.proj 1)

def liftPlane : Plane →ₗ[ℝ] R3 where
  toFun := floorPoint
  map_add' x y := by ext i; fin_cases i <;> simp [floorPoint,BraidClosure.mkR3]
  map_smul' t x := by ext i; fin_cases i <;> simp [floorPoint,BraidClosure.mkR3]

theorem horizontal_floor (p : Plane) : horizontal (floorPoint p) = p := rfl

theorem floor_horizontal {x : R3} (hx : x 2 = 0) : floorPoint (horizontal x) = x := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact hx.symm

private theorem norm_floor (p : Plane) : ‖floorPoint p‖ = radius p := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three,radius, floorPoint,BraidClosure.mkR3,Real.norm_eq_abs]

/-- An ambient isotopy supported in a ball sends the standard red circle to
the boundary of a bounded convex planar neighborhood of the origin. It acts
along rays, so it preserves the piercing axis. -/
theorem planar_boundary_isotopy (D : Set Plane) (cv : Convex ℝ D) (h0 : D ∈ 𝓝 0)
    (bounded : Bornology.IsBounded D) :
    ∃ (R : ℝ) (H : TopAmbientIsotopy), 1 < R ∧
      H.H 1 '' redCircle = floorPoint '' frontier D ∧
      (∀ t x, R ≤ ‖x‖ → H.H t x = x) ∧ ∀ t x, ∃ a : ℝ, H.H t x = a • x := by
  let q := gauge D
  have cq : Continuous q := continuous_gauge cv h0
  have qp {x : Plane} (hx : x ≠ 0) : 0 < q x :=
    (gauge_pos (absorbent_nhds_zero h0) (NormedSpace.isVonNBounded_of_isBounded ℝ bounded)).mpr hx
  have ne : circle1.Nonempty := ⟨(1,0),by norm_num [circle1]⟩
  obtain ⟨a,ha,amin⟩ := circle_compact.exists_isMinOn ne cq.continuousOn
  obtain ⟨b,hb,bmax⟩ := circle_compact.exists_isMaxOn ne cq.continuousOn
  have pa : 0 < q a := qp (fun eq => by simp [eq,circle1] at ha)
  have pb : 0 < q b := pa.trans_le (bmax ha)
  let d (x : R3) := (max (q a) (min (q b) (q (horizontal x))))⁻¹
  have cd : Continuous d := Continuous.inv₀ (continuous_const.max (continuous_const.min
    (cq.comp horizontal.continuous))) (fun x => (pa.trans_le (le_max_left ..)).ne')
  have agree {p : Plane} (hp : p ∈ circle1) : d (floorPoint p) = (q p)⁻¹ := by
    simp only [d,horizontal_floor,min_eq_right (show q p ≤ q b from bmax hp),max_eq_right (show q a ≤ q p from amin hp)]
  let lo := min (1 : ℝ) ((q b)⁻¹) / 2
  let R := max (1 : ℝ) ((q a)⁻¹) + 1
  have hR : 1 < R := lt_of_le_of_lt (le_max_left 1 _) (lt_add_one _)
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have hsmall : lo < min (1 : ℝ) ((q b)⁻¹) := half_lt_self (lt_min zero_lt_one (inv_pos.mpr pb))
  obtain ⟨H,onSphere,away,rays⟩ := radial_isotopy hlo ⟨hsmall.trans_le (min_le_left ..),hR⟩ d cd (by
    intro x
    have bot := le_max_left (q a) (min (q b) (q (horizontal x)))
    have top : max (q a) (min (q b) (q (horizontal x))) ≤ q b :=
      max_le (bmax ha) (min_le_left ..)
    have hpos := pa.trans_le bot
    exact ⟨(hsmall.trans_le (min_le_right ..)).trans_le ((inv_le_inv₀ pb hpos).mpr top),
      (((inv_le_inv₀ hpos pa).mpr bot).trans (le_max_right ..)).trans_lt (lt_add_one _)⟩)
  have shape {p : Plane} (hp : p ∈ circle1) : H.H 1 (floorPoint p) = floorPoint ((q p)⁻¹ • p) := by
    rw [onSphere _ ((norm_floor p).trans (mem_circle.mp hp)),agree hp]
    exact (liftPlane.map_smul _ _).symm
  refine ⟨R,H,hR,Subset.antisymm ?_ ?_,away,rays⟩
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    have hpq := pa.trans_le (amin hp)
    refine ⟨_,(gauge_eq_one_iff_mem_frontier cv h0).mp ?_,(shape hp).symm⟩
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpq.le)]
    exact inv_mul_cancel₀ hpq.ne'
  · rintro _ ⟨p,hp,rfl⟩
    have gp : q p = 1 := (gauge_eq_one_iff_mem_frontier cv h0).mpr hp
    have hn : p ≠ 0 := by
      intro hz
      simp [q,hz] at gp
    have hr : 0 < radius p := (radius_nonneg p).lt_of_ne' (fun he => hn (radius_eq_zero.mp he))
    have hdir := direction_mem hr
    have v : q (direction p) = (radius p)⁻¹ := by
      change gauge D ((radius p)⁻¹ • p) = _
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hr.le),show gauge D p = 1 from gp,smul_eq_mul,mul_one]
    refine ⟨_, mem_image_of_mem _ hdir, ?_⟩
    rw [shape hdir, v,inv_inv,smul_direction]

private theorem frontier_triangle (b : AffineBasis (Fin 3) ℝ Plane) :
    frontier (convexHull ℝ (range b)) = segment ℝ (b 0) (b 1) ∪
      segment ℝ (b 1) (b 2) ∪ segment ℝ (b 2) (b 0) := by
  have hc := (finite_range b).isCompact_convexHull ℝ
  rw [← closure_sdiff_interior, hc.isClosed.closure_eq,b.interior_convexHull,b.convexHull_eq_nonneg_coord]
  ext x
  constructor
  · rintro ⟨pos,hn⟩
    change ¬ ∀ i, 0 < b.coord i x at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hz : b.coord i x = 0 := le_antisymm hi (pos i)
    have hs := b.sum_coord_apply_eq_one x
    have eq := b.affineCombination_coord_eq_self x
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs,Fin.sum_univ_three] at eq
    rw [Fin.sum_univ_three] at hs
    fin_cases i
    · change b.coord 0 x = 0 at hz
      exact Or.inl (Or.inr ⟨_,_,pos 1,pos 2,by simpa [hz] using hs,by simpa [hz] using eq⟩)
    · change b.coord 1 x = 0 at hz
      exact Or.inr ⟨_,_,pos 2,pos 0,by simpa [hz,add_comm] using hs,by simpa [hz,add_comm] using eq⟩
    · change b.coord 2 x = 0 at hz
      exact Or.inl (Or.inl ⟨_,_,pos 0,pos 1,by simpa [hz] using hs,by simpa [hz] using eq⟩)
  · intro hx
    have sub (i j : Fin 3) : segment ℝ (b i) (b j) ⊆ convexHull ℝ (range b) :=
      (convex_convexHull ..).segment_subset (subset_convexHull _ _ (mem_range_self i))
        (subset_convexHull _ _ (mem_range_self j))
    have zero {i j k : Fin 3} (hi : k ≠ i) (hj : k ≠ j) (h : x ∈ segment ℝ (b i) (b j)) :
        b.coord k x = 0 := by
      rw [segment_eq_image_lineMap] at h
      obtain ⟨t,_,rfl⟩ := h
      rw [(b.coord k).apply_lineMap]
      simp [b.coord_apply,hi,hj]
    have pair : x ∈ convexHull ℝ (range b) ∧ ∃ k, b.coord k x = 0 := by
      rcases hx with (h | h) | h
      · exact ⟨sub _ _ h, 2, zero (by decide) (by decide) h⟩
      · exact ⟨sub _ _ h, 0, zero (by decide) (by decide) h⟩
      · exact ⟨sub _ _ h, 1, zero (by decide) (by decide) h⟩
    obtain ⟨h,k,hk⟩ := pair
    exact ⟨b.convexHull_eq_nonneg_coord ▸ h, fun pos => (pos k).ne' hk⟩

/-- The relative frontier of a nondegenerate planar triangle is an admissible
target of the radial isotopy when its center is an interior piercing. -/
theorem triangle_isotopy (p : Fin 3 → Plane) (hi : AffineIndependent ℝ p)
    (h0 : 0 ∈ convexHull ℝ (range p))
    (hn : 0 ∉ segment ℝ (p 0) (p 1) ∪ segment ℝ (p 1) (p 2) ∪ segment ℝ (p 2) (p 0)) :
    ∃ (R : ℝ) (H : TopAmbientIsotopy), 1 < R ∧
      H.H 1 '' redCircle = floorPoint '' (segment ℝ (p 0) (p 1) ∪
        segment ℝ (p 1) (p 2) ∪ segment ℝ (p 2) (p 0)) ∧
      (∀ t x, R ≤ ‖x‖ → H.H t x = x) ∧ ∀ t x, ∃ a : ℝ, H.H t x = a • x := by
  let b : AffineBasis (Fin 3) ℝ Plane :=
    ⟨p,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  have eq := frontier_triangle b
  have hh : 0 ∈ interior (convexHull ℝ (range b)) := by
    by_contra hb
    exact hn (eq ▸ (show 0 ∈ frontier (convexHull ℝ (range b)) from ⟨subset_closure h0,hb⟩))
  obtain ⟨R,H,hR,he,ho,hr⟩ := planar_boundary_isotopy _ (convex_convexHull ..)
    (mem_interior_iff_mem_nhds.mp hh) ((finite_range b).isCompact_convexHull ℝ).isBounded
  exact ⟨R,H,hR,eq ▸ he,ho,hr⟩

end
end Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle
