import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PhysicalCapPolygon
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.RelabelCaps
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PolarBox
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolygonDiskUnknot

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology
open MeridianBall (Plane triangle sectionMap sectionDisk)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL (Independent)
open Submission.Lib.PolygonalMoves (FinitePL)
open Submission.Lib.PolyhedralPairs (solid)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)

/-- A finite polygonal disk in the physical tube, with two horizontal cap
connectors and the two remaining arcs on opposite sides of a vertical plane.
All coordinates of the separating planes are measured in the source of h. -/
structure PolarDisk (h : R3 ≃ₜ R3) (δ : ℝ) where
  A : Set Plane
  f : Plane → R3
  continuous : ContinuousOn f A
  injective : InjOn f A
  F : Finset (Plane →ᵃ[ℝ] R3)
  formulas : ∀ x ∈ A, ∃ L ∈ F, f x = L x
  box : ∀ x ∈ A, h.symm (f x) ∈ thinBox δ
  low : ℝ
  high : ℝ
  low_bounds : low ∈ Ioo (-1+δ) (-1+2*δ)
  high_bounds : high ∈ Ioo (1-2*δ) (1-δ)
  arcs : CapPolygon A (fun z => h.symm (f z) 1) (fun z => h.symm (f z.val) 0) low high
  J : PolygonalCircle
  carrier : J.carrier = (arcs.first.carrier ∪ arcs.top) ∪ (arcs.second.carrier ∪ arcs.bottom)
  region : J.closedRegion ⊆ A

theorem PolarDisk.unknot {h : R3 ≃ₜ R3} {δ : ℝ} (P : PolarDisk h δ) :
    ∃ (g : R3 ≃ₜ R3) (u v w : R3), FinitePL g ∧ Independent u v w ∧
      g '' (P.f '' P.J.carrier) = DiskSweep.boundaryEdges {u,v,w} :=
  DiskSweep.ambient_unknot_of_polygon P.J P.f (P.continuous.mono P.region) (P.injective.mono P.region)
    P.F (fun x hx => P.formulas x (P.region hx))

theorem PolarDisk.separator_positive {h : R3 ≃ₜ R3} {δ : ℝ} (P : PolarDisk h δ) : 0 < P.arcs.separator := by
  let a := P.arcs.first
  let x : P.A := ⟨a.left,a.inside a.arc.left_mem⟩
  exact ((P.box x.val x.property).1).trans (P.arcs.below x a.arc.left_mem)

theorem polar_disk (h : R3 ≃ₜ R3) {δ : ℝ} (C : PolarCollars h δ) : Nonempty (PolarDisk h δ) := by
  classical
  obtain ⟨p : AffineBasis (Fin 3) ℝ Plane⟩ := AffineBasis.exists_affineBasis_of_finiteDimensional
    (ι := Fin 3) (k := ℝ) (P := Plane) (V := Plane) (by simp [Plane])
  let Y := -1+δ
  let Z := 1-δ
  have dp := C.positive
  have ds := C.small
  have wp : 0 < δ/32 := by positivity
  have order : Y < Z := by dsimp [Y,Z]; linarith
  have gp : 0 < Z-Y := sub_pos.mpr order
  have gs : Z-Y ≤ 2 := by dsimp [Y,Z]; linarith
  let b := cylinderBasis wp Y
  let v := point 0 (Z-Y) 0
  let W := h '' thinBox δ
  let q := depth Y Z
  obtain ⟨rise,zero⟩ := frame_depth wp order p
  have sectionIn (z : Plane) (hz : z ∈ triangle p) : sectionMap b p z ∈ thinBox δ := by
    simpa only [zero_smul,zero_vadd] using section_cylinder_box dp ds p z hz 0 (left_mem_Icc.mpr zero_le_one)
  have actual (x : R3) : x 1 = Y+(Z-Y)*q x := by
    change x 1 = Y+(Z-Y)*depth Y Z x
    rw [depth_apply]
    field_simp
    ring
  have lowMark {t : ℝ} (ht : t ∈ Ioo (δ/8) (δ/4)) : Y+(Z-Y)*t ∈ Ioo (-1+δ) (-1+2*δ) := by
    have lt := mul_lt_mul_of_pos_left ht.2 gp
    have ge := mul_pos gp (show 0 < t by linarith [ht.1])
    have le := mul_le_mul_of_nonneg_right gs (show 0 ≤ δ/4 by positivity)
    change -1+δ < (-1+δ)+(Z-Y)*t ∧ (-1+δ)+(Z-Y)*t < -1+2*δ
    constructor <;> linarith
  have highMark {t : ℝ} (ht : t ∈ Ioo (1-δ/4) (1-δ/8)) : Y+(Z-Y)*t ∈ Ioo (1-2*δ) (1-δ) := by
    have u := lowMark (t := 1-t) (show 1-t ∈ Ioo (δ/8) (δ/4) from ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    have eq : (Y+(Z-Y)*t)+(Y+(Z-Y)*(1-t)) = 0 := by dsimp [Y,Z]; ring
    exact ⟨by linarith [u.2],by linarith [u.1]⟩
  have near (x : R3) (hx : x ∈ sectionDisk b ∩ frontier (solid b)) : HasAffineFormulasAt h x := by
    obtain ⟨z,hz,rfl⟩ := (show x ∈ sectionMap b p '' triangle p from (MeridianBall.sectionMap_image b p).symm ▸ hx.1)
    have y := actual (sectionMap b p z)
    rw [show q (sectionMap b p z) = 0 from zero z,mul_zero,add_zero] at y
    have cap := box_polar_distance (sectionIn z hz) (t := -1) (by rw [y,abs_lt]; dsimp [Y]; constructor <;> linarith)
    exact ⟨C.south,mem_of_superset (isOpen_ball.mem_nhds cap) (fun z hz => C.south_maps z hz)⟩
  let F := C.invSouth.image q.comp
  let G := C.invNorth.image q.comp
  have lowF (y : R3) (hy : y ∈ W) (hh : q (h.symm y) ∈ Ioo (δ/8) (δ/4)) :
      ∃ L ∈ F, q (h.symm y) = L y := by
    obtain ⟨x,hx,rfl⟩ := hy
    rw [h.symm_apply_apply] at hh ⊢
    have bd : x 1 ∈ Ioo (-1+δ) (-1+2*δ) := (actual x).symm ▸ lowMark hh
    obtain ⟨L,hL,eq⟩ := C.south_inverse x (box_polar_distance hx (t := -1) (by
      rw [abs_lt]; constructor <;> linarith [bd.1,bd.2]))
    exact ⟨q.comp L,Finset.mem_image_of_mem _ hL,congrArg q eq⟩
  have highF (y : R3) (hy : y ∈ W) (hh : q (h.symm y) ∈ Ioo (1-δ/4) (1-δ/8)) :
      ∃ L ∈ G, q (h.symm y) = L y := by
    obtain ⟨x,hx,rfl⟩ := hy
    rw [h.symm_apply_apply] at hh ⊢
    have bd : x 1 ∈ Ioo (1-2*δ) (1-δ) := (actual x).symm ▸ highMark hh
    obtain ⟨L,hL,eq⟩ := C.north_inverse x (box_polar_distance hx (t := 1) (by
      rw [abs_lt]; constructor <;> linarith [bd.1,bd.2]))
    exact ⟨q.comp L,Finset.mem_image_of_mem _ hL,congrArg q eq⟩
  obtain ⟨T,_,d,inside,⟨forms,hforms⟩,H,hH,l,hl,r,hr,P,J,car,reg⟩ := physical_cap_polygon
    b p h near v (frame_vertical wp Y Z p) q rise zero (h.isOpenMap _ (thinBox_open δ))
    (fun z hz t ht => mem_image_of_mem h (section_cylinder_box dp ds p z hz t ht))
    (a₀ := δ/8) (a₁ := δ/4) (b₀ := 1-δ/4) (b₁ := 1-δ/8)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith) F G lowF highF
  let A := triangle p
  let f := Function.extend (Subtype.val : A → Plane) (fun z : A => (d z).val) (fun _ => (0:R3))
  have val (x : A) : f x.val = (d x).val := Subtype.val_injective.extend_apply _ _ x
  have cf : ContinuousOn f A := continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtype_val.comp d.continuous).congr (fun x => (val x).symm))
  have inj : InjOn f A := fun x hx y hy eq => congrArg Subtype.val (d.injective
    (Subtype.ext ((val ⟨x,hx⟩).symm.trans (eq.trans (val ⟨y,hy⟩)))))
  have ys (z : Plane) (hz : z ∈ A) : h.symm (f z) 1 = Y+(Z-Y)*H z := by
    rw [show f z = _ from val ⟨z,hz⟩,hH ⟨z,hz⟩]
    exact actual _
  have xs (z : A) : h.symm (f z.val) 0 = δ/32+(δ/32)*p.coord 2 (MeridianBall.sectionProjection b p (h.symm (d z).val)) := by
    rw [val,frame_separator wp Y p]
    field_simp
    ring
  refine ⟨⟨A,f,cf,inj,forms,?_,?_,Y+(Z-Y)*l,Y+(Z-Y)*r,lowMark hl,highMark hr,
    P.relabel Y (Z-Y) (δ/32) (δ/32) gp wp ys xs,J,car,reg.trans interior_subset⟩⟩
  · intro x hx
    obtain ⟨L,hm,he⟩ := hforms ⟨x,hx⟩
    exact ⟨L,hm,(val ⟨x,hx⟩).trans he⟩
  · intro x hx
    obtain ⟨z,hz,he⟩ := inside (d ⟨x,hx⟩).property
    rw [val ⟨x,hx⟩,← he,h.symm_apply_apply]
    exact hz

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
