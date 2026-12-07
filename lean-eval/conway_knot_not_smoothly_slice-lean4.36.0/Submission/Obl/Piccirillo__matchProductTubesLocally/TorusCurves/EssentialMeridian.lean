-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/EssentialMeridian.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.AnnulusDisk
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Meridian

/-! Essential meridian circles enclose the missing disk in planar radial coordinates. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Metric Topology Submission.Lib.SquareTubeGeometry

private def meridianRetraction : C(({0}ᶜ : Set Plane),MeridianAnnulus) :=
  ⟨fun x => (projIcc 0 1 zero_le_one (‖x.val‖-1),(homeomorphUnitSphereProd Plane x).1),
    (continuous_projIcc.comp (continuous_subtype_val.norm.sub continuous_const)).prodMk
      (homeomorphUnitSphereProd Plane).continuous.fst⟩

private theorem meridianRetraction_point (p : MeridianAnnulus)
    (h : meridianPoint p ∈ ({0}ᶜ : Set Plane)) : meridianRetraction ⟨meridianPoint p,h⟩ = p := by
  apply Prod.ext
  · change projIcc 0 1 zero_le_one (‖meridianPoint p‖-1) = p.1
    rw [norm_meridianPoint,add_sub_cancel_left,projIcc_of_mem _ p.1.2]
  · apply Subtype.ext
    rw [show (meridianRetraction ⟨meridianPoint p,h⟩).2.val =
      ((homeomorphUnitSphereProd Plane ⟨meridianPoint p,h⟩).1 : Plane) from rfl,
      homeomorphUnitSphereProd_apply_fst_coe,norm_meridianPoint]
    have hn : 1 + (p.1 : ℝ) ≠ 0 := (by linarith [p.1.2.1] : 0 < 1 + (p.1 : ℝ)).ne'
    simp [meridianPoint,smul_smul,hn]

private theorem compact_in_ball_of_frontier {B : Set Plane} (hc : IsCompact B)
    (hn : B.Nonempty) {r : ℝ} (b : frontier B ⊆ ball 0 r) : B ⊆ ball 0 r := by
  have coords (x : Plane) (h : x ∈ ball 0 r) : |x.1| < r ∧ |x.2| < r := by
    simpa only [mem_ball_zero_iff,Prod.norm_def,max_lt_iff,Real.norm_eq_abs] using h
  have bx := heights_of_compact_frontier hc hn (a := -r) (b := r)
    (fun x hx => abs_lt.mp (coords x (b hx)).1)
  let e := Homeomorph.prodComm ℝ ℝ
  have by' := heights_of_compact_frontier (hc.image e.continuous) (hn.image e) (a := -r) (b := r) (by
    rw [← e.image_frontier]
    rintro _ ⟨x,hx,rfl⟩
    exact abs_lt.mp (coords x (b hx)).2)
  intro z hz
  change ‖z - 0‖ < r
  rw [sub_zero,Prod.norm_def,max_lt_iff]
  exact ⟨abs_lt.mpr (bx z hz),abs_lt.mpr (by' (e z) (mem_image_of_mem e hz))⟩

/-- The enclosed Jordan disk of an essential meridian loop contains the entire
inner model disk in its interior and stays strictly inside the outer disk. -/
theorem essential_meridian_bounds (w : C(Square,MeridianAnnulus)) (hess : ¬w.Nullhomotopic)
    (wh : ∀ z, (w z).1.val ∈ Ioo (0 : ℝ) 1)
    (e : Plane ≃ₜ Plane) (he : e '' sphere 0 1 = range (fun z => meridianPoint (w z))) :
    let B := e '' closedBall 0 1
    closedBall 0 1 ⊆ interior B ∧ B ⊆ ball 0 2 := by
  let B := e '' closedBall (0:Plane) 1
  let f : C(Square,Plane) := ⟨fun z => meridianPoint (w z),continuous_meridianPoint.comp w.continuous⟩
  have hf : frontier B = range f := by
    rw [show B = e '' closedBall 0 1 from rfl,←e.image_frontier,frontier_closedBall _ one_ne_zero,he]
    rfl
  have hc : IsCompact B := (isCompact_closedBall _ _).image e.continuous
  have hn : B.Nonempty := (nonempty_closedBall.mpr zero_le_one).image e
  have ann (x) (hx : x ∈ frontier B) : 1 < ‖x‖ ∧ ‖x‖ < 2 := by
    obtain ⟨z,rfl⟩ := hf ▸ hx
    change 1 < ‖meridianPoint (w z)‖ ∧ ‖meridianPoint (w z)‖ < 2
    rw [norm_meridianPoint]
    constructor <;> linarith [(wh z).1,(wh z).2]
  have zero : (0 : Plane) ∈ B := by
    by_contra h
    let j : C(B,({0}ᶜ : Set Plane)) := ⟨fun b => ⟨b.val,fun h₀ => h (mem_singleton_iff.mp h₀ ▸ b.2)⟩,
      continuous_subtype_val.subtype_mk _⟩
    let G : C(Square,B) := ⟨fun z => ⟨f z,hc.isClosed.frontier_subset (hf.symm ▸ mem_range_self z)⟩,
      f.continuous.subtype_mk _⟩
    let : ContractibleSpace (CellDisk Plane) := contractibleSpace_closedBall zero_le_one
    let : ContractibleSpace B := (e.image (closedBall 0 1)).contractibleSpace_iff.mp inferInstance
    have null := ((id_nullhomotopic B).comp_left G).comp_right (meridianRetraction.comp j)
    apply hess
    refine (show (meridianRetraction.comp j).comp ((ContinuousMap.id B).comp G) = w from
      ContinuousMap.ext (fun z => meridianRetraction_point _ _)) ▸ null
  have sep : Disjoint (closedBall (0:Plane) 1) (frontier B) := disjoint_left.mpr
    (fun _ h₁ h₂ => (ann _ h₂).1.not_ge (mem_closedBall_zero_iff.mp h₁))
  have side : closedBall (0:Plane) 1 ⊆ interior B ∨ closedBall 0 1 ⊆ interior Bᶜ := by
    apply (isConnected_closedBall zero_le_one).isPreconnected.subset_or_subset isOpen_interior isOpen_interior
      (disjoint_left.mpr (fun _ hi ho => (interior_subset (s := Bᶜ) ho) (interior_subset hi)))
    rw [← compl_frontier_eq_union_interior]
    exact disjoint_left.mp sep
  refine ⟨side.resolve_right (fun out => (interior_subset (s := Bᶜ)
    (out (mem_closedBall_self zero_le_one))) zero),?_⟩
  exact compact_in_ball_of_frontier hc hn (fun x hx => mem_ball_zero_iff.mpr (ann x hx).2)

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
