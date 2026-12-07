import Submission.Lib.SolidTorusSlopes
import Submission.Lib.SquareTubeGeometry.Model
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.SquareModel

/-! Two parametrizations of the tube. The polygon sweep supplies affine coordinates.
Its longitude on the core also parametrizes the transverse square perimeter. -/

noncomputable section
namespace Submission.Obl.Piccirillo__realizeTorusWindingPL

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.PolyhedralTorus Submission.Lib.SolidTorusSlopes
open Submission.Lib.PolygonProductTube
open Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel

abbrev Plane := ℝ × ℝ
abbrev Disk := closedBall (0 : Plane) 1
abbrev ProductTube := Angle × Disk

def transverse (x : R3) : Plane := (max |x 0| |x 1| - 2, x 2)

theorem depth_eq (x : R3) : depth x = ‖transverse x‖ := rfl

def diskZero : Disk := ⟨0, by simp⟩

def scaledFiber (v : Disk) : Fiber :=
  let h := mem_closedBall_zero_iff.mp v.2
  let bound (a : ℝ) (ha : |a| ≤ 1) : a / width ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp ha
    constructor <;> dsimp [width] <;> linarith
  (⟨v.val.1 / width, bound _ ((le_max_left ..).trans h)⟩,
   ⟨v.val.2 / width, bound _ ((le_max_right ..).trans h)⟩)

theorem scaledFiber_continuous : Continuous scaledFiber := by
  unfold scaledFiber
  fun_prop

def toPeriod : Angle ≃ₜ AddCircle (square.vertices.length : ℝ) :=
  AddCircle.homeomorphAddCircle 1 _ one_ne_zero (by norm_num [length_square])

theorem toPeriod_coe (s : ℝ) : toPeriod (s : Angle) = ((4*s : ℝ) : AddCircle (square.vertices.length : ℝ)) := by
  change (((s * ((1:ℝ)⁻¹ * square.vertices.length) : ℝ)) : AddCircle (square.vertices.length : ℝ)) = _
  congr 1
  norm_num [length_square]; ring

def modelPoint (p : ProductTube) : R3 :=
  solidMap frame width (toPeriod p.1, scaledFiber p.2)

theorem modelPoint_continuous : Continuous modelPoint := by
  apply (continuous_solidMap frame).comp (f := fun p : ProductTube =>
    (width,toPeriod p.1,scaledFiber p.2))
  exact continuous_const.prodMk ((toPeriod.continuous.comp continuous_fst).prodMk
    (scaledFiber_continuous.comp continuous_snd))

theorem angle_rep (a : Angle) : ∃ s ∈ Ico (0 : ℝ) 1, (s : Angle) = a :=
  let s := AddCircle.equivIco (1 : ℝ) 0 a
  ⟨s, by simpa using s.2, AddCircle.coe_equivIco⟩

theorem quarter {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ i : Fin 4, 4*s - i ∈ Icc (0 : ℝ) 1 := by
  have hn : 0 ≤ 4*s := by linarith [hs.1]
  let i : Fin 4 := ⟨⌊4*s⌋₊, (Nat.floor_lt hn).mpr (by push_cast; linarith [hs.2])⟩
  exact ⟨i, sub_nonneg.mpr (Nat.floor_le hn), by dsimp [i]; linarith [Nat.lt_floor_add_one (4*s)]⟩

theorem model_sector (s : ℝ) (i : Fin 4) (hs : 4*s - i ∈ Icc (0 : ℝ) 1) (v : Disk) :
    modelPoint ((s : Angle),v) =
      turn i (radius (scaledFiber v).1) (lateral (4*s-i) (scaledFiber v).1) (level (scaledFiber v).2) := by
  unfold modelPoint
  rw [toPeriod_coe, ← square_sector i hs, add_sub_cancel]

theorem transverse_modelPoint (p : ProductTube) : transverse (modelPoint p) = p.2.val := by
  rcases p with ⟨a,v⟩
  obtain ⟨s,hs,rfl⟩ := angle_rep a
  obtain ⟨i,hi⟩ := quarter hs
  let y := lateral (4*s-i) (scaledFiber v).1
  let R := radius (scaledFiber v).1
  have hr : 0 < R := radius_pos _
  have hr' : R = 2 + v.val.1 := by dsimp [R,radius,scaledFiber,width]; ring
  have hz : level (scaledFiber v).2 = v.val.2 := by dsimp [level,scaledFiber,width]; ring
  have hnorm : |y| ≤ R := by
    have hb := abs_bend_le (ε := width) (t := 4*s-i) (by positivity [hi.1]) (width*((scaledFiber v).1:ℝ))
    have hb' := abs_sub_bend_le (ε := width) (t := 4*s-i) (u := width*((scaledFiber v).1:ℝ))
      (by norm_num) hi (by simpa [abs_of_pos (by norm_num : 0 < width)] using transverse_bound width (scaledFiber v).1)
    obtain ⟨hl,hu⟩ := abs_le.mp hb
    obtain ⟨hl',hu'⟩ := abs_le.mp hb'
    dsimp [y,lateral,R,radius,width] at *
    apply abs_le.mpr
    constructor <;> linarith [hi.1,hi.2]
  rw [model_sector s i hi]
  change transverse (turn i R y _) = _
  fin_cases i <;> simp [transverse,turn,xyz,BraidClosure.mkR3,abs_of_pos hr,max_eq_left hnorm,
    max_eq_right hnorm,hz] <;> rw [hr'] <;> simp

theorem model_bij : Bijective (fun p : ProductTube => (⟨modelPoint p, show depth (modelPoint p) ≤ 1 by
    rw [depth_eq, transverse_modelPoint]; exact mem_closedBall_zero_iff.mp p.2.2⟩ : tube)) := by
  constructor
  · rintro ⟨a,v⟩ ⟨b,w⟩ h
    have h' := congrArg Subtype.val h
    have H := square_injective (show solidMap frame width _ = solidMap frame width _ from h')
    exact Prod.ext (toPeriod.injective (congrArg Prod.fst H))
      (Subtype.ext ((transverse_modelPoint _).symm.trans ((congrArg transverse h').trans (transverse_modelPoint _))))
  · intro x
    obtain ⟨p,hp⟩ := (show x.val ∈ range (solidMap frame width) by
      rw [range_model]; exact (show depth x.val ≤ 1 from x.2).trans (by norm_num : (1:ℝ) ≤ width))
    have hd := depth_solidMap p
    rw [hp] at hd
    let v : Disk := ⟨(width*(p.2.1:ℝ),width*(p.2.2:ℝ)), mem_closedBall_zero_iff.mpr (hd.ge.trans (show depth x.val ≤ 1 from x.2))⟩
    have he : scaledFiber v = p.2 := by
      apply Prod.ext <;> apply Subtype.ext <;> dsimp [scaledFiber,v,width] <;> ring
    refine ⟨(toPeriod.symm p.1,v), Subtype.ext ?_⟩
    simpa [modelPoint,he] using hp

def model : ProductTube ≃ₜ tube :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ model_bij)
    (modelPoint_continuous.subtype_mk _)

theorem model_val (p : ProductTube) : (model p).val = modelPoint p := rfl

/-- Formulas for the chart on one unwrapped period, including the scalings
used to match it to the disk of radius one. -/
theorem model_formulas :
    ∃ F : Finset (R3 ≃ᵃ[ℝ] R3), ∀ s ∈ Ico (0:ℝ) 1, ∀ v : Disk,
      ∃ f ∈ F, f (xyz (4*s) (v.val.1 / width) (v.val.2 / width)) = (model ((s:Angle),v)).val := by
  obtain ⟨F,hF⟩ := sweep_formulas frame (by norm_num : 0 < width) square_small
  refine ⟨F,fun s hs v => ?_⟩
  change ∃ f ∈ F, _ = solidMap frame width (toPeriod (s : Angle),scaledFiber v)
  rw [toPeriod_coe,solidMap_coe]
  apply hF (4*s) _ (scaledFiber v)
  rw [length_square]
  constructor <;> push_cast <;> linarith [hs.1,hs.2]

end Submission.Obl.Piccirillo__realizeTorusWindingPL
