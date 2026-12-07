import Submission.Lib.PolygonProductTube
import Submission.Lib.PolyhedralTorus

/-! The four affine sectors of the standard square torus. -/

namespace Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel

open LeanEval.KnotTheory Set Function
open Submission.Lib.PolygonMotion
open Submission.Lib.PolyhedralTorus
open Submission.Lib.PolygonProductTube
noncomputable section

/-- An enlarged model of depth 3/2 leaves an open collar around depth one. -/
abbrev width : ℝ := 3 / 2

def turn (i : Fin 4) (r y z : ℝ) : R3 :=
  ![xyz r y z, xyz y (-r) z, xyz (-r) (-y) z, xyz (-y) r z] i

private theorem xyz_ext (x : R3) : xyz (x 0) (x 1) (x 2) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem turn_unique {i j : Fin 4} {r y z r' y' z' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hy : y ∈ Ioc (-r) r) (hy' : y' ∈ Ioc (-r') r')
    (h : turn i r y z = turn j r' y' z') : i = j ∧ r = r' ∧ y = y' ∧ z = z' := by
  have h₀ := congrArg (fun x : R3 => x 0) h
  have h₁ := congrArg (fun x : R3 => x 1) h
  have h₂ := congrArg (fun x : R3 => x 2) h
  obtain ⟨hl,hu⟩ := hy
  obtain ⟨hl',hu'⟩ := hy'
  fin_cases i <;> fin_cases j <;> norm_num [turn,xyz,BraidClosure.mkR3] at h₀ h₁ h₂ ⊢ <;> grind

private theorem turn_covers (x : R3) :
    ∃ (i : Fin 4) (y : ℝ), let r := max |x 0| |x 1|
      y ∈ Icc (-r) r ∧ turn i r y (x 2) = x := by
  have x0 := abs_le.mp (le_max_left |x 0| |x 1|)
  have x1 := abs_le.mp (le_max_right |x 0| |x 1|)
  rcases le_total |x 0| |x 1| with h | h
  · rw [max_eq_right h] at x0 x1 ⊢
    rcases le_total 0 (x 1) with h₁ | h₁
    · refine ⟨3,-x 0,?_,?_⟩
      · constructor <;> linarith [x0.1,x0.2]
      · simpa [turn,abs_of_nonneg h₁] using xyz_ext x
    · refine ⟨1,x 0,x0,?_⟩
      simpa [turn,abs_of_nonpos h₁] using xyz_ext x
  · rw [max_eq_left h] at x0 x1 ⊢
    rcases le_total 0 (x 0) with h₀ | h₀
    · refine ⟨0,x 1,x1,?_⟩
      simpa [turn,abs_of_nonneg h₀] using xyz_ext x
    · refine ⟨2,-x 1,?_,?_⟩
      · constructor <;> linarith [x1.1,x1.2]
      · simpa [turn,abs_of_nonpos h₀] using xyz_ext x

def square : PLKnot where
  vertices := [xyz 2 2 0, xyz 2 (-2) 0, xyz (-2) (-2) 0, xyz (-2) 2 0]
  three_le := by decide

theorem length_square : square.vertices.length = 4 := rfl

def vertical := xyz 0 0 1
def ray (i : ℤ) : R3 := (1/2 : ℝ) • vertex square i

private theorem ray_per : Periodic ray (square.vertices.length : ℤ) := by
  intro i
  simp [ray,vertex]

private theorem cross_value (e w : R3) : crossForm vertical e w = e 0 * w 1 - e 1 * w 0 := by
  change (e 0 - 0*e 2)*(w 1-0*w 2) - (e 1-0*e 2)*(w 0-0*w 2) = _
  ring

private theorem square_orientation (k : ℤ) :
    0 < crossForm vertical (edgeVelocity square (k-1)) (ray k) ∧
    0 < crossForm vertical (edgeVelocity square k) (ray k) := by
  let C (j : ℤ) := 0 < crossForm vertical (edgeVelocity square (j-1)) (ray j) ∧
    0 < crossForm vertical (edgeVelocity square j) (ray j)
  have hp : Periodic C (square.vertices.length : ℤ) := by
    intro j
    unfold C
    rw [show j+square.vertices.length-1 = j-1+square.vertices.length by omega]
    simp only [edge_periodic square _,ray_per _]
  change C k
  rw [← periodic_index hp k]
  generalize index square k = i
  change Fin 4 at i
  fin_cases i <;>
    norm_num [C,cross_value,edgeVelocity,vertex,ray,square,xyz,BraidClosure.mkR3,PiLp.smul_apply]

def frame : Frame square where
  d := vertical
  w := ray
  height := rfl
  periodic := ray_per
  left i := (square_orientation i).1
  right i := (square_orientation i).2

theorem square_small (k : ℤ) : Small frame k width := by
  rw [← periodic_index (small_periodic frame width) k]
  generalize index square k = i
  change Fin 4 at i
  fin_cases i <;> norm_num [Submission.Lib.PolygonProductTube.Small,alongForm,side_eval,frame,cross_value,width,edgeVelocity,
    vertex,ray,square,xyz,BraidClosure.mkR3,PiLp.smul_apply]

def radius (u : Icc (-1 : ℝ) 1) : ℝ := 2 + width*(u:ℝ)
def level (v : Icc (-1 : ℝ) 1) : ℝ := width * (v:ℝ)
def lateral (t : ℝ) (u : Icc (-1 : ℝ) 1) : ℝ :=
  radius u - 4*t - 2*bend width t (width*(u:ℝ))

theorem radius_pos (u : Icc (-1 : ℝ) 1) : 0 < radius u := by
  unfold radius width
  linarith [u.2.1]

private theorem lateral_start (u : Icc (-1 : ℝ) 1) : lateral 0 u = radius u := by
  simp [lateral,bend_zero_time]

private theorem lateral_end (u : Icc (-1 : ℝ) 1) : lateral 1 u = -radius u := by
  have hb : |width*(u:ℝ)| ≤ width := by simpa [abs_of_pos (by norm_num : 0 < width)] using transverse_bound width u
  rw [lateral,bend_one_time hb,radius]
  ring

private theorem lateral_anti (u : Icc (-1 : ℝ) 1) : StrictAnti (fun t => lateral t u) := by
  intro t s h
  have hb := bend_sub_le (ε := width) (by norm_num) t s (width*(u:ℝ))
  rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hb
  have hh := (abs_le.mp hb).2
  unfold lateral width at *
  linarith

private theorem lateral_mem {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (u : Icc (-1 : ℝ) 1) :
    lateral t u ∈ Ioc (-(radius u)) (radius u) := by
  rw [← lateral_end,← lateral_start]
  exact ⟨lateral_anti u ht.2,(lateral_anti u).antitone ht.1⟩

private theorem lateral_onto {u : Icc (-1 : ℝ) 1} {y : ℝ} (hy : y ∈ Icc (-(radius u)) (radius u)) :
    ∃ t ∈ Icc (0:ℝ) 1, lateral t u = y := by
  have hc : Continuous (fun t : ℝ => lateral t u) := by unfold lateral bend; fun_prop
  apply intermediate_value_Icc' (f := fun t => lateral t u) zero_le_one hc.continuousOn
  simpa [lateral_start,lateral_end] using hy

/-- On each sector the radial and height coordinates are constant along a
longitudinal line, while its tangential coordinate traverses an entire side. -/
theorem square_cell (i : Fin 4) (t : ℝ) (a : Fiber) :
    cell frame i.val width t a = turn i (radius a.1) (lateral t a.1) (level a.2) := by
  fin_cases i <;> apply PiLp.ext <;> intro j <;> fin_cases j <;>
    norm_num [cell,frame,point,ray,edgeVelocity,vertex,square,vertical,turn,lateral,radius,
      level,xyz,BraidClosure.mkR3,PiLp.smul_apply,width] <;> ring

abbrev Model := AddCircle (square.vertices.length : ℝ) × Fiber

local instance square_positive : Fact ((0:ℝ) < square.vertices.length) := ⟨by norm_num [length_square]⟩

theorem square_sector (i : Fin 4) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (a : Fiber) :
    solidMap frame width ((((i:ℝ)+t : ℝ) : AddCircle (square.vertices.length:ℝ)),a) =
      turn i (radius a.1) (lateral t a.1) (level a.2) := by
  rw [solidMap_coe,sweep_cell frame (i.val:ℤ)]
  · push_cast
    rw [show (i:ℝ)+t-i = t by ring,square_cell]
  · push_cast
    constructor <;> linarith [ht.1,ht.2]

private theorem square_presentation (z : Model) : ∃ (i : Fin 4) (t : ℝ), t ∈ Ico (0:ℝ) 1 ∧
    z.1 = (((i:ℝ)+t : ℝ) : AddCircle (square.vertices.length:ℝ)) ∧
    solidMap frame width z = turn i (radius z.2.1) (lateral t z.2.1) (level z.2.2) := by
  let s := AddCircle.equivIco (square.vertices.length:ℝ) 0 z.1
  have hs : ((s:ℝ) : AddCircle (square.vertices.length:ℝ)) = z.1 := AddCircle.coe_equivIco (a := 0)
  have hs4 : (s:ℝ) < 4 := by simpa [length_square] using s.2.2
  let i : Fin 4 := ⟨⌊(s:ℝ)⌋₊,(Nat.floor_lt s.2.1).mpr (by exact_mod_cast hs4)⟩
  let t : ℝ := s-i
  have ht : t ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le s.2.1),
    by dsimp [t,i]; linarith [Nat.lt_floor_add_one (s:ℝ)]⟩
  have h : (i:ℝ)+t = s := by dsimp [t]; ring
  refine ⟨i,t,ht,by rw [h,hs],?_⟩
  convert square_sector i (Ico_subset_Icc_self ht) z.2 using 2
  rw [h,hs]

theorem square_injective : Injective (solidMap frame width) := by
  intro x y h
  obtain ⟨i,t,ht,hx,h₁⟩ := square_presentation x
  obtain ⟨j,s,hs,hy,h₂⟩ := square_presentation y
  obtain ⟨hij,hr,hl,hv⟩ := turn_unique (radius_pos _) (radius_pos _) (lateral_mem ht _)
    (lateral_mem hs _) (h₁.symm.trans (h.trans h₂))
  have hu : x.2.1 = y.2.1 := Subtype.ext (by unfold radius width at hr; linarith)
  have hv' : x.2.2 = y.2.2 := Subtype.ext (by unfold level width at hv; linarith)
  rw [hu] at hl
  have hts := (lateral_anti _).injective hl
  exact Prod.ext (by rw [hx,hy,hij,hts]) (Prod.ext hu hv')

private theorem depth_turn (i : Fin 4) {r y : ℝ} (hr : 0 < r) (hy : y ∈ Icc (-r) r) (z : ℝ) :
    depth (turn i r y z) = max |r-2| |z| := by
  have hh := abs_le.mpr hy
  fin_cases i <;> simp [depth,turn,xyz,BraidClosure.mkR3,abs_of_pos hr,
    max_eq_left hh,max_eq_right hh]

theorem depth_solidMap (z : Model) : depth (solidMap frame width z) =
    max |width*(z.2.1:ℝ)| |width*(z.2.2:ℝ)| := by
  obtain ⟨i,t,ht,_,hz⟩ := square_presentation z
  rw [hz,depth_turn i (radius_pos _) (Ioc_subset_Icc_self (lateral_mem ht _))]
  simp [radius,level]

theorem range_model : range (solidMap frame width) = {x : R3 | depth x ≤ width} := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    change depth _ ≤ width
    rw [depth_solidMap]
    exact max_le (by simpa [abs_of_pos (by norm_num : 0 < width)] using transverse_bound width z.2.1)
      (by simpa [abs_of_pos (by norm_num : 0 < width)] using transverse_bound width z.2.2)
  · intro hx
    let r := max |x 0| |x 1|
    change max |r-2| |x 2| ≤ width at hx
    have hw : 0 < width := by norm_num
    have hmem {b : ℝ} (hb : |b| ≤ width) : b/width ∈ Icc (-1:ℝ) 1 := by
      have h := abs_le.mp hb
      constructor
      · apply (le_div_iff₀ hw).mpr; linarith [h.1]
      · apply (div_le_iff₀ hw).mpr; linarith [h.2]
    let u : Icc (-1:ℝ) 1 := ⟨(r-2)/width,hmem (max_le_iff.mp hx).1⟩
    let v : Icc (-1:ℝ) 1 := ⟨x 2/width,hmem (max_le_iff.mp hx).2⟩
    have hu : radius u = r := by dsimp [radius,u]; field_simp; ring
    have hv : level v = x 2 := by dsimp [level,v]; field_simp
    obtain ⟨i,y,hyr,hi⟩ := turn_covers x
    change y ∈ Icc (-r) r at hyr
    obtain ⟨t,ht,hy⟩ := lateral_onto (u := u) (by simpa [hu] using hyr)
    refine ⟨((((i:ℝ)+t : ℝ) : AddCircle (square.vertices.length:ℝ)),u,v),?_⟩
    rw [square_sector i ht]
    simpa only [hu,hv,hy] using hi

def modelHomeo : Model ≃ₜ {x : R3 | depth x ≤ width} :=
  let hc := (continuous_solidMap frame).comp (f := fun z : Model => (width,z))
    (continuous_const.prodMk continuous_id)
  ((hc.isClosedEmbedding square_injective).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr range_model)

theorem modelHomeo_apply (z : Model) : (modelHomeo z).val = solidMap frame width z := rfl

theorem modelCore (z : Model) : solidMap frame width z ∈ core ↔
    (z.2.1:ℝ) = 0 ∧ (z.2.2:ℝ) = 0 := by
  change depth _ = 0 ↔ _
  rw [depth_solidMap]
  constructor
  · intro h
    have h' := max_le_iff.mp h.le
    exact ⟨(mul_eq_zero.mp (abs_nonpos_iff.mp h'.1)).resolve_left (by norm_num),
      (mul_eq_zero.mp (abs_nonpos_iff.mp h'.2)).resolve_left (by norm_num)⟩
  · rintro ⟨hu,hv⟩
    simp [hu,hv]

end
end Submission.Obl.Piccirillo__productTubeOfEdgeCircle.TubeModel
