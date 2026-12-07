import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Cuffs
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion.Cuffs
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.ModelWindows

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Metric LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.KirbyPants
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants (cuffCenter cuffRadius cuffPlane base middleWindow Window)
open Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion (radius_triangle)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped unitInterval ContDiff

noncomputable section

def squareSide (i : Fin 3) : ℝ := if i = 2 then 3 else 3/4

theorem side_pos (i) : 0 < squareSide i := by unfold squareSide; split <;> norm_num

theorem middle_rim (i : Fin 3) (x : Plane) :
    x ∈ (middleWindow i).rim ↔ ‖x-cuffCenter i‖ = squareSide i := by
  rcases x with ⟨x,y⟩
  fin_cases i <;> norm_num [squareSide,middleWindow,Window.ofRat,Window.rim,Window.closed,Window.inside,
    cuffCenter,Prod.norm_def,Real.norm_eq_abs,mem_sdiff,mem_prod,mem_Icc,mem_Ioo,
    le_antisymm_iff, max_le_iff, ← not_lt, max_lt_iff,abs_le,abs_lt] <;> grind

def onCircle (i : Fin 3) (x : Plane) := cuffPlane i (direction (x-cuffCenter i))

def radialStep (i : Fin 3) (t : ℝ) (x : Plane) := x+t • (onCircle i x-x)

private def factor (i : Fin 3) (t : ℝ) (x : Plane) :=
  1-t+t*(cuffRadius i / radius (x-cuffCenter i))

private theorem radial_formula (i t x) :
    radialStep i t x = cuffCenter i + factor i t x • (x-cuffCenter i) := by
  simp only [radialStep,onCircle,cuffPlane,direction,factor,div_eq_mul_inv,smul_smul,sub_smul,add_smul]
  module

private theorem radius_bounds (x : Plane) : ‖x‖ ≤ radius x ∧ radius x ≤ (3/2) * ‖x‖ := by
  constructor
  · exact Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.norm_le_radius x
  · have hx : |x.1| ≤ ‖x‖ := le_max_left ..; have hy : |x.2| ≤ ‖x‖ := le_max_right ..
    have xx := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mpr hx
    have yy := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mpr hy
    rw [sq_abs] at xx yy
    nlinarith [radius_sq x,norm_nonneg x,sq_nonneg ‖x‖]

private theorem input_radius {i x} (hx : x ∈ (middleWindow i).rim) :
    squareSide i ≤ radius (x-cuffCenter i) ∧ radius (x-cuffCenter i) ≤ (3/2)*squareSide i := by
  simpa only [(middle_rim i x).mp hx] using radius_bounds (x-cuffCenter i)

theorem radial_pos {i x} (hx : x ∈ (middleWindow i).rim) : 0 < radius (x-cuffCenter i) :=
  (side_pos i).trans_le (input_radius hx).1

private theorem factor_lower (t : I) {i x} (hx : x ∈ (middleWindow i).rim) :
    1/5 ≤ factor i t x := by
  have hr := radial_pos hx
  have up := (input_radius hx).2
  have rad : 1/5 ≤ cuffRadius i / radius (x-cuffCenter i) := by
    rw [le_div_iff₀ hr]
    fin_cases i <;> norm_num [cuffRadius,squareSide] at up ⊢ <;> linarith
  unfold factor
  nlinarith only [t.2.2,mul_nonneg t.2.1 (sub_nonneg.mpr rad)]

private theorem radial_distance (t : I) {i x} (hx : x ∈ (middleWindow i).rim) :
    radius (radialStep i t x-cuffCenter i) = (1-(t:ℝ))*radius (x-cuffCenter i) + (t:ℝ)*cuffRadius i := by
  have pos : 0 < factor i t x := lt_of_lt_of_le (by norm_num) (factor_lower t hx)
  rw [radial_formula,add_sub_cancel_left,radius_smul,abs_of_pos pos]
  unfold factor
  field_simp [(radial_pos hx).ne']

private theorem radial_interval (t : I) {i x} (hx : x ∈ (middleWindow i).rim) :
    (1-(t:ℝ))*squareSide i + (t:ℝ)*cuffRadius i ≤ radius (radialStep i t x-cuffCenter i) ∧
    radius (radialStep i t x-cuffCenter i) ≤ (1-(t:ℝ))*((3/2)*squareSide i) + (t:ℝ)*cuffRadius i := by
  rw [radial_distance t hx]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (input_radius hx).1 (sub_nonneg.mpr t.2.2)) le_rfl,
    add_le_add (mul_le_mul_of_nonneg_left (input_radius hx).2 (sub_nonneg.mpr t.2.2)) le_rfl⟩

private theorem radial_model_bounds (x : Plane) :
    4 ≤ radius (x-cuffCenter 0) + radius (x-cuffCenter 1) ∧
    radius x ≤ radius (x-cuffCenter 0)+2 ∧ radius x ≤ radius (x-cuffCenter 1)+2 :=
  Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion.distance_bounds x

theorem radial_mem_base (t : I) {i x} (hx : x ∈ (middleWindow i).rim) : radialStep i t x ∈ base := by
  have h := radial_interval t hx
  let y := radialStep i t x
  have eq : y = radialStep i t x := rfl
  rw [← eq] at h
  obtain ⟨a,b,c⟩ := radial_model_bounds y
  change radius y ≤ 9/2 ∧ 1/2 ≤ radius (y-cuffCenter 0) ∧ 1/2 ≤ radius (y-cuffCenter 1)
  have h2 : cuffCenter 2 = 0 := rfl
  fin_cases i <;> norm_num [squareSide,cuffRadius,h2] at h <;> grind [t.2.1,t.2.2]

private theorem inner_origin {i : Fin 3} (hi : i ≠ 2) {x : Plane} (hx : x ∈ (middleWindow i).rim) :
    radius x ≤ 29/10 := by
  rcases x with ⟨a,b⟩
  have box : |a| ≤ 11/4 ∧ |b| ≤ 3/4 := by
    fin_cases i <;> norm_num at hi <;>
      norm_num [middleWindow,Window.rim,Window.closed,Window.ofRat,mem_prod,abs_le] at hx ⊢ <;> grind
  have A := (sq_le_sq₀ (abs_nonneg a) (show 0 ≤ (11:ℝ)/4 by norm_num)).mpr box.1
  have B := (sq_le_sq₀ (abs_nonneg b) (show 0 ≤ (3:ℝ)/4 by norm_num)).mpr box.2
  rw [sq_abs] at A B
  have h := radius_sq (a,b)
  dsimp only at h
  nlinarith

private theorem inner_step_origin (t : I) {i : Fin 3} (hi : i ≠ 2) {x : Plane} (hx : x ∈ (middleWindow i).rim) :
    radius (radialStep i t x) ≤ (1-(t:ℝ))*(29/10)+(t:ℝ)*3 := by
  have circle : radius (onCircle i x) ≤ 3 := by
    have tr := radius_triangle (cuffCenter i) (cuffRadius i • direction (x-cuffCenter i))
    rw [radius_smul,mem_circle.mp (direction_mem (radial_pos hx)),mul_one] at tr
    change radius ((cuffCenter i)+cuffRadius i • direction (x-cuffCenter i)) ≤ 3
    apply tr.trans
    fin_cases i <;> first | exact (hi rfl).elim | norm_num [cuffCenter,cuffRadius,radius]
  rw [show radialStep i t x = (1-(t:ℝ)) • x + (t:ℝ) • onCircle i x by unfold radialStep; module]
  apply (radius_triangle ..).trans
  rw [radius_smul,radius_smul,abs_of_nonneg (sub_nonneg.mpr t.2.2),abs_of_nonneg t.2.1]
  exact add_le_add (mul_le_mul_of_nonneg_left (inner_origin hi hx) (sub_nonneg.mpr t.2.2))
    (mul_le_mul_of_nonneg_left circle t.2.1)

theorem radial_apart (t : I) : Pairwise fun i j : Fin 3 =>
    Disjoint (radialStep i t '' (middleWindow i).rim) (radialStep j t '' (middleWindow j).rim) := by
  intro i j h
  wlog lt : i < j generalizing i j
  · exact (this h.symm (lt_of_le_of_ne (le_of_not_gt lt) h.symm)).symm
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  by_cases big : j = 2
  · subst j
    have a := inner_step_origin t (ne_of_lt lt) hx
    have b := (radial_interval t hy).1
    rw [he] at b
    norm_num [squareSide,cuffRadius,cuffCenter] at b
    linarith [t.2.1]
  · obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 1 := Fin.ext (by omega)
    have l := (radial_interval t hx).2
    have r := (radial_interval t hy).2
    rw [he] at r
    norm_num [cuffRadius,squareSide] at l r
    linarith [(radial_model_bounds (radialStep 0 t x)).1,t.2.1]

theorem onCircle_image (i : Fin 3) :
    onCircle i '' (middleWindow i).rim = cuffPlane i '' circle1 := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,direction_mem (radial_pos hx),rfl⟩
  · rintro _ ⟨u,hu,rfl⟩
    have ne : u ≠ 0 := fun h => by simpa [h,radius_zero] using mem_circle.mp hu
    let a := squareSide i/‖u‖
    have pos : 0 < a := div_pos (side_pos i) (norm_pos_iff.mpr ne)
    refine ⟨cuffCenter i + a • u,(middle_rim ..).mpr ?_,?_⟩
    · rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg pos.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)]
    · unfold onCircle direction
      rw [add_sub_cancel_left,radius_smul,abs_of_pos pos,mem_circle.mp hu,mul_one,inv_smul_smul₀ pos.ne']

/-- Two rays with equal initial sup norm retain a quantitative lower chord
bound after positive, possibly different, radial scalings. -/
private theorem radial_chord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E)
    (huv : ‖u‖ = ‖v‖) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * ‖u-v‖ ≤ 2 * ‖a • u-b • v‖ := by
  have z := abs_norm_sub_norm_le (a • u) (b • v)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,huv,← sub_mul,
    abs_mul,abs_of_nonneg (norm_nonneg v)] at z
  have tr := norm_add_le (a • u-b • v) ((b-a) • v)
  rw [show a • u-b • v+(b-a) • v = a • (u-v) by module,norm_smul,norm_smul,
    Real.norm_of_nonneg ha,Real.norm_eq_abs,abs_sub_comm b a] at tr
  linarith

theorem radial_lower (t : I) {i : Fin 3} {x y : Plane} (hx : x ∈ (middleWindow i).rim)
    (hy : y ∈ (middleWindow i).rim) : dist x y ≤ 10 * dist (radialStep i t x) (radialStep i t y) := by
  let c := cuffCenter i
  have ne : ‖x-c‖ = ‖y-c‖ := ((middle_rim i x).mp hx).trans ((middle_rim i y).mp hy).symm
  have pt := factor_lower t hx
  have h := radial_chord (x-c) (y-c) ne (by linarith : 0 ≤ factor i t x)
    (by linarith [factor_lower t hy] : 0 ≤ factor i t y)
  rw [sub_sub_sub_cancel_right] at h
  simpa only [dist_eq_norm,radial_formula,add_sub_add_left_eq_sub] using
    (show ‖x-y‖ ≤ 10*‖factor i t x • (x-c)-factor i t y • (y-c)‖ by
      nlinarith only [h,mul_le_mul_of_nonneg_right pt (norm_nonneg (x-y))])

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
