import Submission.Lib.BraidSaddleMoves.SaddleBox
import Submission.Lib.BandWordCover

namespace Submission.Lib.BraidSaddleMoves.SaddleBox

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BandWordCover Submission.Lib.DiskMeridians
open Submission.Lib.PolygonRounding (composeIsotopies)
noncomputable section

private def factor (s r : ℝ) := Real.exp (s*Real.log r)
private theorem factor_ne (s r : ℝ) : factor s r ≠ 0 := (Real.exp_pos _).ne'
private theorem factor_zero (r : ℝ) : factor 0 r = 1 := by simp [factor]
private theorem factor_one {r : ℝ} (h : 0 < r) : factor 1 r = r := by simp [factor,Real.exp_log h]

private def shrink (t : ℝ) := (Real.sqrt (1+t^2))⁻¹
private theorem shrink_pos (t : ℝ) : 0 < shrink t := by unfold shrink; positivity
private def width (n : ℕ) : ℝ := (2*((n:ℝ)+2))⁻¹
private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
private def center (k n : ℕ) : ℝ := ((k:ℝ)+1/2)/((n:ℝ)+2)
private def protect (x : ℝ) := max (1/2:ℝ) x
private theorem protect_pos (x : ℝ) : 0 < protect x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

private def place (k n : ℕ) (s : ℝ) (x : R3) : R3 :=
  let w := factor s (width n)
  let r := (s*(2+center k n)+w*x 0) * factor s (shrink (x 1))
  mkR3 r (x 1 * factor s (protect r)) (w*x 2)

private def unplace (k n : ℕ) (s : ℝ) (x : R3) : R3 :=
  let w := factor s (width n)
  let t := x 1 / factor s (protect (x 0))
  mkR3 ((x 0 / factor s (shrink t) - s*(2+center k n))/w) t (x 2 / w)

private theorem factor_cont {X : Type*} [TopologicalSpace X] {s r : X → ℝ} (hs : Continuous s)
    (hr : Continuous r) (hp : ∀ x, 0 < r x) : Continuous fun x => factor (s x) (r x) :=
  Real.continuous_exp.comp (hs.mul (hr.log fun x => (hp x).ne'))

attribute [local fun_prop] factor_cont

private theorem shrink_cont : Continuous shrink := by unfold shrink; fun_prop (disch := intro x; positivity)
private theorem protect_cont : Continuous protect := by unfold protect; fun_prop

attribute [local fun_prop] shrink_cont protect_cont

private def window (k n : ℕ) : TopAmbientIsotopy where
  H := place k n
  Hinv := unplace k n
  continuous := by
    unfold uncurry place
    apply mk_cont <;> fun_prop (disch := first | exact fun _ => width_pos _ | exact fun _ => shrink_pos _ | exact fun _ => protect_pos _ | apply width_pos | apply shrink_pos | apply protect_pos)
  continuous_inv := by
    unfold uncurry unplace
    have coord (i : Fin 3) : Continuous fun x : ℝ × R3 => x.2 i := by fun_prop
    have w : Continuous fun x : ℝ × R3 => factor x.1 (width n) :=
      factor_cont continuous_fst continuous_const (fun _ => width_pos n)
    have d : Continuous fun x : ℝ × R3 => factor x.1 (protect (x.2 0)) :=
      factor_cont continuous_fst (protect_cont.comp (coord 0)) (fun _ => protect_pos _)
    have time := (coord 1).div d (fun _ => factor_ne _ _)
    have scale := factor_cont continuous_fst (shrink_cont.comp time) (fun _ => shrink_pos _)
    exact mk_cont ((((coord 0).div scale (fun _ => factor_ne _ _)).sub
      (continuous_fst.mul continuous_const)).div w (fun _ => factor_ne _ _)) time
      ((coord 2).div w (fun _ => factor_ne _ _))
  inv_left s x := by
    apply mk_ext <;> simp [place,unplace,coordinates,factor_ne]
  inv_right s x := by
    have cancel (r y : ℝ) : factor s r * (y / factor s r) = y := by field_simp [factor_ne]
    apply mk_ext <;> simp [place,unplace,coordinates,cancel,factor_ne]
  start := by funext x; apply mk_ext <;> simp [place,coordinates,factor_zero]

/-- Positive angular time on the displayed torus sector. -/
def clock (t : ℝ) := Real.arctan t / (2*Real.pi)

theorem clock_strictMono : StrictMono clock := Real.arctan_strictMono.div_const (by positivity)

private theorem phase_re (t : ℝ) : (turn (clock t)).re = shrink t := by
  change Real.cos (2*Real.pi*(Real.arctan t/(2*Real.pi))) = _
  rw [show 2*Real.pi*(Real.arctan t/(2*Real.pi)) = Real.arctan t by field_simp,Real.cos_arctan,one_div]
  rfl

private theorem phase_im (t : ℝ) : (turn (clock t)).im = t * shrink t := by
  change Real.sin (2*Real.pi*(Real.arctan t/(2*Real.pi))) = _
  rw [show 2*Real.pi*(Real.arctan t/(2*Real.pi)) = Real.arctan t by field_simp,Real.sin_arctan,div_eq_mul_inv]
  rfl

private theorem row_parts (k n : ℕ) (x : R3) :
    (row k x / ((n:ℂ)+2)).re = center k n + width n * x 0 ∧
    (row k x / ((n:ℂ)+2)).im = width n * x 2 := by
  have hd : 0 < (n:ℝ)+2 := by positivity
  have eq : (row k x / ((n:ℂ)+2)) =
      Complex.mk (center k n + width n*x 0) (width n*x 2) := by
    apply (div_eq_iff (by exact_mod_cast hd.ne' : ((n:ℂ)+2) ≠ 0)).mpr
    apply Complex.ext <;> simp [row,center,width,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
    all_goals (field_simp <;> ring)
  exact ⟨congrArg Complex.re eq,congrArg Complex.im eq⟩

private theorem window_apply (k n : ℕ) (s : ℝ) (x : R3) : (window k n).H s x = place k n s x := rfl

private theorem torus_coordinates (z w : ℂ) : inTorus (z,w) =
    mkR3 ((2+w.re)*z.re) ((2+w.re)*z.im) w.im := rfl

private theorem place_at_one (k n : ℕ) (x : R3) (ht : x 1 ∈ Icc (0:ℝ) 1)
    (hx : -1 ≤ x 0) :
    (window k n).H 1 x = inTorus (turn (clock (x 1)),row k x / ((n:ℂ)+2)) := by
  let r := (2+center k n+width n*x 0)*shrink (x 1)
  have row_min : 0 ≤ center k n + width n * x 0 := by
    have lb := mul_le_mul_of_nonneg_left hx (width_pos n).le
    have ck : center k n - width n = (k:ℝ)/((n:ℝ)+2) := by
      dsimp [center,width]; field_simp; ring
    have nn : 0 ≤ center k n - width n := ck ▸ div_nonneg (Nat.cast_nonneg _) (by positivity)
    linarith
  have sr : 1/2 ≤ shrink (x 1) := by
    apply (le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr (by positivity))).mpr
    norm_num
    apply Real.sqrt_le_iff.mpr
    constructor <;> nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have rlo : 1/2 ≤ r := by
    dsimp [r]
    nlinarith [mul_nonneg row_min (shrink_pos (x 1)).le]
  have p : protect r = r := max_eq_right rlo
  obtain ⟨re,im⟩ := row_parts k n x
  apply mk_ext
  all_goals simp only [window_apply,place,factor_one (width_pos n),factor_one (shrink_pos _),one_mul,
    factor_one (protect_pos _),torus_coordinates,phase_re,phase_im,re,im]
  · change (2+center k n+width n*x 0)*shrink (x 1) = (2+(center k n+width n*x 0))*shrink (x 1)
    ring
  · change x 1 * protect r = (2+(center k n+width n*x 0))*(x 1*shrink (x 1))
    rw [p]; dsimp [r]; ring
  · rfl

/-- A single spatial ambient isotopy puts both complementary oriented resolutions
of the diamond in the same true angular sector. One is straight; the other is
the displayed signed generator, with the prescribed strand scale. -/
theorem saddle_window (k n : ℕ) : ∃ H : TopAmbientIsotopy, ∀ (i : Bool) (t : ℝ), t ∈ Icc 0 1 →
    H.H 1 (leg i i t) = inTorus (turn (clock t), (strand k i : ℂ)/((n:ℂ)+2)) ∧
    H.H 1 (leg i (!i) t) = inTorus (turn (clock t),crossingPoint k t (strand k i)/((n:ℂ)+2)) := by
  refine ⟨composeIsotopies shear (window k n),fun i t ht => ?_⟩
  have hstraight := straight_leg i ht.1
  have hcross := crossing_leg i ht.1
  have hf : (shear.H 1 (leg i i t)) 1 = t := congrArg (fun z : R3 => z 1) hstraight
  have hg : (shear.H 1 (leg i (!i) t)) 1 = t := congrArg (fun z : R3 => z 1) hcross
  have hf' : -1 ≤ (shear.H 1 (leg i i t)) 0 := by rw [hstraight]; cases i <;> norm_num [coordinates]
  have hg' : -1 ≤ (shear.H 1 (leg i (!i) t)) 0 := by
    rw [hcross]; cases i <;> simp [coordinates] <;> linarith [ht.1,ht.2]
  constructor
  · exact (place_at_one k n _ (by rw [hf]; exact ht) hf').trans (by rw [hf,row_straight k i ht.1])
  · exact (place_at_one k n _ (by rw [hg]; exact ht) hg').trans (by rw [hg,row_crossing k i ht.1])

end
end Submission.Lib.BraidSaddleMoves.SaddleBox
