import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CylinderFrame
import Submission.Obl.Piccirillo__collarTriangulatedRegion.Formulas

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function AffineMap LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion (Formulas)

noncomputable section

def travel (t : ℝ) : ℝ := max 0 (5*t-4)

def travelOffset (a b t : ℝ) : ℝ := b*(1-t) + a*(t-travel t)

def capGate (b K u : ℝ) : ℝ := max 0 (K*(b-u))

def clamp (g s : ℝ) : ℝ := max (-g) (min g s)

/-- Bend the generator on the inner side of the separator while leaving
the outer generator vertical. The height never changes. On each horizontal
slice the first output coordinate is strictly increasing in the first
input coordinate. -/
def capShear (a b : R3) (d l K : ℝ) (x : R3) : R3 :=
  let t := depth d l x
  let g := capGate (b 0) K (x 0)
  point (x 0 - min (travelOffset (a 0) (b 0) t) g) (x 1)
    (x 2 - clamp g (travelOffset (a 2) (b 2) t))

theorem capShear_height (a b : R3) (d l K : ℝ) (x : R3) :
    capShear a b d l K x 1 = x 1 := rfl

private def packPoint : (ℝ × ℝ) × ℝ →ₗ[ℝ] R3 where
  toFun x := point x.1.1 x.1.2 x.2
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

theorem capShear_continuous (a b : R3) (d l K : ℝ) : Continuous (capShear a b d l K) := by
  have c (i : Fin 3) : Continuous (fun z : R3 => z i) := (EuclideanSpace.proj i).continuous
  have t := (depth d l).continuous_of_finiteDimensional
  have ρ : Continuous (fun x => travel (depth d l x)) := continuous_const.max ((continuous_const.mul t).sub (continuous_const (y := (4:ℝ))))
  have off (u v : ℝ) : Continuous (fun x => travelOffset u v (depth d l x)) :=
    (continuous_const.mul (continuous_const.sub t)).add (continuous_const.mul (t.sub ρ))
  have g : Continuous (fun x : R3 => capGate (b 0) K (x 0)) :=
    continuous_const.max (continuous_const.mul (continuous_const.sub (c 0)))
  exact packPoint.continuous_of_finiteDimensional.comp
    ((((c 0).sub ((off _ _).min g)).prodMk (c 1)).prodMk ((c 2).sub (g.neg.max (g.min (off _ _)))))

theorem capShear_formulas (a b : R3) (d l K : ℝ) : Formulas (capShear a b d l K) := by
  have c (i : Fin 3) : Formulas (fun z : R3 => z i) := Formulas.affine (coord i)
  have t := Formulas.affine (depth d l)
  have ρ : Formulas (fun x => travel (depth d l x)) :=
    (Formulas.const 0).max ((t.smul 5).sub (Formulas.const 4))
  have off (u v : ℝ) : Formulas (fun x => travelOffset u v (depth d l x)) :=
    (((Formulas.const 1).sub t).smul v).add ((t.sub ρ).smul u)
  have g : Formulas (fun x : R3 => capGate (b 0) K (x 0)) :=
    (Formulas.const 0).max (((Formulas.const (b 0)).sub (c 0)).smul K)
  have ng : Formulas (fun x : R3 => -(capGate (b 0) K (x 0))) := by
    simpa only [zero_sub] using (Formulas.const 0).sub g
  exact (Formulas.affine packPoint.toAffineMap).comp
    ((((c 0).sub ((off _ _).min g)).pair (c 1)).pair ((c 2).sub (ng.max (g.min (off _ _)))))

theorem capShear_injective (a b : R3) (d l : ℝ) {K : ℝ} (kp : 0 ≤ K) : Injective (capShear a b d l K) := by
  intro x y eq
  have h := congrArg (fun z : R3 => z 1) eq
  change x 1 = y 1 at h
  have t : depth d l x = depth d l y := by rw [depth_apply,depth_apply,h]
  let p := travelOffset (a 0) (b 0) (depth d l y)
  let g := capGate (b 0) K
  have anti : Antitone g := fun s t st => max_le_max le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left st _) kp)
  have order : StrictMono (fun u => u - min p (g u)) := fun s t st =>
    by have m := min_le_min_left p (anti st.le); dsimp; linarith
  have ex := congrArg (fun z : R3 => z 0) eq
  change x 0 - min (travelOffset _ _ (depth d l x)) (g (x 0)) = y 0 - min p (g (y 0)) at ex
  rw [t] at ex
  have x0 := order.injective ex
  have ez := congrArg (fun z : R3 => z 2) eq
  change x 2 - clamp (g (x 0)) (travelOffset _ _ (depth d l x)) =
    y 2 - clamp (g (y 0)) (travelOffset _ _ (depth d l y)) at ez
  rw [x0,t] at ez
  ext i
  fin_cases i
  · exact x0
  · exact h
  · exact sub_left_inj.mp ez

theorem travel_bounds {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ travel t ∧ travel t ≤ t :=
  ⟨le_max_left ..,max_le ht.1 (by linarith [ht.2])⟩

theorem offset_bounds {a b M t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |travelOffset a b t| ≤ M := by
  obtain ⟨nn,le⟩ := travel_bounds ht
  have m := (abs_nonneg a).trans ha
  calc
    |travelOffset a b t| ≤ |b*(1-t)| + |a*(t-travel t)| := abs_add_le .. 
    _ = |b| * (1-t) + |a| * (t-travel t) := by rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg (sub_nonneg.mpr le)]
    _ ≤ M*(1-t) + M*(t-travel t) := add_le_add
      (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr le))
    _ ≤ M := by nlinarith [mul_nonneg m nn]

theorem offset_nonneg {a b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ travelOffset a b t := add_nonneg (mul_nonneg hb (sub_nonneg.mpr ht.2))
      (mul_nonneg ha (sub_nonneg.mpr (travel_bounds ht).2))

theorem abs_clamp_le {g s : ℝ} (hg : 0 ≤ g) : |clamp g s| ≤ |s| := by
  unfold clamp
  rcases le_total s 0 with hs|hs
  · rw [min_eq_right (hs.trans hg),abs_of_nonpos hs,abs_of_nonpos (max_le (neg_nonpos.mpr hg) hs)]
    exact neg_le_neg (le_max_right ..)
  · rw [max_eq_right ((neg_nonpos.mpr hg).trans (le_min hg hs)),abs_of_nonneg hs,abs_of_nonneg (le_min hg hs)]
    exact min_le_right .. 

theorem capShear_base (a b : R3) {d l K : ℝ} (dl : l ≠ d) {x : R3} (hx : x 1 = l) :
    capShear a b d l K x = x := by
  have t : depth d l x = 1 := by rw [depth_apply,hx,div_self (sub_ne_zero.mpr dl)]
  have p (u v : ℝ) : travelOffset u v 1 = 0 := by norm_num [travelOffset,travel]
  have g : 0 ≤ capGate (b 0) K (x 0) := le_max_left .. 
  ext i
  fin_cases i
  · change x 0 - min (travelOffset _ _ (depth d l x)) _ = x 0
    rw [t,p,min_eq_left g,sub_zero]
  · rfl
  · change x 2 - clamp _ (travelOffset _ _ (depth d l x)) = x 2
    rw [t,p,clamp,min_eq_right g,max_eq_right (neg_nonpos.mpr g),sub_zero]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
