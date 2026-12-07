-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RotationWinding.lean.
import Submission.Lib.RoundTubeGeometry.Model
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters

/-! If a loop in the punctured plane misses a rotation of itself, its angular
map has a continuous logarithm. The two coordinate loops of the torus of
differences contract by radial scaling at a point of largest modulus. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open Set Metric Function Topology
open Submission.Lib.RoundTubeGeometry (phase phase_eq phase_smooth)
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary (character exists_character_log zpow_log_eq_zero)

private def directionMap {X : Type*} [TopologicalSpace X] (g : C(X,ℂ)) (nz : ∀ x, g x ≠ 0) :
    C(X,Circle) :=
  ⟨fun x => phase (g x),continuous_iff_continuousAt.mpr fun x => tendsto_subtype_rng.mpr
    ((phase_smooth (nz x)).continuousAt.comp g.continuous.continuousAt)⟩

private theorem direction_cone_log {X : Type*} [TopologicalSpace X]
    (G : C(unitInterval × X,ℂ)) (nz : ∀ x, G x ≠ 0) (a : ℂ) (start : ∀ x, G (0,x) = a) :
    ∃ L : C(X,ℝ), ∀ x, Circle.exp (L x) = phase (G (1,x)) := by
  let H := directionMap G nz
  obtain ⟨t,ht⟩ := Circle.exp_surjective (phase a)
  let c := ContinuousMap.const X t
  have atZero (x : X) : H (0,x) = Circle.exp (c x) := (congrArg phase (start x)).trans ht.symm
  let F := Circle.isCoveringMap_exp.liftHomotopy H c atZero
  exact ⟨⟨fun x => F (1,x),F.continuous.comp (continuous_const.prodMk continuous_id)⟩,fun x =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H c atZero) (1,x)⟩

private theorem torus_log_of_slices (F : C(Circle × Circle,Circle)) (p : Circle)
    (l m : C(Circle,ℝ)) (hl : ∀ z, Circle.exp (l z) = F (z,p))
    (hm : ∀ z, Circle.exp (m z) = F (p,z)) :
    ∃ L : C(Circle × Circle,ℝ), ∀ z, Circle.exp (L z) = F z := by
  have apply_char (a b : ℤ) (z : Circle × Circle) :
      character a b z = z.1 ^ a * z.2 ^ b := rfl
  obtain ⟨a,b,L,e⟩ := exists_character_log F
  have a0 : a = 0 := by
    apply zpow_log_eq_zero a ⟨fun z => l z - L (z,p) - ((p ^ b : Circle):ℂ).arg,by fun_prop⟩
    intro z
    simp only [ContinuousMap.coe_mk,Circle.exp_sub,hl,e,apply_char,Circle.exp_arg]
    simp
  have b0 : b = 0 := by
    apply zpow_log_eq_zero b ⟨fun z => m z - L (p,z) - ((p ^ a : Circle):ℂ).arg,by fun_prop⟩
    intro z
    simp only [ContinuousMap.coe_mk,Circle.exp_sub,hm,e,apply_char,Circle.exp_arg]
    simp
  exact ⟨L,fun z => by simpa [a0,b0,apply_char] using (e z).symm⟩

private theorem shrink_ne {x m : ℂ} (hm : m ≠ 0) (bound : ‖x‖ ≤ ‖m‖) (ne : x ≠ m)
    (s : unitInterval) : (s:ℝ) • x ≠ m := by
  by_cases h : s = 1
  · simpa [h] using ne
  have hs : (s:ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun he => h (Subtype.ext he))
  have lt : ‖(s:ℝ) • x‖ < ‖m‖ := by
    rw [norm_smul,Real.norm_of_nonneg s.property.1]
    exact (mul_le_mul_of_nonneg_left bound s.property.1).trans_lt
      (mul_lt_of_lt_one_left (norm_pos_iff.mpr hm) hs)
  exact fun eq => lt.ne (congrArg norm eq)

private theorem phase_mul_unit {a : ℂ} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r) (v : Circle) :
    phase (a * (r • (v:ℂ))) = phase a * v := by
  apply Subtype.ext
  rw [Circle.coe_mul,phase_eq (mul_ne_zero ha (smul_ne_zero hr.ne' v.coe_ne_zero)),phase_eq ha,
    norm_mul,norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,mul_inv_rev]
  field_simp [hr.ne',norm_ne_zero_iff.mpr ha]

/-- A simple essential loop cannot have two disjoint lifts differing by a
nontrivial rotation in a cyclic cover of an annulus. -/
theorem logarithm_of_disjoint_rotation (v : C(Circle,Circle)) (r : C(Circle,ℝ)) (hr : ∀ z, 0 < r z)
    (w : Circle) (hw : w ≠ 1)
    (dis : ∀ x y, r x • (v x : ℂ) ≠ (w:ℂ) * (r y • (v y : ℂ))) :
    ∃ L : C(Circle,ℝ), ∀ z, Circle.exp (L z) = v z := by
  let B : C(Circle,ℂ) := ⟨fun z => r z • (v z : ℂ),r.continuous.smul (continuous_subtype_val.comp v.continuous)⟩
  have normB (z : Circle) : ‖B z‖ = r z := by simp [B,Real.norm_of_nonneg (hr z).le]
  have nz (z : Circle) : B z ≠ 0 := norm_pos_iff.mp ((normB z).symm ▸ hr z)
  let D : C(Circle × Circle,ℂ) := ⟨fun p => B p.1 - (w:ℂ)*B p.2,by fun_prop⟩
  let F := directionMap D (fun p => sub_ne_zero.mpr (dis p.1 p.2))
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set Circle)) univ_nonempty r.continuous.continuousOn
  have maxR (z : Circle) : r z ≤ r p := hp (mem_univ z)
  let left : C(unitInterval × Circle,ℂ) := ⟨fun q => (q.1:ℝ) • B q.2 - (w:ℂ)*B p,by fun_prop⟩
  have nl (q : unitInterval × Circle) : left q ≠ 0 := by
    apply sub_ne_zero.mpr
    exact shrink_ne (mul_ne_zero w.coe_ne_zero (nz p)) (by simpa [normB,abs_of_pos (hr q.2)] using maxR q.2) (dis _ _) q.1
  obtain ⟨l,hl⟩ := direction_cone_log left nl (-(w:ℂ)*B p) (fun z => by simp [left])
  let right : C(unitInterval × Circle,ℂ) := ⟨fun q => B p - (q.1:ℝ) • ((w:ℂ)*B q.2),by fun_prop⟩
  have nr (q : unitInterval × Circle) : right q ≠ 0 := by
    apply sub_ne_zero.mpr
    exact (shrink_ne (nz p) (by simpa [normB,abs_of_pos (hr q.2)] using maxR q.2) (dis p q.2).symm q.1).symm
  obtain ⟨m,hm⟩ := direction_cone_log right nr (B p) (fun z => by simp [right])
  obtain ⟨L,hL⟩ := torus_log_of_slices F p l m
    (fun z => by simpa [F,D,left,directionMap] using hl z)
    (fun z => by simpa [F,D,right,directionMap] using hm z)
  let a : ℂ := 1 - (w:ℂ)
  have ha : a ≠ 0 := sub_ne_zero.mpr (fun h => hw (Subtype.ext h.symm))
  refine ⟨⟨fun z => L (z,z) - a.arg,by fun_prop⟩,fun z => ?_⟩
  have val : F (z,z) = phase a * v z := by
    change phase (B z - (w:ℂ)*B z) = _
    rw [show B z - (w:ℂ)*B z = a*B z by dsimp [a]; ring]
    exact phase_mul_unit ha (hr z) (v z)
  change Circle.exp (L (z,z) - a.arg) = v z
  rw [Circle.exp_sub,hL,val,show Circle.exp a.arg = phase a from rfl]
  exact mul_div_cancel_left _ _

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
