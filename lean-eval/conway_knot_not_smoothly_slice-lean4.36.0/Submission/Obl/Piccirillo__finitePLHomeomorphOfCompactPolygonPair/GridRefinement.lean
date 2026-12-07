import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SamplingGrid
import Submission.Obl.Piccirillo__projectVertexStep.PolygonParameter

open LeanEval.KnotTheory Function Set AffineMap
open Submission.Lib.KnotMotion Submission.Lib.PolygonMotion
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open Submission.Obl.Piccirillo__projectVertexStep

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

/-- The map is affine on each closed interval of the indicated regular mesh. -/
def GridAffine (f : ℝ → R3) (D : ℝ) : Prop :=
  ∀ i : ℤ, ∃ A : ℝ →ᵃ[ℝ] R3, EqOn f A (Icc (meshPoint D i) (meshPoint D (i+1)))

theorem gridAffine_parameter (P : PLKnot) : GridAffine (parameter P) (meshStep P.vertices.length) := by
  let d := meshStep P.vertices.length
  have hn := vertex_count_pos P
  have hd : 0 < d := div_pos period_pos hn
  intro i
  let clock : ℝ →ᵃ[ℝ] ℝ := lineMap (-(i:ℝ)) (d⁻¹-i)
  have hclock (s : ℝ) : clock s = s/d - i := by simp [clock,lineMap_apply_ring',div_eq_mul_inv,sub_eq_add_neg]
  refine ⟨(lineMap (vertex P i) (vertex P (i+1))).comp clock, fun s hs => ?_⟩
  have hmem : s/d ∈ Icc (i:ℝ) (i+1) := ⟨(le_div_iff₀ hd).mpr hs.1,
    (div_le_iff₀ hd).mpr (by simpa only [meshPoint,Int.cast_add,Int.cast_one] using hs.2)⟩
  have he : s / (2 * Real.pi) * P.vertices.length = s/d := by
    dsimp [d,meshStep,period]; field_simp [hn.ne',Real.pi_ne_zero]
  change plCurve P.vertices _ = _
  rw [he, pl_edge P i _ hmem,AffineMap.comp_apply,hclock, lineMap_apply_module', edgeVelocity,add_comm]

theorem GridAffine.reverse {f : ℝ → R3} {d : ℝ} (hf : GridAffine f d) :
    GridAffine (fun s => f (-s)) d := by
  intro i
  obtain ⟨A,hA⟩ := hf (-i-1)
  refine ⟨A.comp (-LinearMap.id (R := ℝ) (M := ℝ)).toAffineMap, fun x hx => ?_⟩
  apply hA
  simp only [mem_Icc, meshPoint, Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one] at *
  constructor <;> linarith [hx.1,hx.2]

/-- Sampling a polygon at any integer subdivision of its clock recovers its
entire parameter, including intervals containing negative times. -/
theorem gridInterpolation_refines {f : ℝ → R3} {d : ℝ} {m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hf : GridAffine f ((m:ℝ)*d)) : gridInterpolation d f = f := by
  funext s
  let j := ⌊s/d⌋
  let i := j / (m:ℤ)
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  have hlo : i*m ≤ j := Int.ediv_mul_le _ hmz.ne'
  have hhi : j+1 ≤ (i+1)*m := by
    have he := Int.emod_add_mul_ediv j m
    have hl := Int.emod_lt_of_pos j hmz
    rw [add_mul,one_mul,mul_comm i] 
    change j+1 ≤ (m:ℤ)*(j/m)+m
    omega
  have hl : meshPoint ((m:ℝ)*d) i ≤ meshPoint d j := by
    simp only [meshPoint, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlo) hd.le
  have hh : meshPoint d (j+1) ≤ meshPoint ((m:ℝ)*d) (i+1) := by
    simp only [meshPoint, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) hd.le
  have hb := mesh_bracket hd s
  have hs : meshPoint d j ≤ s := hb.1
  have ht : s ≤ meshPoint d (j+1) := hb.2.le
  obtain ⟨A,hA⟩ := hf i
  have hleft := hA (x := meshPoint d j) ⟨hl, hs.trans (ht.trans hh)⟩
  have hright := hA (x := meshPoint d (j+1)) ⟨hl.trans (hs.trans ht),hh⟩
  change lineMap (f (meshPoint d j)) (f (meshPoint d (j+1))) _ = f s
  rw [hleft,hright, ← A.apply_lineMap,hA (x := s) ⟨hl.trans hs,ht.trans hh⟩]
  apply congrArg A
  rw [lineMap_apply_ring', meshPoint_succ, add_sub_cancel_left]
  change (s/d - (j:ℝ)) * d + (j:ℝ)*d = s
  field_simp
  ring

theorem step_subdivision {a m : ℕ} (ha : 0 < a) (hm : 0 < m) :
    (m:ℝ) * meshStep (a*m) = meshStep a := by
  have h₁ : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have h₂ : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  dsimp [meshStep]; push_cast; field_simp

/-- A common refinement of the original edge clock recovers the full
polygonal parametrization, in either orientation. -/
theorem parameter_sampled_subdivision (P : PLKnot) {n : ℕ} (hn : 3 ≤ n)
    (hdiv : P.vertices.length ∣ n) (f : ℝ → R3)
    (hf : f = parameter P ∨ f = fun s => parameter P (-s)) :
    parameter (sampledPolygon n hn f) = f := by
  obtain ⟨m,rfl⟩ := hdiv
  have hm : 0 < m := by
    by_contra! hz
    obtain rfl : m = 0 := by omega
    simp at hn
  have hlen : 0 < P.vertices.length := by have := P.three_le; omega
  have hmesh := meshStep_pos (Nat.mul_pos hlen hm)
  have hp := parameter_periodic P
  have main {g : ℝ → R3} (hper : Periodic g period) (hgr : GridAffine g (meshStep P.vertices.length)) :
      parameter (sampledPolygon _ hn g) = g :=
    (sampled_parameter hn hper).trans (gridInterpolation_refines hmesh hm ((step_subdivision hlen hm).symm ▸ hgr))
  rcases hf with rfl | rfl
  · exact main hp (gridAffine_parameter P)
  · exact main (fun s => by simpa only [neg_add, ← sub_eq_add_neg] using hp.sub_eq (-s))
      (gridAffine_parameter P).reverse

theorem image_sampled_parameter (P : PLKnot) {n : ℕ} (hn : 3 ≤ n)
    (hdiv : P.vertices.length ∣ n) (f : ℝ → R3)
    (hf : f = parameter P ∨ f = fun s => parameter P (-s)) :
    (sampledPolygon n hn f).image = P.image := by
  rw [← range_polygon_parameter,parameter_sampled_subdivision P hn hdiv f hf,← range_polygon_parameter P]
  rcases hf with rfl | rfl
  · rfl
  · exact neg_surjective.range_comp (parameter P)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
