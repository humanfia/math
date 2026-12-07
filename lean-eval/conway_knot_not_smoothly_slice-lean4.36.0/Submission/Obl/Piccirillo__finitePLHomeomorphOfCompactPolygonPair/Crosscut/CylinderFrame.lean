import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set LeanEval.KnotTheory
open MeridianBall (Plane sectionMap sectionProjection triangle)

noncomputable section

def point (x y z : ℝ) : R3 := WithLp.toLp 2 ![x,y,z]

private def vertices (w Y : ℝ) : Fin 4 → R3 :=
  ![point w (Y-w) (-w), point w (Y+w) (-w), point w Y w, point (2*w) Y 0]

private theorem independent {w : ℝ} (hw : 0 < w) (Y : ℝ) : AffineIndependent ℝ (vertices w Y) := by
  apply (affineIndependent_iff_of_fintype _ _).mpr
  intro c hs hv i
  rw [Finset.weightedVSub_eq_linear_combination _ hs,Fin.sum_univ_four] at hv
  rw [Fin.sum_univ_four] at hs
  have x := congrArg (fun t : R3 => t 0) hv
  have y := congrArg (fun t : R3 => t 1) hv
  have z := congrArg (fun t : R3 => t 2) hv
  change c 0*w + c 1*w + c 2*w + c 3*(2*w) = 0 at x
  change c 0*(Y-w) + c 1*(Y+w) + c 2*Y + c 3*Y = 0 at y
  change c 0*(-w) + c 1*(-w) + c 2*w + c 3*0 = 0 at z
  have e3 : c 3 = 0 := (mul_eq_zero.mp (show w * c 3 = 0 by linear_combination x - w*hs)).resolve_left hw.ne'
  have e1 : c 1 - c 0 = 0 := (mul_eq_zero.mp (show w*(c 1-c 0) = 0 by linear_combination y - Y*hs)).resolve_left hw.ne'
  have e2 : c 2 - c 0 - c 1 = 0 := (mul_eq_zero.mp (show w*(c 2-c 0-c 1) = 0 by linear_combination z)).resolve_left hw.ne'
  fin_cases i
  · exact (show c 0 = 0 by linarith only [hs,e1,e2,e3])
  · exact (show c 1 = 0 by linarith only [hs,e1,e2,e3])
  · exact (show c 2 = 0 by linarith only [hs,e1,e2,e3])
  · exact e3

def cylinderBasis {w : ℝ} (hw : 0 < w) (Y : ℝ) : AffineBasis (Fin 4) ℝ R3 :=
  ⟨vertices w Y,independent hw Y,(independent hw Y).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩

private theorem cylinderBasis_apply {w : ℝ} (hw : 0 < w) (Y : ℝ) (i : Fin 4) :
    cylinderBasis hw Y i = vertices w Y i := rfl

def coord (i : Fin 3) : R3 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj i).toLinearMap.toAffineMap

def depth (Y Z : ℝ) : R3 →ᵃ[ℝ] ℝ := (Z-Y)⁻¹ • (coord 1 - AffineMap.const ℝ R3 Y)

theorem depth_apply (Y Z : ℝ) (x : R3) : depth Y Z x = (x 1 - Y)/(Z-Y) := by
  change (Z-Y)⁻¹ * (x 1 - Y) = _
  ring

private theorem agree_on_basis {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis (Fin n) ℝ E) (f g : E →ᵃ[ℝ] ℝ) (eq : ∀ i, f (b i) = g (b i)) : f = g := by
  apply AffineMap.ext
  intro x
  apply AffineMap.eqOn_affineSpan (s := range b) (fun y ⟨i,hi⟩ => hi ▸ eq i)
  rw [b.tot]
  trivial

theorem frame_section {w : ℝ} (hw : 0 < w) (Y : ℝ) (p : AffineBasis (Fin 3) ℝ Plane) (z : Plane) :
    sectionMap (cylinderBasis hw Y) p z = point (w + w * p.coord 2 z) Y (w * (p.coord 1 z - p.coord 0 z)) := by
  let m := sectionMap (cylinderBasis hw Y) p
  let V : Fin 3 → (Plane →ᵃ[ℝ] ℝ) :=
    ![AffineMap.const ℝ Plane w + w • p.coord 2, AffineMap.const ℝ Plane Y, w • (p.coord 1 - p.coord 0)]
  have form (i : Fin 3) : (coord i).comp m = V i := by
    apply agree_on_basis p
    intro j
    rw [AffineMap.comp_apply,show m = sectionMap (cylinderBasis hw Y) p from rfl,MeridianBall.sectionMap_on_vertex]
    fin_cases i <;> fin_cases j <;>
      simp [V,coord,cylinderBasis_apply,vertices,point,midpoint_eq_smul_add,smul_eq_mul,PiLp.add_apply,PiLp.smul_apply] <;> ring
  ext i
  have val := DFunLike.congr_fun (form i) z
  fin_cases i <;> exact val

theorem frame_separator {w : ℝ} (hw : 0 < w) (Y : ℝ) (p : AffineBasis (Fin 3) ℝ Plane) (x : R3) :
    p.coord 2 (sectionProjection (cylinderBasis hw Y) p x) = (x 0 - w)/w := by
  have form : (p.coord 2).comp (sectionProjection (cylinderBasis hw Y) p) =
      w⁻¹ • (coord 0 - AffineMap.const ℝ R3 w) := by
    apply agree_on_basis (cylinderBasis hw Y)
    intro i
    rw [AffineMap.comp_apply,MeridianBall.sectionProjection_on_vertex]
    fin_cases i <;> simp [cylinderBasis_apply,vertices,point,coord,smul_eq_mul]
    field_simp
    ring
  have val := DFunLike.congr_fun form x
  change _ = w⁻¹ * (x 0 - w) at val
  exact val.trans (by ring)

theorem frame_vertical {w : ℝ} (hw : 0 < w) (Y Z : ℝ) (p : AffineBasis (Fin 3) ℝ Plane) :
    (sectionProjection (cylinderBasis hw Y) p).linear (point 0 (Z-Y) 0) = 0 := by
  let b := cylinderBasis hw Y
  let f := sectionProjection b p
  have rem : f.linear (b 1 - b 0) = 0 := by
    rw [← vsub_eq_sub,AffineMap.linear_apply_vsub]
    simp [f,MeridianBall.sectionProjection_on_vertex]
  have vec : point 0 (Z-Y) 0 = ((Z-Y)/(2*w)) • (b 1 - b 0) := by
    ext i
    fin_cases i
    · change 0 = _ * (w-w)
      ring
    · change Z-Y = _ * ((Y+w)-(Y-w))
      field_simp
      ring
    · change 0 = _ * (-w-(-w))
      ring
  rw [vec,map_smul,show (sectionProjection (cylinderBasis hw Y) p).linear (b 1 - b 0) = 0 from rem,smul_zero]

theorem frame_depth {w : ℝ} (hw : 0 < w) {Y Z : ℝ} (order : Y < Z) (p : AffineBasis (Fin 3) ℝ Plane) :
    (depth Y Z).linear (point 0 (Z-Y) 0) = 1 ∧ ∀ z, depth Y Z (sectionMap (cylinderBasis hw Y) p z) = 0 := by
  constructor
  · change (Z-Y)⁻¹ * ((Z-Y)-0) = 1
    rw [sub_zero,inv_mul_cancel₀ (sub_ne_zero.mpr order.ne')]
  · intro z
    rw [depth_apply,frame_section]
    change (Y-Y)/(Z-Y) = 0
    simp

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
