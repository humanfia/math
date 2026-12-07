-- Adapted from o003/x0008, 136ac1b, Submission/Obl/Disk__nontrivialFundamentalGroup/CylinderCoordinates.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.BoundedChart
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.ClosedFace

/-!
# Coordinates for the collision charts of a cylinder

The first three coordinates are the homotopy parameter and the two base
parameters. The three successive gap parameters occupy slots seven to nine.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Function
open scoped ContDiff

noncomputable section

def cylinderSpace (x : Coord 19) : Total := WithLp.toLp 2 (fun j ↦ x j.succ)

def cylinderPack (t : ℝ) (z : Total) : Coord 19 := Fin.cons t (fun j ↦ z j)

@[simp] theorem cylinderPack_time (t : ℝ) (z : Total) : cylinderPack t z 0 = t := rfl

@[simp] theorem cylinderSpace_pack (t : ℝ) (z : Total) : cylinderSpace (cylinderPack t z) = z := by
  ext i
  change cylinderPack t z i.succ = z i
  simp only [cylinderPack,Fin.cons_succ]

theorem cylinderPack_eta (x : Coord 19) : cylinderPack (x 0) (cylinderSpace x) = x :=
  Fin.cons_self_tail x

theorem smooth_cylinderSpace : ContDiff ℝ ∞ cylinderSpace :=
  (contDiff_piLp 2).mpr (fun j ↦ contDiff_apply ℝ _ j.succ)

theorem smooth_cylinderPack : ContDiff ℝ ∞ (fun x : ℝ × Total ↦ cylinderPack x.1 x.2) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases (by exact contDiff_fst) (fun j ↦ ?_) i
  simp only [cylinderPack,Fin.cons_succ]
  fun_prop

def cylinderRatioSlots : Fin 3 ↪ Fin 19 where
  toFun l := ⟨7 + l.val, by omega⟩
  inj' := fun _ _ h ↦ Fin.ext (by have he := congrArg Fin.val h; dsimp at he; omega)

def coordinateSector (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) : CylinderSector (Coord 19) where
  projection := t
  order := π
  ranks := ρ
  time x := x 0
  base x := parameter (cylinderSpace x)
  center x := vertex (cylinderSpace x) 0
  ratios x := chartRatios (cylinderSpace x)
  coords x := chartCoordinates (cylinderSpace x)
  smooth_time := contDiff_apply ℝ _ _
  smooth_base := contDiff_parameter.comp smooth_cylinderSpace
  smooth_center := (contDiff_vertex _).comp smooth_cylinderSpace
  smooth_ratios l := (contDiff_chartRatios l).comp smooth_cylinderSpace
  smooth_coords l j := (contDiff_chartCoordinates l j).comp smooth_cylinderSpace

theorem coordinateSector_ratios (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    (x : Coord 19) (l : Fin 3) : (coordinateSector t π ρ).ratios x l = x (cylinderRatioSlots l) := by
  change x (⟨6+l.val, by omega⟩ : Fin 18).succ = x ⟨7+l.val, by omega⟩
  exact congrArg x (Fin.ext (by simp only [Fin.val_succ]; omega))

def cylinderChart (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (x : Coord 19) : Coord 19 :=
  cylinderPack (x 0) (configurationChart t π ρ (cylinderSpace x))

theorem smooth_cylinderChart (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) :
    ContDiff ℝ ∞ (cylinderChart t π ρ) :=
  smooth_cylinderPack.comp ((contDiff_apply ℝ (fun _ : Fin 19 ↦ ℝ) 0).prodMk ((contDiff_configurationChart t π ρ).comp smooth_cylinderSpace))

theorem cylinderChart_inj (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) :
    InjOn (cylinderChart t π ρ) {x | ∀ l, 0 < x (cylinderRatioSlots l)} := by
  intro x hx y hy he
  have ht := congrArg (fun z : Coord 19 ↦ z 0) he
  have hspace := congrArg cylinderSpace he
  simp only [cylinderChart,cylinderSpace_pack] at hspace
  have hp (z : Coord 19) (hz : ∀ l, 0 < z (cylinderRatioSlots l)) (l : Fin 3) :
      0 < chartRatios (cylinderSpace z) l := by
    change 0 < (coordinateSector t π ρ).ratios z l
    rw [coordinateSector_ratios]
    exact hz l
  have hxy := configurationChart_inj t π ρ (hp x hx) (hp y hy) hspace
  rw [← cylinderPack_eta x, ← cylinderPack_eta y, hxy]
  exact congrArg (fun τ ↦ cylinderPack τ (cylinderSpace y)) ht

def cylinderEdge (e : Fin 6) (x : Coord 19) : ℝ × PairChart := (x 0,edgeProjection e (cylinderSpace x))

theorem smooth_cylinderEdge (e : Fin 6) : ContDiff ℝ ∞ (cylinderEdge e) :=
  (contDiff_apply ℝ (fun _ : Fin 19 ↦ ℝ) 0).prodMk ((contDiff_parameter.prodMk ((contDiff_vertex (firstVertex e)).prodMk
    (contDiff_vertex (lastVertex e)))).comp smooth_cylinderSpace)

theorem cylinderEdge_chart (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (e : Fin 6) :
    cylinderEdge e ∘ cylinderChart t π ρ = (coordinateSector t π ρ).pair (firstVertex e) (lastVertex e) := by
  funext x
  simp only [comp_apply,cylinderEdge,cylinderChart,cylinderPack_time,cylinderSpace_pack,
    edgeProjection,configurationChart,parameter_packConfiguration,vertex_packConfiguration]
  rfl

/-- Ordinary coordinate bounds. Enlarging the common positive bound makes
all artificial outer faces disjoint from any prescribed compact chart box. -/
def cylinderLower (D : ℝ) (i : Fin 19) : ℝ :=
  if i.val < 3 ∨ 7 ≤ i.val ∧ i.val < 10 then 0 else -D

def cylinderUpper (D : ℝ) (i : Fin 19) : ℝ := if i.val < 3 then 1 else D

@[simp] theorem cylinderLower_slot (D : ℝ) (l : Fin 3) : cylinderLower D (cylinderRatioSlots l) = 0 := by
  exact ite_eq_left (Or.inr ⟨by change 7 ≤ 7 + l.val; omega, by change 7 + l.val < 10; omega⟩)

@[simp] theorem cylinderUpper_slot (D : ℝ) (l : Fin 3) : cylinderUpper D (cylinderRatioSlots l) = D := by
  exact ite_eq_right (by change ¬7+l.val < 3; omega)

theorem coordinateSector_valid (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    {D : ℝ} {x : Coord 19} (hx : x ∈ Icc (cylinderLower D) (cylinderUpper D)) :
    (coordinateSector t π ρ).valid x := by
  have hbin (i : Fin 19) (hi : i.val < 3) : x i ∈ Icc 0 1 :=
    ⟨by simpa only [cylinderLower,ite_eq_left (Or.inl hi)] using hx.1 i,
      by simpa only [cylinderUpper,ite_eq_left hi] using hx.2 i⟩
  exact ⟨hbin 0 (by decide),⟨hbin 1 (by decide),hbin 2 (by decide)⟩,fun l ↦ by
    rw [coordinateSector_ratios]
    simpa only [cylinderLower_slot] using hx.1 (cylinderRatioSlots l)⟩

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
