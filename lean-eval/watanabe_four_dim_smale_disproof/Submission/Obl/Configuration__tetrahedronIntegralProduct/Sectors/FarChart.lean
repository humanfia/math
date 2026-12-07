-- Adapted from o003/x0008, 9a19a15, Submission/Obl/Disk__nontrivialFundamentalGroup/FarChart.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.BoundedChart
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Reducing a point at infinity to a finite collision

Replace the escaping position Y by b + Y/‖Y‖², where b is one of the three
bounded vertices. Choosing b farthest along the direction of Y makes all
four auxiliary vertices distinct. The inverse of this substitution opens a
finite collision chart into a chart at infinity.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Set Function
open scoped RealInnerProductSpace ContDiff

noncomputable section

def spatialInversion : E → E := EuclideanGeometry.inversion 0 1

@[simp] theorem spatialInversion_twice (v : E) : spatialInversion (spatialInversion v) = v :=
  EuclideanGeometry.inversion_inversion _ one_ne_zero _

@[simp] theorem norm_spatialInversion (v : E) : ‖spatialInversion v‖ = ‖v‖⁻¹ := by
  simpa [spatialInversion] using EuclideanGeometry.dist_inversion_center (0 : E) v 1

theorem spatialInversion_ne_zero {v : E} (hv : v ≠ 0) : spatialInversion v ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_spatialInversion]
  exact inv_ne_zero (norm_ne_zero_iff.mpr hv)

theorem spatialInversion_smul {r : ℝ} (hr : 0 < r) (v : E) :
    spatialInversion (r • v) = r⁻¹ • spatialInversion v := by
  simp only [spatialInversion,EuclideanGeometry.inversion, dist_zero_right,one_div,vsub_eq_sub,
    sub_zero,vadd_eq_add,add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hr,smul_smul]
  congr 1
  field_simp

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem smoothAt_spatialInversion {v : X → E} {x : X} (hv : ContDiffAt ℝ ∞ v x) (hn : v x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ spatialInversion (v y)) x := by
  have hn' := (contDiffAt_norm ℝ hn).comp x hv
  have h := ((hn'.inv (norm_ne_zero_iff.mpr hn)).pow 2).smul hv
  simp only [spatialInversion,EuclideanGeometry.inversion,dist_zero_right,one_div,vsub_eq_sub,
    sub_zero,vadd_eq_add,add_zero]
  exact h

/-- Decode a far vertex from its displacement relative to a finite anchor. -/
def openFarChart (i a : Fin 4) (z : Total) : Total :=
  packConfiguration (parameter z) (fun k ↦ if k = i then spatialInversion (vertex z i - vertex z a) else vertex z k)

/-- Encode the far vertex as a bounded displacement from the anchor. -/
def closeFarChart (i a : Fin 4) (z : Total) : Total :=
  packConfiguration (parameter z) (fun k ↦ if k = i then vertex z a + spatialInversion (vertex z i) else vertex z k)

theorem vertex_openFar (i a k : Fin 4) (z : Total) : vertex (openFarChart i a z) k =
    if k = i then spatialInversion (vertex z i - vertex z a) else vertex z k := by
  simp [openFarChart]

theorem vertex_closeFar (i a k : Fin 4) (z : Total) : vertex (closeFarChart i a z) k =
    if k = i then vertex z a + spatialInversion (vertex z i) else vertex z k := by
  simp [closeFarChart]

@[simp] theorem parameter_openFar (i a : Fin 4) (z : Total) : parameter (openFarChart i a z) = parameter z :=
  parameter_packConfiguration _ _

@[simp] theorem parameter_closeFar (i a : Fin 4) (z : Total) : parameter (closeFarChart i a z) = parameter z :=
  parameter_packConfiguration _ _

private theorem config_ext {x y : Total} (hb : parameter x = parameter y)
    (hv : ∀ k, vertex x k = vertex y k) : x = y :=
  (packConfiguration_eta x).symm.trans ((congrArg₂ packConfiguration hb (funext hv)).trans (packConfiguration_eta y))

theorem close_openFar {i a : Fin 4} (ha : a ≠ i) (z : Total) : closeFarChart i a (openFarChart i a z) = z := by
  apply config_ext (by simp)
  intro k
  by_cases h : k = i
  · subst k
    simp [vertex_closeFar,vertex_openFar,ha]
  · simp [vertex_closeFar,vertex_openFar,h]

theorem open_closeFar {i a : Fin 4} (ha : a ≠ i) (z : Total) : openFarChart i a (closeFarChart i a z) = z := by
  apply config_ext (by simp)
  intro k
  by_cases h : k = i
  · subst k
    simp [vertex_closeFar,vertex_openFar,ha]
  · simp [vertex_closeFar,vertex_openFar,h]

theorem openFarChart_injective {i a : Fin 4} (ha : a ≠ i) : Injective (openFarChart i a) :=
  Function.LeftInverse.injective (close_openFar ha)

private theorem smoothAt_packConfiguration {a : X → Base} {y : Fin 4 → X → E} {x : X}
    (ha : ContDiffAt ℝ ∞ a x) (hy : ∀ i, ContDiffAt ℝ ∞ (y i) x) :
    ContDiffAt ℝ ∞ (fun z ↦ packConfiguration (a z) (fun i ↦ y i z)) x := by
  apply (contDiffAt_piLp 2).mpr
  intro k
  refine Fin.addCases (m := 2) (n := 16) (fun j ↦ ?_) (fun l ↦ ?_) k
  · fin_cases j
    · exact ha.fst
    · exact ha.snd
  · let ij := (finProdFinEquiv : Fin 4 × Fin 4 ≃ Fin 16).symm l
    simpa only [packConfiguration,WithLp.ofLp_toLp,Fin.addCases_right] using
      (contDiffAt_piLp 2).mp (hy ij.1) ij.2

theorem smoothAt_openFarChart (i a : Fin 4) {z : Total} (hn : vertex z i ≠ vertex z a) :
    ContDiffAt ℝ ∞ (openFarChart i a) z := by
  apply smoothAt_packConfiguration contDiff_parameter.contDiffAt
  intro k
  by_cases h : k = i
  · simpa only [ite_eq_left h] using smoothAt_spatialInversion
      ((contDiff_vertex i).contDiffAt.sub (contDiff_vertex a).contDiffAt) (sub_ne_zero.mpr hn)
  · simpa only [ite_eq_right h] using (contDiff_vertex k).contDiffAt

private theorem anchor_exists (i : Fin 4) (y : Fin 4 → E) {d : E} (hd : d ≠ 0) :
    ∃ a ≠ i, ∀ k ≠ i, y a + d ≠ y k := by
  classical
  let s := Finset.univ.erase i
  have hs : s.Nonempty := by
    by_cases hi : i = 0
    · exact ⟨1,by simp [s,hi]⟩
    · exact ⟨0,by simp [s,Ne.symm hi]⟩
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s (fun k ↦ inner ℝ (y k) d) hs
  refine ⟨a,(Finset.mem_erase.mp ha).1,?_⟩
  intro k hk he
  have hh := hmax k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
  have hinner := congrArg (fun v : E ↦ inner ℝ v d) he
  rw [inner_add_left, real_inner_self_eq_norm_sq] at hinner
  linarith [sq_pos_of_pos (norm_pos_iff.mpr hd)]

/-- When all but one vertex are bounded by R, some choice of finite anchor
puts the auxiliary configuration in the bounded region of radius R+1. -/
theorem exists_bounded_closeFar {R : ℝ} {z : Total} (hz : z ∈ configurations) (i : Fin 4)
    (hfar : 1 ≤ ‖vertex z i‖) (hnear : ∀ k ≠ i, ‖vertex z k‖ ≤ R) :
    ∃ a ≠ i, closeFarChart i a z ∈ boundedConfigurations (R+1) := by
  have hn : vertex z i ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hfar)
  obtain ⟨a,ha,hsep⟩ := anchor_exists i (vertex z) (spatialInversion_ne_zero hn)
  refine ⟨a,ha,⟨?_,?_⟩,?_⟩
  · simpa only [parameter_closeFar] using hz.1
  · intro k l he
    rw [vertex_closeFar,vertex_closeFar] at he
    by_cases hk : k = i <;> by_cases hl : l = i
    · exact hk.trans hl.symm
    · exact False.elim (hsep l hl (by simpa only [ite_eq_left hk, ite_eq_right hl] using he))
    · exact False.elim (hsep k hk (by simpa only [ite_eq_left hl, ite_eq_right hk] using he.symm))
    · exact hz.2 (by simpa only [ite_eq_right hk,ite_eq_right hl] using he)
  · intro k
    rw [vertex_closeFar]
    by_cases hk : k = i
    · simp only [ite_eq_left hk]
      exact (norm_add_le _ _).trans (add_le_add (hnear a ha) (by
        rw [norm_spatialInversion]
        exact inv_le_one_of_one_le₀ hfar))
    · simp only [ite_eq_right hk]
      linarith [hnear k hk]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
