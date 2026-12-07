-- Adapted from o003/x0108, 7b9af85, Submission/Obl/Disk__nontrivialFundamentalGroup/CylinderCover.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.CylinderCoordinates
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.FiniteFlux

/-!
# Finite cylinder charts in the original configuration coordinates

Positive gap charts cover configurations with distinct vertices, including
when two projected gaps have the same length. Only the three physical
parameter faces are excluded by the open coordinate boxes.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Function Filter Topology
open scoped ContDiff

noncomputable section

def openSquare : Set Base := Ioo 0 1 ×ˢ Ioo 0 1

def openCylinder : Set (Coord 19) := {x | x 0 ∈ Ioo 0 1 ∧ parameter (cylinderSpace x) ∈ openSquare ∧
  Injective (vertex (cylinderSpace x))}

theorem closed_base_of_open {q : Base} (h : q ∈ openSquare) : q ∈ square :=
  ⟨⟨h.1.1.le,h.1.2.le⟩,⟨h.2.1.le,h.2.2.le⟩⟩

theorem openBox_positive {a b : Coord 19} (ha : ∀ k, a (cylinderRatioSlots k) = 0) {x : Coord 19}
    (hx : x ∈ openBox a b) (k : Fin 3) : 0 < x (cylinderRatioSlots k) := ha k ▸ (hx _ trivial).1

theorem cylinderChart_open {t : ℝ} {π : Equiv.Perm (Fin 4)} {ρ : Equiv.Perm (Fin 3)}
    {D : ℝ} {x : Coord 19} (hx : x ∈ openBox (cylinderLower D) (cylinderUpper D)) :
    cylinderChart t π ρ x ∈ openCylinder := by
  have ht (i : Fin 19) (hi : i.val < 3) : x i ∈ Ioo 0 1 := by
    simpa only [cylinderUpper,cylinderLower,ite_eq_left hi,ite_eq_left (Or.inl hi)] using hx i trivial
  have hb : parameter (cylinderSpace x) ∈ openSquare := ⟨ht 1 (by decide),ht 2 (by decide)⟩
  have hr (l : Fin 3) : 0 < chartRatios (cylinderSpace x) l := by
    change 0 < (coordinateSector t π ρ).ratios x l
    rw [coordinateSector_ratios]
    exact openBox_positive (cylinderLower_slot D) hx l
  refine ⟨ht 0 (by decide),?_,?_⟩
  · simpa only [cylinderChart,cylinderSpace_pack,configurationChart,parameter_packConfiguration] using hb
  · simpa only [cylinderChart,cylinderSpace_pack] using
      (configurationChart_mem t π ρ (closed_base_of_open hb) hr).2

/-- Any compact bounded configuration chart fits strictly inside an enlarged
rectangular box in the free spatial coordinates. -/
theorem exists_chart_box_bound (s : ℝ × ℝ) (B : ℝ) : ∃ D > (1 : ℝ), ∀ {τ : ℝ} {z : Total},
    τ ∈ Ioo 0 1 → parameter z ∈ openSquare → z ∈ chartDomain s B →
    cylinderPack τ z ∈ openBox (cylinderLower D) (cylinderUpper D) := by
  obtain ⟨C,hC⟩ := (chartBox_isCompact s B).exists_bound_of_continuousOn (f := id) continuousOn_id
  let D := max C 1 + 1
  have hCD : C < D := by dsimp [D]; linarith [le_max_left C (1 : ℝ)]
  refine ⟨D,by dsimp [D]; linarith [le_max_right C (1 : ℝ)],?_⟩
  intro τ z hτ hb hz i _
  let x := cylinderPack τ z
  have hfront (hi : i.val < 3) : x i ∈ Ioo 0 1 := by
    have hor : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hor with rfl | rfl | rfl
    · exact hτ
    · exact hb.1
    · exact hb.2
  by_cases hi : i.val < 3
  · simpa only [cylinderLower,cylinderUpper,ite_eq_left hi,ite_eq_left (Or.inl hi)] using hfront hi
  have hnorm : |x i| < D := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show i ≠ 0 from fun e ↦ hi (by simp [e]))
    change |cylinderPack τ z j.succ| < D
    simp only [cylinderPack,Fin.cons_succ,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z j).trans_lt ((hC z hz.1).trans_lt hCD)
  have hp (hk : 7 ≤ i.val ∧ i.val < 10) : 0 < x i := by
    let l : Fin 3 := ⟨i.val-7,by omega⟩
    have he : i = cylinderRatioSlots l := Fin.ext (by change i.val = 7+(i.val-7); omega)
    rw [he]
    have hr : 0 < (coordinateSector 0 1 1).ratios x l := by
      change 0 < chartRatios (cylinderSpace (cylinderPack τ z)) l
      rw [cylinderSpace_pack]
      exact hz.2 l
    rwa [coordinateSector_ratios] at hr
  by_cases hk : 7 ≤ i.val ∧ i.val < 10
  · exact ⟨by simpa only [cylinderLower,ite_eq_left (Or.inr hk)] using hp hk,
      by simpa only [cylinderUpper,ite_eq_right hi] using (abs_lt.mp hnorm).2⟩
  · change cylinderLower D i < x i ∧ x i < cylinderUpper D i
    simpa only [cylinderLower,cylinderUpper,ite_eq_right hi,ite_eq_right (not_or.mpr ⟨hi,hk⟩)] using abs_lt.mp hnorm

/-- A finite set of smooth injective images covers the whole bounded
configuration region in the interior of the clutching cylinder. -/
theorem bounded_cylinder_cover : ∃ charts : Finset (ℝ × ℝ), ∀ B : ℝ, ∃ D : ℝ × ℝ → ℝ,
    (∀ s, 1 < D s) ∧ ∀ x ∈ openCylinder, (∀ i, ‖vertex (cylinderSpace x) i‖ ≤ B) →
    ∃ s ∈ charts, ∃ (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)),
      x ∈ cylinderChart s.1 π ρ '' openBox (cylinderLower (D s)) (cylinderUpper (D s)) := by
  obtain ⟨charts,hcover⟩ := finite_chart_image_cover
  refine ⟨charts,?_⟩
  intro B
  choose D hD hbox using fun s ↦ exists_chart_box_bound s B
  refine ⟨D,hD,?_⟩
  intro x hx hB
  have hz : cylinderSpace x ∈ boundedConfigurations B := ⟨⟨closed_base_of_open hx.2.1,hx.2.2⟩,hB⟩
  obtain ⟨s,h⟩ := mem_iUnion.mp (hcover B hz)
  obtain ⟨hs,h⟩ := mem_iUnion.mp h
  obtain ⟨π,h⟩ := mem_iUnion.mp h
  obtain ⟨ρ,z,hz,he⟩ := mem_iUnion.mp h
  have hbase := congrArg parameter he
  simp only [configurationChart,parameter_packConfiguration] at hbase
  refine ⟨s,hs,π,ρ,cylinderPack (x 0) z,hbox s hx.1 (hbase.symm ▸ hx.2.1) hz,?_⟩
  simp only [cylinderChart,cylinderPack_time,cylinderSpace_pack,he,cylinderPack_eta]

/-- The original ten global scales in time-first coordinates. -/
def cylinderScale (k : Fin 10) (x : Coord 19) : ℝ :=
  Fin.addCases (m := 6) (n := 4) (fun e ↦ ‖vertex (cylinderSpace x) (lastVertex e) -
    vertex (cylinderSpace x) (firstVertex e)‖)
    (fun i ↦ inverseVertexRadius (vertex (cylinderSpace x) i)) k

theorem cylinderScale_chart (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (k : Fin 10)
    (x : Coord 19) : cylinderScale k (cylinderChart t π ρ x) = (coordinateSector t π ρ).globalScale k x := by
  simp only [cylinderScale,cylinderChart,cylinderSpace_pack,configurationChart,vertex_packConfiguration]
  rfl

variable {p q : SmoothLoop} {u : Propagator p} {v : Propagator q} {H : SmoothFamily p q}

theorem cutoff_error_bounded_chart (w : Extension H u v) (t : ℝ) (π : Equiv.Perm (Fin 4))
    (ρ : Equiv.Perm (Fin 3)) {D : ℝ} (hD : 0 < D) (χ : ℕ → Coord 19 → ℝ)
    (hχ : ∀ m x, x ∈ openCylinder → DifferentiableAt ℝ (χ m) x)
    (hcut : ∀ m x, x ∈ openCylinder → χ m x = ∏ k, Real.smoothTransition (m + Real.log (cylinderScale k x))) :
    Tendsto (integralCutoffError (n := 18) (cylinderChart t π ρ '' openBox (cylinderLower D) (cylinderUpper D))
      (cylinderGraphForm w.form cylinderEdge) χ) atTop (𝓝 0) := by
  refine (coordinateSector t π ρ).bounded_cutoff_error w cylinderRatioSlots (coordinateSector_ratios t π ρ)
    (cylinderLower_slot D) (fun k ↦ by simpa only [cylinderUpper_slot] using hD)
    (fun _ hx ↦ coordinateSector_valid t π ρ hx) (cylinderChart t π ρ)
    (fun _ _ ↦ (smooth_cylinderChart t π ρ).contDiffAt)
    ((cylinderChart_inj t π ρ).mono (fun _ hx ↦ openBox_positive (cylinderLower_slot D) hx))
    cylinderEdge (fun e _ ↦ (smooth_cylinderEdge e).contDiffAt) (cylinderEdge_chart t π ρ)
    χ (fun m _ hx ↦ hχ m _ (cylinderChart_open hx)) ?_
  intro m x hx
  simpa only [cylinderScale_chart] using hcut m _ (cylinderChart_open (t := t) (π := π) (ρ := ρ) hx)

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
