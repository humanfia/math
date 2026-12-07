import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CylinderImages

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, EscapeCover.lean. -/

/-!
# A finite family of escaping-vertex images

The choice of exterior widths is made for all projections, orders, gap
ranks, escaping vertices and finite anchors. A single bound works for
all of these finitely many labels.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Function Filter Topology
open scoped ContDiff

noncomputable section

abbrev EscapeLabel (T : Finset (ℝ × ℝ)) := CylinderLabel T × {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}

namespace EscapeLabel

variable {T : Finset (ℝ × ℝ)} (j : EscapeLabel T)

abbrev sector : CylinderSector (Coord 19) := coordinateSector j.1.1.val.1 j.1.2.1 j.1.2.2
abbrev anchor : Fin 4 := j.2.val.1
abbrev far : Fin 4 := j.2.val.2
theorem distinct : j.anchor ≠ j.far := j.2.prop

end EscapeLabel

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

/-- The measurable narrow charts cover every sufficiently far configuration
with its other three vertices bounded by the exterior cutoff radius. -/
theorem escape_image_family_of_extensions {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hc : PairFormClosed A) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ)
    {R : ℝ} (hext : HasEscapeExtensions H A R) :
    ∃ (M : ℝ) (T : Finset (Set (Coord 19))), 1 ≤ M ∧ (∀ S ∈ T, cylinderImageEstimate A χ S) ∧
      ∀ x ∈ openCylinder, ∀ f : Fin 4, M < ‖vertex (cylinderSpace x) f‖ → (∀ i ≠ f, ‖vertex (cylinderSpace x) i‖ ≤ R) →
      ∃ S ∈ T, x ∈ S := by
  classical
  obtain ⟨charts,hcover⟩ := bounded_cylinder_cover
  obtain ⟨D,hD,hfolders⟩ := hcover (R+1)
  let d (j : EscapeLabel charts) := D j.1.1.val
  have hwidth (j : EscapeLabel charts) := j.sector.escape_widths j.distinct H R
    (lo := cylinderLower (d j)) (hi := cylinderUpper (d j)) cylinderRatioSlots (coordinateSector_ratios _ _ _)
    (fun x hx ↦ coordinateSector_valid _ _ _ hx) (fun k ↦ by simpa only [cylinderUpper_slot] using zero_lt_one.trans (hD j.1.1.val))
  choose ε m hε hgood hbound using hwidth
  let M := 1 + ∑ j : EscapeLabel charts, |m j|
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ ↦ abs_nonneg (m j)))
  have hM' (j : EscapeLabel charts) : m j ≤ M := by
    have he := Finset.single_le_sum (s := Finset.univ) (f := fun l ↦ |m l|) (fun l _ ↦ abs_nonneg _) (Finset.mem_univ j)
    dsimp only [M]
    linarith [le_abs_self (m j)]
  let labels := Finset.univ.filter (fun z : EscapeLabel charts × Fin 3 ↦ z.2 ∈ z.1.sector.radialIndices z.1.distinct)
  let sets (z : EscapeLabel charts × Fin 3) := z.1.sector.openedChart z.1.distinct ''
    openBox (cylinderLower (d z.1)) (narrowUpper (d z.1) z.2 (ε z.1 z.2))
  refine ⟨M,labels.image sets,hM,?_,?_⟩
  · intro S hS
    obtain ⟨⟨j,k⟩,hjk,rfl⟩ := Finset.mem_image.mp hS
    have hk : k ∈ j.sector.radialIndices j.distinct := (Finset.mem_filter.mp hjk).2
    apply narrow_image_estimate_of_extensions hA hc hχ hext _ _ _ j.distinct k
    · simpa only [cylinderUpper_slot] using (hε j k).2
    · exact hgood j k hk
  · intro x hx f hfar hnear
    let z := cylinderSpace x
    have hz : z ∈ configurations := ⟨closed_base_of_open hx.2.1,hx.2.2⟩
    obtain ⟨a,af,henc⟩ := exists_bounded_closeFar hz f (hM.trans hfar.le) hnear
    let y := cylinderPack (x 0) (closeFarChart f a z)
    have hopen : y ∈ openCylinder := by
      refine ⟨hx.1,?_,?_⟩
      · simpa only [y,cylinderSpace_pack,parameter_closeFar] using hx.2.1
      · simpa only [y,cylinderSpace_pack] using henc.1.2
    have hB (i) : ‖vertex (cylinderSpace y) i‖ ≤ R+1 := by simpa only [y,cylinderSpace_pack] using henc.2 i
    obtain ⟨c,hc,π,ρ,ξ,hξ,he⟩ := hfolders y hopen hB
    let j : EscapeLabel charts := ((⟨c,hc⟩,π,ρ),⟨(a,f),af⟩)
    have hp := openBox_positive (cylinderLower_slot (D c)) hξ
    have htime := congrArg (fun v : Coord 19 ↦ v 0) he
    have hspace := congrArg cylinderSpace he
    simp only [y,cylinderChart,cylinderPack_time] at htime
    simp only [y,cylinderChart,cylinderSpace_pack] at hspace
    have horig : j.sector.openedChart j.distinct ξ = x := by
      change (coordinateSector c.1 π ρ).openedChart af ξ = x
      rw [openedChart_eq_openFar _ _ _ af hp,hspace,open_closeFar af,htime]
      exact cylinderPack_eta x
    have hY : j.sector.escapePoint j.distinct ξ = vertex z f := by
      have he' := congrArg (fun X ↦ vertex (cylinderSpace X) f) horig
      simpa only [openedChart,cylinderSpace_pack,vertex_packConfiguration,openedPoint,j,EscapeLabel.far,ite_true,eq_self] using he'
    have hK : ξ ∈ Icc (cylinderLower (d j)) (cylinderUpper (d j)) :=
      ⟨fun l ↦ (hξ l trivial).1.le,fun l ↦ (hξ l trivial).2.le⟩
    obtain ⟨k,hk,hsmall⟩ := hbound j ξ hK (hY ▸ (hM' j).trans_lt hfar)
    exact ⟨sets (j,k),Finset.mem_image_of_mem sets (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩),
      ξ,narrow_openBox hξ hsmall,horig⟩

theorem escape_image_family (w : Extension H u v) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ)
    {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R) :
    ∃ (M : ℝ) (T : Finset (Set (Coord 19))), 1 ≤ M ∧ (∀ S ∈ T, cylinderImageEstimate w.form χ S) ∧
      ∀ x ∈ openCylinder, ∀ f : Fin 4, M < ‖vertex (cylinderSpace x) f‖ → (∀ i ≠ f, ‖vertex (cylinderSpace x) i‖ ≤ R) →
      ∃ S ∈ T, x ∈ S :=
  escape_image_family_of_extensions w.smooth w.closed hχ (hasEscapeExtensions_of_extension w hR hext)

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
