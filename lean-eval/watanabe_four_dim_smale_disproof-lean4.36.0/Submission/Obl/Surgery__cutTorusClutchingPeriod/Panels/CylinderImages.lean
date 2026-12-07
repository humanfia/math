import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.EscapeBox

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CylinderImages.lean. -/

/-!
# Measurable images of the ordinary and one-point-end cylinder charts
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes Submission.Lib.GraphCutoffFlux
open CylinderSector Set Function Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

/-- The common Cartesian cutoff need only be characterized on the open
distinct-configuration region to identify its chart error integrals. -/
structure CylinderCutoffSpec (χ : ℕ → Coord 19 → ℝ) : Prop where
  differentiable : ∀ m x, x ∈ openCylinder → DifferentiableAt ℝ (χ m) x
  value : ∀ m x, x ∈ openCylinder → χ m x = ∏ j, Real.smoothTransition (m + Real.log (cylinderScale j x))

def cylinderImageEstimate (A : ThreeForm (ℝ × PolarChart)) (χ : ℕ → Coord 19 → ℝ) (S : Set (Coord 19)) : Prop :=
  MeasurableSet S ∧ S ⊆ openCylinder ∧ Tendsto (integralCutoffError (n := 18) S (cylinderGraphForm A cylinderEdge) χ) atTop (𝓝 0)

private theorem box_image_measurable {n : ℕ} {lo hi : Coord n} {Φ : Coord n → Coord n}
    (hΦ : ∀ x ∈ openBox lo hi, ContDiffAt ℝ ∞ Φ x) (hinj : InjOn Φ (openBox lo hi)) : MeasurableSet (Φ '' openBox lo hi) :=
  (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet.image_of_continuousOn_injOn
    (fun x hx ↦ (hΦ x hx).continuousAt.continuousWithinAt) hinj

abbrev CylinderLabel (T : Finset (ℝ × ℝ)) := T × Equiv.Perm (Fin 4) × Equiv.Perm (Fin 3)

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

theorem bounded_image_family_of_traces {A : ThreeForm (ℝ × PolarChart)} (hA : FiniteSectorConditions A) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) (B : ℝ) :
    ∃ T : Finset (Set (Coord 19)), (∀ S ∈ T, cylinderImageEstimate A χ S) ∧
      ∀ x ∈ openCylinder, (∀ i, ‖vertex (cylinderSpace x) i‖ ≤ B) → ∃ S ∈ T, x ∈ S := by
  classical
  obtain ⟨T,hcover⟩ := bounded_cylinder_cover
  obtain ⟨D,hD,hfolders⟩ := hcover B
  let boxes (j : CylinderLabel T) := cylinderChart j.1.val.1 j.2.1 j.2.2 ''
    openBox (cylinderLower (D j.1.val)) (cylinderUpper (D j.1.val))
  refine ⟨Finset.univ.image boxes,?_,?_⟩
  · intro S hS
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hS
    have hinc := (cylinderChart_inj j.1.val.1 j.2.1 j.2.2).mono (fun _ hx ↦ openBox_positive (b := cylinderUpper (D j.1.val)) (cylinderLower_slot (D j.1.val)) hx)
    refine ⟨box_image_measurable (fun _ _ ↦ (smooth_cylinderChart _ _ _).contDiffAt) hinc,?_,?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact cylinderChart_open hx
    · exact cutoff_error_bounded_chart_of_traces hA _ _ _ (zero_lt_one.trans (hD _)) χ hχ.differentiable hχ.value
  · intro x hx hB
    obtain ⟨s,hs,π,ρ,he⟩ := hfolders x hx hB
    let j : CylinderLabel T := (⟨s,hs⟩,π,ρ)
    exact ⟨boxes j,Finset.mem_image_of_mem boxes (Finset.mem_univ _),he⟩

theorem bounded_image_family (w : Extension H u v) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ) (B : ℝ) :
    ∃ T : Finset (Set (Coord 19)), (∀ S ∈ T, cylinderImageEstimate w.form χ S) ∧
      ∀ x ∈ openCylinder, (∀ i, ‖vertex (cylinderSpace x) i‖ ≤ B) → ∃ S ∈ T, x ∈ S :=
  bounded_image_family_of_traces (finiteSectorConditions_of_extension w) hχ B

theorem openedChart_eq_openFar (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3))
    {a f : Fin 4} (af : a ≠ f) {y : Coord 19} (hp : ∀ l, 0 < y (cylinderRatioSlots l)) :
    (coordinateSector t π ρ).openedChart af y = cylinderPack (y 0)
      (openFarChart f a (configurationChart t π ρ (cylinderSpace y))) := by
  let s := coordinateSector t π ρ
  have hr : 0 < s.scale af y := sectorScale_pos _ (fun l ↦ by
    change 0 < (coordinateSector t π ρ).ratios y l
    rw [coordinateSector_ratios]
    exact hp l) _
  change cylinderPack (y 0) (packConfiguration (s.base y) (fun i ↦ s.openedPoint af i y)) = _
  apply congrArg (cylinderPack (y 0))
  simp only [openFarChart,configurationChart,parameter_packConfiguration,vertex_packConfiguration]
  apply congrArg (packConfiguration (s.base y))
  funext i
  simp only [openedPoint,s.escapePoint_eq_inversion af hr]
  rfl

theorem openedChart_inj (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) {a f : Fin 4} (af : a ≠ f) :
    InjOn ((coordinateSector t π ρ).openedChart af) {x | ∀ l, 0 < x (cylinderRatioSlots l)} := by
  intro x hx y hy he
  rw [openedChart_eq_openFar t π ρ af hx,openedChart_eq_openFar t π ρ af hy] at he
  have ht := congrArg (fun z : Coord 19 ↦ z 0) he
  have hconfig := congrArg cylinderSpace he
  simp only [cylinderSpace_pack] at hconfig
  have hopen := openFarChart_injective af hconfig
  apply cylinderChart_inj t π ρ hx hy
  change cylinderPack (x 0) _ = cylinderPack (y 0) _
  exact congrArg₂ cylinderPack ht hopen

/-- Narrowing the radial box preserves injectivity and the three strict
parameter bounds. Its image is Borel measurable. -/
theorem narrow_image_estimate_of_extensions {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hc : PairFormClosed A) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ)
    {R : ℝ} (hext : HasEscapeExtensions H A R)
    (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) {a f : Fin 4} (af : a ≠ f)
    {D d : ℝ} (k : Fin 3) (hd : d ≤ D)
    (hgood : ∀ x ∈ Icc (cylinderLower D) (cylinderUpper D), x (cylinderRatioSlots k) ≤ d →
      (coordinateSector t π ρ).escapeGood af H R x) :
    cylinderImageEstimate A χ ((coordinateSector t π ρ).openedChart af '' openBox (cylinderLower D) (narrowUpper D k d)) := by
  let s := coordinateSector t π ρ
  obtain ⟨endForm⟩ := hext s af
  let O := openBox (cylinderLower D) (narrowUpper D k d)
  let K := Icc (cylinderLower D) (narrowUpper D k d)
  have hK (x) (hx : x ∈ K) : s.valid x ∧ s.escapeGood af H R x := by
    have hb : x ∈ Icc (cylinderLower D) (cylinderUpper D) := ⟨hx.1,hx.2.trans (narrowUpper_le k hd)⟩
    exact ⟨coordinateSector_valid t π ρ hb,hgood x hb (by simpa [narrowUpper] using hx.2 (cylinderRatioSlots k))⟩
  have hsub : O ⊆ K := fun x hx ↦ ⟨fun i ↦ (hx i trivial).1.le,fun i ↦ (hx i trivial).2.le⟩
  have hp (x) (hx : x ∈ O) (l) : 0 < s.ratios x l :=
    coordinateSector_ratios t π ρ x l ▸ openBox_positive (cylinderLower_slot D) hx l
  have hparam (x) (hx : x ∈ O) : s.time x ∈ Ioo 0 1 ∧ s.base x ∈ openSquare := by
    have ho := cylinderChart_open (t := t) (π := π) (ρ := ρ) (narrow_openBox_subset k hd hx)
    refine ⟨ho.1,?_⟩
    change parameter (cylinderSpace x) ∈ openSquare
    simpa only [cylinderChart,cylinderSpace_pack,configurationChart,parameter_packConfiguration] using ho.2.1
  have hinj : InjOn (s.openedChart af) O :=
    (openedChart_inj t π ρ af).mono (fun _ hx ↦ openBox_positive (cylinderLower_slot D) hx)
  refine ⟨box_image_measurable (fun x hx ↦ s.smoothAt_openedChart af (hK x (hsub hx)).1 (sectorScale_pos _ (hp x hx) _)) hinj,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact s.openedChart_mem af (hK x (hsub hx)).1 (hK x (hsub hx)).2 (hp x hx) (hparam x hx).1 (hparam x hx).2
  · exact s.escape_cutoff_error_of_extension af hA hc endForm cylinderRatioSlots (coordinateSector_ratios t π ρ) (cylinderLower_slot D)
      hK hparam hinj χ hχ.differentiable hχ.value

theorem narrow_image_estimate (w : Extension H u v) {χ : ℕ → Coord 19 → ℝ} (hχ : CylinderCutoffSpec χ)
    {R : ℝ} (hR : 1 < R) (hext : cylinderExterior w R)
    (t : ℝ) (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) {a f : Fin 4} (af : a ≠ f)
    {D d : ℝ} (k : Fin 3) (hd : d ≤ D)
    (hgood : ∀ x ∈ Icc (cylinderLower D) (cylinderUpper D), x (cylinderRatioSlots k) ≤ d →
      (coordinateSector t π ρ).escapeGood af H R x) :
    cylinderImageEstimate w.form χ ((coordinateSector t π ρ).openedChart af '' openBox (cylinderLower D) (narrowUpper D k d)) :=
  narrow_image_estimate_of_extensions w.smooth w.closed hχ (hasEscapeExtensions_of_extension w hR hext)
    t π ρ af k hd hgood

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
