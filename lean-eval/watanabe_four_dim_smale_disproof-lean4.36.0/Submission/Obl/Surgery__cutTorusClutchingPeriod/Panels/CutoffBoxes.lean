import Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels.CutoffLimit

/- Adapted from this LOT tree, o003, x0008 at d9c9e16, CutoffBoxes.lean. -/

/-!
# The cutoff estimate on variable Cartesian boxes

The three parameter boundary pairs and the pair diagonals have measure zero.
Consequently every sequence of measurable or nonmeasurable subsets of the
closed parameter slab satisfies the same absolute error estimate.
-/

namespace Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels

open Submission.Lib.TetrahedronIntegral Submission.Lib.ClutchingCylinder
open Submission.Lib.CubicalGraphStokes
open CylinderSector Set Function Filter Topology MeasureTheory

noncomputable section

private theorem ae_coordinate_ne {i j : Fin 19} (h : i ≠ j) :
    ∀ᵐ x : Coord 19 ∂volume, x i ≠ x j := by
  let L : Coord 19 →ₗ[ℝ] ℝ := (LinearMap.proj i : Coord 19 →ₗ[ℝ] ℝ) - (LinearMap.proj j : Coord 19 →ₗ[ℝ] ℝ)
  have hker : LinearMap.ker L ≠ ⊤ := by
    intro he
    have hm : Pi.single i (1 : ℝ) ∈ LinearMap.ker L := he ▸ Submodule.mem_top
    have hz := LinearMap.mem_ker.mp hm
    simp [L,Pi.single_eq_of_ne h.symm] at hz
  apply ae_iff.mpr
  apply measure_mono_null _ (Measure.addHaar_submodule volume _ hker)
  intro x hx
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (not_not.mp hx))

theorem ae_distinct_cylinderVertices : ∀ᵐ x : Coord 19 ∂volume, Injective (vertex (cylinderSpace x)) := by
  let slot (i : Fin 4) : Fin 19 := (⟨2 + 4 * i.val + (0 : Fin 4).val, by omega⟩ : Fin 18).succ
  have hs : Injective slot := by
    intro i j h
    exact Fin.ext (by have := congrArg Fin.val h; dsimp [slot] at this; omega)
  have hall : ∀ᵐ x : Coord 19 ∂volume, ∀ (i j : Fin 4), i ≠ j → x (slot i) ≠ x (slot j) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall (fun _ hn ↦ (hn h).elim)
    · exact (ae_coordinate_ne (hs.ne h)).mono (fun _ hx _ ↦ hx)
  filter_upwards [hall] with x hx
  intro i j he
  by_contra h
  exact hx i j h (congrArg (fun v : E ↦ v (0 : Fin 4)) he)

/-- The raw parameter slab allows collisions and includes all parameter faces. -/
def cylinderSlab : Set (Coord 19) := {x | x 0 ∈ Icc 0 1 ∧ parameter (cylinderSpace x) ∈ square}

theorem cylinderSlab_ae_openCylinder : cylinderSlab =ᵐ[volume] openCylinder := by
  have he (i : Fin 19) (a : ℝ) : ∀ᵐ x : Coord 19 ∂volume, x i ≠ a :=
    Measure.ae_eval_ne (fun _ : Fin 19 ↦ (volume : Measure ℝ)) i a
  filter_upwards [ae_distinct_cylinderVertices,he 0 0,he 0 1,he 1 0,he 1 1,he 2 0,he 2 1] with x hsep h₀ h₁ h₂ h₃ h₄ h₅
  constructor
  · rintro ⟨ha,hb,hc⟩
    exact ⟨⟨ha.1.lt_of_ne h₀.symm,ha.2.lt_of_ne h₁⟩,
      ⟨⟨hb.1.lt_of_ne h₂.symm,hb.2.lt_of_ne h₃⟩,⟨hc.1.lt_of_ne h₄.symm,hc.2.lt_of_ne h₅⟩⟩,hsep⟩
  · exact fun h ↦ ⟨(openCylinder_subset h).1,(openCylinder_subset h).2.1⟩

theorem closedCylinder_ae_openCylinder : closedCylinder =ᵐ[volume] openCylinder := by
  filter_upwards [cylinderSlab_ae_openCylinder] with x hx
  exact ⟨fun h ↦ hx.mp ⟨h.1,h.2.1⟩,fun h ↦ openCylinder_subset h⟩

variable {p q : SmoothLoop} {H : SmoothFamily p q} {u : Propagator p} {v : Propagator q}

private theorem cutoff_limit_on_subsets {n : ℕ}
    (G : Coord (n+1) → Coord (n+1) [⋀^Fin n]→L[ℝ] ℝ) (χ : ℕ → Coord (n+1) → ℝ)
    {S : Set (Coord (n+1))} (hI : ∀ m, IntegrableOn (fun x ↦ |cutoffErrorDensity G χ m x|) S)
    (hlim : Tendsto (integralCutoffError S G χ) atTop (𝓝 0))
    (D : ℕ → Set (Coord (n+1))) (hD : ∀ m, D m ≤ᵐ[volume] S) :
    Tendsto (fun m ↦ integralCutoffError (D m) G χ m) atTop (𝓝 0) := by
  apply squeeze_zero _ _ hlim
  · intro m
    rw [integralCutoffError_eq]
    exact integral_nonneg (fun _ ↦ abs_nonneg _)
  · intro m
    rw [integralCutoffError_eq, integralCutoffError_eq]
    exact setIntegral_mono_set (hI m) (Eventually.of_forall fun _ ↦ abs_nonneg _) (hD m)

/-- Absolute error convergence on arbitrary moving subsets of the physical
slab. In particular, the cutoff and the spatial truncation may vary together. -/
theorem cutoff_error_on_subsets_of_limit {A : ThreeForm (ℝ × PolarChart)} (hA : PolarFormSmooth A)
    (hc : PairFormClosed A) {χ : ℕ → Coord 19 → ℝ}
    (hχ : CylinderCutoffSpec χ)
    (hlim : Tendsto (integralCutoffError (n := 18) openCylinder (cylinderGraphForm A cylinderEdge) χ) atTop (𝓝 0))
    (D : ℕ → Set (Coord 19)) (hD : ∀ m, D m ≤ᵐ[volume] cylinderSlab) :
    Tendsto (fun m ↦ integralCutoffError (n := 18) (D m) (cylinderGraphForm A cylinderEdge) χ m)
      atTop (𝓝 0) :=
  cutoff_limit_on_subsets (cylinderGraphForm A cylinderEdge) χ
    (integrableOn_cutoffErrorDensity_of_regular hA hc hχ) hlim D
    (fun m ↦ (hD m).trans cylinderSlab_ae_openCylinder.subset)

theorem cylinder_cutoff_error_on_subsets (w : Extension H u v) {χ : ℕ → Coord 19 → ℝ}
    (hχ : CylinderCutoffSpec χ) (D : ℕ → Set (Coord 19)) (hD : ∀ m, D m ≤ᵐ[volume] cylinderSlab) :
    Tendsto (fun m ↦ integralCutoffError (n := 18) (D m) (cylinderGraphForm w.form cylinderEdge) χ m)
      atTop (𝓝 0) :=
  cutoff_error_on_subsets_of_limit w.smooth w.closed hχ (cylinder_cutoff_error_tendsto_zero w hχ) D hD

end

end Submission.Obl.Surgery__cutTorusClutchingPeriod.Panels
