import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedClassMeasure
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankIncidences
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.T1DensityNumerics

/-! Actual T1 families on every substantial class of one global shading. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame fineCellFlag)
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- Once the actual S2 caps and their sparse comparison hold, the same global
shading manufactures every literal class/plank family. All clocks and priors
in the incidence floors remain the original ones. -/
theorem exists_shaded_class_plank_families (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
      {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
      {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ},
    p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ →
    ∀ {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin W → Set Incidence},
    a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H →
    (∀ w, IsProbabilityMeasure (ν w)) →
    ∀ (width flat θ epsClass share β : ℝ), flat ≤ 1 → 0 < θ → 0 < share → 0 < β →
    ∀ (Dfine Dcoarse : ℕ), 1 ≤ Dfine → 0 < Dcoarse → (Dfine : ℝ) ^ (-η) ≤ θ →
    ∀ (Sl : Finset (Fin a.n × ℤ))
      (S : Set (Fin a.n × Trajectory)) (E : Set ((Fin a.n × Trajectory) × ℝ)),
    MeasurableSet S → MeasurableSet E → E ⊆ S ×ˢ Icc (0 : ℝ) 1 →
    (∀ z ∈ E, z.1.2 ∈ a.assigned z.1.1) →
    (∀ z ∈ E, (a.clockEncoding.symm z).2 ∈ a.counted z.1.1) →
    (∀ x ∈ S, ENNReal.ofReal θ ≤ Submission.Obl.k4_initial_horizon_bound.incidenceDuration E x) →
    (∀ l : Sl, 0 < (a.oldNativeClassLaw ν width l.val).real univ ∧
      0 < (shadedClassNativeMass a ν flat width E l.val).toReal ∧
      epsClass * (a.oldNativeClassLaw ν width l.val).real univ ≤
        (shadedClassNativeMass a ν flat width E l.val).toReal) →
    ∀ Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ)),
    E ⊆ a.clockEncoding.symm ⁻¹' fineCellFlag a width Dfine Good →
    (∀ l : Sl, ∀ cell ∈ Good l.val,
      ENNReal.ofReal (share * β * |(originalPlankFrame p (a.original l.val.1)).D.det| /
          (4 * (Dfine : ℝ) ^ 3)) ≤
        a.oldNativeClassLaw ν width l.val
          (actualBaseCell Dfine physicalStart physicalVelocity ⁻¹' {cell})) →
    ∀ φc : Sl → ℝ, (∀ l, 0 ≤ φc l) →
    (∀ l : Sl, ∀ cell,
      (((shadedClassPrior a ν flat l.val).restrict (shadedClassLines a width S l.val)).prod volume).real
        (shadedClassSection a width E l.val ∩
          actualBaseCell Dcoarse
            (nativePlankStart (originalPlankFrame p (a.original l.val.1)))
            (nativePlankSpeed (originalPlankFrame p (a.original l.val.1))) ⁻¹' {cell}) ≤
        φc l / (Dcoarse : ℝ) ^ 3) →
    (∀ l : Sl, 512 * φc l / θ <
      oldCellDensity (shadedClassNativeMass a ν flat width E l.val).toReal
        (share * β * |(originalPlankFrame p (a.original l.val.1)).D.det| / 4)
        ((a.oldNativeClassLaw ν width l.val).real univ) / (C * (Dfine : ℝ) ^ ε)) →
    ∃ family : (l : Sl) → ClassPlankGeometry p a width Dfine l.val.1 l.val.2,
      (∀ l, ((family l).n : ℝ) ≤
        (C * (Dfine : ℝ) ^ (2 + ε) /
          oldCellDensity (shadedClassNativeMass a ν flat width E l.val).toReal
            (share * β * |(originalPlankFrame p (a.original l.val.1)).D.det| / 4)
            ((a.oldNativeClassLaw ν width l.val).real univ)) *
          ((shadedClassPrior a ν flat l.val).restrict (shadedClassLines a width S l.val)).real univ) ∧
      (∀ l j, |((family l).matrix j).det| < 8 / (Dcoarse : ℝ)) ∧
      (∀ l j, ENNReal.ofReal
          ((θ * epsClass * share * β / (1936 * C * (Dfine : ℝ) ^ ε)) *
            |((originalPlankFrame p (a.original l.val.1)).D * (family l).matrix j).det| * a.clockLength) ≤
        ((ν (p.world (a.original l.val.1))).prod volume)
          (classPlankOriginalEvent (family l) (shadedClassSection a width E l.val) j)) ∧
      (∀ l, ENNReal.ofReal
          (a.clockLength * (θ * ((shadedClassNativeMass a ν flat width E l.val).toReal / 2))) ≤
        ∑ j, ((ν (p.world (a.original l.val.1))).prod volume)
          (classPlankOriginalEvent (family l) (shadedClassSection a width E l.val) j)) := by
  obtain ⟨η,hη,C,hC,hcover⟩ := actual_class_plank_construction ε hε
  refine ⟨η,hη,C,hC,?_⟩
  intro W m Mp Dp p N L κ₁ δ₀ σ ω ν Ev B f s hp a Ξ Mf Df α e H ha hν
    width flat θ epsClass share β hflat hθ hshare hβ Dfine Dcoarse hDf hDc hlong
    Sl S E hS hE hunit hassigned hcounted hdur hkeep Good hflag hcells φc hφc hcap hsparse
  classical
  letI : ∀ w, IsProbabilityMeasure (ν w) := hν
  have hνfin : ∀ w, IsFiniteMeasure (ν w) := fun _ => inferInstance
  let μ := fun l : Sl => shadedClassPrior a ν flat l.val
  have hμfin (l : Sl) : IsFiniteMeasure (μ l) := by
    dsimp only [μ,shadedClassPrior]
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hfam (l : Sl) := by
    letI := hμfin l
    exact hcover hp ha hνfin l.val.1 width l.val.2 Dfine Dcoarse hDf hDc (μ l)
      (shadedClassLines a width S l.val) (measurableSet_shadedClassLines a width hS l.val)
      (shadedClassLines_eligible a width hθ hdur hassigned l.val)
      (shadedClassSection a width E l.val) (measurableSet_shadedClassSection a width hE l.val)
      (shadedClassSection_unit a width hunit l.val) θ hθ hlong
      (shadedClassSection_duration a width E hdur l.val)
      (Good l.val) (shadedClassNativeMass a ν flat width E l.val).toReal
      (share * β * |(originalPlankFrame p (a.original l.val.1)).D.det|) (φc l)
      (hkeep l).1 (hkeep l).2.1 (by
        have hd := abs_pos.mpr (originalPlankFrame_det_ne_zero hp (a.original l.val.1))
        positivity)
      (shadedClassNativeMass_real_le_lines a ν flat width hunit l.val)
      (hcells l) (shadedClassSection_visits_old_cells ha hflag l.val) (hφc l) (hcap l) (hsparse l)
  choose family hn hthin hmass htotal using hfam
  refine ⟨family,hn,hthin,?_,?_⟩
  · intro l j
    apply classPlankOriginalEvent_mass_floor hp ha (family l)
      (measurableSet_shadedClassSection a width hE l.val) (μ l)
      (shadedClassPrior_le a ν hflat l.val) (hmass l) ?_ j
    exact physical_plank_density_lower (hkeep l).1
      (abs_pos.mpr (originalPlankFrame_det_ne_zero hp (a.original l.val.1))) hC
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < Dfine by omega)) ε)
      hθ.le hshare.le hβ.le (hkeep l).2.2
  · intro l
    exact classPlankOriginalEvent_total_floor ha (family l)
      (measurableSet_shadedClassSection a width hE l.val) (μ l)
      (shadedClassPrior_le a ν hflat l.val) (htotal l)

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
