import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualPlankFamily
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.CellCapCover
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.WholePlankFamily
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.FineCellCertificates

/-! Construct each actual class/plank family from the literal old cells and current shading. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow

open MeasureTheory Set
open Submission.Lib.K4XInterface
open Submission.Lib.K4ContinuousPlanks Submission.Lib.K4FinitePlankAtlases
open Submission.Lib.K4ChartLifting (Trajectory)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell measurable_actualBaseCell)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence originalPlankFrame)
open scoped ENNReal

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The T1 constants are chosen before every path, class and current shading.
The result is the SAME literal whole-class priorities used by the output charts. -/
theorem actual_class_plank_construction (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
    ∀ {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
      {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
      {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ},
    p.Valid 0 N L ω ν Ev B f κ₁ m s δ₀ Mp Dp σ →
    ∀ {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin W → Set Incidence},
    a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H →
    (∀ w, IsFiniteMeasure (ν w)) →
    ∀ (v : Fin a.n) (width : ℝ) (code : ℤ) (Dfine Dcoarse : ℕ), 1 ≤ Dfine → 0 < Dcoarse →
    ∀ (μ : Measure Trajectory) [IsFiniteMeasure μ] (S : Set Trajectory), MeasurableSet S →
      S ⊆ a.assigned v ∩ {l | a.interceptCode v width l = code} →
    ∀ E : Set Incidence, MeasurableSet E → E ⊆ S ×ˢ Icc (0 : ℝ) 1 →
    ∀ θ : ℝ, 0 < θ → (Dfine : ℝ) ^ (-η) ≤ θ →
      (∀ l ∈ S, ENNReal.ofReal θ ≤ Submission.Obl.k4_initial_horizon_bound.incidenceDuration E l) →
    ∀ (Good : Finset (ℕ × (Fin 2 → ℤ))) (mass φ φc : ℝ),
    let old := a.oldNativeClassLaw ν width (v,code)
    let F := originalPlankFrame p (a.original v)
    let density := oldCellDensity mass (φ / 4) (old.real univ) / (C * (Dfine : ℝ) ^ ε)
    0 < old.real univ → 0 < mass → 0 < φ → mass ≤ (μ.restrict S).real univ →
    (∀ cell ∈ Good, ENNReal.ofReal (φ / (4 * (Dfine : ℝ) ^ 3)) ≤
      old (actualBaseCell Dfine physicalStart physicalVelocity ⁻¹' {cell})) →
    (∀ z ∈ E, actualBaseCell Dfine (nativePlankStart F) (nativePlankSpeed F) z ∈ Good) →
    0 ≤ φc →
    (∀ cell, ((μ.restrict S).prod volume).real
      (E ∩ actualBaseCell Dcoarse (nativePlankStart F) (nativePlankSpeed F) ⁻¹' {cell}) ≤
        φc / (Dcoarse : ℝ) ^ 3) →
    512 * φc / θ < density →
    ∃ family : ClassPlankGeometry p a width Dfine v code,
      (family.n : ℝ) ≤ (C * (Dfine : ℝ) ^ (2 + ε) /
        oldCellDensity mass (φ / 4) (old.real univ)) * (μ.restrict S).real univ ∧
      (∀ j, |(family.matrix j).det| < 8 / (Dcoarse : ℝ)) ∧
      (∀ j, (θ * density / 4) * |(family.matrix j).det| ≤
        (μ.prod volume).real
          (E ∩ (plankClassAssignment a v width code F family.plank j ×ˢ univ))) ∧
      θ * (mass / 2) ≤ ∑ j, (μ.prod volume).real
        (E ∩ (plankClassAssignment a v width code F family.plank j ×ˢ univ)) := by
  obtain ⟨η,hη,C,hC,hcover⟩ := thin_plank_cover_of_retained_cell_caps ε hε
  refine ⟨η,hη,C,hC,?_⟩
  intro W m Mp Dp p N L κ₁ δ₀ σ ω ν Ev B f s hp a Ξ Mf Df α e H ha hν
    v width code Dfine Dcoarse hDf hDc μ _ S hS hSA E hE hunit θ hθ hlong hdur
    Good mass φ φc
  dsimp only
  intro hold hmass hφ hm hcells hvisited hφc hcap hsparse
  letI : ∀ w, IsFiniteMeasure (ν w) := hν
  let old := a.oldNativeClassLaw ν width (v,code)
  letI : IsFiniteMeasure old := OriginalSource.isFiniteMeasure_oldNativeClassLaw a ν width (v,code)
  let F := originalPlankFrame p (a.original v)
  let A := a.assigned v ∩ {l | a.interceptCode v width l = code}
  let b := nativePlankStart F
  let u := nativePlankSpeed F
  let density := oldCellDensity mass (φ / 4) (old.real univ) / (C * (Dfine : ℝ) ^ ε)
  have hA : MeasurableSet A := (ha.assigned_measurable v).inter
    ((measurableSet_singleton code).preimage (a.interceptCode_measurable v width))
  have hb : Measurable b := measurable_nativePlankStart F
  have hu : Measurable u := measurable_nativePlankSpeed F
  have hbu : ∀ l ∈ A, ‖b l‖ ≤ 1 ∧ ‖u l‖ ≤ 1 := by
    intro l hl
    have hsub := (ha.2.2.2.2.2.2.2.2.1 v).2.2.1 hl.1
    have hh := OriginalSource.originalPlankFrame_lines hp (a.original v) l hsub
    constructor
    · change ‖Submission.Lib.K4ChartLifting.planarPoint (F.normTraj l) 0‖ ≤ 1
      exact (hh.1 0 (by simp)).trans (by norm_num)
    · change ‖Submission.Lib.K4ChartLifting.velocity (F.normTraj l)‖ ≤ 1
      exact hh.2.trans (by norm_num)
  have hcellReal : ∀ cell ∈ Good, (φ / 4) / (Dfine : ℝ) ^ 3 ≤
      old.real (actualBaseCell Dfine physicalStart physicalVelocity ⁻¹' {cell}) := by
    intro cell hcell
    have hh := ENNReal.toReal_mono (measure_ne_top old _) (hcells cell hcell)
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    simpa only [Measure.real,div_div] using hh
  have hcode := measurable_actualBaseCell Dfine physicalStart physicalVelocity
    OriginalSource.measurable_physicalStart OriginalSource.measurable_physicalVelocity
  obtain ⟨n,q,hcount,hthin,hprior,htotal⟩ := hcover Dfine Dcoarse hDf hDc Trajectory μ S hS b u hb hu
    (fun l hl => hbu l (hSA hl)) E hE hunit θ hθ hlong hdur Incidence old
    (actualBaseCell Dfine physicalStart physicalVelocity) hcode Good mass (φ / 4)
    hold hmass (by positivity) hm hcellReal hvisited φc hφc hcap hsparse
  have hdensity : 0 < density := by unfold density oldCellDensity; positivity
  obtain ⟨_,_,c,w,Q,hframes,hall⟩ := whole_plank_family_with_incidence_floors μ A S hA hS hSA b u hb hu
    hbu E hE hunit hθ hdensity hdur hDf q (s₀ := 1 / (Dcoarse : ℝ)) hthin hprior htotal
  have heq (j : Fin n) : plankClassAssignment a v width code F q j =
      firstAssignment (fun j => (q j).fitSet b u) j ∩ A := by
    ext l
    simp only [plankClassAssignment,A,b,u,F,mem_inter_iff]
    tauto
  let family : ClassPlankGeometry p a width Dfine v code := {
    n := n
    plank := q
    center := c
    speed := w
    matrix := Q
    det_ne := fun j => (hframes j).1
    center_bound := fun j => (hframes j).2.1
    matrix_bound := fun j => (hframes j).2.2.1
    entries_bound := fun j => (hframes j).2.2.2.1
    fits := by
      intro j l hl
      change l ∈ plankClassAssignment a v width code F q j at hl
      rw [heq j] at hl
      exact (hframes j).2.2.2.2.2.2.1 l hl }
  refine ⟨family,hcount,?_,?_,?_⟩
  · intro j
    change |(Q j).det| < 8 / (Dcoarse : ℝ)
    simpa only [div_eq_mul_inv,one_mul] using (hframes j).2.2.2.2.2.1
  · intro j
    change (θ * density / 4) * |(Q j).det| ≤
      (μ.prod volume).real (E ∩ (plankClassAssignment a v width code F q j ×ˢ univ))
    rw [heq j]
    exact (hframes j).2.2.2.2.2.2.2
  · change θ * (mass / 2) ≤ ∑ j, (μ.prod volume).real
      (E ∩ (plankClassAssignment a v width code F q j ×ˢ univ))
    simp_rw [heq]
    exact hall

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
