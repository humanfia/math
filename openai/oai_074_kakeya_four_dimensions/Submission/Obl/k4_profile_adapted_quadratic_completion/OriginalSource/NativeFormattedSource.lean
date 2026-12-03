import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeFormattedPrior
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.GeometricClassFlattening
import Submission.Lib.K4ChartLifting.NormDensity

/-!
An ORIGINAL assigned event has an exact formatted raw law after affine
time/trajectory normalization. The only mass conversion is its actual clock
length q. No assigned-mass or intercept-posterior division occurs.
-/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set
open Submission.Lib.K4ChartLifting
open Submission.Obl.k4_original_observation_atlas_encoding
open Submission.Obl.k4_native_base_flattening
open Submission.Obl.k4_horizon_light_cell_mass (Raw rawChart)

noncomputable section

/-- The exact original selected law and normalized assigned-prior law differ
by the original clock length alone, including when the assignment is null. -/
theorem frame_original_incidence_law (F : Frame) (hq : 0 < F.q) (hD : IsUnit F.D.det)
    (ν : Measure Trajectory) [SFinite ν]
    {A₀ : Set Trajectory} {E : Set Incidence} (hA : MeasurableSet A₀) (hE : MeasurableSet E)
    (hsub : ∀ p ∈ E, p.1 ∈ A₀ ∧ p.2 ∈ Icc F.t₀ (F.t₀ + F.q)) :
    ENNReal.ofReal F.q •
      ((((ν.restrict A₀).map F.normTraj).prod volume).restrict (F.normEvent A₀ E)) =
        (((ν.prod volume).restrict E).map F.normInc) := by
  have hmE := F.measurableSet_normEvent hA hE
  ext S hS
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS,
    Measure.map_apply F.measurable_normInc hS, Measure.restrict_apply (F.measurable_normInc hS)]
  have hkey := Submission.Lib.K4ChartLifting.prod_lift_apply ν F.normTraj
    (ChartSystem.measurable_normTraj F) A₀ hA F.t₀ F.q hq
    (S ∩ F.normEvent A₀ E) (hS.inter hmE)
  have hset : {p : Incidence | p.1 ∈ A₀ ∧
      (F.normTraj p.1, (p.2 - F.t₀) / F.q) ∈ S ∩ F.normEvent A₀ E} =
      F.normInc ⁻¹' S ∩ E := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    rw [F.mem_iff_normEvent hq hD hsub p]
    change _ ↔ F.normInc p ∈ S ∧ p.1 ∈ A₀ ∧ F.normInc p ∈ F.normEvent A₀ E
    tauto
  rw [hset] at hkey
  exact hkey.symm

/-- The ORIGINAL native law is a formatted polynomial mixture, before all
later H selections. Both affine pullback formats and the coefficient-prior
Jacobian are supplied by the accepted normalization library. -/
theorem formatted_native_original_source
    {N : ℝ} (hN : 2 ≤ N) {Mν Dν MA DA ME DE MF : ℕ}
    (F : Frame) (hq : 0 < F.q) (hD : IsUnit F.D.det)
    (ν : Measure Trajectory) [IsFiniteMeasure ν] (hν : PriorFormat N Mν Dν ν)
    (A₀ : Set Trajectory) (E : Set Incidence) (hA₀ : MeasurableSet A₀) (hE : MeasurableSet E)
    (hAfmt : ∀ i : ℕ, Fmt (N ^ MA) DA {x : Fin 6 → ℝ | (i, x) ∈ A₀})
    (hEfmt : ∀ i : ℕ, Fmt (N ^ ME) DE
      {x : Fin 7 → ℝ | ((i, fun j : Fin 6 => x j.castSucc), x 6) ∈ E})
    (hsub : ∀ p ∈ E, p.1 ∈ A₀ ∧ p.2 ∈ Icc F.t₀ (F.t₀ + F.q))
    (hframe : F.normBound ≤ N ^ MF) (hjac : |F.normMatrix.det|⁻¹ ≤ N ^ MF) :
    let M := Mν + MA + ME + MF + 4
    let D := max (max Dν DA) (max (max DA 1) DE)
    ∃ f : Raw → ℝ,
      NativeMixtureFormat N M D f ∧ Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      Integrable f volume ∧ (∀ x, |f x| ≤ N ^ (2 * M)) ∧
      (((((ν.restrict A₀).map F.normTraj).prod volume).restrict
        (F.normEvent A₀ E)).map rawChart = volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
      ENNReal.ofReal F.q •
        ((((ν.restrict A₀).map F.normTraj).prod volume).restrict (F.normEvent A₀ E)) =
          (((ν.prod volume).restrict E).map F.normInc) := by
  dsimp only
  let M := Mν + MA + ME + MF + 4
  let D := max (max Dν DA) (max (max DA 1) DE)
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hprior : PriorFormat N M D ((ν.restrict A₀).map F.normTraj) :=
    (formatted_normalized_original_prior hN F hq.ne' hD ν hν A₀ hA₀ hAfmt hframe hjac).mono
      hN1 (by dsimp [M]; omega) (le_max_left _ _)
  have hcount : N ^ MA + 2 + N ^ ME ≤ N ^ M := by
    have ha : N ^ MA ≤ N ^ (MA + ME + 1) := pow_le_pow_right₀ hN1 (by omega)
    have he : N ^ ME ≤ N ^ (MA + ME + 1) := pow_le_pow_right₀ hN1 (by omega)
    have htwo : 2 ≤ N ^ (MA + ME + 1) := by
      exact hN.trans (by simpa using pow_le_pow_right₀ hN1 (show 1 ≤ MA + ME + 1 by omega))
    calc
      N ^ MA + 2 + N ^ ME ≤ 3 * N ^ (MA + ME + 1) := by linarith
      _ ≤ N ^ 2 * N ^ (MA + ME + 1) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = N ^ (MA + ME + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ N ^ M := pow_le_pow_right₀ hN1 (by dsimp [M]; omega)
  have hnormfmt (i : ℕ) :
      Submission.Lib.K4XInterface.gfmt 7 (N ^ M) D
        {x : Fin 7 → ℝ | ((i, fun j : Fin 6 => x j.castSucc), x 6) ∈ F.normEvent A₀ E} :=
    (F.fmt_normEvent_slice i (hAfmt i) (hEfmt i)).mono hcount (le_max_right _ _)
  have htime : F.normEvent A₀ E ⊆ univ ×ˢ Icc (0 : ℝ) 1 := fun _ hx => ⟨mem_univ _, hx.2.1⟩
  obtain ⟨f, hformat, hf, hf0, hfb, hlaw⟩ :=
    Submission.Obl.k4_horizon_light_cell_mass.exists_formatted_source N M D hN
      ((ν.restrict A₀).map F.normTraj) (F.normEvent A₀ E) hprior
      (F.measurableSet_normEvent hA₀ hE) htime hnormfmt
  exact ⟨f, hformat, hf, hf0,
    raw_density_integrable _ _ htime f hf hf0 hlaw, hfb, hlaw,
    frame_original_incidence_law F hq hD ν hA₀ hE hsub⟩

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
