/- Adapted from this LOT tree, o289, branch x1048, commit d19f4f04.
Source: Submission/Obl/k4_profile_adapted_potential_completion/Quadratic/NativeLongRows.lean.
Concrete original-law construction; earlier same-tree provenance retained below. -/
/- Adapted from this LOT tree, o283, branch x1015, commit 2dc55c9aa24de2b53dd248fb781998584b975e84.
   Source: Submission/Obl/k4_quadratic_original_reference_completion/NativeLongRows.lean.
   Concrete original-law construction; no completion end theorem is used. -/
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeClock
import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.NativeSheetSignal

/-! Native long-row sources as submeasures of the exact original source. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set MvPolynomial
open scoped ENNReal

noncomputable section

/-- A restriction with genuine long native-clock witnesses. Its reference
is still the original full assignment and all original caps descend. -/
structure NativeLongRowSource {W : ℕ} (p : OriginalPath W)
    (ω : Fin W → ℝ) (ν : Fin W → Measure Trajectory) (b : Fin p.C)
    (ρ : Measure Incidence) (K : Set Incidence) (θ : ENNReal) where
  law : Measure Incidence
  dominated : law ≤ ρ
  loss : ρ univ ≤ law univ + θ * originalReference p ω ν b
  times : Trajectory → Set ℝ
  times_measurable : ∀ l, MeasurableSet (times l)
  times_unit : ∀ l, times l ⊆ Icc (0 : ℝ) 1
  rows : ∀ l, ∀ t ∈ times l, (nativeClockEncoding p b).symm (l,t) ∈ K
  supported : ∀ᵐ z ∂law,
    (nativeClockEncoding p b z).2 ∈ times z.1 ∧ θ ≤ volume (times z.1)

section Actual

variable {W m Mp Dp : ℕ} {p : OriginalPath W} {Nk L κ₁ δ₀ σp : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 Nk L ω ν E B f κ₁ m s δ₀ Mp Dp σp)

include hp in
/-- The clocked density pruning produces a literal original submeasure,
so later base and angular caps are inherited without a normalization. -/
theorem exists_native_long_row_source (b : Fin p.C)
    (hν : IsProbabilityMeasure (ν (p.world b))) (ρ : Measure Incidence)
    (hρ : ρ ≤ ENNReal.ofReal (ω (p.world b)) • (ν (p.world b)).prod volume)
    (K : Set Incidence) (hK : MeasurableSet K) (hKb : K ⊆ p.counted b)
    (hsupp : ∀ᵐ z ∂ρ,z ∈ K) (θ : ENNReal) :
    Nonempty (NativeLongRowSource p ω ν b ρ K θ) := by
  obtain ⟨h,hh,hbound,hrep,G,hG,hGK,hloss,htime⟩ :=
    exists_native_clock_time_floors hp b hν ρ hρ K hK hKb hsupp θ
  let e := nativeClockEncoding p b
  let μ := ((nativeTrajectoryReference p ω ν b).prod volume).withDensity h
  change μ = ρ.map e at hrep
  let retained := (μ.restrict G).map e.symm
  have hretained : retained ≤ ρ := by
    calc
      _ ≤ μ.map e.symm := Measure.map_mono Measure.restrict_le_self e.symm.measurable
      _ = ρ := by rw [hrep,MeasurableEquiv.map_symm_map]
  have hmass : retained univ = μ G := by
    rw [Measure.map_apply e.symm.measurable MeasurableSet.univ,preimage_univ,
      Measure.restrict_apply_univ]
  have hs : ∀ᵐ z ∂retained,
      (e z).2 ∈ (Prod.mk z.1 ⁻¹' G) ∧ θ ≤ volume (Prod.mk z.1 ⁻¹' G) := by
    apply (ae_map_iff e.symm.measurable.aemeasurable ?_).mpr
    filter_upwards [ae_restrict_mem hG] with z hz
    have ht := (htime z hz).2
    rw [MeasurableEquiv.apply_symm_apply]
    change z.2 ∈ Prod.mk z.1 ⁻¹' G ∧ θ ≤ volume (Prod.mk z.1 ⁻¹' G)
    exact ⟨hz,ht⟩
    · dsimp only [Set.ofPred_and]
      apply MeasurableSet.inter
      · exact hG.preimage e.measurable
      · have hsection := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) hG
        exact measurableSet_le measurable_const (hsection.comp measurable_fst)
  refine ⟨⟨retained,hretained,?_,fun l => Prod.mk l ⁻¹' G,
    fun l => hG.preimage measurable_prodMk_left,?_,?_,hs⟩⟩
  · rw [hmass]
    exact hloss
  · intro l t ht
    exact (hGK ht).2.2
  · intro l t ht
    exact (hGK ht).1

end Actual

end

end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
