import Submission.Geometry
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Lattice fundamental-domain averaging

This file isolates the measure-theoretic unfolding used in the geometric
amplifier.  A periodized indicator counts the translates of a measurable set
which contain a sample point.  Integrating that count over one fundamental
domain recovers the measure of the original set.
-/

open scoped ENNReal Pointwise

namespace Submission.Averaging

open MeasureTheory

section


variable {G E : Type*} [AddGroup G] [AddAction G E] [Countable G]
  [MeasurableSpace E]

/-- The `ENNReal`-valued lattice count obtained by periodizing the indicator
of `S`. -/
noncomputable def periodizedIndicator (G : Type*) [AddGroup G]
    [AddAction G E] (S : Set E) (a : E) : ENNReal :=
  ∑' g : G, S.indicator (fun _ => (1 : ENNReal)) (g +ᵥ a)

/-- Unfold a periodized indicator over one additive fundamental domain. -/
theorem lintegral_periodizedIndicator
    (μ : Measure E) [MeasurableConstVAdd G E]
    [VAddInvariantMeasure G E μ] (F S : Set E)
    (hF : IsAddFundamentalDomain G F μ) (hS : MeasurableSet S) :
    ∫⁻ a in F, periodizedIndicator G S a ∂μ = μ S := by
  let g : E → ENNReal := S.indicator fun _ => 1
  have hg : Measurable g := Measurable.indicator measurable_const hS
  have htranslate (l : G) :
      AEMeasurable (fun a : E => g (l +ᵥ a)) (μ.restrict F) :=
    (hg.comp (measurable_const_vadd l)).aemeasurable
  change ∫⁻ a in F, ∑' l : G, g (l +ᵥ a) ∂μ = μ S
  calc
    ∫⁻ a in F, ∑' l : G, g (l +ᵥ a) ∂μ =
        ∑' l : G, ∫⁻ a in F, g (l +ᵥ a) ∂μ := by
          simpa using
            (lintegral_tsum (μ := μ.restrict F)
              (f := fun l : G => fun a : E => g (l +ᵥ a)) htranslate)
    _ = ∫⁻ a, g a ∂μ := (hF.lintegral_eq_tsum'' g).symm
    _ = μ S := by simp [g, hS]

/-- Measurability of the periodized count on a fundamental domain. -/
theorem aemeasurable_periodizedIndicator
    (μ : Measure E) [MeasurableConstVAdd G E]
    (F S : Set E) (hS : MeasurableSet S) :
    AEMeasurable (periodizedIndicator G S) (μ.restrict F) := by
  apply AEMeasurable.tsum
  intro g
  exact ((Measurable.indicator measurable_const hS).comp
    (measurable_const_vadd g)).aemeasurable

/-- If `S` has finite measure, the real-valued periodized count is
integrable on a fundamental domain. -/
theorem integrable_periodizedIndicator_toReal
    (μ : Measure E) [MeasurableConstVAdd G E]
    [VAddInvariantMeasure G E μ] (F S : Set E)
    (hF : IsAddFundamentalDomain G F μ) (hS : MeasurableSet S)
    (hμS : μ S ≠ ∞) :
    Integrable (fun a => (periodizedIndicator G S a).toReal)
      (μ.restrict F) := by
  apply integrable_toReal_of_lintegral_ne_top
    (aemeasurable_periodizedIndicator μ F S hS)
  simpa [lintegral_periodizedIndicator μ F S hF hS] using hμS

/-- Real-valued form of fundamental-domain unfolding. -/
theorem integral_periodizedIndicator_toReal
    (μ : Measure E) [MeasurableConstVAdd G E]
    [VAddInvariantMeasure G E μ] (F S : Set E)
    (hF : IsAddFundamentalDomain G F μ) (hS : MeasurableSet S)
    (hμS : μ S ≠ ∞) :
    ∫ a in F, (periodizedIndicator G S a).toReal ∂μ = μ.real S := by
  have hmeas := aemeasurable_periodizedIndicator (G := G) μ F S hS
  have hlin : ∫⁻ a in F, periodizedIndicator G S a ∂μ ≠ ∞ := by
    rw [lintegral_periodizedIndicator μ F S hF hS]
    exact hμS
  rw [integral_toReal hmeas (ae_lt_top' hmeas hlin)]
  rw [lintegral_periodizedIndicator μ F S hF hS]
  rfl

/-- Fundamental-domain unfolding commutes with a finite sum of periodized
counts.  This is the abstract directed-edge averaging identity. -/
theorem integral_finset_periodizedIndicator_toReal
    {ι : Type*} (μ : Measure E) [MeasurableConstVAdd G E]
    [VAddInvariantMeasure G E μ] (F : Set E) (U : Finset ι)
    (S : ι → Set E) (hF : IsAddFundamentalDomain G F μ)
    (hS : ∀ u ∈ U, MeasurableSet (S u))
    (hμS : ∀ u ∈ U, μ (S u) ≠ ∞) :
    ∫ a in F, ∑ u ∈ U, (periodizedIndicator G (S u) a).toReal ∂μ =
      ∑ u ∈ U, μ.real (S u) := by
  rw [integral_finsetSum U]
  · apply Finset.sum_congr rfl
    intro u hu
    exact integral_periodizedIndicator_toReal μ F (S u) hF
      (hS u hu) (hμS u hu)
  · intro u hu
    exact integrable_periodizedIndicator_toReal μ F (S u) hF
      (hS u hu) (hμS u hu)

end

section

variable {G E : Type*} [AddGroup G] [AddAction G E]

/-- When the relevant translate set is finite, the periodized indicator is
its ordinary finite cardinality. -/
theorem periodizedIndicator_eq_ncard
    (S : Set E) (a : E) (hfinite : {g : G | g +ᵥ a ∈ S}.Finite) :
    periodizedIndicator G S a =
      ({g : G | g +ᵥ a ∈ S}.ncard : ENNReal) := by
  let T : Set G := {g : G | g +ᵥ a ∈ S}
  have hsum : periodizedIndicator G S a = ∑' g : T, (1 : ENNReal) := by
    rw [periodizedIndicator]
    calc
      (∑' g : G, S.indicator (fun _ => (1 : ENNReal)) (g +ᵥ a)) =
          ∑' g : G, T.indicator (fun _ => (1 : ENNReal)) g := by
            apply tsum_congr
            intro g
            by_cases hg : g ∈ T
            · have : g +ᵥ a ∈ S := hg
              simp [hg, this]
            · have : g +ᵥ a ∉ S := hg
              simp [hg, this]
      _ = ∑' g : T, (1 : ENNReal) :=
        (tsum_subtype T fun _ => (1 : ENNReal)).symm
  rw [hsum, ENNReal.tsum_set_one]
  have hT : T.Finite := hfinite
  exact_mod_cast hT.cast_ncard_eq.symm

end

section ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]

/-- The canonical half-open fundamental parallelepiped of a full
`ℤ`-lattice. -/
noncomputable def zLatticeFundamentalDomain (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] : Set E :=
  ZSpan.fundamentalDomain
    ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)

theorem zLattice_isAddFundamentalDomain (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsAddFundamentalDomain L (zLatticeFundamentalDomain L) volume := by
  simpa [zLatticeFundamentalDomain] using
    (ZLattice.isAddFundamentalDomain (L := L)
      (b := Module.Free.chooseBasis ℤ L) volume)

end ZLattice

private noncomputable instance measurableConstVAdd_submodule
    {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
    (L : Submodule ℤ E) :
    MeasurableConstVAdd L E := by
  refine ⟨?_⟩
  intro l
  change Measurable ((l : E) + · : E → E)
  simpa [vadd_eq_add] using (measurable_const_add (c := (l : E)))

private noncomputable instance vaddInvariantVolume_submodule
    {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] (L : Submodule ℤ E) :
    VAddInvariantMeasure L E volume := by
  refine ⟨?_⟩
  intro l s hs
  change volume (((fun x : E => (l : E) + x) ⁻¹' s)) = volume s
  exact VAddInvariantMeasure.measure_preimage_vadd
    (μ := volume) (c := (l : E)) (s := s) hs

section ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- The canonical lattice specialization of
`lintegral_periodizedIndicator`. -/
theorem zLattice_lintegral_periodizedIndicator
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (S : Set E) (hS : MeasurableSet S) :
    ∫⁻ a in zLatticeFundamentalDomain L,
        periodizedIndicator L S a ∂volume = volume S := by
  exact lintegral_periodizedIndicator volume
    (zLatticeFundamentalDomain L) S
    (zLattice_isAddFundamentalDomain L) hS

end ZLattice

end Submission.Averaging
