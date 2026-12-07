/-
Adapted from: here:o139
Variable candidate alphabets on one finite probability law.
Own proofs from session x0595, commit 1b059864, file
Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SigmaMixture.lean.
The finite entropy identities import the accepted probability libraries.
-/

import Submission.Lib.BR3ApertureCoherence.FiniteConditioning
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Lib.BR3SigmaCandidates

open MeasureTheory
open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

/-- Default measurable sigma spaces over finite discrete fibers are discrete. -/
scoped instance sigmaFiniteMeasurableSingleton {J : Type*} {K : J → Type*}
    [∀ j, Fintype (K j)] [∀ j, MeasurableSpace (K j)]
    [∀ j, MeasurableSingletonClass (K j)] : MeasurableSingletonClass (Σ j, K j) where
  measurableSet_singleton x := by
    change MeasurableSet[⨅ j, (inferInstance : MeasurableSpace (K j)).map (Sigma.mk j)] {x}
    rw [MeasurableSpace.measurableSet_iInf]
    intro j
    change MeasurableSet ((Sigma.mk j) ⁻¹' {x})
    exact (Set.toFinite _).measurableSet

/-- A finite mixture retains its actual component label. -/
def sigmaMixture {J : Type*} {K : J → Type*}
    (π : J → ℝ) (q : ∀ j, K j → ℝ) (z : Σ j, K j) : ℝ := π z.1 * q z.1 z.2

/-- A dependent local observable with the component label retained. -/
def sigmaObservable {J : Type*} {K X : J → Type*}
    (x : ∀ j, K j → X j) (z : Σ j, K j) : Σ j, X j := ⟨z.1, x z.1 z.2⟩

theorem sigmaMixture_nonneg {J : Type*} {K : J → Type*}
    {π : J → ℝ} {q : ∀ j, K j → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (hq : ∀ j z, 0 ≤ q j z) :
    ∀ z, 0 ≤ sigmaMixture π q z := fun z => mul_nonneg (hπ z.1) (hq z.1 z.2)

theorem sigmaMixture_total {J : Type*} [Fintype J] {K : J → Type*}
    [∀ j, Fintype (K j)] (π : J → ℝ) (q : ∀ j, K j → ℝ)
    (hπ : ∑ j, π j = 1) (hq : ∀ j, ∑ z, q j z = 1) :
    ∑ z, sigmaMixture π q z = 1 := by
  simp only [sigmaMixture, Fintype.sum_sigma, ← Finset.mul_sum, hq, mul_one, hπ]

/-- The marginal of the dependent observation is the corresponding
mixture of its actual local marginals, exactly. -/
theorem sigmaMixture_fiberMass {J : Type*} [Fintype J] {K X : J → Type*}
    [∀ j, Fintype (K j)] (π : J → ℝ) (q : ∀ j, K j → ℝ)
    (x : ∀ j, K j → X j) (j : J) (a : X j) :
    fiberMass (sigmaMixture π q) (sigmaObservable x) ⟨j, a⟩ =
      π j * fiberMass (q j) (x j) a := by
  classical
  unfold fiberMass
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hi : (⟨j, x j z⟩ : Σ j, X j) = ⟨j, a⟩ ↔ x j z = a :=
      (Function.Embedding.sigmaMk (β := X) j).injective.eq_iff
    simp only [sigmaObservable, sigmaMixture, hi, mul_ite, mul_zero]
  · intro j' _ hj
    have hnot (z : K j') : (⟨j', x j' z⟩ : Σ j, X j) ≠ ⟨j, a⟩ := by
      intro hh
      exact hj (congrArg Sigma.fst hh)
    simp only [sigmaObservable, hnot, ite_false, Finset.sum_const_zero]
  · simp

/-- The component tag has the prescribed marginal. -/
theorem sigmaMixture_tag_fiber {J : Type*} [Fintype J] {K : J → Type*}
    [∀ j, Fintype (K j)] (π : J → ℝ) (q : ∀ j, K j → ℝ)
    (hq : ∀ j, ∑ z, q j z = 1) (j : J) :
    fiberMass (sigmaMixture π q) Sigma.fst j = π j := by
  unfold fiberMass
  rw [Fintype.sum_sigma]
  change (∑ j', ∑ z : K j', if j' = j then π j' * q j' z else 0) = π j
  rw [Finset.sum_eq_single j]
  · simp only [ite_true, ← Finset.mul_sum, hq, mul_one]
  · intro j' _ hj
    simp only [ite_eq_right hj, Finset.sum_const_zero]
  · simp

/-- Joint componentwise recoding is injective even when both alphabets
vary with the component. -/
private theorem sigma_pair_injective {J : Type*} {X Y : J → Type*} : Function.Injective
    (fun z : Σ j, X j × Y j =>
      ((⟨z.1, z.2.1⟩ : Σ j, X j), (⟨z.1, z.2.2⟩ : Σ j, Y j))) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : i = j := congrArg (fun z : (Σ j, X j) × (Σ j, Y j) => z.1.1) h
  subst j
  have hx : a.1 = b.1 := (Function.Embedding.sigmaMk (β := X) i).injective
    (congrArg (fun z : (Σ j, X j) × (Σ j, Y j) => z.1) h)
  have hy : a.2 = b.2 := (Function.Embedding.sigmaMk (β := Y) i).injective
    (congrArg (fun z : (Σ j, X j) × (Σ j, Y j) => z.2) h)
  exact congrArg (Sigma.mk i) (Prod.ext hx hy)

section Entropy

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  {K X Y : J → Type*} [∀ j, Fintype (K j)] [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)]
  [∀ j, MeasurableSpace (K j)] [∀ j, MeasurableSingletonClass (K j)]
  [∀ j, MeasurableSpace (X j)] [∀ j, MeasurableSingletonClass (X j)]
  [∀ j, MeasurableSpace (Y j)] [∀ j, MeasurableSingletonClass (Y j)]
  (π : J → ℝ) (q : ∀ j, K j → ℝ)
  (hπ : ∀ j, 0 ≤ π j) (hπsum : ∑ j, π j = 1)
  (hq : ∀ j z, 0 ≤ q j z) (hqsum : ∀ j, ∑ z, q j z = 1)

include hπ hπsum hq hqsum

/-- Entropy of the actual mixture tag. -/
theorem entropy_sigmaMixture_tag :
    entropy (tableMeasure (sigmaMixture π q)) Sigma.fst =
      Submission.Lib.BR3Transport.massEntropy π := by
  rw [Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy
    _ (sigmaMixture_nonneg hπ hq) (sigmaMixture_total π q hπsum hqsum)]
  congr 1
  funext j
  exact sigmaMixture_tag_fiber π q hqsum j

/-- The exact entropy chain rule for varying finite alphabets. The
accepted mass-entropy sigma identity is applied to the literal marginal. -/
theorem entropy_sigmaMixture (x : ∀ j, K j → X j) :
    entropy (tableMeasure (sigmaMixture π q)) (sigmaObservable x) =
      entropy (tableMeasure (sigmaMixture π q)) Sigma.fst +
        ∑ j, π j * entropy (tableMeasure (q j)) (x j) := by
  rw [entropy_sigmaMixture_tag π q hπ hπsum hq hqsum,
    Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy
      _ (sigmaMixture_nonneg hπ hq) (sigmaMixture_total π q hπsum hqsum)]
  have hmarg : fiberMass (sigmaMixture π q) (sigmaObservable x) =
      fun z : Σ j, X j => π z.1 * fiberMass (q z.1) (x z.1) z.2 := by
    funext z
    exact sigmaMixture_fiberMass π q x z.1 z.2
  rw [hmarg, Submission.Lib.BR3RootSupremum.massEntropy_sigma π
    (fun j => fiberMass (q j) (x j)) (fun j => by
      have hh := fiber_sum_mul (q j) (x j) (fun _ => (1 : ℝ))
      simpa only [mul_one, hqsum] using hh)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Submission.Lib.BR3ApertureCoherence.entropy_table_eq_massEntropy
    _ (hq j) (hqsum j)]

/-- Conditional entropy on the one sigma law is the weighted local
conditional entropy. No supplied entropy inequality is used. -/
theorem conditional_sigmaMixture (x : ∀ j, K j → X j) (y : ∀ j, K j → Y j) :
    conditional (tableMeasure (sigmaMixture π q)) (sigmaObservable x) (sigmaObservable y) =
      ∑ j, π j * conditional (tableMeasure (q j)) (x j) (y j) := by
  have he := entropy_comp_injective (tableMeasure (sigmaMixture π q))
    (Measurable.of_discrete : Measurable (sigmaObservable (fun j z => (x j z, y j z))))
    (fun z : Σ j, X j × Y j =>
      ((⟨z.1, z.2.1⟩ : Σ j, X j), (⟨z.1, z.2.2⟩ : Σ j, Y j)))
    (sigma_pair_injective (X := X) (Y := Y))
  have he' : entropy (tableMeasure (sigmaMixture π q))
      (fun z => (sigmaObservable x z, sigmaObservable y z)) =
        entropy (tableMeasure (sigmaMixture π q))
          (sigmaObservable (fun j z => (x j z, y j z))) := he
  unfold conditional
  rw [he', entropy_sigmaMixture π q hπ hπsum hq hqsum,
    entropy_sigmaMixture π q hπ hπsum hq hqsum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- A common clock alphabet needs no redundant copy of the component
label on its left: that label is already known from the source. -/
theorem conditional_sigmaMixture_common_left
    {C : Type*} [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    (x : ∀ j, K j → C) (y : ∀ j, K j → Y j) :
    conditional (tableMeasure (sigmaMixture π q)) (fun z => x z.1 z.2) (sigmaObservable y) =
      ∑ j, π j * conditional (tableMeasure (q j)) (x j) (y j) := by
  let f : C × (Σ j, Y j) → (Σ _ : J, C) × (Σ j, Y j) :=
    fun z => (⟨z.2.1, z.1⟩, z.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (congrArg (fun z : (Σ _ : J, C) × (Σ j, Y j) => z.1.2) h)
      (congrArg (fun z : (Σ _ : J, C) × (Σ j, Y j) => z.2) h)
  have he := entropy_comp_injective (tableMeasure (sigmaMixture π q))
    (Measurable.of_discrete : Measurable (fun z => (x z.1 z.2, sigmaObservable y z))) f hf
  have he' : entropy (tableMeasure (sigmaMixture π q))
      (fun z => (sigmaObservable x z, sigmaObservable y z)) =
      entropy (tableMeasure (sigmaMixture π q))
        (fun z => (x z.1 z.2, sigmaObservable y z)) := he
  have hh := conditional_sigmaMixture π q hπ hπsum hq hqsum x y
  unfold conditional at hh ⊢
  rw [he'] at hh
  exact hh

/-- Common aperture labels may be written as `(J,D)` in the usual
product alphabet, preserving the exact weighted conditional entropy. -/
theorem conditional_sigmaMixture_common_right
    {D : Type*} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    (x : ∀ j, K j → X j) (y : ∀ j, K j → D) :
    conditional (tableMeasure (sigmaMixture π q)) (sigmaObservable x)
      (fun z => (z.1, y z.1 z.2)) =
        ∑ j, π j * conditional (tableMeasure (q j)) (x j) (y j) := by
  let f : (Σ _ : J, D) → J × D := fun z => (z.1, z.2)
  have hf : Function.Injective f := by
    intro a b h
    exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
  have he := conditional_comp_injective (tableMeasure (sigmaMixture π q))
    (Measurable.of_discrete : Measurable (sigmaObservable x))
    (Measurable.of_discrete : Measurable (sigmaObservable y)) f hf
  have he' : conditional (tableMeasure (sigmaMixture π q)) (sigmaObservable x)
      (fun z => (z.1, y z.1 z.2)) =
      conditional (tableMeasure (sigmaMixture π q)) (sigmaObservable x) (sigmaObservable y) := he
  rw [he']
  exact conditional_sigmaMixture π q hπ hπsum hq hqsum x y

end Entropy

end Submission.Lib.BR3SigmaCandidates
