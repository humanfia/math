/-
Adapted from: here:o033

Finite packet helper proofs developed by session x0111.
-/

import Mathlib
import LeanPool.ZhangYeungInequality.PFR.ForMathlib.Entropy.Kernel.MutualInfo

/-!
Finite information inequalities for the incoming packet credit in Section 11.
The kernel entropy module of `LeanPool.ZhangYeungInequality` imports cleanly
next to Mathlib; its random-variable `Entropy.Basic` module has a name clash.
We therefore express the needed random-variable quantities locally in terms
of the imported measure entropy and prove the comparisons through kernels.
-/

open MeasureTheory ProbabilityTheory

namespace Submission.Lib.BR3PacketFinite.Information

variable {Ω S T U V : Type*} [MeasurableSpace Ω]
  [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace V]

/-- Entropy of a finite-valued random variable. -/
noncomputable def entropy (μ : Measure Ω) (X : Ω → S) : ℝ :=
  ProbabilityTheory.measureEntropy (μ.map X)

/-- Conditional entropy, in its chain-rule form. -/
noncomputable def conditional (μ : Measure Ω) (X : Ω → S) (Y : Ω → T) : ℝ :=
  entropy μ (fun ω => (X ω, Y ω)) - entropy μ Y

/-- Mutual information in its three-entropy form. -/
noncomputable def mutualInformation (μ : Measure Ω) (X : Ω → S) (Y : Ω → T) : ℝ :=
  entropy μ X + entropy μ Y - entropy μ (fun ω => (X ω, Y ω))

/-- Conditional mutual information, in its four-entropy form. -/
noncomputable def information (μ : Measure Ω) (X : Ω → S) (Y : Ω → T)
    (Z : Ω → U) : ℝ :=
  entropy μ (fun ω => (X ω, Z ω)) + entropy μ (fun ω => (Y ω, Z ω)) -
    entropy μ Z - entropy μ (fun ω => (X ω, Y ω, Z ω))

variable [Fintype S] [Fintype T] [Fintype U] [Fintype V]
  [MeasurableSingletonClass S] [MeasurableSingletonClass T]
  [MeasurableSingletonClass U] [MeasurableSingletonClass V]

omit [Fintype T] in
/-- Entropy is unchanged by an injective relabeling. -/
theorem entropy_comp_injective (μ : Measure Ω) {X : Ω → S} (hX : Measurable X)
    (f : S → T) (hf : Function.Injective f) :
    entropy μ (f ∘ X) = entropy μ X := by
  unfold entropy
  rw [← Measure.map_map (Measurable.of_discrete : Measurable f) hX]
  exact ProbabilityTheory.measureEntropy_map_of_injective _ f Measurable.of_discrete hf

/-- Data processing for a finite-valued random variable. -/
theorem entropy_comp_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} (hX : Measurable X) (f : S → T) :
    entropy μ (f ∘ X) ≤ entropy μ X := by
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have h := ProbabilityTheory.Kernel.entropy_map_le f
    (μ := Measure.dirac ())
    ((ProbabilityTheory.Kernel.finiteKernelSupport_of_const (T := Unit) (μ.map X)).aefiniteKernelSupport _)
  simpa [entropy, ProbabilityTheory.Kernel.map_const, Measure.map_map,
    Measurable.of_discrete, hX] using h

/-- Two finite labels which determine one another on the actual law have equal
entropy; the reconstruction functions need not be globally injective. -/
theorem entropy_eq_of_maps (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y)
    (f : S → T) (g : T → S)
    (hf : ∀ ω, f (X ω) = Y ω) (hg : ∀ ω, g (Y ω) = X ω) :
    entropy μ X = entropy μ Y := by
  have h₁ := entropy_comp_le μ hX f
  have h₂ := entropy_comp_le μ hY g
  have hfx : f ∘ X = Y := funext hf
  have hgy : g ∘ Y = X := funext hg
  rw [hfx] at h₁
  rw [hgy] at h₂
  exact le_antisymm h₂ h₁

/-- The conditional entropy is nonnegative, including when a label type is empty. -/
theorem conditional_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y) :
    0 ≤ conditional μ X Y := by
  have h := entropy_comp_le μ (hX.prodMk hY) Prod.snd
  exact sub_nonneg.mpr h

/-- Submodularity of finite random-variable entropy. -/
theorem entropy_submodular (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    entropy μ (fun ω => (X ω, Y ω, Z ω)) + entropy μ Z ≤
      entropy μ (fun ω => (X ω, Z ω)) + entropy μ (fun ω => (Y ω, Z ω)) := by
  have hXYZ := hX.prodMk (hY.prodMk hZ)
  let ν := μ.map (fun ω => (X ω, Y ω, Z ω))
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hXYZ.aemeasurable).mpr inferInstance
  let κ := ProbabilityTheory.Kernel.const Unit ν
  have hsnd : κ.snd = ProbabilityTheory.Kernel.const Unit (μ.map (fun ω => (Y ω, Z ω))) := by
    dsimp only [κ, ν]
    rw [ProbabilityTheory.Kernel.snd_eq, ProbabilityTheory.Kernel.map_const _ measurable_snd]
    rw [Measure.map_map measurable_snd hXYZ]
    rfl
  have hz : κ.snd.snd = ProbabilityTheory.Kernel.const Unit (μ.map Z) := by
    rw [hsnd, ProbabilityTheory.Kernel.snd_eq,
      ProbabilityTheory.Kernel.map_const _ measurable_snd,
      Measure.map_map measurable_snd (hY.prodMk hZ)]
    rfl
  have hxz : κ.deleteMiddle =
      ProbabilityTheory.Kernel.const Unit (μ.map (fun ω => (X ω, Z ω))) := by
    dsimp only [κ, ν]
    rw [ProbabilityTheory.Kernel.deleteMiddle_eq,
      ProbabilityTheory.Kernel.map_const _ (by fun_prop),
      Measure.map_map (by fun_prop) hXYZ]
    rfl
  have h := ProbabilityTheory.Kernel.entropy_triple_add_entropy_le κ (Measure.dirac ())
    ((ProbabilityTheory.Kernel.finiteKernelSupport_of_const ν).aefiniteKernelSupport _)
  rw [hz, hxz, hsnd] at h
  simpa [entropy, κ, ν] using h

/-- Conditional mutual information is nonnegative. -/
theorem information_nonneg (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    0 ≤ information μ X Y Z := by
  have h := entropy_submodular μ hX hY hZ
  unfold information
  linarith

/-- Interchanging the first two coordinates of a triple does not change entropy. -/
theorem entropy_swap_front (μ : Measure Ω)
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    entropy μ (fun ω => (X ω, Y ω, Z ω)) =
      entropy μ (fun ω => (Y ω, X ω, Z ω)) := by
  symm
  apply entropy_comp_injective μ (hX.prodMk (hY.prodMk hZ))
    (fun p : S × T × U => (p.2.1, p.1, p.2.2))
  intro a b h
  simp only [Prod.mk.injEq] at h
  apply Prod.ext h.2.1
  exact Prod.ext h.1 h.2.2

/-- Reassociating a triple does not change entropy. -/
theorem entropy_assoc (μ : Measure Ω)
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    entropy μ (fun ω => ((X ω, Y ω), Z ω)) =
      entropy μ (fun ω => (X ω, Y ω, Z ω)) := by
  symm
  exact entropy_comp_injective μ ((hX.prodMk hY).prodMk hZ)
    (Equiv.prodAssoc S T U) (Equiv.prodAssoc S T U).injective

/-- Entropy is symmetric in a pair of labels. -/
theorem entropy_swap (μ : Measure Ω) {X : Ω → S} {Y : Ω → T}
    (hX : Measurable X) (hY : Measurable Y) :
    entropy μ (fun ω => (X ω, Y ω)) = entropy μ (fun ω => (Y ω, X ω)) := by
  symm
  exact entropy_comp_injective μ (hX.prodMk hY) Prod.swap Prod.swap_injective

/-- Passing from one coarse label to another costs at most the entropy needed
to specify the new label from the old one. All quantities use the same law. -/
theorem conditional_comparison (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {P : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hP : Measurable P) (hZ : Measurable Z) :
    conditional μ X P - conditional μ Z P ≤ conditional μ X Z := by
  have hs := entropy_submodular μ hX hP hZ
  have hd := entropy_comp_le μ (hX.prodMk (hP.prodMk hZ))
    (fun p : S × T × U => (p.1, p.2.1))
  rw [entropy_swap μ hP hZ] at hs
  unfold conditional
  change entropy μ (fun ω => (X ω, P ω)) ≤
    entropy μ (fun ω => (X ω, P ω, Z ω)) at hd
  linarith

/-- The conditional chain rule in finite entropy units. -/
theorem conditional_chain (μ : Measure Ω)
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    conditional μ (fun ω => (X ω, Y ω)) Z =
      conditional μ Y Z + conditional μ X (fun ω => (Y ω, Z ω)) := by
  unfold conditional
  rw [entropy_assoc μ hX hY hZ]
  ring

omit [Fintype S] [Fintype T] [Fintype U] [MeasurableSingletonClass S]
  [MeasurableSingletonClass T] [MeasurableSingletonClass U] in
theorem information_eq_conditional (μ : Measure Ω)
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U} :
    information μ X Y Z = conditional μ X Z - conditional μ X (fun ω => (Y ω, Z ω)) := by
  unfold information conditional
  ring

/-- Adding a conditioning label cannot increase conditional entropy. -/
theorem conditional_monotone (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    conditional μ X (fun ω => (Y ω, Z ω)) ≤ conditional μ X Z := by
  have h := information_nonneg μ hX hY hZ
  rw [information_eq_conditional] at h
  exact sub_nonneg.mp h

omit [Fintype U] in
/-- Injective changes of the conditioning label preserve conditional entropy. -/
theorem conditional_comp_injective (μ : Measure Ω)
    {X : Ω → S} {Y : Ω → T} (hX : Measurable X) (hY : Measurable Y)
    (f : T → U) (hf : Function.Injective f) :
    conditional μ X (f ∘ Y) = conditional μ X Y := by
  have hpair := entropy_comp_injective μ (hX.prodMk hY)
    (fun p : S × T => (p.1, f p.2)) (by
      intro a b h
      have hh := Prod.mk.inj h
      exact Prod.ext hh.1 (hf hh.2))
  unfold conditional
  rw [entropy_comp_injective μ hY f hf]
  exact congrArg (fun x => x - entropy μ Y) hpair

/-- Chain rule for the information revealed by two labels. -/
theorem information_chain (μ : Measure Ω)
    {X : Ω → S} {Y : Ω → T} {W : Ω → V} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z) :
    information μ X (fun ω => (Y ω, W ω)) Z =
      information μ X Y Z + information μ X W (fun ω => (Y ω, Z ω)) := by
  have hc := conditional_comp_injective μ hX ((hY.prodMk hW).prodMk hZ)
    (fun p : (T × V) × U => (p.1.2, p.1.1, p.2)) (by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext h.2.1 h.1) h.2.2)
  simp only [information_eq_conditional]
  change conditional μ X (fun ω => (W ω, Y ω, Z ω)) =
    conditional μ X (fun ω => ((Y ω, W ω), Z ω)) at hc
  rw [hc]
  ring

/-- The fine statistic shared approximately by a particle and an aperture
supplies conditional mutual information. The two prediction errors remain
explicit, so the statement is stable under subsequent conditioning. -/
theorem incoming_credit_information (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Ω → S} {Y : Ω → T} {W : Ω → V} {Z : Ω → U}
    (hX : Measurable X) (hY : Measurable Y) (hW : Measurable W) (hZ : Measurable Z) :
    conditional μ W Z - conditional μ W (fun ω => (Y ω, Z ω)) -
        conditional μ W (fun ω => (X ω, Z ω)) ≤ information μ X Y Z := by
  have hs := entropy_submodular μ hX hY (hW.prodMk hZ)
  have hd := entropy_comp_le μ (hX.prodMk (hY.prodMk (hW.prodMk hZ)))
    (fun p : S × T × V × U => (p.1, p.2.1, p.2.2.2))
  rw [entropy_swap_front μ hX hW hZ, entropy_swap_front μ hY hW hZ] at hs
  unfold conditional information
  change entropy μ (fun ω => (X ω, Y ω, Z ω)) ≤
    entropy μ (fun ω => (X ω, Y ω, W ω, Z ω)) at hd
  linarith

section TimeCorrection

variable {W Z : Type*} [MeasurableSpace W] [MeasurableSpace Z]
  [Fintype W] [Fintype Z] [MeasurableSingletonClass W] [MeasurableSingletonClass Z]

/-- The exact time-correct splitting used in Section 11. The coarse particle
label may depend on time and the localizer, rather than on the particle alone. -/
theorem time_correct_information_splitting (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → S) (D : Ω → T) (G : Ω → U) (C : Ω → V) (F : Ω → W) (J : Ω → Z)
    (hX : Measurable X) (hD : Measurable D) (hG : Measurable G) (hJ : Measurable J)
    (cD : T → V) (cG : U → V) (f : S × V × Z → W)
    (hCD : ∀ ω, C ω = cD (D ω)) (hCG : ∀ ω, C ω = cG (G ω))
    (hF : ∀ ω, F ω = f (X ω, C ω, J ω)) :
    information μ X D J - information μ X G J =
      information μ F D (fun ω => (C ω, J ω)) -
        information μ F G (fun ω => (C ω, J ω)) +
      information μ X D (fun ω => (F ω, J ω)) -
        information μ X G (fun ω => (F ω, J ω)) := by
  have hCm : Measurable C := by
    have heq : C = cD ∘ D := funext hCD
    rw [heq]
    exact Measurable.of_discrete.comp hD
  have hFm : Measurable F := by
    have heq : F = f ∘ (fun ω => (X ω, C ω, J ω)) := funext hF
    rw [heq]
    exact Measurable.of_discrete.comp (hX.prodMk (hCm.prodMk hJ))
  have hDC : entropy μ (fun ω => (D ω, C ω, J ω)) =
      entropy μ (fun ω => (D ω, J ω)) :=
    entropy_eq_of_maps μ (hD.prodMk (hCm.prodMk hJ)) (hD.prodMk hJ)
      (fun p : T × V × Z => (p.1, p.2.2))
      (fun p : T × Z => (p.1, cD p.1, p.2))
      (fun _ => rfl) (by intro ω; simp [hCD])
  have hGC : entropy μ (fun ω => (G ω, C ω, J ω)) =
      entropy μ (fun ω => (G ω, J ω)) :=
    entropy_eq_of_maps μ (hG.prodMk (hCm.prodMk hJ)) (hG.prodMk hJ)
      (fun p : U × V × Z => (p.1, p.2.2))
      (fun p : U × Z => (p.1, cG p.1, p.2))
      (fun _ => rfl) (by intro ω; simp [hCG])
  have hFDC : entropy μ (fun ω => (F ω, D ω, C ω, J ω)) =
      entropy μ (fun ω => (D ω, F ω, J ω)) :=
    entropy_eq_of_maps μ (hFm.prodMk (hD.prodMk (hCm.prodMk hJ)))
      (hD.prodMk (hFm.prodMk hJ))
      (fun p : W × T × V × Z => (p.2.1, p.1, p.2.2.2))
      (fun p : T × W × Z => (p.2.1, p.1, cD p.1, p.2.2))
      (fun _ => rfl) (by intro ω; simp [hCD])
  have hFGC : entropy μ (fun ω => (F ω, G ω, C ω, J ω)) =
      entropy μ (fun ω => (G ω, F ω, J ω)) :=
    entropy_eq_of_maps μ (hFm.prodMk (hG.prodMk (hCm.prodMk hJ)))
      (hG.prodMk (hFm.prodMk hJ))
      (fun p : W × U × V × Z => (p.2.1, p.1, p.2.2.2))
      (fun p : U × W × Z => (p.2.1, p.1, cG p.1, p.2.2))
      (fun _ => rfl) (by intro ω; simp [hCG])
  have hXDF : entropy μ (fun ω => (X ω, D ω, F ω, J ω)) =
      entropy μ (fun ω => (X ω, D ω, J ω)) :=
    entropy_eq_of_maps μ (hX.prodMk (hD.prodMk (hFm.prodMk hJ)))
      (hX.prodMk (hD.prodMk hJ))
      (fun p : S × T × W × Z => (p.1, p.2.1, p.2.2.2))
      (fun p : S × T × Z => (p.1, p.2.1, f (p.1, cD p.2.1, p.2.2), p.2.2))
      (fun _ => rfl) (by intro ω; simp [hF, hCD])
  have hXGF : entropy μ (fun ω => (X ω, G ω, F ω, J ω)) =
      entropy μ (fun ω => (X ω, G ω, J ω)) :=
    entropy_eq_of_maps μ (hX.prodMk (hG.prodMk (hFm.prodMk hJ)))
      (hX.prodMk (hG.prodMk hJ))
      (fun p : S × U × W × Z => (p.1, p.2.1, p.2.2.2))
      (fun p : S × U × Z => (p.1, p.2.1, f (p.1, cG p.2.1, p.2.2), p.2.2))
      (fun _ => rfl) (by intro ω; simp [hF, hCG])
  unfold information
  rw [hDC, hGC, hFDC, hFGC, hXDF, hXGF]
  ring

end TimeCorrection

section FiniteTable

variable [Fintype Ω] [MeasurableSingletonClass Ω]

open scoped Classical

/-- A nonnegative real probability table viewed as a measure on its finite alphabet. -/
noncomputable def tableMeasure (p : Ω → ℝ) : Measure Ω :=
  ∑ ω, ENNReal.ofReal (p ω) • Measure.dirac ω

omit [MeasurableSingletonClass Ω] in
theorem tableMeasure_probability (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) : IsProbabilityMeasure (tableMeasure p) := by
  constructor
  simp only [tableMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => hp ω), hsum]
  simp

theorem tableMeasure_apply (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (s : Set Ω) :
    tableMeasure p s = ENNReal.ofReal (∑ ω, if ω ∈ s then p ω else 0) := by
  simp only [tableMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rw [ENNReal.ofReal_sum_of_nonneg (fun ω _ => by
    split_ifs
    · exact hp ω
    · exact le_rfl)]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hω : ω ∈ s <;> simp [hω]

theorem tableMeasure_real (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (s : Set Ω) :
    (tableMeasure p).real s = ∑ ω, if ω ∈ s then p ω else 0 := by
  change (tableMeasure p s).toReal = _
  rw [tableMeasure_apply p hp, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun ω _ => by
    split_ifs
    · exact hp ω
    · exact le_rfl

omit [Fintype S] in
/-- The imported entropy API uses precisely the finite marginals in the frozen
positive-transport statement, including the zero-mass convention. -/
theorem tableMeasure_map_real (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (X : Ω → S) (s : S) :
    ((tableMeasure p).map X).real {s} = ∑ ω, if X ω = s then p ω else 0 := by
  rw [map_measureReal_apply Measurable.of_discrete (.singleton _), tableMeasure_real p hp]
  rfl

theorem entropy_table (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (X : Ω → S) :
    entropy (tableMeasure p) X =
      ∑ s, -((∑ ω, if X ω = s then p ω else 0) *
        Real.log (∑ ω, if X ω = s then p ω else 0)) := by
  have := tableMeasure_probability p hp hsum
  unfold entropy
  rw [ProbabilityTheory.measureEntropy_of_isProbabilityMeasure, tsum_fintype]
  simp_rw [tableMeasure_map_real p hp, Real.negMulLog_eq_neg]

/-- A marginal of a real finite table. -/
noncomputable def fiberMass (p : Ω → ℝ) (X : Ω → S) (s : S) : ℝ :=
  ∑ ω, if X ω = s then p ω else 0

omit [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSingletonClass Ω] in
/-- Finite pushforward and expectation agree, with no normalization needed. -/
theorem fiber_sum_mul (p : Ω → ℝ) (X : Ω → S) (f : S → ℝ) :
    (∑ s, fiberMass p X s * f s) = ∑ ω, p ω * f (X ω) := by
  unfold fiberMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  simp [ite_mul, eq_comm]

omit [MeasurableSpace Ω] [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
  [MeasurableSingletonClass Ω] in
/-- Every marginal at a positive-probability sample has positive mass. -/
theorem fiber_mass_pos (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (X : Ω → S)
    (ω : Ω) (hω : 0 < p ω) : 0 < fiberMass p X (X ω) := by
  have hle : p ω ≤ fiberMass p X (X ω) := by
    simpa [fiberMass] using
      (Finset.single_le_sum (s := Finset.univ)
        (f := fun ω' => if X ω' = X ω then p ω' else 0)
        (fun ω' _ => by split_ifs; exact hp ω'; exact le_rfl) (Finset.mem_univ ω))
  exact hω.trans_le hle

/-- Entropy can be averaged on the original sample space. -/
theorem entropy_table_expectation (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) :
    entropy (tableMeasure p) X = -∑ ω, p ω * Real.log (fiberMass p X (X ω)) := by
  rw [entropy_table p hp hsum]
  change (∑ s, -(fiberMass p X s * Real.log (fiberMass p X s))) = _
  rw [Finset.sum_neg_distrib, fiber_sum_mul]

/-- Conditional entropy is the expectation of the logarithmic conditional mass. -/
theorem conditional_table_eq_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) :
    conditional (tableMeasure p) X Y =
      ∑ ω, p ω * (Real.log (fiberMass p Y (Y ω)) -
        Real.log (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω))) := by
  unfold conditional
  rw [entropy_table_expectation p hp hsum, entropy_table_expectation p hp hsum]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Mutual information is exactly the finite logarithmic ratio appearing in
the positive-transport hypothesis. Zero-probability samples contribute zero. -/
theorem mutual_table_eq_sum (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) :
    mutualInformation (tableMeasure p) X Y =
      ∑ ω, p ω * Real.log (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω) /
        (fiberMass p X (X ω) * fiberMass p Y (Y ω))) := by
  have hpoint (ω : Ω) :
      p ω * Real.log (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω) /
        (fiberMass p X (X ω) * fiberMass p Y (Y ω))) =
      p ω * (Real.log (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω)) -
        Real.log (fiberMass p X (X ω)) - Real.log (fiberMass p Y (Y ω))) := by
    rcases (hp ω).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hxy := fiber_mass_pos p hp (fun v => (X v, Y v)) ω hpos
      have hx := fiber_mass_pos p hp X ω hpos
      have hy := fiber_mass_pos p hp Y ω hpos
      rw [Real.log_div hxy.ne' (mul_pos hx hy).ne', Real.log_mul hx.ne' hy.ne']
      ring
  unfold mutualInformation
  rw [entropy_table_expectation p hp hsum, entropy_table_expectation p hp hsum,
    entropy_table_expectation p hp hsum]
  simp_rw [hpoint, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The real-table entropy API recovers the particle/aperture mutual-information
sum in the frozen positive-transport input verbatim. -/
theorem mutual_product_table_eq (p : S → T → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hsum : ∑ i, ∑ j, p i j = 1) :
    mutualInformation (tableMeasure (fun q : S × T => p q.1 q.2)) Prod.fst Prod.snd =
      ∑ i, ∑ j, p i j * Real.log (p i j / ((∑ k, p i k) * ∑ l, p l j)) := by
  let P : S × T → ℝ := fun q => p q.1 q.2
  have hP : ∀ q, 0 ≤ P q := fun q => hp q.1 q.2
  have hPsum : ∑ q, P q = 1 := by simpa [P, Fintype.sum_prod_type] using hsum
  have hfst (i : S) : fiberMass P Prod.fst i = ∑ j, p i j := by
    simp [fiberMass, P, Fintype.sum_prod_type, Finset.sum_ite_irrel, eq_comm]
  have hsnd (j : T) : fiberMass P Prod.snd j = ∑ i, p i j := by
    simp [fiberMass, P, Fintype.sum_prod_type, eq_comm]
  have hpair (i : S) (j : T) :
      fiberMass P (fun q => (q.1, q.2)) (i, j) = p i j := by
    simp [fiberMass, P]
  have h := mutual_table_eq_sum P hP hPsum Prod.fst Prod.snd
  simpa only [Fintype.sum_prod_type, hfst, hsnd, hpair, P] using h

/-- A pointwise upper bound on conditional fiber probabilities gives the
matching lower bound on conditional entropy. -/
theorem conditional_ge_of_fiber_bound (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T) {u : ℝ} (hu : 0 < u)
    (hbound : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (X v, Y v)) (X ω, Y ω) ≤ u * fiberMass p Y (Y ω)) :
    -Real.log u ≤ conditional (tableMeasure p) X Y := by
  rw [conditional_table_eq_sum p hp hsum]
  have hpoint (ω : Ω) : p ω * (-Real.log u) ≤
      p ω * (Real.log (fiberMass p Y (Y ω)) -
        Real.log (fiberMass p (fun v => (X v, Y v)) (X ω, Y ω))) := by
    rcases (hp ω).eq_or_lt with h0 | hpos
    · simp [← h0]
    · have hxy := fiber_mass_pos p hp (fun v => (X v, Y v)) ω hpos
      have hy := fiber_mass_pos p hp Y ω hpos
      have hlog := Real.log_le_log hxy (hbound ω hpos)
      rw [Real.log_mul hu.ne' hy.ne'] at hlog
      exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have hs := Finset.sum_le_sum (s := Finset.univ) fun ω _ => hpoint ω
  simpa only [← Finset.sum_mul, hsum, one_mul] using hs

/-- The incoming pointwise credit of Section 11 implies its normalized
conditional-entropy credit, with the accumulated error left explicit. -/
theorem conditional_ge_credit (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → S) (Y : Ω → T)
    {e k α : ℝ} (he : 0 < e) (he1 : e < 1)
    (hbound : ∀ ω, 0 < p ω →
      fiberMass p (fun v => (X v, Y v)) (X ω, Y ω) ≤
        e ^ (k - α) * fiberMass p Y (Y ω)) :
    k - α ≤ conditional (tableMeasure p) X Y / Real.log (1 / e) := by
  have hm := conditional_ge_of_fiber_bound p hp hsum X Y
    (Real.rpow_pos_of_pos he (k - α)) hbound
  rw [Real.log_rpow he] at hm
  have hL : 0 < Real.log (1 / e) := by
    rw [one_div, Real.log_inv]
    exact neg_pos.mpr (Real.log_neg he he1)
  apply (le_div_iff₀ hL).mpr
  rw [one_div, Real.log_inv]
  linarith

end FiniteTable

end Submission.Lib.BR3PacketFinite.Information
