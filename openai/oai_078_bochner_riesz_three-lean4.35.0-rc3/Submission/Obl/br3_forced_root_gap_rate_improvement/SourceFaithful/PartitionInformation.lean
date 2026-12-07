-- Adapted from this LOT tree, obligation o139, session x0595, commit eaa76ba6eb0877a1a45319832621619f301a7200
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PartitionInformation.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Lib.BR3ApertureCoherence.FiniteConditioning
import Submission.Lib.BR3PacketAssembly.AlmostEverywhere

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

open scoped Classical

scoped instance finiteSigmaMeasurableSingleton {J : Type*} {n : J → ℕ} :
    MeasurableSingletonClass (Σ j, Fin (n j)) where
  measurableSet_singleton x := by
    change MeasurableSet[⨅ j, (inferInstance : MeasurableSpace (Fin (n j))).map (Sigma.mk j)] {x}
    rw [MeasurableSpace.measurableSet_iInf]
    intro j
    change MeasurableSet ((Sigma.mk j) ⁻¹' {x})
    exact (Set.toFinite _).measurableSet

/-- Injective recodings on the support preserve a conditional entropy.
This permits different finite source alphabets in different localizers. -/
theorem conditional_recode_ae
    {Ω X X' Y Y' : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace X'] [MeasurableSingletonClass X']
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace Y'] [MeasurableSingletonClass Y']
    (μ : Measure Ω) (x : Ω → X) (x' : Ω → X') (y : Ω → Y) (y' : Ω → Y')
    (hx : Measurable x) (hy : Measurable y)
    (f : X → X') (g : Y → Y') (hf : Function.Injective f) (hg : Function.Injective g)
    (hxx : x' =ᵐ[μ] fun ω => f (x ω)) (hyy : y' =ᵐ[μ] fun ω => g (y ω)) :
    conditional μ x' y' = conditional μ x y := by
  have hpair : (fun ω => (x' ω, y' ω)) =ᵐ[μ] fun ω => (f (x ω), g (y ω)) := by
    filter_upwards [hxx, hyy] with ω hωx hωy
    rw [hωx, hωy]
  have he := entropy_comp_injective μ (hx.prodMk hy)
    (fun z : X × Y => (f z.1, g z.2)) (by
      intro a b hab
      exact Prod.ext (hf (congrArg (fun z : X' × Y' => z.1) hab))
        (hg (congrArg (fun z : X' × Y' => z.2) hab)))
  have hy' := entropy_comp_injective μ hy g hg
  simp only [Function.comp_def] at he hy'
  unfold conditional
  rw [entropy_congr_ae μ hpair, entropy_congr_ae μ hyy, he, hy']

/-- Conditional information is unchanged by injective source and cell
recodings on the positive support of the current law. -/
theorem information_recode_ae
    {Ω X X' D F F' : Type*} [MeasurableSpace Ω]
    [Fintype X] [Fintype X'] [Fintype D] [Fintype F] [Fintype F']
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace X'] [MeasurableSingletonClass X']
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace F'] [MeasurableSingletonClass F']
    (μ : Measure Ω) (x : Ω → X) (x' : Ω → X') (d : Ω → D) (cell : Ω → F) (cell' : Ω → F')
    (hx : Measurable x) (hd : Measurable d) (hcell : Measurable cell)
    (f : X → X') (g : F → F') (hf : Function.Injective f) (hg : Function.Injective g)
    (hxx : x' =ᵐ[μ] fun ω => f (x ω)) (hcc : cell' =ᵐ[μ] fun ω => g (cell ω)) :
    information μ x' d cell' = information μ x d cell := by
  have hpair : (fun ω => (d ω, cell' ω)) =ᵐ[μ] fun ω => (d ω, g (cell ω)) := by
    filter_upwards [hcc] with ω hω
    rw [hω]
  have h1 := conditional_recode_ae μ x x' cell cell' hx hcell f g hf hg hxx hcc
  have h2 := conditional_recode_ae μ x x' (fun ω => (d ω, cell ω))
    (fun ω => (d ω, cell' ω)) hx (hd.prodMk hcell) f
    (fun z : D × F => (z.1, g z.2)) hf (by
      intro a b hab
      exact Prod.ext (congrArg (fun z : D × F' => z.1) hab)
        (hg (congrArg (fun z : D × F' => z.2) hab))) hxx hpair
  simp only [information_eq_conditional, h1, h2]

/-- Average conditional information over actual normalized partition
laws. The old sample and all its stochastic labels are retained. -/
theorem information_partition_conditional_average
    {Ω J X D F : Type*} [Fintype Ω] [Fintype J] [Fintype X] [Fintype D] [Fintype F]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    [MeasurableSpace F] [MeasurableSingletonClass F]
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (hq : ∀ j ω, 0 ≤ q j ω) (hqsum : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (x : Ω → X) (d : Ω → D) (cell : Ω → F) :
    information (tableMeasure p) x d (fun ω => (tag ω, cell ω)) =
      ∑ j, π j * information (tableMeasure (q j)) x d cell := by
  have hswap := conditional_comp_injective (tableMeasure p)
    (Measurable.of_discrete : Measurable x)
    (Measurable.of_discrete : Measurable (fun ω => (d ω, tag ω, cell ω)))
    (fun z : D × J × F => (z.2.1, z.1, z.2.2)) (by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      exact Prod.ext hab.2.1 (Prod.ext hab.1 hab.2.2))
  simp only [Function.comp_def] at hswap
  simp only [information_eq_conditional]
  rw [← hswap,
    Submission.Lib.BR3ApertureCoherence.conditional_partition_average
      p tag π q hp hsum hq hqsum hjoint x cell,
    Submission.Lib.BR3ApertureCoherence.conditional_partition_average
      p tag π q hp hsum hq hqsum hjoint x (fun ω => (d ω, cell ω))]
  simp only [mul_sub, Finset.sum_sub_distrib]

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
