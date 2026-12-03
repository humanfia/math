/-
Adapted from: here:o139
General finite entropy and normal-strip helpers developed by x0595.
Original LOT source provenance is preserved at the adapted proof.
-/

import Submission.Lib.BR3PacketAssembly.ResampledInformation
import Submission.Lib.BR3PacketFinite.CoarseLabels

namespace Submission.Lib.BR3RootAlignment

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

-- Adapted from this LOT tree, o149, session x0546, revision
-- 3ed2e05dd20984325c12f22de5546f1efc4b100f,
-- Submission/Obl/br3_forced_root_gap_rate_improvement/Alignment/Entropy.lean,
-- information_le_of_resampled_coarsening. The supplied list bounds there
-- are replaced by the actual conditional entropies on the two laws.

private theorem conditional_drop_second
    {Ω V W Z : Type*} [MeasurableSpace Ω]
    [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → V} {B : Ω → W} {C : Ω → Z}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    conditional μ A (fun ω => (B ω, C ω)) ≤ conditional μ A B := by
  have h := conditional_monotone μ hA hC hB
  have heq := conditional_comp_injective μ hA (hB.prodMk hC) Prod.swap
    Prod.swap_injective
  simp only [Function.comp_def, Prod.swap_prod_mk] at heq
  rwa [heq] at h

/-- Reverse information on an arbitrary full sample law. The explicit
resampling retains every old observable and is independent of the old
sample given the isotropic cell. No support counts or list estimates are
assumed in this identity-to-inequality step. -/
theorem information_le_resampled_entropy
    {Ω X Y M K : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
    (atom : Ω → X) (aperture : Ω → Y) (cell : X → M) (coarse : Ω → K) :
    let q := Submission.Lib.BR3PacketAssembly.resampledTable p (fun ω => cell (atom ω)) coarse
    information (tableMeasure p) atom aperture (fun ω => cell (atom ω)) ≤
      conditional (tableMeasure q) (fun z => atom z.1) Prod.snd +
        conditional (tableMeasure p) coarse aperture - conditional (tableMeasure p) atom aperture := by
  classical
  let μ := tableMeasure p
  let Mv : Ω → M := fun ω => cell (atom ω)
  let q := Submission.Lib.BR3PacketAssembly.resampledTable p Mv coarse
  let ν := tableMeasure q
  haveI : IsProbabilityMeasure μ := tableMeasure_probability p hp hsum
  have mT : Measurable atom := Measurable.of_discrete
  have mD : Measurable aperture := Measurable.of_discrete
  have mM : Measurable Mv := Measurable.of_discrete
  have mK : Measurable coarse := Measurable.of_discrete
  have e1 : entropy μ (fun ω => (atom ω, Mv ω)) = entropy μ atom :=
    entropy_comp_injective μ mT (fun x : X => (x, cell x))
      (fun _ _ he => congrArg Prod.fst he)
  have e2 : entropy μ (fun ω => (atom ω, aperture ω, Mv ω)) =
      entropy μ (fun ω => (atom ω, aperture ω)) := by
    exact entropy_comp_injective μ (mT.prodMk mD)
      (fun v : X × Y => (v.1, v.2, cell v.1)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 hab.2.1)
  have hinfo : information μ atom aperture Mv =
      entropy μ atom - entropy μ Mv + conditional μ Mv aperture -
        conditional μ atom aperture := by
    unfold information conditional
    rw [e1, e2, entropy_swap μ mD mM]
    ring
  have htri := conditional_triangle μ mM mK mD
  have hdrop := conditional_drop_second μ mM mK mD
  have hT' : entropy ν (fun z => atom z.1) = entropy μ atom :=
    Submission.Lib.BR3PacketAssembly.entropy_resampling_old p hp Mv coarse atom
  have hM' : entropy ν (fun z => Mv z.1) = entropy μ Mv :=
    Submission.Lib.BR3PacketAssembly.entropy_resampling_old p hp Mv coarse Mv
  have hjoint := Submission.Lib.BR3PacketAssembly.resampling_joint_map_eq p hp Mv coarse
  have hUM : entropy ν (fun z => (z.2, Mv z.1)) =
      entropy μ (fun ω => (coarse ω, Mv ω)) := by
    unfold entropy
    rw [hjoint]
  have hU : entropy ν (fun z => z.2) = entropy μ coarse := by
    have h1 : ν.map (fun z : Ω × K => z.2) =
        (ν.map (fun z : Ω × K => (z.2, Mv z.1))).map Prod.fst := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    have h2 : μ.map coarse = (μ.map (fun ω => (coarse ω, Mv ω))).map Prod.fst := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    unfold entropy
    rw [h1, h2, hjoint]
  have hindep := Submission.Lib.BR3PacketAssembly.resampled_observation_information_zero
    p hp hsum Mv coarse atom
  have e1' : entropy ν (fun z => (atom z.1, Mv z.1)) =
      entropy ν (fun z => atom z.1) :=
    entropy_comp_injective ν (Measurable.of_discrete : Measurable (fun z : Ω × K => atom z.1))
      (fun x : X => (x, cell x)) (fun _ _ he => congrArg Prod.fst he)
  have e2' : entropy ν (fun z => (atom z.1, z.2, Mv z.1)) =
      entropy ν (fun z => (atom z.1, z.2)) := by
    exact entropy_comp_injective ν
      (Measurable.of_discrete : Measurable (fun z : Ω × K => (atom z.1, z.2)))
      (fun v : X × K => (v.1, v.2, cell v.1)) (by
        intro a b hab
        simp only [Prod.mk.injEq] at hab
        exact Prod.ext hab.1 hab.2.1)
  change information ν (fun z => atom z.1) Prod.snd (fun z => Mv z.1) = 0 at hindep
  unfold information at hindep
  rw [e1', e2'] at hindep
  have hMK : conditional μ Mv coarse =
      entropy ν (fun z => (z.2, Mv z.1)) - entropy ν Prod.snd := by
    unfold conditional
    rw [hUM, hU, entropy_swap μ mK mM]
  change information μ atom aperture Mv ≤
    conditional ν (fun z => atom z.1) Prod.snd + conditional μ coarse aperture -
      conditional μ atom aperture
  rw [hinfo]
  unfold conditional at htri hdrop ⊢
  unfold conditional at hMK
  linarith

end Cut

end Submission.Lib.BR3RootAlignment
