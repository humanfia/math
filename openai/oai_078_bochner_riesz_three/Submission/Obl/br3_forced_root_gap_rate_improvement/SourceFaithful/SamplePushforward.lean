-- Adapted from this LOT tree, obligation o139, session x0595, commit 80f43d279b65212ec0426bee00268e9c54e404ad
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/SamplePushforward.lean
-- Earlier attributions retained; native o110 model unchanged.

/-
Adapted from this LOT tree, obligation o150, session x0547, revision
b97671ab61901163e4e0b733ef68ebdabf9bd2ac,
Submission/Obl/br3_critical_packet_forced_root_reduction/Cell/Classical.lean,
section Pushforward. Only names and the owned namespace changed.
-/

import Submission.Lib.BR3PacketAssembly.ResampledInformation
import Submission.Lib.BR3PacketAssembly.TransportInformation

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open MeasureTheory Finset
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

section Pushforward

variable {Ω T G S : Type*} [Fintype Ω] [Fintype T] [Fintype G] [Fintype S]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [MeasurableSpace G] [MeasurableSingletonClass G]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The `(particle, aperture)` pushforward table of a finite law. -/
noncomputable def samplePairTable (q : Ω → ℝ) (Tv : Ω → T) (Gv : Ω → G) (x : T × G) : ℝ :=
  Submission.Lib.BR3PacketFinite.Information.fiberMass q (fun ω => (Tv ω, Gv ω)) x

omit [Fintype T] [Fintype G] [Fintype S] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem samplePairTable_nonneg (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Tv : Ω → T) (Gv : Ω → G)
    (x : T × G) : 0 ≤ samplePairTable q Tv Gv x := by
  unfold samplePairTable Submission.Lib.BR3PacketFinite.Information.fiberMass
  exact Finset.sum_nonneg fun ω _ => by split_ifs; exact hq ω; exact le_rfl

omit [Fintype S] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace T] [MeasurableSingletonClass T] [MeasurableSpace G]
  [MeasurableSingletonClass G] [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Expectations of functions of `(T, G)` are computed on the pushforward. -/
theorem sum_samplePairTable (q : Ω → ℝ) (Tv : Ω → T) (Gv : Ω → G) (f : T × G → ℝ) :
    ∑ x, samplePairTable q Tv Gv x * f x = ∑ ω, q ω * f (Tv ω, Gv ω) := by
  unfold samplePairTable Submission.Lib.BR3PacketFinite.Information.fiberMass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _
  rw [Finset.sum_eq_single (Tv ω, Gv ω)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Entropies of functions of `(T, G)` are computed on the pushforward. -/
theorem entropy_samplePairTable (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (Tv : Ω → T) (Gv : Ω → G)
    (F : T × G → S) :
    entropy (tableMeasure q) (fun ω => F (Tv ω, Gv ω)) =
      entropy (tableMeasure (samplePairTable q Tv Gv)) F := by
  unfold entropy
  congr 1
  apply Submission.Lib.BR3PacketAssembly.tableMeasure_map_eq_of_fibers q (samplePairTable q Tv Gv) hq
    (samplePairTable_nonneg q hq Tv Gv)
  intro s
  have h := sum_samplePairTable q Tv Gv (fun x => if F x = s then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold Submission.Lib.BR3PacketFinite.Information.fiberMass
  rw [← h]

end Pushforward

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
