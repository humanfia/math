-- Adapted from this LOT tree, obligation o139, session x0595, commit eaa76ba6eb0877a1a45319832621619f301a7200
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/DependentRepayment.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineRepayment
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.PartitionRepayment

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

open scoped Classical

def partitionAtom {Ω J : Type} (S : J → PacketSystem) (tag : Ω → J)
    (atom : ∀ j, Ω → Fin (S j).n) (ω : Ω) : Σ j, Fin (S j).n :=
  ⟨tag ω, atom (tag ω) ω⟩

def partitionCell {Ω J : Type} {S : J → PacketSystem}
    (data : ∀ j, PacketSystem.LineTransportData (S j) Ω) (tag : Ω → J) (ω : Ω) :
    Σ j, Fin (data j).nCell :=
  ⟨tag ω, (data (tag ω)).cell ω⟩

def partitionClock {Ω J : Type} {S : J → PacketSystem}
    (data : ∀ j, PacketSystem.LineTransportData (S j) Ω) (tag : Ω → J) (ω : Ω) :
    Σ j, Fin (2 ^ (S j).nt) :=
  ⟨tag ω, (data (tag ω)).oldClock ω⟩

/-- The actual local alphabets can have different cardinalities. Their
disjoint unions retain the localizer exactly, and the local before-credit
bounds still average under the single original sample law. -/
theorem dependent_line_repayment_of_partition
    {Ω J D : Type} [Fintype Ω] [Fintype J] [Fintype D]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    [MeasurableSpace D] [MeasurableSingletonClass D]
    (S : J → PacketSystem) (data : ∀ j, PacketSystem.LineTransportData (S j) Ω)
    (p : Ω → ℝ) (tag : Ω → J) (π : J → ℝ) (q : J → Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1) (hπ : ∀ j, 0 ≤ π j)
    (hq : ∀ j ω, 0 ≤ q j ω) (hqsum : ∀ j, ∑ ω, q j ω = 1)
    (hjoint : ∀ ω j, (if tag ω = j then p ω else 0) = π j * q j ω)
    (atom : ∀ j, Ω → Fin (S j).n) (oldD : Ω → D)
    (w g : J → ℝ) (ell κ : ℝ)
    (hlocal : ∀ j, 0 < π j → w j +
      (conditional (tableMeasure (q j)) (atom j) oldD +
        2 * conditional (tableMeasure (q j)) (data j).oldClock (atom j) +
        information (tableMeasure (q j)) (atom j) oldD (data j).cell) / ell ≤ g j + κ) :
    (∑ ω, p ω * w (tag ω)) +
      (conditional (tableMeasure p) (partitionAtom S tag atom) (fun ω => (tag ω, oldD ω)) +
        2 * conditional (tableMeasure p) (partitionClock data tag)
          (fun ω => (tag ω, partitionAtom S tag atom ω)) +
        information (tableMeasure p) (partitionAtom S tag atom) oldD (partitionCell data tag)) / ell ≤
      (∑ ω, p ω * g (tag ω)) + κ := by
  classical
  let A := partitionAtom S tag atom
  let C := partitionClock data tag
  let F := partitionCell data tag
  have hper (j : J) (hj : 0 < π j) : w j +
      (conditional (tableMeasure (q j)) A oldD +
        2 * conditional (tableMeasure (q j)) C A +
        information (tableMeasure (q j)) A oldD F) / ell ≤ g j + κ := by
    have htag (ω : Ω) (hω : 0 < q j ω) : tag ω = j := by
      by_contra hne
      have hh := hjoint ω j
      rw [if_neg hne] at hh
      exact (mul_pos hj hω).ne' hh.symm
    have hA : A =ᵐ[tableMeasure (q j)] fun ω => (⟨j, atom j ω⟩ : Σ i, Fin (S i).n) := by
      filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive
        (q j) (hq j)] with ω hω
      exact congrArg (fun i => (⟨i, atom i ω⟩ : Σ j, Fin (S j).n)) (htag ω hω)
    have hC : C =ᵐ[tableMeasure (q j)] fun ω =>
        (⟨j, (data j).oldClock ω⟩ : Σ i, Fin (2 ^ (S i).nt)) := by
      filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive
        (q j) (hq j)] with ω hω
      exact congrArg (fun i => (⟨i, (data i).oldClock ω⟩ : Σ j, Fin (2 ^ (S j).nt))) (htag ω hω)
    have hF : F =ᵐ[tableMeasure (q j)] fun ω =>
        (⟨j, (data j).cell ω⟩ : Σ i, Fin (data i).nCell) := by
      filter_upwards [Submission.Lib.BR3PacketAssembly.Information.tableMeasure_ae_positive
        (q j) (hq j)] with ω hω
      exact congrArg (fun i => (⟨i, (data i).cell ω⟩ : Σ j, Fin (data j).nCell)) (htag ω hω)
    have h1 := conditional_recode_ae (tableMeasure (q j)) (atom j) A oldD oldD
      Measurable.of_discrete Measurable.of_discrete
      (fun i : Fin (S j).n => (⟨j, i⟩ : Σ k, Fin (S k).n)) id
      (Function.Embedding.sigmaMk (β := fun k => Fin (S k).n) j).injective
      Function.injective_id hA
      Filter.EventuallyEq.rfl
    have h2 := conditional_recode_ae (tableMeasure (q j)) (data j).oldClock C (atom j) A
      Measurable.of_discrete Measurable.of_discrete
      (Function.Embedding.sigmaMk (β := fun k => Fin (2 ^ (S k).nt)) j)
      (Function.Embedding.sigmaMk (β := fun k => Fin (S k).n) j)
      (Function.Embedding.sigmaMk (β := fun k => Fin (2 ^ (S k).nt)) j).injective
      (Function.Embedding.sigmaMk (β := fun k => Fin (S k).n) j).injective hC hA
    have h3 := information_recode_ae (tableMeasure (q j)) (atom j) A oldD (data j).cell F
      Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
      (Function.Embedding.sigmaMk (β := fun k => Fin (S k).n) j)
      (Function.Embedding.sigmaMk (β := fun k => Fin (data k).nCell) j)
      (Function.Embedding.sigmaMk (β := fun k => Fin (S k).n) j).injective
      (Function.Embedding.sigmaMk (β := fun k => Fin (data k).nCell) j).injective hA hF
    rw [h1, h2, h3]
    exact hlocal j hj
  have hmean := line_repayment_of_partition p tag π q hp hsum hπ hq hqsum hjoint
    A oldD C F w g ell κ hper
  have hencode : Function.Injective
      (fun z : (Σ j, Fin (data j).nCell) => (z.1, z)) := by
    intro x y hxy
    exact congrArg Prod.snd hxy
  have hI := information_recode_ae (tableMeasure p) A A oldD F
    (fun ω => (tag ω, F ω)) Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete id (fun z : (Σ j, Fin (data j).nCell) => (z.1, z))
    Function.injective_id hencode Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl
  rw [hI] at hmean
  exact hmean

end Cut

end Submission.Obl.br3_forced_root_gap_rate_improvement
