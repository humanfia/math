/-
Adapted from: here:o062
Original source: o062/x0212, d293fdb3, Submission/Obl/k4_scalar_mesh_projection/PolynomialFiberLists.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreTools.Finalization.PolynomialBinLists
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory

/-- The polynomial-bin list on each observation fiber is constructed
from actual original-time witnesses for the qualifying polynomials.
The constant is fixed before the source and observation types. -/
theorem exists_original_witness_polynomial_fiber_lists_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω I : Type*) (A : Set Ω) (obs : Ω → I)
      (p : Ω → Polynomial ℝ) (K ε : ℝ), 1 ≤ K → 0 < ε →
      (∀ ω ∈ A, (p ω).natDegree ≤ D) →
      ∀ (values : I → ℝ → Finset ℤ),
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → ((values i t).card : ℝ) ≤ K) →
      (∀ ω ∈ A, ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
        ENNReal.ofReal K⁻¹ ≤ volume T ∧
        ∀ t ∈ T, ∃ z ∈ values (obs ω) t, |(p ω).eval t-ε*(z : ℝ)| ≤ K*ε) →
      ∃ L : I → Finset (Fin (D+1) → ℤ),
        (∀ i, ((L i).card : ℝ) ≤ C*K^(3*(D+1)+(D+1)^2*D)) ∧
        ∀ ω ∈ A, (fun k : Fin (D+1) => ⌊(p ω).coeff k/ε⌋) ∈ L (obs ω) := by
  classical
  obtain ⟨C,hC,hlist⟩ := exists_represented_polynomial_bin_list_constant D
  refine ⟨C,hC,?_⟩
  intro Ω I A obs p K ε hK hε hdegree values hvalues hwitness
  have hL (i : I) : ∃ F : Finset (Fin (D+1) → ℤ),
      (↑F : Set (Fin (D+1) → ℤ))=representedPolynomialBins D K ε (values i) ∧
      (F.card : ℝ) ≤ C*K^(3*(D+1)+(D+1)^2*D) :=
    hlist K ε hK hε (values i) (hvalues i)
  choose L hLeq hLcard using hL
  refine ⟨L,hLcard,?_⟩
  intro ω hω
  have hrepresented : (fun k : Fin (D+1) => ⌊(p ω).coeff k/ε⌋) ∈
      representedPolynomialBins D K ε (values (obs ω)) :=
    ⟨p ω,hdegree ω hω,(fun _ => rfl),hwitness ω hω⟩
  rw [← hLeq (obs ω)] at hrepresented
  exact hrepresented

/-- Component lists form one joint coefficient-bin list, retaining all
components of every actual source witness. -/
theorem exists_joint_original_polynomial_fiber_lists_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω I ι : Type*) [Fintype ι]
      (A : Set Ω) (obs : Ω → I) (p : ι → Ω → Polynomial ℝ) (K ε : ℝ),
      1 ≤ K → 0 < ε → (∀ c, ∀ ω ∈ A, (p c ω).natDegree ≤ D) →
      ∀ (values : ι → I → ℝ → Finset ℤ),
      (∀ c i t, t ∈ Icc (0 : ℝ) 1 → ((values c i t).card : ℝ) ≤ K) →
      (∀ c, ∀ ω ∈ A, ∃ T : Set ℝ, MeasurableSet T ∧ T ⊆ Icc (0 : ℝ) 1 ∧
        ENNReal.ofReal K⁻¹ ≤ volume T ∧
        ∀ t ∈ T, ∃ z ∈ values c (obs ω) t, |(p c ω).eval t-ε*(z : ℝ)| ≤ K*ε) →
      ∃ L : I → Finset (ι → Fin (D+1) → ℤ),
        (∀ i, ((L i).card : ℝ) ≤ (C*K^(3*(D+1)+(D+1)^2*D))^(Fintype.card ι)) ∧
        ∀ ω ∈ A, (fun c (k : Fin (D+1)) => ⌊(p c ω).coeff k/ε⌋) ∈ L (obs ω) := by
  classical
  obtain ⟨C,hC,hbase⟩ := exists_original_witness_polynomial_fiber_lists_constant D
  refine ⟨C,hC,?_⟩
  intro Ω I ι _ A obs p K ε hK hε hdegree values hvalues hwitness
  obtain ⟨Lc,hLcard,hknown⟩ := hbase (ι × Ω) (ι × I) {z | z.2 ∈ A}
    (fun z => (z.1,obs z.2)) (fun z => p z.1 z.2) K ε hK hε
    (fun z hz => hdegree z.1 z.2 hz)
    (fun i => values i.1 i.2) (fun i => hvalues i.1 i.2)
    (fun z hz => hwitness z.1 z.2 hz)
  let L : I → Finset (ι → Fin (D+1) → ℤ) := fun i =>
    Fintype.piFinset (fun c => Lc (c,i))
  refine ⟨L,?_,?_⟩
  · intro i
    rw [Fintype.card_piFinset, Nat.cast_prod]
    calc
      _ ≤ ∏ _c : ι, C*K^(3*(D+1)+(D+1)^2*D) :=
        Finset.prod_le_prod₀ (fun c _ => Nat.cast_nonneg _) (fun c _ => hLcard (c,i))
      _ = _ := by simp
  · intro ω hω
    apply Fintype.mem_piFinset.mpr
    intro c
    exact hknown (c,ω) hω

end Submission.Lib.K4ScalarCoreAssembly
