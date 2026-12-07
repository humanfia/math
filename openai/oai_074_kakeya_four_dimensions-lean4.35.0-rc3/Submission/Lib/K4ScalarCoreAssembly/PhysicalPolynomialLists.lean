/-
Adapted from: here:o062
Original proof: o062/x0212, 71f65b82, Submission/Obl/k4_scalar_mesh_projection/PhysicalPolynomialLists.lean.
Original law, observed physical palettes and witness rows remain unnormalized.
-/

import Submission.Lib.K4ScalarCoreAssembly.NeighborhoodPalettes
import Submission.Lib.K4ScalarCoreAssembly.PolynomialFiberLists
import Submission.Lib.K4ScalarCoreAssembly.BinnedFiberFits
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly

open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory

/-- Actual physical palettes and original trajectory-row witnesses
construct the polynomial lists on a Cartesian fiber. The value lists
and their cardinal bounds are conclusions of this construction. -/
theorem exists_physical_polynomial_fiber_lists_constant (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω I : Type*) (n m : ℕ)
      (A : Set Ω) (obs : Ω → I) (p : Fin m → Ω → Polynomial ℝ)
      (T : Ω → Set ℝ) (G : Fin m → Ω → ℝ → ℝ)
      (physical : Ω → ℝ → Fin n → ℝ) (center : I × ℝ → Fin n → ℝ)
      (ε ρ R Kold K : ℝ),
      0 < ε → 0 ≤ R → 0 ≤ Kold → 1 ≤ K → (4*R+11)^n*Kold ≤ K → ρ+ε ≤ K*ε →
      (∀ e, ∀ ω ∈ A, (p e ω).natDegree ≤ D) →
      (∀ ω ∈ A, MeasurableSet (T ω)) → (∀ ω ∈ A, T ω ⊆ Icc (0 : ℝ) 1) →
      (∀ ω ∈ A, ENNReal.ofReal K⁻¹ ≤ volume (T ω)) →
      (∀ e, ∀ ω ∈ A, ∀ t ∈ T ω, |(p e ω).eval t-G e ω t| ≤ ρ) →
      ∀ L : (Fin n → ℤ) → Finset (Fin m → ℤ),
      (∀ q, ((L q).card : ℝ) ≤ Kold) →
      (∀ ω ∈ A, ∀ t ∈ T ω,
        (fun e => ⌊G e ω t/ε⌋) ∈ L (fun j => ⌊physical ω t j/ε⌋)) →
      (∀ ω ∈ A, ∀ t ∈ T ω, ∀ j, |physical ω t j-center (obs ω,t) j| ≤ R*ε) →
      ∃ (values : Fin m → I → ℝ → Finset ℤ) (bins : I → Finset (Fin m → Fin (D+1) → ℤ)),
        (∀ e i t, ((values e i t).card : ℝ) ≤ K) ∧
        (∀ ω ∈ A, ∀ t ∈ T ω, ∀ e, ⌊G e ω t/ε⌋ ∈ values e (obs ω) t) ∧
        (∀ i, ((bins i).card : ℝ) ≤ (C*K^(3*(D+1)+(D+1)^2*D))^m) ∧
        ∀ ω ∈ A, (fun e (k : Fin (D+1)) => ⌊(p e ω).coeff k/ε⌋) ∈ bins (obs ω) := by
  classical
  obtain ⟨C,hC,hbin⟩ := exists_joint_original_polynomial_fiber_lists_constant D
  refine ⟨C,hC,?_⟩
  intro Ω I n m A obs p T G physical center ε ρ R Kold K hε hR hKold hK hcardBudget
    herrorBudget hdegree hTm hTunit hTlength hfit L hL hknown hnear
  let S : Set (Ω × ℝ) := {z | z.1 ∈ A ∧ z.2 ∈ T z.1}
  obtain ⟨F,hFcard,hFknown⟩ := exists_neighborhood_field_palettes n S
    (fun z => (obs z.1,z.2)) (fun z => physical z.1 z.2) center
    (fun z e => ⌊G e z.1 z.2/ε⌋) ε R Kold hε hR hKold L hL
    (fun z hz => hknown z.1 hz.1 z.2 hz.2)
    (fun z hz => hnear z.1 hz.1 z.2 hz.2)
  let values : Fin m → I → ℝ → Finset ℤ := fun e i t => (F (i,t)).image (fun b => b e)
  have hvalues (e : Fin m) (i : I) (t : ℝ) : ((values e i t).card : ℝ) ≤ K := by
    have hcard : (values e i t).card ≤ (F (i,t)).card := Finset.card_image_le
    exact (Nat.cast_le.mpr hcard).trans ((hFcard (i,t)).trans hcardBudget)
  have hvknown (ω : Ω) (hω : ω ∈ A) (t : ℝ) (ht : t ∈ T ω) (e : Fin m) :
      ⌊G e ω t/ε⌋ ∈ values e (obs ω) t :=
    Finset.mem_image.mpr ⟨(fun c => ⌊G c ω t/ε⌋),hFknown (ω,t) ⟨hω,ht⟩,rfl⟩
  have hwitness (e : Fin m) (ω : Ω) (hω : ω ∈ A) :
      ∃ S : Set ℝ, MeasurableSet S ∧ S ⊆ Icc (0 : ℝ) 1 ∧
        ENNReal.ofReal K⁻¹ ≤ volume S ∧ ∀ t ∈ S,
          ∃ z ∈ values e (obs ω) t, |(p e ω).eval t-ε*(z : ℝ)| ≤ K*ε := by
    refine ⟨T ω,hTm ω hω,hTunit ω hω,hTlength ω hω,?_⟩
    intro t ht
    refine ⟨⌊G e ω t/ε⌋,hvknown ω hω t ht e,?_⟩
    have hf := Submission.Lib.K4ScalarCoreTools.Finalization.floor_scaled_error hε (G e ω t)
    exact ((abs_sub_le ((p e ω).eval t) (G e ω t) (ε*(⌊G e ω t/ε⌋ : ℝ))).trans
      (add_le_add (hfit e ω hω t ht) hf)).trans herrorBudget
  obtain ⟨bins,hbins,hbinsKnown⟩ := hbin Ω I (Fin m) A obs p K ε hK hε hdegree values
    (fun e i t _ => hvalues e i t) hwitness
  refine ⟨values,bins,hvalues,hvknown,?_,hbinsKnown⟩
  simpa only [Fintype.card_fin] using hbins

end Submission.Lib.K4ScalarCoreAssembly
