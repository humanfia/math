/-
Adapted from: here:o062
Original source: o062/x0212, d293fdb3, Submission/Obl/k4_scalar_mesh_projection/ListedCartesian.lean.
Uses the unchanged general CoreTools primitives; no pending proof is treated as accepted.
-/

import Submission.Lib.K4ScalarCoreAssembly.BinnedCartesian
import Submission.Lib.K4ScalarCoreAssembly.PaddedBinChoice
import Submission.Lib.K4ScalarCoreAssembly.GridExtension
import Submission.Lib.K4ScalarCoreAssembly.Support

namespace Submission.Lib.K4ScalarCoreAssembly


open Submission.Lib.K4ScalarCoreTools.Finalization
open Submission.Lib.K4ScalarCoreTools.Simulation.Switching
open Submission.Lib.K4ScalarCoreTools.HeavyGroups.Switching
open Submission.Lib.K4ScalarActualSwitching
open Submission.Lib.K4ScalarSwitching.Switching

open Set MeasureTheory MvPolynomial
open scoped ENNReal

noncomputable def polynomialCoefficientCode (D : ℕ) (ε : ℝ) (p : Polynomial ℝ) :
    Fin (D+1) → ℤ := fun k => ⌊p.coeff k/ε⌋

/-- Three actual local lists fix a cell value and two polynomial bins.
The qualifying per-state polynomials then produce one actual field on
a measurable part of the original source law. -/
theorem exists_original_cartesian_field_from_local_lists {Ω X Y : Type*}
    [MeasurableSpace Ω] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A : Set Ω) (hA : MeasurableSet A)
    (cell : Ω → X × Y) (hcell : ∀ c, MeasurableSet {ω | cell ω=c})
    (D : ℕ) (v : X → ℝ) (w : Y → ℝ)
    (hinjv : Function.Injective v) (hinjw : Function.Injective w)
    (B gap Bx By η ε ρ H K θ m M : ℝ)
    (hB : 1 ≤ B) (hgap : 0 < gap) (hBx : 0 ≤ Bx) (hBy : 0 ≤ By)
    (hη : 0 < η) (hε : 0 < ε) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (hK : 1 ≤ K)
    (hθ : 0 < θ) (hm : 0 < m) (hM : 0 < M)
    (hv : ∀ x, |v x| ≤ B) (hw : ∀ y, |w y| ≤ B)
    (hlower : ENNReal.ofReal m ≤ μ A)
    (hcap : ∀ c, μ (A ∩ {ω | cell ω=c}) ≤ ENNReal.ofReal M)
    (hlight : θ*((Fintype.card X : ℝ)*(Fintype.card Y : ℝ)) ≤ (m/K^3)/2)
    (hηmass : 2*M*((Fintype.card X : ℝ)*(Fintype.card Y : ℝ))*η ≤ m/K^3)
    (hthinX : ∀ z, gridMean (finiteUniformWeights X)
      (fun x => if |v x-z| < gap then 1 else 0) ≤ Bx)
    (hthinY : ∀ z, gridMean (finiteUniformWeights Y)
      (fun y => if |w y-z| < gap then 1 else 0) ≤ By)
    (hloss : ((D : ℝ)+2)^2*Bx+((D : ℝ)+2)^2*By ≤ η^((D+2)^2)/2)
    (G : Ω → ℝ) (Pr Pc : Ω → Polynomial ℝ)
    (hG : ∀ ω ∈ A, |G ω| ≤ H)
    (hPr : ∀ ω ∈ A, (Pr ω).natDegree ≤ D)
    (hPc : ∀ ω ∈ A, (Pc ω).natDegree ≤ D)
    (hrowfit : ∀ ω ∈ A, |G ω-(Pr ω).eval (v (cell ω).1)| ≤ ρ)
    (hcolfit : ∀ ω ∈ A, |G ω-(Pc ω).eval (w (cell ω).2)| ≤ ρ)
    (hmG : ∀ j : ℤ, MeasurableSet {ω | ⌊G ω/ε⌋=j})
    (hmPr : ∀ c, MeasurableSet {ω | polynomialCoefficientCode D ε (Pr ω)=c})
    (hmPc : ∀ c, MeasurableSet {ω | polynomialCoefficientCode D ε (Pc ω)=c})
    (L₀ : X × Y → Finset ℤ)
    (Lr : Y → Finset (Fin (D+1) → ℤ)) (Lc : X → Finset (Fin (D+1) → ℤ))
    (hc₀ : ∀ c, ((L₀ c).card : ℝ) ≤ K)
    (hcr : ∀ y, ((Lr y).card : ℝ) ≤ K) (hcc : ∀ x, ((Lc x).card : ℝ) ≤ K)
    (hk₀ : ∀ ω ∈ A, ⌊G ω/ε⌋ ∈ L₀ (cell ω))
    (hkr : ∀ ω ∈ A, polynomialCoefficientCode D ε (Pr ω) ∈ Lr (cell ω).2)
    (hkc : ∀ ω ∈ A, polynomialCoefficientCode D ε (Pc ω) ∈ Lc (cell ω).1) :
    let W := ((D : ℝ)+1)*(2*B/gap)^D
    let Err := ε+ρ+2*((D : ℝ)+1)*ε*B^D
    ∃ (P : MvPolynomial (Fin 2) ℝ) (S : Set Ω),
      P.totalDegree ≤ 2*D ∧
      (∀ x y : ℝ, |x| ≤ B → |y| ≤ B → |eval ![x,y] P| ≤ (ε+H)*W^2) ∧
      MeasurableSet S ∧ S ⊆ A ∧
      ENNReal.ofReal (θ*((Fintype.card X : ℝ)*(Fintype.card Y : ℝ))*(η^((D+2)^2)/2)) ≤ μ S ∧
      ∀ ω ∈ S, |G ω-eval ![v (cell ω).1,w (cell ω).2] P| ≤ ε+Err*(1+2*W+W^2) := by
  classical
  dsimp only
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hoY (y : Y) : MeasurableSet {ω | (cell ω).2=y} :=
    measurableSet_finite_observation_predicate cell hcell (fun c => c.2=y)
  have hoX (x : X) : MeasurableSet {ω | (cell ω).1=x} :=
    measurableSet_finite_observation_predicate cell hcell (fun c => c.1=x)
  have hK' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hK
  obtain ⟨c₀,cr,cc,S,hSm,hSA,hcost,hcoh⟩ := exists_three_original_bin_choices μ A hA
    cell (fun ω => (cell ω).2) (fun ω => (cell ω).1) hcell hoY hoX
    (fun ω => ⌊G ω/ε⌋) (fun ω => polynomialCoefficientCode D ε (Pr ω))
    (fun ω => polynomialCoefficientCode D ε (Pc ω)) hmG hmPr hmPc L₀ Lr Lc hk₀ hkr hkc
    (ENNReal.ofReal K) hK'
    (fun c => by simpa using ENNReal.ofReal_le_ofReal (hc₀ c))
    (fun y => by simpa using ENNReal.ofReal_le_ofReal (hcr y))
    (fun x => by simpa using ENNReal.ofReal_le_ofReal (hcc x))
  have hSfloor : ENNReal.ofReal (m/K^3) ≤ μ S :=
    original_floor_after_bin_choices μ A S K m hK0 hm.le hlower hcost
  let f := cartesianGridExtension v w (fun x y => ε*(c₀ (x,y) : ℝ))
  have hfield (ω : Ω) (hω : ω ∈ S) :
      |f (v (cell ω).1) (w (cell ω).2)-G ω| ≤ ε := by
    dsimp only [f]
    rw [cartesianGridExtension_at v w hinjv hinjw]
    have h := Submission.Lib.K4ScalarCoreTools.Finalization.floor_scaled_error hε (G ω)
    rw [(hcoh ω hω).1] at h
    simpa only [Prod.mk.eta, abs_sub_comm] using h
  have hrowbins (ω : Ω) (hω : ω ∈ S) (ω' : Ω) (hω' : ω' ∈ S)
      (hsame : (cell ω).2=(cell ω').2) :
      ∀ k : Fin (D+1), ⌊(Pr ω).coeff k/ε⌋=⌊(Pr ω').coeff k/ε⌋ := by
    have heq : polynomialCoefficientCode D ε (Pr ω)=polynomialCoefficientCode D ε (Pr ω') :=
      (hcoh ω hω).2.1 |>.trans ((congrArg cr hsame).trans (hcoh ω' hω').2.1.symm)
    intro k
    exact congrFun heq k
  have hcolbins (ω : Ω) (hω : ω ∈ S) (ω' : Ω) (hω' : ω' ∈ S)
      (hsame : (cell ω).1=(cell ω').1) :
      ∀ k : Fin (D+1), ⌊(Pc ω).coeff k/ε⌋=⌊(Pc ω').coeff k/ε⌋ := by
    have heq : polynomialCoefficientCode D ε (Pc ω)=polynomialCoefficientCode D ε (Pc ω') :=
      (hcoh ω hω).2.2 |>.trans ((congrArg cc hsame).trans (hcoh ω' hω').2.2.symm)
    intro k
    exact congrFun heq k
  have hScap (c : X × Y) : μ (S ∩ {ω | cell ω=c}) ≤ ENNReal.ofReal M :=
    (measure_mono (Set.inter_subset_inter_left _ hSA)).trans (hcap c)
  obtain ⟨P,T,hP,hNorm,hTm,hTS,hMass,hfit⟩ :=
    exists_original_cartesian_field_from_binned_witnesses μ S hSm cell hcell D v w
      B gap Bx By η ε ε ρ H θ (m/K^3) M hB hgap hBx hBy hη hε hε.le hρ hH
      hθ (by positivity) hM hv hw hSfloor hScap hlight hηmass hthinX hthinY hloss f G Pr Pc
      (fun ω hω => hG ω (hSA hω)) hfield
      (fun ω hω => hPr ω (hSA hω)) (fun ω hω => hPc ω (hSA hω))
      (fun ω hω => hrowfit ω (hSA hω)) (fun ω hω => hcolfit ω (hSA hω)) hrowbins hcolbins
  exact ⟨P,T,hP,hNorm,hTm,hTS.trans hSA,hMass,hfit⟩

end Submission.Lib.K4ScalarCoreAssembly
