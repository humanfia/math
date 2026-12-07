import Submission.Lib.BR3Homogenization.FiniteObservations
import Submission.Obl.br3_ren_wang.PencilInformation

/-!
Actual conditional prefix entropies after a dominated change of law.
The finite conditional-bin theorem is imported from BR3Homogenization;
the adapter here identifies it with the finite-observation entropy used
by the incidence APIs. The original common pencil populations remain
the reference, even when the retained law has zero atoms and unequal
conditional pencils.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_ren_wang.ConditionalPrefixEntropy

open Finset MeasureTheory
open scoped BigOperators
open Submission.Lib.BR3Incidence (Plane)
open Submission.Lib.BR3PacketFinite.Information
open Submission.Obl.br3_rw_uncapped_point_window_transfer_interior.MI

section FiniteLaws

variable {Ω S T : Type*} [Fintype Ω] [Fintype S] [Fintype T]

/-- Swapping the displayed order of two observations does not alter
their joint mass at the corresponding displayed value. -/
theorem fiberMass_pair_swap (p : Ω → ℝ) (X : Ω → S) (Y : Ω → T) (x : S) (y : T) :
    fiberMass p (fun ω => (X ω, Y ω)) (x, y) =
      fiberMass p (fun ω => (Y ω, X ω)) (y, x) := by
  classical
  unfold fiberMass
  simp only [Prod.mk.injEq, and_comm]

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]

/-- The two accepted finite conditional-entropy conventions agree.
The first observation is the conditioning parent in the table API. -/
theorem conditional_eq_finite_observation_entropy
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω, q ω = 1)
    (X : Ω → S) (Y : Ω → T) :
    conditional (tableMeasure q) Y X =
      Submission.Lib.BR3Homogenization.FiniteObservations.entropy q X Y := by
  rw [conditional_table_eq_sum q hq hqsum]
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.entropy
  rw [Submission.Lib.BR3Homogenization.FiniteConditioning.conditionalEntropy_eq_sum
    (Submission.Lib.BR3Homogenization.FiniteObservations.table_nonneg hq X Y)]
  rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_expectation]
  simp_rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_row]
  unfold Submission.Lib.BR3Homogenization.FiniteObservations.table
  simp_rw [fiberMass_pair_swap q X Y]

/-- An original conditional mass bin costs only log K under any
K-dominated law. The law of the conditioning parent may also change. -/
theorem conditional_bounds_of_original_bin
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    {K δ U : ℝ} (hK : 0 < K) (hδ : 0 < δ)
    (hdom : ∀ ω, q ω ≤ K * p ω) (X : Ω → S) (Y : Ω → T)
    (hbin : ∀ ω, 0 < q ω →
      δ ≤ fiberMass p (fun v => (Y v, X v)) (Y ω, X ω) / fiberMass p X (X ω) ∧
        fiberMass p (fun v => (Y v, X v)) (Y ω, X ω) / fiberMass p X (X ω) ≤ U) :
    -Real.log U - Real.log K ≤ conditional (tableMeasure q) Y X ∧
      conditional (tableMeasure q) Y X ≤ -Real.log δ := by
  let P := Submission.Lib.BR3Homogenization.FiniteObservations.table p X Y
  let Q := Submission.Lib.BR3Homogenization.FiniteObservations.table q X Y
  have hb : ∀ x y, 0 < Q x y →
      δ ≤ P x y / Submission.Lib.BR3Homogenization.FiniteConditioning.row P x ∧
        P x y / Submission.Lib.BR3Homogenization.FiniteConditioning.row P x ≤ U := by
    apply Submission.Lib.BR3Homogenization.FiniteObservations.table_property_of_support hq X Y
    intro ω hω
    simpa only [P, Submission.Lib.BR3Homogenization.FiniteObservations.table_row,
      Submission.Lib.BR3Homogenization.FiniteObservations.table,
      fiberMass_pair_swap p X Y] using hbin ω hω
  have h := Submission.Lib.BR3Homogenization.FiniteConditioning.entropy_bounds_of_conditional_bin
    (Submission.Lib.BR3Homogenization.FiniteObservations.table_nonneg hp X Y)
    (Submission.Lib.BR3Homogenization.FiniteObservations.table_nonneg hq X Y)
    (by rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_total, hpsum])
    (by rw [Submission.Lib.BR3Homogenization.FiniteObservations.table_total, hqsum]) hK hδ
    (Submission.Lib.BR3Homogenization.FiniteObservations.table_domination hdom X Y) hb
  rw [conditional_eq_finite_observation_entropy q hq hqsum]
  exact h

/-- Exact uniform conditional reference masses preserve their entropy
with a one-sided loss of at most log K. -/
theorem conditional_bounds_of_original_ratio
    (p q : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hq : ∀ ω, 0 ≤ q ω)
    (hpsum : ∑ ω, p ω = 1) (hqsum : ∑ ω, q ω = 1)
    {K r : ℝ} (hK : 0 < K) (hr : 0 < r)
    (hdom : ∀ ω, q ω ≤ K * p ω) (X : Ω → S) (Y : Ω → T)
    (hratio : ∀ ω, 0 < q ω →
      fiberMass p (fun v => (Y v, X v)) (Y ω, X ω) / fiberMass p X (X ω) = r) :
    -Real.log r - Real.log K ≤ conditional (tableMeasure q) Y X ∧
      conditional (tableMeasure q) Y X ≤ -Real.log r :=
  conditional_bounds_of_original_bin p q hp hq hpsum hqsum hK hr hdom X Y
    (fun ω hω => by rw [hratio ω hω]; exact ⟨le_rfl, le_rfl⟩)

end FiniteLaws

local instance prefixPairMSC (P : Finset Plane) (T : Plane → Finset Plane) :
    MeasurableSingletonClass (IΩ P T × IΩ P T) := Prod.instMeasurableSingletonClass

open Submission.Obl.br3_ren_wang.PencilInformation

/-- The actual original prefix population bounds the retained
conditional pencil entropy, even if retained point marginals change. -/
theorem dominated_pencil_prefix_entropy {J : Type*} [DecidableEq J]
    {P : Finset Plane} {T : Plane → Finset Plane} {m r : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m) (hr : 0 < r)
    (hT : ∀ x ∈ P, (T x).card = m) (tag : Plane → J)
    (hpop : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => tag v = tag l)).card = r)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m) :
    Real.log (m : ℝ) - Real.log (r : ℝ) - Real.log K ≤
        conditional (tableMeasure q) (pencilLabel tag P T) (pointLab P T) ∧
      conditional (tableMeasure q) (pencilLabel tag P T) (pointLab P T) ≤
        Real.log (m : ℝ) - Real.log (r : ℝ) := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hu := unif_pos hP hm
  have hratio (ω : IΩ P T) (_hω : 0 < q ω) :
      fiberMass (fun _ => unif P m)
          (fun v => (pencilLabel tag P T v, pointLab P T v))
          (pencilLabel tag P T ω, pointLab P T ω) /
        fiberMass (fun _ => unif P m) (pointLab P T) (pointLab P T ω) =
          (r : ℝ) / m := by
    rw [pencil_point_fiber_mass tag, point_fiber_mass hT]
    obtain ⟨hx, hl⟩ := mem_incPairs.mp ω.2
    rw [hpop _ hx _ hl]
    field_simp
  have h := conditional_bounds_of_original_ratio (fun _ => unif P m) q
    (fun _ => hu.le) hq (sum_unif hP hm hT) hqsum hK (div_pos hrpos hmpos)
    hdom (pointLab P T) (pencilLabel tag P T) hratio
  rw [Real.log_div hrpos.ne' hmpos.ne'] at h
  constructor <;> linarith only [h.1, h.2]

/-- Refining a retained tube costs the true original pencil increment
and only one log K, rather than an ambient entropy-continuity error. -/
theorem dominated_pencil_information_increment {J L : Type*} [DecidableEq J] [DecidableEq L]
    {P : Finset Plane} {T : Plane → Finset Plane} {m rC rF : ℕ}
    [Nonempty (IΩ P T)] (hP : P.Nonempty) (hm : 0 < m)
    (hC : 0 < rC) (hF : 0 < rF) (hT : ∀ x ∈ P, (T x).card = m)
    (coarse : Plane → J) (fine : Plane → L) (f : L → J)
    (hf : ∀ l, coarse l = f (fine l))
    (hpopC : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => coarse v = coarse l)).card = rC)
    (hpopF : ∀ x ∈ P, ∀ l ∈ T x,
      ((T x).filter (fun v => fine v = fine l)).card = rF)
    (q : IΩ P T → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hqsum : ∑ ω, q ω = 1)
    {K : ℝ} (hK : 0 < K) (hdom : ∀ ω, q ω ≤ K * unif P m) :
    conditional (tableMeasure q) (pencilLabel fine P T) (pencilLabel coarse P T) -
        (Real.log (rC : ℝ) - Real.log (rF : ℝ)) - Real.log K ≤
      information (tableMeasure q) (pointLab P T) (pencilLabel fine P T)
        (pencilLabel coarse P T) := by
  letI := tableMeasure_probability q hq hqsum
  have hfine := dominated_pencil_prefix_entropy hP hm hF hT fine hpopF q hq hqsum hK hdom
  have hcoarse := dominated_pencil_prefix_entropy hP hm hC hT coarse hpopC q hq hqsum hK hdom
  have h := information_refinement_ge_of_bounds (tableMeasure q) (pointLab P T)
    (pencilLabel coarse P T) (pencilLabel fine P T) Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (pencilLabel coarse P T)
    (pencilLabel_refines fine coarse f hf) hfine.2 hcoarse.1
  linarith only [h]

end Submission.Obl.br3_ren_wang.ConditionalPrefixEntropy
