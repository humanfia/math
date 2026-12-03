/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/ConditionalBlockInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit 4f318fa8331db569ae5f96df32cb75d5695cb7c0.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConditionalBlockInformation.lean. All previous attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 8690ffb1ec3ec3377ca7f4b89b5c7094ac264d80.
Source: Submission/Obl/br3_transport_of_cap_bounds/ConditionalBlockInformation.lean.
Relocated into o080 PhysicalProfile; prior provenance retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CompleteFiberLaws
import Submission.Obl.br3_selected_profile_affine_block_laws.ProductDivergence
import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteBlockCore
import Submission.Lib.BR3ApertureCoherence.FiniteConditioning
import Submission.Lib.BR3ApertureCoherence.FiniteLawScores

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketScore (pushTable conditional_comp_push)
open Submission.Lib.BR3ApertureCoherence (information_partition_average conditional_partition_average)
open scoped Classical

variable {Ω J A B : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
  {np nl k : ℕ}

/-- The explicitly completed conditional sample laws give the accepted
information API's exact disintegration, including all null base cells. -/
lemma completeFiberLaw_information_joint (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (base : Ω → J) (ω : Ω) (j : J) :
    (@ite ℝ (base ω = j) (Classical.propDecidable (base ω = j)) (p ω) 0) =
      fiberMass p base j * completeFiberLaw p base j ω := by
  rw [information_fiberMass_eq_transport]
  have h := (completeFiberLaw_factor p hp base j ω).symm
  by_cases heq : base ω = j <;> simpa only [heq, ite_true, ite_false] using h

/-- The actual conditional coordinate-product divergence on a finite
point-label table, for any finite coordinate observations. -/
noncomputable def coordinateTableDivergence (p : Fin np → Fin nl → ℝ)
    (C : Fin k → Fin np → Fin nl → A) : ℝ :=
  observationDivergence (Function.uncurry p) (fun ω => (ω.2, fun j => C j ω.1 ω.2))
    (coordinateProductReference (Function.uncurry p) Prod.snd (fun j ω => C j ω.1 ω.2))

lemma coordinateTableDivergence_nonneg (p : Fin np → Fin nl → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : ∑ i, ∑ j, p i j = 1)
    (C : Fin k → Fin np → Fin nl → A) : 0 ≤ coordinateTableDivergence p C := by
  have hprob : ∑ ω, Function.uncurry p ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hp1
  exact observationDivergence_nonneg (Function.uncurry p) (fun ω : Fin np × Fin nl => hp ω.1 ω.2) hprob
    (fun ω => (ω.2, fun j => C j ω.1 ω.2))
    (coordinateProductReference (Function.uncurry p) Prod.snd (fun j ω => C j ω.1 ω.2))
    (coordinateProductReference_nonneg _ (fun ω : Fin np × Fin nl => hp ω.1 ω.2) _ _)
    (coordinateProductReference_total _ hprob _ _)
    (coordinateProductReference_ac _ (fun ω : Fin np × Fin nl => hp ω.1 ω.2) _ _)

lemma FiniteBlocks.blockPairDivergence_nonneg (p : Fin np → Fin nl → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hp1 : ∑ i, ∑ j, p i j = 1) :
    0 ≤ FiniteBlocks.blockPairDivergence p := by
  have hprob : ∑ ω, Function.uncurry p ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hp1
  exact observationDivergence_nonneg (Function.uncurry p) (fun ω : Fin np × Fin nl => hp ω.1 ω.2) hprob
    (fun ω => (ω.1, ω.2)) (pairProductReference (Function.uncurry p) Prod.fst Prod.snd)
    (pairProductReference_nonneg _ (fun ω : Fin np × Fin nl => hp ω.1 ω.2) _ _)
    (pairProductReference_total _ hprob _ _)
    (pairProductReference_ac _ (fun ω : Fin np × Fin nl => hp ω.1 ω.2) _ _)

lemma observationTransportTable_conditional (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (particle : Ω → Fin np) (label : Ω → Fin nl) (x : Fin np × Fin nl → A)
    (y : Fin np × Fin nl → B) :
    conditional (tableMeasure (Function.uncurry (observationTransportTable p particle label))) x y =
      conditional (tableMeasure p) (fun ω => x (particle ω, label ω))
        (fun ω => y (particle ω, label ω)) := by
  symm
  exact conditional_comp_push p hp (fun ω => (particle ω, label ω)) x y
    Measurable.of_discrete Measurable.of_discrete

/-- The ORIGINAL pushed pair's divergence is its information on the
original sample law. No coarse-cell mass appears in this equality. -/
theorem blockPairDivergence_observationTransportTable (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp1 : ∑ ω, p ω = 1) (particle : Ω → Fin np) (label : Ω → Fin nl) :
    FiniteBlocks.blockPairDivergence (observationTransportTable p particle label) =
      mutualInformation (tableMeasure p) particle label := by
  let q := observationTransportTable p particle label
  have hq := observationTransportTable_nonneg p hp particle label
  have hq1 := observationTransportTable_prob p hp1 particle label
  have hqp : ∑ ω, Function.uncurry q ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hq1
  unfold FiniteBlocks.blockPairDivergence
  rw [pairProductReference_divergence (Function.uncurry q) (fun ω => hq ω.1 ω.2) hqp]
  have hmutual : mutualInformation (tableMeasure (Function.uncurry q)) Prod.fst Prod.snd =
      Submission.Lib.BR3Transport.tableInformation q := by
    rw [Submission.Lib.BR3Transport.tableInformation_eq_sum q hq]
    exact mutual_product_table_eq q hq hq1
  rw [hmutual]
  exact Submission.Lib.BR3ApertureCoherence.tableInformation_pushTable p particle label hp hp1

/-- Pushing onto (point,label) preserves every actual coordinate
conditional entropy and hence the coordinate divergence exactly. -/
theorem coordinateTableDivergence_observationTransportTable
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (particle : Ω → Fin np) (label : Ω → Fin nl) (C : Fin k → Fin np → Fin nl → A) :
    coordinateTableDivergence (observationTransportTable p particle label) C =
      (∑ j, conditional (tableMeasure p) (fun ω => C j (particle ω) (label ω)) label) -
        conditional (tableMeasure p) (fun ω j => C j (particle ω) (label ω)) label := by
  let q := observationTransportTable p particle label
  have hq := observationTransportTable_nonneg p hp particle label
  have hq1 : ∑ ω, Function.uncurry q ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using
      observationTransportTable_prob p hp1 particle label
  unfold coordinateTableDivergence
  rw [coordinateProductReference_divergence (Function.uncurry q) (fun ω => hq ω.1 ω.2) hq1]
  have hs (j : Fin k) := observationTransportTable_conditional p hp particle label
    (fun u => C j u.1 u.2) (Prod.snd : Fin np × Fin nl → Fin nl)
  have ht := observationTransportTable_conditional p hp particle label
    (fun u j => C j u.1 u.2) (Prod.snd : Fin np × Fin nl → Fin nl)
  congr 1
  exact sum_congr rfl (fun j _ => hs j)

/-- The weighted conditional pair divergences are exactly the ORIGINAL
conditional information, with the whole original sample retained. -/
theorem blockPairDivergence_partition_average
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl) :
    (∑ e, fiberMass p base e * FiniteBlocks.blockPairDivergence
      (completeFiberTable p base particle label e)) =
      information (tableMeasure p) particle label base := by
  have hq := completeFiberLaw_nonneg p hp base
  have hq1 := completeFiberLaw_prob p hp1 base
  have hjoint := completeFiberLaw_information_joint p hp base
  have hmean := information_partition_average p base (fiberMass p base)
    (completeFiberLaw p base) hp hp1 hq hq1 hjoint particle label
  rw [hmean]
  apply sum_congr rfl
  intro e _
  rw [completeFiberTable, blockPairDivergence_observationTransportTable _ (hq e) (hq1 e)]

/-- Coordinate multiinformation is averaged over the selected base cell
AND its label. It is not assumed uniformly small on individual labels. -/
theorem coordinateTableDivergence_partition_average
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (base : Ω → J) (particle : Ω → Fin np) (label : Ω → Fin nl)
    (C : Fin k → Fin np → Fin nl → A) :
    (∑ e, fiberMass p base e * coordinateTableDivergence (completeFiberTable p base particle label e) C) =
      (∑ j, conditional (tableMeasure p) (fun ω => C j (particle ω) (label ω)) (fun ω => (base ω, label ω))) -
        conditional (tableMeasure p) (fun ω j => C j (particle ω) (label ω)) (fun ω => (base ω, label ω)) := by
  have hq := completeFiberLaw_nonneg p hp base
  have hq1 := completeFiberLaw_prob p hp1 base
  have hjoint := completeFiberLaw_information_joint p hp base
  have hpoint (e : J) := coordinateTableDivergence_observationTransportTable
    (completeFiberLaw p base e) (hq e) (hq1 e) particle label C
  have hs (j : Fin k) := (conditional_partition_average p base (fiberMass p base)
    (completeFiberLaw p base) hp hp1 hq hq1 hjoint (fun ω => C j (particle ω) (label ω)) label).symm
  have ht := (conditional_partition_average p base (fiberMass p base)
    (completeFiberLaw p base) hp hp1 hq hq1 hjoint (fun ω j => C j (particle ω) (label ω)) label).symm
  simp only [completeFiberTable, hpoint, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm]
  simp_rw [hs, ht]

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
