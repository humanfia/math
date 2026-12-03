# `erdos_197`: Disproof of Erdős Problem #197

Can `ℕ` be partitioned into two sets, each of which can be enumerated (permuted) so that it contains
no monotone three-term arithmetic progression in the order of enumeration? **The answer is no.**

- Problem ID: `erdos_197`
- Target theorem: `erdos_197` (in `Challenge.lean`, corresponding to `Erdos197.not_exists_isCompl_and_not_hasMonotoneAP_three` in `reference/blueprint/Enumeration.lean.txt`)
- Definitions: `ChallengeDeps.lean` (`List.IsAPOfLengthWith`, `List.IsAPOfLength`, `HasMonotoneAP`, copied verbatim from `google-deepmind/formal-conjectures` commit `f606af1`)
- Pre-formalized library: `Submission/Erdos197/` (**94 zero-sorry modules**, **1,339 declarations**, all compiling cleanly on Lean `v4.36.0`)
- Reference materials: `reference/proof.md`, `reference/corrections.md`, `reference/blueprint/*.lean.txt`, `reference/STATUS.md`, `reference/DEADENDS.md`, and `reference/proofs/*.md` (145 detailed proof notes)

---

## 1. The Target Statement

In `Challenge.lean`:

```lean
import Mathlib
import ChallengeDeps

/-- **Erdős Problem #197 (Disproof: no partition of ℕ avoids monotone 3-APs under both enumerations).**
Can `ℕ` be partitioned into two sets, each of which can be enumerated (permuted) so that it contains
no monotone three-term arithmetic progression in the order of enumeration? The answer is no. -/
theorem erdos_197 :
    ¬ ∃ left right : Set ℕ, IsCompl left right ∧
      (∃ enumerateLeft : ℕ ≃ left, ¬ HasMonotoneAP (Subtype.val ∘ enumerateLeft) 3) ∧
      (∃ enumerateRight : ℕ ≃ right, ¬ HasMonotoneAP (Subtype.val ∘ enumerateRight) 3) := by
  sorry
```

In `ChallengeDeps.lean` (re-exported by `Submission.Erdos197.Analysis.Combinatorics.ArithmeticProgression.Defs`):

```lean
@[expose]
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

@[expose]
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

@[expose]
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)
```

---

## 2. Overview of the Proof (`reference/proof.md` & `reference/corrections.md`)

`reference/proof.md` gives a complete 11-section disproof showing that no partition of `ℕ_{>0}`
(`Set.Ioi 0`) into two sets admits enumerations of both sets avoiding monotone 3-term arithmetic
progressions (`HasMonotoneThreeTermAP`); deleting `0` and reindexing via
`Submission.Erdos197.Analysis.Order.Enumeration.exists_equiv_strictMono_reindex_of_image_subset_range`
transfers this immediately to partitions `IsCompl left right` of `ℕ`.

### Progress Summary by Section of `reference/proof.md`

| Section of `reference/proof.md` | Status | Formalized Modules in `Submission/Erdos197/` | Remaining Open Blueprint Target(s) |
|---|---|---|---|
| **Discrete reduction**: AP correspondence, index order, reindexing, adjacent anchors | **Formalized (100%)** | `Enumeration`, `IndexOrder`, `Anchors`, `ProgressionRestrictions`, `Reflection`, `Order.Enumeration` | Headline glue in `reference/blueprint/Enumeration.lean.txt` |
| **§1 Limits of the enumerations**: cyclic Fourier extraction, phase rate dichotomy, compact phase group, rank limits, full phase model | **Formalized (100%)** | 26 modules in `Analysis/Fourier/*`, `RankLimits`, `RankedArrayLimits`, `RankLabel`, `RankLabelLimits`, `EnumerationPhaseModel`, `EnumerationPhaseLimit`, `ConditionalRanks` | Convenience wrapper `exists_isFull` in `reference/blueprint/FullModel.lean.txt` |
| **§2 Tests on lower-dimensional sections**: independent reflection rule, real-section rank rule, flow-line transfer, interval rank constancy | **Formalized (100%)** | `Group.SectionReflection`, `RealSections`, `FlowSections`, `IntervalRank`, `RankIntervalPacking`, `Group.RankAtomicity`, `Group.RankDensity`, `Group.RankNormalization` | Countability helper `ae_mem_countable_of_ae_not_isStrictlyBetween` / `ae_mem_of_ae_same_class_reflection` (`reference/blueprint/RealSections.lean.txt`) |
| **§3 Anchors and wide annuli**: tail shift-orbit closure, phase doubling, moving-anchor inequality, pure-band exclusion, uniform lower density on wide annuli | **Formalized (100%)** | `AnchorDensity`, `PhaseDoubling`, `ShiftOrbit`, `AffineTransport`, `MovingAnchors`, `PureBands`, `AnnulusDensity`, `RankedAnnulusDensity`, `UniformAnnulusDensity` | None (all §3 main theorems are proved; Note: `exists_pos_eventually_le_annulusProportion_affine_preimage` replaces the Bohr-window variant, see `reference/corrections.md` line 199) |
| **§4 Two common ranks on ordinary residues**: factorial residue filtration, martingale fiber density, common-rank obstruction | **Partly formalized** (prerequisites proved) | `OrdinaryResidues`, `OrdinaryResidueDensity`, `CommonRanks`, `Measure.PartitionDensity` | `ordinaryHaar_commonRankPhases_inter_eq_zero` (`reference/blueprint/ResidueSections.lean.txt`) |
| **§5 Angular rank components**: support bound `≤ 1/2`, middle-third doubling recursion, half-arc character on equality | **Formalized (100%)** | `Group.RankSupport` (`measure_le_half_of_ae_rank_reflection_on_flow`), `Group.DoublingInterval` (`eq_middle_third_of_ae_indicator_add_double_eq`) | None (`measure_le_half_of_ae_rank_reflection_on_flow` is completely proved!) |
| **§6 Linked real sections**: opposite-colour weight sum along shift orbit closure, linked rank stability near 0 | **Partly formalized** (shift-orbit weight bounds proved) | `AffineTransport` (`ae_phaseWeight_add_le_one_of_phaseRank_lt_of_ae_mem_shiftOrbitClosure`, `ae_phaseWeight_add_ge_one_opposite_of_ae_mem_shiftOrbitClosure`), `ShiftOrbit` | `exists_constantRankOn_Ioo_zero_of_weight_add_ge_one` (`reference/blueprint/SectionGeometry.lean.txt`) |
| **§7 Maximal rank stability**: dilation accumulation, descendants, common descendant of a chain, stability-maximal model, positive conditional joint stability | **Open** | Supporting diagonal/subsequence tools in `Topology.Order.Filter.Diagonal`, `EnumerationPhaseLimit` | `Descendants.lean.txt`, `FullModel.lean.txt` (`exists_full_stability_maximal`), `ResidueSections.lean.txt` (`ae_pos_conditional_joint_stability`) |
| **§8 Stationary half-arcs are impossible**: half-arc character carry and moving-anchor contradiction on a wide band | **Open** | `Group.RankSupport` (`halfArc`, `isOpen_halfArc`, `measure_halfArc`), `MovingAnchors`, `RankedArrays` | `not_exists_stationary_halfArc` (`reference/blueprint/AffineTransport.lean.txt`) |
| **§9 Half-arcs at almost every layer**: affine cut equation across real layers and reduction to §8 | **Open** | `Group.RankSupport` (`measure_le_half_of_ae_rank_reflection_on_flow`), `FlowSections` | `ordinaryHaar_ae_not_hasAngularCommonRank_eq_zero` (`reference/blueprint/LayerRanks.lean.txt`) |
| **§10 Logarithmic means on real rank intervals**: `intervalDouble`, logarithmic integral inequality on maximal constant-rank intervals, layer weight bound `≤ 1/2` | **Open** | `IntervalRank`, `RealSections` | `integral_div_nonpos_of_ae_add_comp_intervalDouble_nonpos` (`RealSections.lean.txt`), `integral_weight_sub_half_div_neg_of_maximal_constantRankOn` (`SectionGeometry.lean.txt`), `ae_ordinaryWeight_le_half_of_not_hasCommonRankNeighbourhood` (`LayerRanks.lean.txt`) |
| **§11 A dilation-invariant average**: extreme ergodic invariant measure, retained dilation states, three-case dilation average contradiction `not_isFull_of_stability_maximal` | **Partly formalized** (ergodic measure existence proved) | `Analysis.Dynamics.Ergodic.InvariantMeasure` (`exists_ergodic_probabilityMeasure_of_continuous`) | `ae_eq_zero_of_measurePreserving_of_ae_comp_eq_two_mul` (`InvariantMeans.lean.txt`), `RetainedWidths.lean.txt` (`not_isFull_of_stability_maximal`) |

---

## 3. Using `Submission.Erdos197` in Proofs and `lot lib add` in Splits

### Importing `Submission.Erdos197` in Proof Files
All 94 modules live under `Submission/Erdos197/` in `namespace Erdos197` (or Mathlib namespaces for
general measure/Fourier lemmas).
- Import individual modules you need, e.g.:
  ```lean
  import Submission.Erdos197.Analysis.Combinatorics.ArithmeticProgression.Enumeration
  import Submission.Erdos197.Analysis.Combinatorics.ArithmeticProgression.UniformAnnulusDensity
  import Submission.Erdos197.Analysis.MeasureTheory.Group.RankSupport
  ```
  (Or `import Submission.Erdos197` to import all 94 modules at once.)
- Note that `Submission/Erdos197/` files use Lean 4's `module` system (`module`, `public import`,
  `public section`, `@[expose]`). Both `module` files and ordinary non-`module` files (like
  `Submission.lean` or `Submission/Obl/*.lean`) can `import Submission.Erdos197.<Module>` directly.
- `Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/Defs.lean` has
  `public import ChallengeDeps`, so `List.IsAPOfLengthWith`, `List.IsAPOfLength`, and
  `HasMonotoneAP` in `Submission.Erdos197` are the **exact same declarations** as in `ChallengeDeps`.

### Exposing Definitions for Child Statements in `lot split` via `lot lib add`
When `check.sh <node_id>` checks a child obligation of `lot split`, it elaborates `NodeChallenge.lean`
with only:
1. `import Mathlib`
2. `import ChallengeDeps` (from `imports.txt`)
3. `import Submission.Lib.<Name>` for up to 16 modules listed in the child's `lib_imports` field.

**Crucial rule of `check.sh` / `lotcheck.py`**: The import closure of `NodeChallenge.lean` must NOT
reach `Submission.Erdos197.*` directly unless those definitions are in `Submission.Lib.*` modules
that themselves only import `Mathlib`, `ChallengeDeps`, `LeanPool.*`, and other `Submission.Lib.*`
modules!
Therefore, when decomposing `erdos_197` via `lot split`:
- Either state child obligations directly in terms of `Mathlib` and `ChallengeDeps` types (for
  example, the analytical lemmas on `RealSections` or `InvariantMeans` such as
  `integral_div_nonpos_of_ae_add_comp_intervalDouble_nonpos`,
  `ae_eq_zero_of_measurePreserving_of_ae_comp_eq_two_mul`,
  `not_map_two_mul_eq_of_ae_pos`, or `exists_monotone_three_term_ap_of_partition_Ioi` use only
  standard `Mathlib` / `ChallengeDeps` types!), **OR**
- Use `lot lib add` to place shared definitions (`HasMonotoneThreeTermAP`, `IsEnumerationPartition`,
  `PhaseProduct`, `phaseCharacter`, `projectPhase`, `EnumerationPhaseModel`, `RankLabel`, `halfArc`,
  `IsExtremalOrConstant`, `RankSection`, etc.) into a self-contained `Submission/Lib/Defs.lean`
  module (importing only `Mathlib` and `ChallengeDeps`), and bridge or re-export them in
  `Submission/Erdos197/` so that child nodes can reference `Submission.Lib.Defs` in `lib_imports`!

---

## 4. Reference Materials in `reference/` (Protected, Inside Workspace)

All reference documents are included directly in your checkout under `reference/`:

1. **`reference/proof.md`**: The complete 11-section natural-language disproof of Erdős Problem #197
   (identical to `FINAL.md` from the research archive).
2. **`reference/corrections.md`**: Essential engineering notes where the Lean formalization in
   `Submission/Erdos197/` refined or departed from `reference/proof.md` (§1 drift adjustment vs.
   `HasPhaseRateDichotomy`, concrete phase subgroup, cyclic modulus `⌈L N_j⌉ + 1`, continuous real
   cutoff removal, §2 product Haar flow transfer, §2–§5 finite-grid rank atomicity and stabilizer
   quotient character, §3 weighted exponential affine pushforward and moving-anchor array
   extraction, §4 error budget `18η` per edge, §11 Krein–Milman extreme invariant measure).
3. **`reference/blueprint/*.lean.txt`**: The 15 blueprint files showing the planned Lean 4 signatures
   and decomposition across the entire proof:
   - `ArithmeticProgression.lean.txt` — Formal-Conjectures AP definitions (already in `ChallengeDeps.lean`)
   - `Enumeration.lean.txt` — Discrete reductions and headline theorems (`not_exists_isCompl_and_not_hasMonotoneAP_three`, `exists_monotone_three_term_ap_of_partition_Ioi`, `exists_monotone_three_term_ap_of_isCompl`)
   - `PhaseLimits.lean.txt` — §1 Fourier correlation limit (proved in `ProgressionCorrelationLimit.lean`)
   - `RealSections.lean.txt` — §2 & §10 1D real reflection lemmas (`ae_eq_const_of_ae_reflection_rank` proved in `IntervalRank.lean`; `intervalDouble`, `integral_div_nonpos_of_ae_add_comp_intervalDouble_nonpos`, `not_map_two_mul_eq_of_ae_pos` open)
   - `RankLaws.lean.txt` — §1 Ranked enumeration limits (proved in `RankLimits.lean`, `RankedArrayLimits.lean`)
   - `Descendants.lean.txt` — §1 & §7 `EnumerationPhaseModel`, `IsPhaseFactor`, `IsDilationAccumulation`, `IsDescendant`, `stabilityMass`, `exists_stability_maximal`
   - `FullModel.lean.txt` — §1 & §7 `RankLabel`, `CountsProgressions`, `IsFull`, `phaseWeight`, `phaseRank` (proved in `RankLabel.lean`, `EnumerationPhaseLimit.lean`, `ConditionalRanks.lean`), and full descendant / stability-maximal existence (`exists_full_stability_maximal` open)
   - `SectionGeometry.lean.txt` — §5, §6, §10 `halfArc`, `IsExtremalOrConstant`, `measure_le_half_of_ae_rank_reflection_on_flow` (proved in `Group/RankSupport.lean` and `Group/SectionReflection.lean`), plus `RankSection` lemmas `exists_constantRankOn_Ioo_zero_of_weight_add_ge_one` (§6) and `integral_weight_sub_half_div_neg_of_maximal_constantRankOn` (§10)
   - `SectionTests.lean.txt` — §2 Section and flow reflection rules (proved in `Group/SectionReflection.lean`, `RealSections.lean`, `FlowSections.lean`)
   - `RankedArrays.lean.txt` — §3 Moving-anchor array extraction (proved in `RankedArrays.lean`, `MovingAnchors.lean`)
   - `ResidueSections.lean.txt` — §3, §4, §7 `annulusProportion` and `exists_pos_eventually_le_annulusProportion` (proved in `AnnulusDensity.lean`, `UniformAnnulusDensity.lean`), `commonRankPhases` (defined in `CommonRanks.lean`), plus open theorems `ordinaryHaar_commonRankPhases_inter_eq_zero` (§4) and `ae_pos_conditional_joint_stability` (§7)
   - `AffineTransport.lean.txt` — §3, §6, §8 `shiftOrbitClosure` and `ae_phaseWeight_add_le_one_of_phaseRank_lt` (proved in `ShiftOrbit.lean`, `AffineTransport.lean`), plus open theorem `not_exists_stationary_halfArc` (§8)
   - `LayerRanks.lean.txt` — §9 & §10 `ordinaryColourLaw`, `ordinaryWeight`, `HasAngularCommonRank`, `HasCommonRankNeighbourhood`, `ordinaryHaar_ae_not_hasAngularCommonRank_eq_zero` (§9), `ae_ordinaryWeight_le_half_of_not_hasCommonRankNeighbourhood` (§10)
   - `InvariantMeans.lean.txt` — §11 `exists_ergodic_probabilityMeasure_of_continuous` (proved in `Dynamics/Ergodic/InvariantMeasure.lean`) and `ae_eq_zero_of_measurePreserving_of_ae_comp_eq_two_mul` (open)
   - `RetainedWidths.lean.txt` — §11 Retained dilation dynamical system, `exists_ergodic_retainedDilation`, `exists_one_common_rank_residues`, `exists_retainedHalfArc_complement`, `exists_measurable_positive_width_doubles`, and the final contradiction `not_isFull_of_stability_maximal`
4. **`reference/STATUS.md` & `reference/DEADENDS.md`**: Chronological research log, dependency audit,
   and counterexamples to naive intermediate statements (e.g., 5-point disconnected group example,
   solenoid examples, 1D two-rank real-line example).
5. **`reference/proofs/*.md`**: 145 self-contained mathematical notes detailing the sub-arguments of
   each section.

---

## 5. Detailed Guide to the 94 Proved Modules in `Submission/Erdos197/`

### A. Problem-Specific Combinatorics & Phase Models (`Submission/Erdos197/Analysis/Combinatorics/ArithmeticProgression/`)

| Module (`Submission.Erdos197.Analysis.Combinatorics.ArithmeticProgression.*`) | Key Proved Declarations | Section / Role |
|---|---|---|
| `Defs` | Re-exports `List.IsAPOfLengthWith`, `List.IsAPOfLength`, `HasMonotoneAP` from `ChallengeDeps` | Base definitions |
| `Enumeration` | `IsEnumerationPartition`, `IsEnumerationPartition.swap`, `HasMonotoneThreeTermAP`, `hasMonotoneAP_three_iff_of_injective` | Equivalence between `HasMonotoneAP · 3` and `HasMonotoneThreeTermAP` |
| `IndexOrder` | `lt_index_of_progression_of_not_hasMonotoneThreeTermAP`, `hasMonotoneThreeTermAP_of_range_eq_Ici` | Reflection index order rule; one colour cannot cover a tail `[start, ∞)` |
| `Anchors` | `exists_adjacent_mem_of_isCompl_of_not_hasMonotoneThreeTermAP`, `exists_adjacent_mem_affine_of_disjoint_of_not_hasMonotoneThreeTermAP` | Existence of consecutive integers `a, a+1` of each colour (and in affine progressions) |
| `ProgressionRestrictions` | `hasMonotoneThreeTermAP_of_affine_reindex`, `IsEnumerationPartition.exists_affine_reindex` | Restricting an enumeration partition to an arithmetic progression `step * n + offset` |
| `Reflection` | `compare_add_eq_compare_add_one_of_odd_of_reflection` | Discrete reflection comparison lemma |
| `RankLimits` | `RankedPhase`, `enumerationRank`, `HasRankedArrayLimit`, `HasRankedEnumerationLimit`, `rankedColourMarginal`, `exists_subsequence_tendsto_rankedFiniteMeasure`, `map_fst_eq_prod_expMeasure_of_tendsto_rankedFiniteMeasure`, `rankedColourMarginal_eq_restrict_of_tendsto_rankedFiniteMeasure` | §1 Exponentially weighted empirical rank measures and their weak limits |
| `RankedArrayLimits` | `exists_subsequence_ranked_array_limit`, `exists_subsequence_ranked_enumeration_limit`, `exists_ranked_enumeration_limit` | §1 Extracting subsequential ranked limits with Haar base and uniform colour marginals |
| `RankLabel` | `RankLabel`, `RankLabel.set`, `RankLabel.entryWeight`, `RankLabel.density`, `measure_frontier_set_eq_zero` | §1 Rational real-band and rank-bin test rectangles |
| `RankLabelLimits` | `tendsto_sum_entryWeight`, `ae_eq_indicator_density_of_tendsto_rankedFiniteMeasure` | §1 Identifying Fourier label densities with Radon–Nikodym derivatives of `model.law` |
| `EnumerationPhaseModel` | `EnumerationPhaseModel`, `EnumerationPhaseModel.Realizes` | §1 Core structure bundling scale, frequencies, closed phase subgroup, shift, Haar measure, ranked law, and ordinary residue coordinates |
| `EnumerationPhaseLimit` | `CountsArrayProgressions`, `CountsProgressions`, `IsFull`, `exists_rankedArrayLimit_counts_preserving_coordinates`, `exists_isFull_preserving_coordinates` | §1 Existence of full phase models (`IsFull`) with dyadic scales, roots of characters on `model.group`, and 3-term progression integral limits |
| `ConditionalRanks` | `phaseColourLaw`, `phaseWeight`, `phaseRank`, `ae_phaseWeight_false_add_phaseWeight_true_eq_one`, `ae_condKernel_eq_dirac_and_not_mem_uIoo_of_isFull`, `ae_phaseRank_ne` | §1 Point-mass (`Measure.dirac`) conditional rank kernels and a.e. avoidance of `phaseRank middle ∈ uIoo (phaseRank first) (phaseRank last)` |
| `RealSections` | `HasRealSectionRankRule`, `hasRealSectionRankRule_of_rankedLaw`, `hasRealSectionRankRule_of_isFull`, `exists_measurable_phaseRank_of_pure_band` | §2 Transferring independent progression avoidance to a.e. 1D real section `IsExtremalOrConstant` |
| `FlowSections` | `ae_isExtremalOrConstant_on_phase_translates_of_isFull`, `ae_isExtremalOrConstant_on_addHom_of_isFull`, `ae_isExtremalOrConstant_on_flow_of_isFull` | §2 Transferring independent progression avoidance to 1D phase flows `t ↦ phase + flow t` |
| `IntervalRank` | `ae_eq_const_of_ae_reflection_rank` | §2 A measurable function on `Ioo left right` satisfying `IsExtremalOrConstant` on reflected triples is a.e. constant |
| `RankIntervalPacking` | `pairwise_disjoint_rankIntervals_of_reflection` | §2–§5 Disjointness of odd-stride rank intervals on finite grids |
| `AnchorDensity` | `closure_range_nsmul_enumeration_tail_eq_of_not_hasMonotoneThreeTermAP` | §3 In any model realizing an AP-free partition, the tail multiples of each colour are dense in `shiftOrbitClosure` |
| `PhaseDoubling` | `halfPhase`, `doublePoint`, `anchorAffine`, `half_smul_map_two_nsmul_haar`, `image_two_nsmul_group`, `quasiMeasurePreserving_anchorAffine` | §3 Phase doubling `x ↦ 2 • x` on `model.group`, parity cosets, and quasi-measure-preserving affine anchor maps |
| `ShiftOrbit` | `shiftOrbitClosure`, `shiftOrbitClosure_subset_group`, `ae_phaseWeight_add_le_one_of_phaseRank_lt_of_mem_shiftOrbitClosure_of_forall_anchor` | §3 Orbit closure of `model.shift` and extension of fixed-anchor inequalities to the closure |
| `AffineTransport` | `ae_phaseWeight_add_le_one_of_phaseRank_lt_at_anchor`, `ae_phaseWeight_add_le_one_of_phaseRank_lt_of_mem_shiftOrbitClosure`, `ae_phaseWeight_add_le_one_of_phaseRank_lt_of_ae_mem_shiftOrbitClosure`, `ae_phaseWeight_add_ge_one_opposite_of_ae_mem_shiftOrbitClosure` | §3 & §6 Fixed-anchor rank/weight inequality `phaseRank c source < phaseRank c target → phaseWeight c source + phaseWeight c target ≤ 1` and opposite-colour lower bound `≥ 1` |
| `MovingAnchors` | `HasMovingAnchorInequality`, `hasMovingAnchorInequality_of_rankedArrayLimit` | §3 Moving-anchor inequality `1 < w(x, ξ) + w(2x, 2ξ - α) → r(2x, 2ξ - α) ≤ r(x, ξ)` |
| `RankedArrays` | `torsion_and_haar_balance_of_hasRankedArrayLimit`, `exists_rankedArrayLimit_with_adjacentAnchors` | §3 Extracting a ranked array limit along adjacent anchors `a_j, a_j + 1` with `HasMovingAnchorInequality` at both `phase` and `phase + model.shift` |
| `PureBands` | `false_of_pure_band_of_hasMovingAnchorInequality` | §3 Contradiction from a pure band of ratio `> 2` (`2 * lower < upper`) under `HasMovingAnchorInequality` at `phase` and `phase + model.shift` |
| `AnnulusDensity` | `annulusProportion`, `adjacentAnchorPrefixSize`, `exists_annulusArray_with_adjacentAnchors_of_not_uniform` | §3 Constructing a counterexample array of enumerations with early adjacent anchors if uniform annulus density fails |
| `RankedAnnulusDensity` | `rankedLaw_colour_realBand_eq_zero_of_annulusProportion_tendsto_zero` | §3 Vanishing `annulusProportion` forces zero mass in `model.law` on the open real band |
| `UniformAnnulusDensity` | `exists_pos_eventually_le_annulusProportion`, `exists_pos_eventually_le_annulusProportion_affine_preimage` | §3 Uniform positive lower bound on `annulusProportion` for every wide annulus `2 * lower < upper` and every affine slice |
| `OrdinaryResidues` | `Realizes.exists_ordinaryResidueProjections`, `Realizes.exists_factorialOrdinaryResidueFiltration`, `comap_ordinaryProjection_eq_generateFrom_residueFibres` | §4 Homomorphisms `model.group →+ ZMod (m + 1)` for ordinary residue coordinates and factorial filtration `m = k! - 1` |
| `OrdinaryResidueDensity` | `Realizes.exists_ae_tendsto_ordinaryResidueDensity`, `Realizes.exists_ae_mem_forall_one_sub_lt_ordinaryResidueDensity_comap_haar` | §4 Martingale convergence of relative Haar density on factorial residue cells `residue (k! - 1) ⁻¹' {c}` |
| `CommonRanks` | `bandColourLaw`, `commonRankPhases`, `ordinaryLaw`, `ordinaryHaar`, `Realizes.exists_measurable_commonRank` | §4 Measurable common-rank sets `commonRankPhases` and measurable rank representative |

### B. Supporting Fourier, Measure Theory, Group, Ergodic, and Topology Modules (`Submission/Erdos197/`)

- **Fourier & Cyclic Progression Extraction (`Analysis/Fourier/`)**: 26 modules implementing cyclic DFT, Parseval/trilinear bounds, Bohr/Fourier polynomial approximation, ranked frequency extraction, and positive real cutoff removal (`CyclicProgressionCount`, `PhaseEquidistribution`, `PhaseLabelLimits`, `PhaseLimits`, `PhaseModeEstimate`, `PhasePolynomial`, `ProgressionCorrelationLimit`, `ProgressionCountLimits`, `ProgressionCounts`, `ProgressionCutoffAssembly`, `ProgressionCutoffDensities`, `ProgressionCutoffLimit`, `ProgressionCutoffLimits`, `ProgressionCyclic`, `ProgressionFixedTests`, `ProgressionFourierComparison`, `ProgressionFourierTests`, `ProgressionIntegralEstimate`, `ProgressionIntegralLimits`, `ProgressionLimit`, `ProgressionRankedExtraction`, `ProgressionReflectionMeasure`, `ProgressionSampleLimit`, `ProgressionSpectra`, `ProgressionWeakTests`, `WeightedGeometricSum`).
- **Measure Theory on Groups & Section Geometry (`Analysis/MeasureTheory/Group/`)**:
  - `RankSupport`: `halfArc`, `isOpen_halfArc`, `measure_halfArc`, and the complete §5 theorem `measure_le_half_of_ae_rank_reflection_on_flow`.
  - `DoublingInterval`: `eq_middle_third_of_ae_indicator_add_double_eq` (middle-third characterization under interval doubling).
  - `SectionReflection`: `IsExtremalOrConstant`, `measurableSet_isExtremalOrConstant`, `ae_isExtremalOrConstant_of_ae_independent_reflection`.
  - `RankAtomicity`, `RankDensity`, `RankNormalization`: finite-grid proof that 1D reflection-avoiding ranks have atoms on every positive-measure support.
  - `AffineRank`, `ProgressionReflection`.
- **General Measure, Integration, Probability, Ergodic, and Topology Modules**:
  - `Analysis/Dynamics/Ergodic/InvariantMeasure`: `exists_ergodic_probabilityMeasure_of_continuous` (§11 Krylov–Bogoliubov + Krein–Milman ergodic invariant probability measure on a compact space).
  - `Analysis/Algebra/Group/Subgroup/Extension`: extending homomorphisms to divisible targets (`AddCircle`).
  - `Analysis/Order/Enumeration`: `exists_equiv_strictMono_reindex_of_image_subset_range`.
  - `Analysis/Probability/Distributions/Exponential` and `Analysis/Probability/Kernel/Dirac`.
  - `Analysis/MeasureTheory/Measure/*` (`FiniteMeasure`, `FiniteMeasureProd`, `Haar/Basic`, `Haar/Unique`, `Haar/VectorSpace`, `Map`, `OpenPos`, `PartitionDensity`, `Prod`, `RankOrder`, `Regular`, `Support`, `WeakDensityLimits`, `WeakRestriction`, `WithDensity`) and `Analysis/MeasureTheory/Integral/*` (`PowerSums`, `RiemannSum`, `Map`, `Prod`).
  - `Topology/Algebra/CountableCharacterGroup`, `Topology/Algebra/PhaseDrift`, `Topology/Instances/AddCircle/ZMod`, `Topology/Order/Filter/Diagonal`.

---

## 6. Detailed Roadmap for the Remaining Open Sections

### Step A: Headline Assembly (`reference/blueprint/Enumeration.lean.txt`)
Once `exists_full_stability_maximal` (§7) and `not_isFull_of_stability_maximal` (§11) are proved:
1. For any partition `left ∪ right = Set.Ioi 0` (`Disjoint left right`) with enumerations avoiding
   `HasMonotoneThreeTermAP`, construct `enumeration : Bool → ℕ → ℕ` satisfying
   `IsEnumerationPartition enumeration` (`cond colour (Subtype.val ∘ enumerateRight) (Subtype.val ∘ enumerateLeft)`).
2. Apply `exists_full_stability_maximal` to obtain a stability-maximal `model : EnumerationPhaseModel`
   with `model.IsFull enumeration`, contradicting `not_isFull_of_stability_maximal`. This proves
   `exists_monotone_three_term_ap_of_partition_Ioi`.
3. Given `IsCompl left right` on `ℕ`, restrict both enumerations to `Set.Ioi 0` by deleting `0`
   (using `exists_equiv_strictMono_reindex_of_image_subset_range` in
   `Submission.Erdos197.Analysis.Order.Enumeration`), apply `exists_monotone_three_term_ap_of_partition_Ioi`,
   and convert between `HasMonotoneThreeTermAP` and `HasMonotoneAP · 3` via
   `hasMonotoneAP_three_iff_of_injective` in `Submission.Erdos197.Analysis.Combinatorics.ArithmeticProgression.Enumeration`.

### Step B: §4 — Two Common Ranks on Ordinary Residues (`ordinaryHaar_commonRankPhases_inter_eq_zero`)
- **Target**: `EnumerationPhaseModel.ordinaryHaar_commonRankPhases_inter_eq_zero` in `reference/blueprint/ResidueSections.lean.txt`.
- **References**:
  - `reference/proof.md` §4 (lines 91–137)
  - `reference/corrections.md` ("Two common ranks on ordinary residues (§4, not yet formalized)", lines 201–217)
  - `reference/proofs/common-ranks-on-measurable-residue-sets.md`
  - `reference/proofs/bounded-positive-anchor-sums.md`
  - `reference/proofs/positive-shift-paths-for-anchor-collisions.md`
- **What is already in `Submission/Erdos197/`**:
  - `OrdinaryResidues.lean`: factorial filtration `residue (k! - 1) : model.group →+ ZMod (k! )`.
  - `OrdinaryResidueDensity.lean`: `Realizes.exists_ae_mem_forall_one_sub_lt_ordinaryResidueDensity_comap_haar` (finding a factorial stage `m = k!` and a residue cell where the intersection of the two common-rank sets has relative Haar density `> 1 - η`, and the empirical rank-bin concentrations hold).
  - `CommonRanks.lean`: `Realizes.exists_measurable_commonRank` (extracting measurable common rank functions on `commonRankPhases`).
  - `UniformAnnulusDensity.lean`: `exists_pos_eventually_le_annulusProportion_affine_preimage` (supplying uniform lower asymptotic density on every residue class mod `m`).

### Step C: §6 — Linked Real Sections (`exists_constantRankOn_Ioo_zero_of_weight_add_ge_one`)
- **Target**: `RankSection.exists_constantRankOn_Ioo_zero_of_weight_add_ge_one` in `reference/blueprint/SectionGeometry.lean.txt`.
- **References**:
  - `reference/proof.md` §6 (lines 173–206)
  - `reference/proofs/linked-real-rank-components.md`
  - `reference/proofs/dense-ordinary-support-by-linked-sections.md`
  - `reference/proofs/dense-real-support-on-ordinary-residues.md`
- **Mathematical content**: Purely 1D real-analysis / measure-theory lemma on a pair of `RankSection`s (`left`, `right`) satisfying `HasComplementaryWeights`, `HasReflectionInequality`, and `hpureRank` with `1 ≤ left.weight cL x + right.weight cR x` a.e. on `(0, ∞)`. If either profile has a pure open interval `Ioo lower upper`, boundary reflection strips transfer between `left` and `right` and force `left.IsConstantRankOn cL (Ioo 0 upper)` or `right.IsConstantRankOn cR (Ioo 0 upper)` on an initial interval `(0, upper)`.

### Step D: §7 — Maximal Rank Stability & Positive Conditional Joint Stability
- **Targets**:
  - `exists_full_descendant_of_isDilationAccumulation`, `exists_full_common_descendant`, `exists_full_stability_maximal` in `reference/blueprint/FullModel.lean.txt` and `reference/blueprint/Descendants.lean.txt`.
  - `ae_pos_conditional_joint_stability` in `reference/blueprint/ResidueSections.lean.txt`.
- **References**:
  - `reference/proof.md` §7 (lines 207–230)
  - `reference/corrections.md` §1 (lines 18–27 on verifying `HasPhaseRateDichotomy` for dilations and diagonal common descendants)
  - `reference/proofs/maximal-real-rank-stability.md`
  - `reference/proofs/inclusive-maximality-and-joint-stability.md`
  - `reference/proofs/joint-stability-at-ordinary-residues.md`
  - `reference/proofs/stable-phase-ranks-after-rescaling.md`
  - `reference/proofs/swapped-reflections-in-recurrent-profiles.md`

### Step E: §8 & §9 — Stationary Half-Arcs and Layer Half-Arcs
- **Targets**:
  - `not_exists_stationary_halfArc` in `reference/blueprint/AffineTransport.lean.txt` (§8).
  - `ordinaryHaar_ae_not_hasAngularCommonRank_eq_zero` in `reference/blueprint/LayerRanks.lean.txt` (§9).
- **References**:
  - `reference/proof.md` §8 (lines 231–258) and §9 (lines 259–277)
  - `reference/proofs/half-angle-with-hidden-phases.md`
  - `reference/proofs/stationary-single-character-colours.md`
  - `reference/proofs/half-arcs-across-real-layers.md`
  - `reference/proofs/angular-layer-density-and-half-arcs.md`
- **What is already in `Submission/Erdos197/`**:
  - `measure_le_half_of_ae_rank_reflection_on_flow` in `Submission.Erdos197.Analysis.MeasureTheory.Group.RankSupport` already proves the entire §5 dichotomy (support measure `≤ 1/2`, and on equality a continuous surjective character mapping the support to `halfArc cut` with constant rank on each connected component).

### Step F: §10 — Logarithmic Means on Real Rank Intervals
- **Targets**:
  - `integral_div_nonpos_of_ae_add_comp_intervalDouble_nonpos` in `reference/blueprint/RealSections.lean.txt`.
  - `integral_weight_sub_half_div_neg_of_maximal_constantRankOn` in `reference/blueprint/SectionGeometry.lean.txt`.
  - `ae_ordinaryWeight_le_half_of_not_hasCommonRankNeighbourhood` in `reference/blueprint/LayerRanks.lean.txt`.
- **References**:
  - `reference/proof.md` §10 (lines 278–301)
  - `reference/proofs/logarithmic-means-on-real-rank-components.md`
  - `reference/proofs/angular-rank-component-means.md`

### Step G: §11 — Dilation-Invariant Average and Final Contradiction (`not_isFull_of_stability_maximal`)
- **Targets**:
  - `ae_eq_zero_of_measurePreserving_of_ae_comp_eq_two_mul` in `reference/blueprint/InvariantMeans.lean.txt` (and `not_map_two_mul_eq_of_ae_pos` in `reference/blueprint/RealSections.lean.txt`).
  - `exists_ergodic_retainedDilation`, `exists_one_common_rank_residues`, `exists_retainedHalfArc_complement`, `exists_measurable_positive_width_doubles`, and `not_isFull_of_stability_maximal` in `reference/blueprint/RetainedWidths.lean.txt`.
- **References**:
  - `reference/proof.md` §11 (lines 302–356)
  - `reference/corrections.md` §11 (lines 90–99)
  - `reference/proofs/dilation-average-ordinary-rank-obstruction.md`
  - `reference/proofs/half-arcs-visible-in-retained-phases.md`
  - `reference/proofs/rational-phase-rank-factor.md`
- **What is already in `Submission/Erdos197/`**:
  - `exists_ergodic_probabilityMeasure_of_continuous` in `Submission.Erdos197.Analysis.Dynamics.Ergodic.InvariantMeasure`.
