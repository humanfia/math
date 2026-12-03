/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.ProfileSelection

/-!
A slowly growing list of observations has simultaneous retained bins with
vanishing discarded mass and a deterministic subpower lower bound on every
retained part.  All finite choices precede the choice of a retained part or
any further law.
-/

namespace Submission.Lib.BR3Homogenization
namespace CountablePartitions

open Filter Topology Finset FiniteObservations ObservationHomogenization ProfileSelection
open scoped Classical

noncomputable def mesh (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem mesh_pos (k : ℕ) : 0 < mesh k := by unfold mesh; positivity

theorem mesh_tendsto : Tendsto mesh atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_mono (fun n : ℕ => by linarith : ∀ n : ℕ, (n : ℝ) ≤ (n : ℝ) + 1)
    tendsto_natCast_atTop_atTop

abbrev Tag (A : ℕ → ℝ) (k : ℕ) := Tags (fun j : Fin k => A j + 1) (mesh k)

noncomputable def binCount (A : ℕ → ℝ) (k : ℕ) : ℝ := Fintype.card (Tag A k)

theorem binCount_pos (A : ℕ → ℝ) (k : ℕ) : 0 < binCount A k := by
  have : Nonempty (Tag A k) := ⟨fun _ => 0⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

theorem binCount_eq (A : ℕ → ℝ) (k : ℕ) : binCount A k =
    (∏ j : Fin k, (⌊(A j + 1) / mesh k⌋₊ + 1) : ℕ) := by
  simp only [binCount, Tag, Tags, Fintype.card_pi, Fintype.card_fin]

variable {Ω : ℕ → Type*} {Parent Child : ℕ → ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n j, Fintype (Parent n j)] [∀ n j, Fintype (Child n j)]

abbrev StagePart (A e : ℕ → ℝ) (p : (n : ℕ) → Ω n → ℝ)
    (X : (n j : ℕ) → Ω n → Parent n j) (Y : (n j : ℕ) → Ω n → Child n j)
    (n k : ℕ) :=
  Part (e n) (p n) (fun j : Fin k => X n j) (fun j : Fin k => Y n j)
    (mesh k) (fun j : Fin k => A j + 1)

/-- The complete countable partition data, with one uniform envelope. -/
structure Partition (A e : ℕ → ℝ) (p : (n : ℕ) → Ω n → ℝ)
    (X : (n j : ℕ) → Ω n → Parent n j) (Y : (n j : ℕ) → Ω n → Child n j) where
  stage : ℕ → ℕ
  stage_tendsto : Tendsto stage atTop atTop
  parts : (n : ℕ) → Tag A (stage n) → StagePart A e p X Y n (stage n)
  kept : (n : ℕ) → Finset (Tag A (stage n))
  disjoint : ∀ n, Pairwise (fun z z' => Disjoint (parts n z).event (parts n z').event)
  mass_lower : ∀ n z, z ∈ kept n → mesh (stage n) / binCount A (stage n) ≤ (parts n z).mass
  mass_retained : ∀ n, 1 - 2 * mesh (stage n) ≤ ∑ z ∈ kept n, (parts n z).mass
  count_cost : ∀ n, Real.log (binCount A (stage n) / mesh (stage n)) /
    Real.log (1 / e n) ≤ mesh (stage n)

theorem exists_partition (A e : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j)
    (p : (n : ℕ) → Ω n → ℝ) (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (X : (n j : ℕ) → Ω n → Parent n j) (Y : (n j : ℕ) → Ω n → Child n j)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1)
    (he0 : Tendsto e atTop (𝓝 0))
    (hell : Tendsto (fun n => Real.log (1 / e n)) atTop atTop)
    (hcard : ∀ j, ∀ᶠ n in atTop, (Fintype.card (Child n j) : ℝ) ≤ e n ^ (-A j)) :
    Nonempty (Partition A e p X Y) := by
  classical
  let P : ℕ → ℕ → Prop := fun k n =>
    (∀ j : Fin k, (Fintype.card (Child n j) : ℝ) ≤ e n ^ (-A j)) ∧
      (k : ℝ) * e n ≤ mesh k ∧
      Real.log (binCount A k / mesh k) / Real.log (1 / e n) ≤ mesh k
  have hP (k : ℕ) : ∀ᶠ n in atTop, P k n := by
    have hc : ∀ᶠ n in atTop, ∀ j : Fin k,
        (Fintype.card (Child n j) : ℝ) ≤ e n ^ (-A j) :=
      eventually_all.mpr (fun j => hcard j)
    have he' : Tendsto (fun n => (k : ℝ) * e n) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul he0
    have hcost : Tendsto (fun n => Real.log (binCount A k / mesh k) /
        Real.log (1 / e n)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hell
    filter_upwards [hc, he'.eventually (eventually_lt_nhds (mesh_pos k)),
      hcost.eventually (eventually_lt_nhds (mesh_pos k))] with n hc hn hcost
    exact ⟨hc, hn.le, hcost.le⟩
  have hP0 (n : ℕ) : P 0 n := by
    refine ⟨fun j => Fin.elim0 j, ?_, ?_⟩
    · norm_num [mesh]
    · simp [binCount_eq, mesh]
  obtain ⟨stage, hstage, _, hstageP⟩ := exists_slow_stage_all P hP hP0
  have hparts (n : ℕ) : ∃ parts : Tag A (stage n) → StagePart A e p X Y n (stage n),
      ∃ Z : Finset (Tag A (stage n)),
        Pairwise (fun z z' => Disjoint (parts z).event (parts z').event) ∧
        (∀ z ∈ Z, mesh (stage n) / binCount A (stage n) ≤ (parts z).mass) ∧
        1 - 2 * mesh (stage n) ≤ ∑ z ∈ Z, (parts z).mass := by
    obtain ⟨parts, Z, hd, hm, hr⟩ := exists_parts (p n) (hp n) (hp1 n)
      (fun j : Fin (stage n) => X n j) (fun j : Fin (stage n) => Y n j)
      (fun j : Fin (stage n) => A j) (fun j => hA j)
      (he n) (he1 n) (mesh_pos _) zero_lt_one (mesh_pos _) (hstageP n).1
    refine ⟨parts, Z, hd, ?_, ?_⟩
    · simpa only [binCount_eq] using hm
    · have hsmall := (hstageP n).2.1
      simp only [Real.rpow_one, Fintype.card_fin] at hr
      linarith
  choose parts kept hd hm hr using hparts
  exact ⟨⟨stage, hstage, parts, kept, hd, hm, hr, fun n => (hstageP n).2.2⟩⟩

variable {A e : ℕ → ℝ} {p : (n : ℕ) → Ω n → ℝ}
  {X : (n j : ℕ) → Ω n → Parent n j} {Y : (n j : ℕ) → Ω n → Child n j}

omit [∀ n j, Fintype (Parent n j)] in
theorem Partition.part_mass_pos (P : Partition A e p X Y)
    (n : ℕ) (z : Tag A (P.stage n)) (hz : z ∈ P.kept n) : 0 < (P.parts n z).mass :=
  (div_pos (mesh_pos _) (binCount_pos _ _)).trans_le (P.mass_lower n z hz)

omit [∀ n j, Fintype (Parent n j)] in
theorem Partition.part_mass_le_one (P : Partition A e p X Y)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (n : ℕ) (z : Tag A (P.stage n)) : (P.parts n z).mass ≤ 1 := by
  change (∑ ω ∈ (P.parts n z).event, p n ω) ≤ 1
  exact (sum_le_univ_sum_of_nonneg (hp n)).trans_eq (hp1 n)

omit [∀ n j, Fintype (Parent n j)] in
theorem Partition.total_mass_le_one (P : Partition A e p X Y)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1) (n : ℕ) :
    (∑ z ∈ P.kept n, (P.parts n z).mass) ≤ 1 := by
  change (∑ z ∈ P.kept n, ∑ ω ∈ (P.parts n z).event, p n ω) ≤ 1
  rw [← sum_biUnion (fun z _ z' _ hne => P.disjoint n hne)]
  exact (sum_le_univ_sum_of_nonneg (hp n)).trans_eq (hp1 n)

theorem Partition.retained_mass_tendsto (P : Partition A e p X Y)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1) :
    Tendsto (fun n => ∑ z ∈ P.kept n, (P.parts n z).mass) atTop (𝓝 1) := by
  have hm := mesh_tendsto.comp P.stage_tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n => 1 - 2 * mesh (P.stage n)) (h := fun _ => 1)
    (by simpa only [Function.comp_def, mul_zero, sub_zero] using
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hm))
    tendsto_const_nhds P.mass_retained (P.total_mass_le_one hp hp1)

theorem Partition.eventually_kept_nonempty (P : Partition A e p X Y)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1) :
    ∀ᶠ n in atTop, (P.kept n).Nonempty := by
  have hpos := (P.retained_mass_tendsto hp hp1).eventually
    (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1))
  filter_upwards [hpos] with n hn
  by_contra hnot
  rw [not_nonempty_iff_eq_empty.mp hnot, sum_empty] at hn
  exact (lt_irrefl _ hn)

/-- Every selection from the retained parts has the same subpower mass
envelope; the estimate does not depend on which part was selected. -/
theorem Partition.selected_mass_cost (P : Partition A e p X Y)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1)
    (z : (n : ℕ) → Tag A (P.stage n)) (hz : ∀ n, z n ∈ P.kept n) :
    Tendsto (fun n => Real.log (1 / (P.parts n (z n)).mass) / Real.log (1 / e n))
      atTop (𝓝 0) := by
  have hpoint (n : ℕ) : 0 ≤ Real.log (1 / (P.parts n (z n)).mass) / Real.log (1 / e n) ∧
      Real.log (1 / (P.parts n (z n)).mass) / Real.log (1 / e n) ≤ mesh (P.stage n) := by
    have hm := P.part_mass_pos n (z n) (hz n)
    have hδ := div_pos (mesh_pos (P.stage n)) (binCount_pos A (P.stage n))
    have hell : 0 < Real.log (1 / e n) := Real.log_pos ((one_lt_div (he n)).mpr (he1 n))
    constructor
    · exact div_nonneg (Real.log_nonneg ((one_le_div₀ hm).mpr
        (P.part_mass_le_one hp hp1 n (z n)))) hell.le
    · have hinv := one_div_le_one_div_of_le hδ (P.mass_lower n (z n) (hz n))
      rw [one_div_div] at hinv
      exact (div_le_div_of_nonneg_right
        (Real.log_le_log (one_div_pos.mpr hm) hinv) hell.le).trans (P.count_cost n)
  exact squeeze_zero (fun n => (hpoint n).1) (fun n => (hpoint n).2)
    (mesh_tendsto.comp P.stage_tendsto)

end CountablePartitions
end Submission.Lib.BR3Homogenization
