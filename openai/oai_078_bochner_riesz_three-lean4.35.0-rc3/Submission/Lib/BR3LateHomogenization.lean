/-
Adapted from: here:o134
Generic late homogeneous selection by x0483, from
Submission/Obl/br3_selected_critical_information_profile/CountableSubpowerSelection.lean.
Uses the accepted BR3Homogenization partition and profile theorems.
The generic reindex helper was developed in this LOT tree by o040/x0145,
commit50d9ef21321ffbd83252e32dedb364ddc289bf54,
HomogeneousPartitionReindex.lean; it was relocated through o080/x0559
and o134/x0483, and its original provenance is retained here.
All source code was developed in this workspace.
-/

import Submission.Lib.BR3Homogenization.CountableHomogenization
import Submission.Lib.BR3DepthProfiles.PrecisionDiagonal

namespace Submission.Lib.BR3LateHomogenization

open Finset Filter Topology
open Submission.Lib.BR3Homogenization
open Submission.Lib.BR3Homogenization.CountablePartitions
open Submission.Lib.BR3Homogenization.ProfileSelection
open scoped Classical

variable {Ω : ℕ → Type*} {Parent Child : ℕ → ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n j, Fintype (Parent n j)] [∀ n j, Fintype (Child n j)]
  {cap ρ : ℕ → ℝ} {p : ∀ n, Ω n → ℝ}
  {X : ∀ n j, Ω n → Parent n j} {Y : ∀ n j, Ω n → Child n j}

/-- Reindex the accepted partition without changing its original parts. -/
def reindexHomogeneousPartition (P : Partition cap ρ p X Y) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    Partition cap (ρ ∘ φ) (fun n => p (φ n)) (fun n j => X (φ n) j) (fun n j => Y (φ n) j) where
  stage := P.stage ∘ φ
  stage_tendsto := P.stage_tendsto.comp hφ.tendsto_atTop
  parts := fun n => P.parts (φ n)
  kept := fun n => P.kept (φ n)
  disjoint := fun n => P.disjoint (φ n)
  mass_lower := fun n => P.mass_lower (φ n)
  mass_retained := fun n => P.mass_retained (φ n)
  count_cost := fun n => P.count_cost (φ n)

noncomputable def indexedPartCenter (P : Partition cap ρ p X Y) (φ : ℕ → ℕ)
    (z : (n : ℕ) → Tag cap (P.stage (φ n))) (n j : ℕ) : ℝ :=
  if hj : j < P.stage (φ n) then (P.parts (φ n) (z n)).center ⟨j, hj⟩ else 0

/-- A late homogeneous selection on an arbitrary finite-law sequence.
It retains the actual original partition and original bins; it does not
replace any previously selected physical or scalar profile. -/
structure CountableSubpowerSelection
    {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    {Parent Child : ℕ → ℕ → Type*}
    [∀ n j, Fintype (Parent n j)] [∀ n j, Fintype (Child n j)]
    (cap ρ : ℕ → ℝ) (p : ∀ n, Ω n → ℝ)
    (X : ∀ n j, Ω n → Parent n j) (Y : ∀ n j, Ω n → Child n j) where
  partition : Partition cap ρ p X Y
  index : ℕ → ℕ
  index_strict : StrictMono index
  tag : ∀ n, Tag cap (partition.stage (index n))
  kept : ∀ n, tag n ∈ partition.kept (index n)
  profile : ℕ → ℝ
  profile_bounds : ∀ j, profile j ∈ Set.Icc 0 (cap j + 1)
  centers : ∀ j, Tendsto (fun n => indexedPartCenter partition index tag n j)
    atTop (𝓝 (profile j))

variable {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
  {Parent Child : ℕ → ℕ → Type*}
  [∀ n j, Fintype (Parent n j)] [∀ n j, Fintype (Child n j)]
  {cap ρ : ℕ → ℝ} {p : ∀ n, Ω n → ℝ}
  {X : ∀ n j, Ω n → Parent n j} {Y : ∀ n j, Ω n → Child n j}

/-- The accepted countable partition machinery supplies the late
selection on any normalized finite laws; criticality is unnecessary. -/
theorem exists_countableSubpowerSelection_of_partition
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (hcap : ∀ j, 0 ≤ cap j) (P : Partition cap ρ p X Y) :
    Nonempty (CountableSubpowerSelection cap ρ p X Y) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (P.eventually_kept_nonempty hp hp1)
  let shift := fun n => N + n
  have hshift : StrictMono shift := fun _ _ h => Nat.add_lt_add_left h N
  have hchoose (n : ℕ) : ∃ z, z ∈ P.kept (shift n) :=
    hN (shift n) (Nat.le_add_right N n)
  choose z hz using hchoose
  let Q := reindexHomogeneousPartition P shift hshift
  obtain ⟨d, hd, φ, hφ, hcenters⟩ := Q.select_profiles hcap z
  refine ⟨{
    partition := P
    index := shift ∘ φ
    index_strict := hshift.comp hφ
    tag := fun n => z (φ n)
    kept := fun n => hz (φ n)
    profile := d
    profile_bounds := hd
    centers := ?_ }⟩
  intro j
  exact hcenters j

theorem exists_countableSubpowerSelection
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (hcap : ∀ j, 0 ≤ cap j) (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1)
    (hlim : Tendsto ρ atTop (𝓝 0))
    (hcard : ∀ j, ∀ᶠ n in atTop, (Fintype.card (Child n j) : ℝ) ≤ (ρ n) ^ (-cap j)) :
    Nonempty (CountableSubpowerSelection cap ρ p X Y) := by
  obtain ⟨P⟩ := exists_partition cap ρ hcap p hp hp1 X Y hρ hρ1 hlim
    (Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim) hcard
  exact exists_countableSubpowerSelection_of_partition hp hp1 hcap P

namespace CountableSubpowerSelection

variable (S : CountableSubpowerSelection cap ρ p X Y)

noncomputable abbrev part (n : ℕ) := S.partition.parts (S.index n) (S.tag n)
noncomputable abbrev law (n : ℕ) := (S.part n).law
noncomputable abbrev mass (n : ℕ) : ℝ := (S.part n).mass
noncomputable abbrev density (n : ℕ) : ℝ := 1 / S.mass n

theorem mass_pos (n : ℕ) : 0 < S.mass n :=
  S.partition.part_mass_pos (S.index n) (S.tag n) (S.kept n)

theorem law_nonneg (n : ℕ) (ω : Ω (S.index n)) : 0 ≤ S.law n ω :=
  (S.part n).law_nonneg (S.mass_pos n) ω

theorem law_total (n : ℕ) : ∑ ω, S.law n ω = 1 :=
  (S.part n).law_total (S.mass_pos n)

theorem density_pos (n : ℕ) : 0 < S.density n := one_div_pos.mpr (S.mass_pos n)

theorem original_domination (hp : ∀ n ω, 0 ≤ p n ω) (n : ℕ) (ω : Ω (S.index n)) :
    S.law n ω ≤ S.density n * p (S.index n) ω := by
  have h := (S.part n).domination (hp (S.index n)) (S.mass_pos n) zero_lt_one
    (q := S.law n) (by intro _; simp only [one_mul]; exact le_rfl)
  exact h.1 ω

theorem law_support (hp : ∀ n ω, 0 ≤ p n ω) (n : ℕ) (ω : Ω (S.index n))
    (hω : 0 < S.law n ω) : ω ∈ (S.part n).event := by
  have h := (S.part n).domination (hp (S.index n)) (S.mass_pos n) zero_lt_one
    (q := S.law n) (by intro _; simp only [one_mul]; exact le_rfl)
  exact h.2 ω hω

theorem density_cost (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) :
    Tendsto (fun n => Real.log (S.density n) / Real.log (1 / ρ (S.index n))) atTop (𝓝 0) := by
  let Q := reindexHomogeneousPartition S.partition S.index S.index_strict
  exact Q.selected_mass_cost (fun n => hp (S.index n)) (fun n => hp1 (S.index n))
    (fun n => hρ (S.index n)) (fun n => hρ1 (S.index n)) S.tag S.kept

/-- The same selected exponents survive EVERY further precision
subsequence and EVERY normalized subpower-dominated restriction. -/
theorem inherited_reindex (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (K : ℕ → ℝ)
    (q : ∀ n, Ω (S.index (ψ n)) → ℝ)
    (hK : ∀ n, 0 < K n) (hq : ∀ n ω, 0 ≤ q n ω) (hq1 : ∀ n, ∑ ω, q n ω = 1)
    (hcost : Tendsto (fun n => Real.log (K n) / Real.log (1 / ρ (S.index (ψ n)))) atTop (𝓝 0))
    (hdom : ∀ n ω, q n ω ≤ K n * S.law (ψ n) ω) :
    ∀ j, Homogeneous (fun n => ρ (S.index (ψ n))) q
      (fun n => X (S.index (ψ n)) j) (fun n => Y (S.index (ψ n)) j) (S.profile j) := by
  let Q := reindexHomogeneousPartition S.partition S.index S.index_strict
  have hcenters (j : ℕ) : Tendsto (fun n => Q.selectedCenter S.tag (ψ n) j)
      atTop (𝓝 (S.profile j)) := (S.centers j).comp hψ.tendsto_atTop
  exact Q.inherited_profiles (fun n => hp (S.index n)) (fun n => hp1 (S.index n))
    (fun n => hρ (S.index n)) (fun n => hρ1 (S.index n))
    ((Submission.Lib.BR3DepthProfiles.log_precision_tendsto hρ hlim).comp S.index_strict.tendsto_atTop)
    S.tag S.kept hψ hcenters K q hK hq hq1 hcost hdom

theorem homogeneous (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (hρ : ∀ n, 0 < ρ n) (hρ1 : ∀ n, ρ n < 1) (hlim : Tendsto ρ atTop (𝓝 0)) :
    ∀ j, Homogeneous (fun n => ρ (S.index n)) S.law
      (fun n => X (S.index n) j) (fun n => Y (S.index n) j) (S.profile j) := by
  exact S.inherited_reindex hp hp1 hρ hρ1 hlim id strictMono_id
    (fun _ => 1) S.law (fun _ => zero_lt_one) S.law_nonneg S.law_total
    (by simpa only [Real.log_one, zero_div] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
    (fun _ _ => by simp only [one_mul]; exact le_rfl)

/-- The ORIGINAL pre-selection probabilities have uniform bins on the
entire selected support. Later restrictions only remove this support. -/
theorem original_bins (hp : ∀ n ω, 0 ≤ p n ω) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ω, 0 < S.law n ω →
      |FiniteObservations.surprise (ρ (S.index n)) (p (S.index n))
        (X (S.index n) j) (Y (S.index n) j) ω - S.profile j| ≤ η := by
  have hstage := (S.partition.stage_tendsto.comp S.index_strict.tendsto_atTop).eventually
    (eventually_gt_atTop j)
  have hwidth := (mesh_tendsto.comp
    (S.partition.stage_tendsto.comp S.index_strict.tendsto_atTop)).eventually
      (gt_mem_nhds (half_pos hη))
  have hcenter := (Metric.tendsto_nhds.mp (S.centers j)) (η / 2) (half_pos hη)
  filter_upwards [hstage, hwidth, hcenter] with n hstage hw hc
  dsimp only [Function.comp_apply] at hstage hw
  intro ω hω
  have hb := (S.part n).bin ω (S.law_support hp n ω hω) ⟨j, hstage⟩
  dsimp only at hb
  have hc' : |(S.part n).center ⟨j, hstage⟩ - S.profile j| < η / 2 := by
    simpa only [Real.dist_eq, indexedPartCenter, dif_pos hstage] using hc
  obtain ⟨hcl, hcu⟩ := abs_lt.mp hc'
  exact abs_le.mpr ⟨by linarith only [hb.1, hcl, hη], by linarith only [hb.2, hcu, hw]⟩

/-- Original pre-selection bins also hold on every later dominated
support. Their reference law is still p, including on full-pin rows. -/
theorem original_bins_of_dominated (hp : ∀ n ω, 0 ≤ p n ω)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (K : ℕ → ℝ)
    (q : ∀ n, Ω (S.index (ψ n)) → ℝ) (hK : ∀ n, 0 < K n)
    (hdom : ∀ n ω, q n ω ≤ K n * S.law (ψ n) ω) (j : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ ω, 0 < q n ω →
      |FiniteObservations.surprise (ρ (S.index (ψ n))) (p (S.index (ψ n)))
        (X (S.index (ψ n)) j) (Y (S.index (ψ n)) j) ω - S.profile j| ≤ η := by
  filter_upwards [hψ.tendsto_atTop.eventually (S.original_bins hp j hη)] with n hn
  intro ω hω
  apply hn ω
  by_contra! hz
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos (hK n).le hz
  exact (not_lt_of_ge ((hdom n ω).trans hnonpos)) hω

end CountableSubpowerSelection

end Submission.Lib.BR3LateHomogenization
