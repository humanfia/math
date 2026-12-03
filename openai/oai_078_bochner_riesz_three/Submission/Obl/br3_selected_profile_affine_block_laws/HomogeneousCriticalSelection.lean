/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousCriticalSelection.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousCriticalSelection.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/HomogeneousCriticalSelection.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalPartSequence

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3DepthProfiles
open Submission.Lib.BR3Homogenization.CountablePartitions
open Submission.Lib.BR3Homogenization.ProfileSelection

/-- Initial homogeneous selection, with the actual original finite cap
data retained for every later mesh/path construction. -/
structure HomogeneousCriticalSelection {γ β m : ℝ} (S : CriticalSequence γ β m)
    {Parent Child : ℕ → ℕ → Type*} [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)]
    (cap : ℕ → ℝ)
    (X : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Parent l j)
    (Y : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Child l j) where
  partition : Partition cap S.ρ (fun l => Function.uncurry (S.data l).p) X Y
  index : ℕ → ℕ
  index_mono : StrictMono index
  tag : (l : ℕ) → Tag cap (partition.stage (index l))
  kept : ∀ l, tag l ∈ partition.kept (index l)
  mass_pos : ∀ l, 0 < (partition.parts (index l) (tag l)).mass
  critical : Tendsto (fun l => (criticalPartData S X Y partition index tag kept mass_pos l).excess) atTop (𝓝 β)
  profile : ℕ → ℝ
  profile_bounds : ∀ j, profile j ∈ Set.Icc 0 (cap j + 1)
  centers : ∀ j, Tendsto (fun l => indexedPartCenter partition index tag l j) atTop (𝓝 (profile j))
  inherited : ∀ (K : ℕ → ℝ) (q : ∀ l, Fin (S.data (index l)).n × Fin (S.data (index l)).m → ℝ),
    (∀ l, 0 < K l) → (∀ l ω, 0 ≤ q l ω) → (∀ l, ∑ ω, q l ω = 1) →
    Tendsto (fun l => Real.log (K l) / Real.log (1 / S.ρ (index l))) atTop (𝓝 0) →
    (∀ l ω, q l ω ≤ K l * (partition.parts (index l) (tag l)).law ω) →
    ∀ j, Homogeneous (fun l => S.ρ (index l)) q (fun l => X (index l) j) (fun l => Y (index l) j) (profile j)

variable {γ β m : ℝ} {S : CriticalSequence γ β m}
  {Parent Child : ℕ → ℕ → Type*} [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)]
  {cap : ℕ → ℝ}
  {X : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Parent l j}
  {Y : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Child l j}

/-- Every actual countable partition gives a selected homogeneous
critical input; all finite-law and total-deficit choices are internal. -/
theorem exists_homogeneousCriticalSelection (Hbase : FiniteBound γ β m) (hcap : ∀ j, 0 ≤ cap j)
    (P : Partition cap S.ρ (fun l => Function.uncurry (S.data l).p) X Y) :
    Nonempty (HomogeneousCriticalSelection S cap X Y) := by
  obtain ⟨φ, hφ, z, hz, hmass, hcritical, d, hd, hcenters, hinherited⟩ :=
    exists_initial_homogeneous_critical_parts S Hbase cap hcap X Y P
  exact ⟨⟨P, φ, hφ, z, hz, hmass, hcritical, d, hd, hcenters, hinherited⟩⟩

namespace HomogeneousCriticalSelection

/-- The exact cap sequence to feed into a fresh retained-mesh construction. -/
noncomputable def seq (H : HomogeneousCriticalSelection S cap X Y) : CriticalSequence γ β m :=
  criticalSequenceOfHomogeneousParts S X Y H.partition H.index H.tag H.kept H.mass_pos H.index_mono H.critical

theorem seq_law (H : HomogeneousCriticalSelection S cap X Y) (l : ℕ) :
    Function.uncurry (H.seq.data l).p = (H.partition.parts (H.index l) (H.tag l)).law :=
  criticalPartData_law S X Y H.partition H.index H.tag H.kept H.mass_pos l

theorem seq_original_fields (H : HomogeneousCriticalSelection S cap X Y) (l : ℕ) :
    (H.seq.data l).n = (S.data (H.index l)).n ∧ (H.seq.data l).m = (S.data (H.index l)).m ∧
    (H.seq.data l).V = (S.data (H.index l)).V ∧ (H.seq.data l).A₀ = (S.data (H.index l)).A₀ ∧
    (H.seq.data l).c = (S.data (H.index l)).c ∧ (H.seq.data l).r = (S.data (H.index l)).r :=
  criticalPartData_original_fields S X Y H.partition H.index H.tag H.kept H.mass_pos l

theorem seq_level_tendsto (H : HomogeneousCriticalSelection S cap X Y) {τ : ℝ}
    (hlevel : Tendsto (fun l => (S.data l).h) atTop (𝓝 τ)) :
    Tendsto (fun l => (H.seq.data l).h) atTop (𝓝 τ) :=
  criticalPartData_level_tendsto S X Y H.partition H.index H.tag H.kept H.mass_pos H.index_mono hlevel

/-- Meshes may choose a FURTHER strict precision sequence before their
normalized dominated laws are built. All initially chosen homogeneous
profiles survive, with the same limiting values. -/
theorem inherited_reindex (H : HomogeneousCriticalSelection S cap X Y)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ)
    (K : ℕ → ℝ) (q : ∀ l, Fin (S.data (H.index (ψ l))).n × Fin (S.data (H.index (ψ l))).m → ℝ)
    (hK : ∀ l, 0 < K l) (hq : ∀ l ω, 0 ≤ q l ω) (hq1 : ∀ l, ∑ ω, q l ω = 1)
    (hcost : Tendsto (fun l => Real.log (K l) / Real.log (1 / S.ρ (H.index (ψ l)))) atTop (𝓝 0))
    (hdom : ∀ l ω, q l ω ≤ K l * (H.partition.parts (H.index (ψ l)) (H.tag (ψ l))).law ω) :
    ∀ j, Homogeneous (fun l => S.ρ (H.index (ψ l))) q
      (fun l => X (H.index (ψ l)) j) (fun l => Y (H.index (ψ l)) j) (H.profile j) := by
  let P' := reindexHomogeneousPartition H.partition H.index H.index_mono
  have hp (l : ℕ) (ω : Fin (S.data (H.index l)).n × Fin (S.data (H.index l)).m) :
      0 ≤ Function.uncurry (S.data (H.index l)).p ω := (S.data (H.index l)).nonneg ω.1 ω.2
  have hp1 (l : ℕ) : ∑ ω, Function.uncurry (S.data (H.index l)).p ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using (S.data (H.index l)).prob
  exact P'.inherited_profiles hp hp1 (fun l => S.precision_pos (H.index l))
    (fun l => S.precision_lt_one (H.index l))
    ((log_precision_tendsto S.precision_pos S.precision_tendsto).comp H.index_mono.tendsto_atTop)
    H.tag H.kept hψ (fun j => (H.centers j).comp hψ.tendsto_atTop) K q hK hq hq1 hcost hdom

end HomogeneousCriticalSelection

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
