/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/CriticalPartSequence.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/CriticalPartSequence.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/CriticalPartSequence.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.InitialHomogeneousCritical

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3RateModel
open Submission.Lib.BR3DepthProfiles
open Submission.Lib.BR3Homogenization.CountablePartitions

variable {γ β m : ℝ} (S : CriticalSequence γ β m)
  {Parent Child : ℕ → ℕ → Type*} [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)]
  {cap : ℕ → ℝ}
  (X : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Parent l j)
  (Y : ∀ l j, Fin (S.data l).n × Fin (S.data l).m → Child l j)
  (P : Partition cap S.ρ (fun l => Function.uncurry (S.data l).p) X Y)
  (φ : ℕ → ℕ) (z : (l : ℕ) → Tag cap (P.stage (φ l)))
  (hz : ∀ l, z l ∈ P.kept (φ l)) (hmass : ∀ l, 0 < (P.parts (φ l) (z l)).mass)

noncomputable def criticalPartData (l : ℕ) : FiniteCapData γ (S.ρ (φ l)) (S.a (φ l)) :=
  capPartData (S.data (φ l))
    (fun j : Fin (P.stage (φ l)) => X (φ l) j)
    (fun j : Fin (P.stage (φ l)) => Y (φ l) j)
    (fun j : Fin (P.stage (φ l)) => cap j + 1) (P.parts (φ l)) (P.kept (φ l)) (P.disjoint (φ l))
    (S.precision_pos (φ l)) (S.precision_lt_one (φ l)) (z l) (hz l) (hmass l)

/-- The complete conditional table is precisely the homogeneous part's
law on the ORIGINAL particle/column sample space. -/
theorem criticalPartData_law (l : ℕ) :
    Function.uncurry (criticalPartData S X Y P φ z hz hmass l).p = (P.parts (φ l) (z l)).law :=
  capPartData_law (S.data (φ l)) _ _ _ _ _ _ _ _ _ (hz l) (hmass l)

theorem criticalPartData_original_fields (l : ℕ) :
    (criticalPartData S X Y P φ z hz hmass l).n = (S.data (φ l)).n ∧
    (criticalPartData S X Y P φ z hz hmass l).m = (S.data (φ l)).m ∧
    (criticalPartData S X Y P φ z hz hmass l).V = (S.data (φ l)).V ∧
    (criticalPartData S X Y P φ z hz hmass l).A₀ = (S.data (φ l)).A₀ ∧
    (criticalPartData S X Y P φ z hz hmass l).c = (S.data (φ l)).c ∧
    (criticalPartData S X Y P φ z hz hmass l).r = (S.data (φ l)).r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Package the selected homogeneous parts as a genuine critical input
sequence. All precision/aspect limits and all finite cap hypotheses are
retained, so the existing mesh constructor can run on it afresh. -/
noncomputable def criticalSequenceOfHomogeneousParts (hφ : StrictMono φ)
    (hexcess : Tendsto (fun l => (criticalPartData S X Y P φ z hz hmass l).excess) atTop (𝓝 β)) :
    CriticalSequence γ β m where
  ρ := S.ρ ∘ φ
  a := S.a ∘ φ
  data := criticalPartData S X Y P φ z hz hmass
  precision_pos := fun l => S.precision_pos (φ l)
  precision_lt_one := fun l => S.precision_lt_one (φ l)
  precision_tendsto := S.precision_tendsto.comp hφ.tendsto_atTop
  aspect_pos := fun l => S.aspect_pos (φ l)
  aspect_le := fun l => S.aspect_le (φ l)
  aspect_tendsto := S.aspect_tendsto.comp hφ.tendsto_atTop
  excess_tendsto := hexcess

/-- The logarithmic cap-level shift is subpower. Initial homogenization
therefore preserves the original cap-level LIMIT as well as its original
physical fields. No new scalar cap-level extraction is needed. -/
theorem criticalPartData_level_tendsto (hφ : StrictMono φ) {τ : ℝ}
    (hlevel : Tendsto (fun l => (S.data l).h) atTop (𝓝 τ)) :
    Tendsto (fun l => (criticalPartData S X Y P φ z hz hmass l).h) atTop (𝓝 τ) := by
  let P' := reindexHomogeneousPartition P φ hφ
  have hp (l : ℕ) (ω : Fin (S.data (φ l)).n × Fin (S.data (φ l)).m) :
      0 ≤ Function.uncurry (S.data (φ l)).p ω := (S.data (φ l)).nonneg ω.1 ω.2
  have hp1 (l : ℕ) : ∑ ω, Function.uncurry (S.data (φ l)).p ω = 1 := by
    simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using (S.data (φ l)).prob
  have hcost := P'.selected_mass_cost hp hp1 (fun l => S.precision_pos (φ l))
    (fun l => S.precision_lt_one (φ l)) z hz
  have h := (hlevel.comp hφ.tendsto_atTop).add hcost
  simp only [add_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro l
  exact (capPartData_level (S.data (φ l)) _ _ _ _ _ _ _ _ _ (hz l) (hmass l)).symm

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
