/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousSaturationDiagonal.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousSaturationDiagonal.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 50d9ef21321ffbd83252e32dedb364ddc289bf54.
Source: Submission/Obl/br3_transport_of_cap_bounds/HomogeneousSaturationDiagonal.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPartitionReindex

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.CountablePartitions

/-- A finite menu is fixed before its positive uniform error is chosen.
Its total error remains below a deterministic vanishing envelope. -/
noncomputable def homogeneousMenuSlack (I : ℕ → Type*) [∀ k, Fintype (I k)] (k : ℕ) : ℝ :=
  mesh k / (4 * ((Fintype.card (I k) : ℝ) + 1))

lemma homogeneousMenuSlack_pos (I : ℕ → Type*) [∀ k, Fintype (I k)] (k : ℕ) :
    0 < homogeneousMenuSlack I k := div_pos (mesh_pos k) (by positivity)

lemma homogeneousMenuSlack_le_mesh (I : ℕ → Type*) [∀ k, Fintype (I k)] (k : ℕ) :
    homogeneousMenuSlack I k ≤ mesh k := by
  unfold homogeneousMenuSlack
  exact div_le_self (mesh_pos k).le (by have h := Nat.cast_nonneg (α := ℝ) (Fintype.card (I k)); linarith)

lemma homogeneousMenuSlack_tendsto (I : ℕ → Type*) [∀ k, Fintype (I k)] :
    Tendsto (homogeneousMenuSlack I) atTop (𝓝 0) :=
  squeeze_zero (fun k => (homogeneousMenuSlack_pos I k).le) (homogeneousMenuSlack_le_mesh I) mesh_tendsto

variable {Ω : ℕ → Type*} {Parent Child : ℕ → ℕ → Type*} {I : ℕ → Type*}
  [∀ l, Fintype (Ω l)] [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)] [∀ k, Fintype (I k)]
  {cap ρ : ℕ → ℝ} {p : ∀ l, Ω l → ℝ}
  {X : ∀ l j, Ω l → Parent l j} {Y : ∀ l j, Ω l → Child l j}

/-- Discharge the total growing-menu budget by choosing precision only
AFTER each finite menu and uniform aperture-error threshold are fixed.
All retained masses are positive on this SAME strict subsequence. The
predicate Q can carry every universal physical aperture estimate needed
by the later component selection. -/
theorem exists_homogeneous_saturation_precision (P : Partition cap ρ p X Y)
    (hρ : ∀ l, 0 < ρ l) (hρ1 : ∀ l, ρ l < 1) (hlim : Tendsto ρ atTop (𝓝 0))
    (hp : ∀ l ω, 0 ≤ p l ω) (hp1 : ∀ l, ∑ ω, p l ω = 1)
    (η : (k l : ℕ) → I k → ℝ) (hη : ∀ k l i, 0 ≤ η k l i)
    (hηlim : ∀ k i, Tendsto (fun l => η k l i) atTop (𝓝 0))
    (Q : ℕ → ℝ → ℕ → Prop)
    (hQ : ∀ k κ, 0 < κ → ∀ᶠ l in atTop, Q k κ l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ k, Q k (homogeneousMenuSlack I k) (φ k)) ∧
      (∀ k, 0 < ∑ z ∈ P.kept (φ k), (P.parts (φ k) z).mass) ∧
      Tendsto (fun k => ∑ i : I k,
        (η k (φ k) i + 3 * Real.log (Fintype.card (Option (Tag cap (P.stage (φ k))))) /
          Real.log (1 / ρ (φ k)) + homogeneousMenuSlack I k)) atTop (𝓝 0) := by
  let E (l : ℕ) := 3 * Real.log (Fintype.card (Option (Tag cap (P.stage l)))) / Real.log (1 / ρ l)
  let R (k l : ℕ) := ∑ i : I k, (η k l i + E l + homogeneousMenuSlack I k)
  have he (l : ℕ) : 0 < Real.log (1 / ρ l) := Real.log_pos ((one_lt_div (hρ l)).mpr (hρ1 l))
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E, mul_div_assoc, mul_zero] using
      (homogeneousPartTag_log_card_tendsto P hρ hρ1 hlim).const_mul 3
  have hRlim (k : ℕ) : Tendsto (R k) atTop (𝓝 ((Fintype.card (I k) : ℝ) * homogeneousMenuSlack I k)) := by
    have h := tendsto_finsetSum univ (fun i _ =>
      ((hηlim k i).add hE).add (tendsto_const_nhds (x := homogeneousMenuSlack I k)))
    simpa only [R, zero_add, sum_const, card_univ, nsmul_eq_mul] using h
  have hRbound (k : ℕ) : (Fintype.card (I k) : ℝ) * homogeneousMenuSlack I k < mesh k := by
    have hκ := homogeneousMenuSlack_pos I k
    calc
      _ ≤ ((Fintype.card (I k) : ℝ) + 1) * homogeneousMenuSlack I k :=
        mul_le_mul_of_nonneg_right (by linarith) hκ.le
      _ = mesh k / 4 := by unfold homogeneousMenuSlack; field_simp
      _ < mesh k := by linarith only [mesh_pos k]
  have hmpos : ∀ᶠ l in atTop, 0 < ∑ z ∈ P.kept l, (P.parts l z).mass :=
    (P.retained_mass_tendsto hp hp1).eventually (eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1))
  have hrequirements (k : ℕ) : ∀ᶠ l in atTop,
      Q k (homogeneousMenuSlack I k) l ∧
        0 < (∑ z ∈ P.kept l, (P.parts l z).mass) ∧ R k l ≤ mesh k := by
    filter_upwards [hQ k _ (homogeneousMenuSlack_pos I k), hmpos,
      (hRlim k).eventually (gt_mem_nhds (hRbound k))] with l hq hm hr
    exact ⟨hq, hm, hr.le⟩
  obtain ⟨φ, hφ, Hφ⟩ := extraction_forall_of_eventually hrequirements
  refine ⟨φ, hφ, fun k => (Hφ k).1, fun k => (Hφ k).2.1, ?_⟩
  apply squeeze_zero (g := mesh)
  · intro k
    exact sum_nonneg (fun i _ => add_nonneg
      (add_nonneg (hη k (φ k) i) (div_nonneg (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)) (he _).le))
      (homogeneousMenuSlack_pos I k).le)
  · exact fun k => (Hφ k).2.2
  · exact mesh_tendsto

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
