/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/HomogeneousMeshInput.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/HomogeneousMeshInput.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousCriticalSelection
import Submission.Obl.br3_selected_profile_affine_block_laws.HomogeneousPullback
import Submission.Obl.br3_selected_profile_affine_block_laws.CriticalDyadicMeshes

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset Filter Topology
open Submission.Lib.BR3Homogenization.ObservationHomogenization
open Submission.Lib.BR3Homogenization.ProfileSelection
open Submission.Obl.br3_isotropic_uniform_rate_gap
open scoped FiniteApertureMesh

variable {γ β m : ℝ} (F : CriticalInput γ β m)
  {Parent Child : ℕ → ℕ → Type*} [∀ l j, Fintype (Parent l j)] [∀ l j, Fintype (Child l j)]
  {cap : ℕ → ℝ}
  {X : ∀ l j, Fin (F.seq.data l).n × Fin (F.seq.data l).m → Parent l j}
  {Y : ∀ l j, Fin (F.seq.data l).n × Fin (F.seq.data l).m → Child l j}
  (H : HomogeneousCriticalSelection F.seq cap X Y)

/-- Initial homogeneous selection retains the actual cap-level limit.
The mesh and every scalar/profile limit may be constructed on this input
without making a later change to their underlying laws. -/
noncomputable def homogeneousCriticalInput : CriticalInput γ β m where
  seq := H.seq
  τ := F.τ
  level_nonneg := F.level_nonneg
  level_upper := F.level_upper
  level_tendsto := H.seq_level_tendsto F.level_tendsto

theorem homogeneousCriticalInput_positive_original (l : ℕ)
    (i : Fin (F.seq.data (H.index l)).n) (j : Fin (F.seq.data (H.index l)).m)
    (hij : 0 < ((homogeneousCriticalInput F H).seq.data l).p i j) :
    0 < (F.seq.data (H.index l)).p i j := by
  have hpart : 0 < (H.partition.parts (H.index l) (H.tag l)).law (i, j) := by
    rw [← H.seq_law]
    exact hij
  by_contra hn
  have hp0 : (F.seq.data (H.index l)).p i j = 0 :=
    le_antisymm (le_of_not_gt hn) ((F.seq.data (H.index l)).nonneg i j)
  simp only [Part.law, Function.uncurry_apply_pair, hp0, zero_div, ite_self,
    lt_self_iff_false] at hpart

theorem homogeneousCriticalInput_chart
    (hchart : ∀ l i j, 0 < (F.seq.data l).p i j →
      |((F.seq.data l).r j).im| ≤ |((F.seq.data l).r j).re|) :
    ∀ l i j, 0 < ((homogeneousCriticalInput F H).seq.data l).p i j →
      |(((homogeneousCriticalInput F H).seq.data l).r j).im| ≤
        |(((homogeneousCriticalInput F H).seq.data l).r j).re| := by
  intro l i j hij
  exact hchart (H.index l) i j (homogeneousCriticalInput_positive_original F H l i j hij)

/-- Every initially homogeneous observation stays homogeneous on the
ACTUAL whole mesh laws, with the same limiting entropy and surprise.
The retained source density and its vanishing logarithmic cost discharge
all density hypotheses, also on any further strict subsequence. -/
theorem mesh_homogeneity (S : CriticalDyadicMeshes (homogeneousCriticalInput F H))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∀ j, Homogeneous
      (fun l => (homogeneousCriticalInput F H).seq.ρ (S.index (ψ l)))
      (fun l => (S.mesh (ψ l)).p)
      (fun l => X (H.index (S.index (ψ l))) j ∘ (S.mesh (ψ l)).source)
      (fun l => Y (H.index (S.index (ψ l))) j ∘ (S.mesh (ψ l)).source)
      (H.profile j) := by
  classical
  let M := fun l => S.mesh (ψ l)
  let q := fun l => Obs.push (M l).p (M l).source
  have hK (l : ℕ) : 0 < (M l).densityBound := zero_lt_one.trans_le (M l).one_le_density
  have hq (l : ℕ) (z) : 0 ≤ q l z := Obs.push_nonneg (M l).nonneg (M l).source z
  have hq1 (l : ℕ) : ∑ z, q l z = 1 := (Obs.sum_push (M l).p (M l).source).trans (M l).prob
  have hdom (l : ℕ) (z) : q l z ≤ (M l).densityBound *
      (H.partition.parts (H.index (S.index (ψ l))) (H.tag (S.index (ψ l)))).law z := by
    rw [← H.seq_law]
    exact (M l).original_domination z
  have hh := H.inherited_reindex (S.index ∘ ψ) (S.index_strict.comp hψ)
    (fun l => (M l).densityBound) q hK hq hq1
    (S.density_cost_tendsto.comp hψ.tendsto_atTop) hdom
  intro j
  exact homogeneous_of_push _ (fun l => (M l).p) (fun l => (M l).source)
    (fun l => X (H.index (S.index (ψ l))) j)
    (fun l => Y (H.index (S.index (ψ l))) j) (hh j)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
