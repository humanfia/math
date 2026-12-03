/-
Adapted from: here:o032
Finite conditioning begun by session x0226; arbitrary observations and
countable retained profiles developed by session x0295.
-/

import Submission.Lib.BR3Homogenization.CountablePartitions

/-!
Any selection of retained parts has a countable homogeneous subsequence.
The profile is extracted before a later dominated law is chosen, and is
inherited by every such law with vanishing normalized logarithmic cost.
-/

namespace Submission.Lib.BR3Homogenization
namespace CountablePartitions

open Filter Topology Finset FiniteObservations ObservationHomogenization ProfileSelection
open scoped Classical

variable {Ω : ℕ → Type*} {Parent Child : ℕ → ℕ → Type*}
  [∀ n, Fintype (Ω n)] [∀ n j, Fintype (Parent n j)] [∀ n j, Fintype (Child n j)]
  {A e : ℕ → ℝ} {p : (n : ℕ) → Ω n → ℝ}
  {X : (n j : ℕ) → Ω n → Parent n j} {Y : (n j : ℕ) → Ω n → Child n j}

/-- Extend the finite list's bin centers by zero outside the current stage. -/
noncomputable def Partition.selectedCenter (P : Partition A e p X Y)
    (z : (n : ℕ) → Tag A (P.stage n)) (n j : ℕ) : ℝ :=
  if hj : j < P.stage n then (P.parts n (z n)).center ⟨j, hj⟩ else 0

omit [∀ n j, Fintype (Parent n j)] in
theorem Partition.selectedCenter_bounds (P : Partition A e p X Y)
    (hA : ∀ j, 0 ≤ A j) (z : (n : ℕ) → Tag A (P.stage n)) (n j : ℕ) :
    P.selectedCenter z n j ∈ Set.Icc 0 (A j + 1) := by
  unfold Partition.selectedCenter
  split_ifs with hj
  · exact (P.parts n (z n)).center_bounds ⟨j, hj⟩
  · exact ⟨le_rfl, by linarith [hA j]⟩

/-- The common extraction is independent of every future dominated law. -/
theorem Partition.select_profiles (P : Partition A e p X Y) (hA : ∀ j, 0 ≤ A j)
    (z : (n : ℕ) → Tag A (P.stage n)) :
    ∃ d : ℕ → ℝ, (∀ j, d j ∈ Set.Icc 0 (A j + 1)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, Tendsto (fun n => P.selectedCenter z (φ n) j) atTop (𝓝 (d j)) :=
  exists_profile_subsequence (P.selectedCenter z) (fun j => A j + 1)
    (P.selectedCenter_bounds hA z)

/-- Every fixed observation is homogeneous along the selected subsequence,
under any further normalized law with a subpower density loss relative to
the normalized retained part. The parent's size and entropy are unrestricted. -/
theorem Partition.inherited_profiles (P : Partition A e p X Y)
    (hp : ∀ n ω, 0 ≤ p n ω) (hp1 : ∀ n, ∑ ω, p n ω = 1)
    (he : ∀ n, 0 < e n) (he1 : ∀ n, e n < 1)
    (hell : Tendsto (fun n => Real.log (1 / e n)) atTop atTop)
    (z : (n : ℕ) → Tag A (P.stage n)) (hz : ∀ n, z n ∈ P.kept n)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {d : ℕ → ℝ}
    (hcenter : ∀ j, Tendsto (fun n => P.selectedCenter z (φ n) j) atTop (𝓝 (d j)))
    (K : ℕ → ℝ) (q : (n : ℕ) → Ω (φ n) → ℝ)
    (hK : ∀ n, 0 < K n) (hq : ∀ n ω, 0 ≤ q n ω) (hq1 : ∀ n, ∑ ω, q n ω = 1)
    (hcost : Tendsto (fun n => Real.log (K n) / Real.log (1 / e (φ n))) atTop (𝓝 0))
    (hdom : ∀ n ω, q n ω ≤ K n * (P.parts (φ n) (z (φ n))).law ω) :
    ∀ j, Homogeneous (fun n => e (φ n)) q
      (fun n => X (φ n) j) (fun n => Y (φ n) j) (d j) := by
  have hφtop := hφ.tendsto_atTop
  let mass : ℕ → ℝ := fun n => (P.parts (φ n) (z (φ n))).mass
  have hmass (n : ℕ) : 0 < mass n := P.part_mass_pos (φ n) (z (φ n)) (hz (φ n))
  have hmasscost : Tendsto (fun n => Real.log (1 / mass n) /
      Real.log (1 / e (φ n))) atTop (𝓝 0) := by
    exact (P.selected_mass_cost hp hp1 he he1 z hz).comp hφtop
  have heffcost : Tendsto (fun n => Real.log (K n / mass n) /
      Real.log (1 / e (φ n))) atTop (𝓝 0) := by
    have heq (n : ℕ) : Real.log (K n / mass n) / Real.log (1 / e (φ n)) =
        Real.log (K n) / Real.log (1 / e (φ n)) +
          Real.log (1 / mass n) / Real.log (1 / e (φ n)) := by
      rw [Real.log_div (hK n).ne' (hmass n).ne']
      simp only [one_div, Real.log_inv]
      ring
    simp_rw [heq]
    simpa only [zero_add] using hcost.add hmasscost
  have hd (n : ℕ) := (P.parts (φ n) (z (φ n))).domination (hp (φ n))
    (hmass n) (hK n) (hdom n)
  intro j
  apply homogeneous_of_bins (fun n => e (φ n)) (fun n => mesh (P.stage (φ n)))
    (fun n => P.selectedCenter z (φ n) j) (fun n => K n / mass n)
    (fun n => p (φ n)) q (fun n => X (φ n) j) (fun n => Y (φ n) j)
    (fun n => hp (φ n)) hq (fun n => hp1 (φ n)) hq1
    (fun n => he (φ n)) (fun n => he1 (φ n)) (fun n => div_pos (hK n) (hmass n))
    (hell.comp hφtop)
    ((mesh_tendsto.comp P.stage_tendsto).comp hφtop)
    (hcenter j) heffcost (fun n => (hd n).1)
  have hstage : ∀ᶠ n in atTop, j < P.stage (φ n) :=
    (P.stage_tendsto.comp hφtop).eventually (eventually_gt_atTop j)
  filter_upwards [hstage] with n hstage
  intro ω hω
  have hb := (P.parts (φ n) (z (φ n))).bin ω ((hd n).2 ω hω) ⟨j, hstage⟩
  simpa only [Partition.selectedCenter, dite_eq_left hstage] using hb

end CountablePartitions
end Submission.Lib.BR3Homogenization
