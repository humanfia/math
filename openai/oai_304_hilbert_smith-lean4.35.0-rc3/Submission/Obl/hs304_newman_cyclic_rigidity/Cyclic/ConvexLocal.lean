module

/- Adapted from the seed's `Submission/Seed/HSPort/hs_newman/Cyclic/ConvexLocal.lean`
   (three-space): the Euclidean dimension is generalized from `3` to `k + 2`. The
   dimension-free lemmas (`homology_low_subsingleton`, `compl_inclusion_bijective`, ...) are
   imported from the seed. -/

public import Submission.Seed.HSPort.hs_newman.Cyclic.ConvexLocal
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import all LeanPool.HopfProblem.Recognition.Smale9
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3

/-!
# Local homology of compact convex sets in Euclidean space of dimension `k + 2`

For a nonempty compact convex `K ⊆ ℝ^(k+2)` and `x ∈ K`, the restriction
`H(ℝ^(k+2) | K) → H(ℝ^(k+2) | x)` is an isomorphism, and `H_n(ℝ^(k+2) | x) = 0` for
`n ≠ k + 2`.
-/

public section

set_option autoImplicit false

open CategoryTheory Mathoverflow1973 Set Function
open Submission.Seed.HSPort.hs_newman.Cyclic.Relative

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative

/-- Euclidean space of dimension at least two minus a point is path-connected. -/
theorem compl_singleton_pathConnectedSpace (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    PathConnectedSpace ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) := by
  have h : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (k + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < k + 2)
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_compl_singleton_of_one_lt_rank h x)

theorem point_subtypeMap_zero_bijective (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) :
    Bijective (SingularMayerVietoris.singularHomologyMap
      (subtypeMap ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2))))) 0) := by
  have := compl_singleton_pathConnectedSpace k x
  exact subtypeMap_zero_bijective _

/-- Local homology of `ℝ^(k+2)` vanishes outside degree `k + 2`. -/
theorem point_homology_subsingleton (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 2))) {n : ℕ}
    (hn : n ≠ k + 2) :
    Subsingleton (homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) n) := by
  rcases n with _ | _ | m
  · exact homology_low_subsingleton _ (point_subtypeMap_zero_bijective k x) (Nat.zero_le 1)
  · exact homology_low_subsingleton _ (point_subtypeMap_zero_bijective k x) le_rfl
  · -- `H_{m+2}(ℝ^(k+2), ℝ^(k+2) ∖ x) ≅ H_{m+1}(ℝ^(k+2) ∖ x) ≅ H_{m+1}(S^(k+1)) = 0`
    have hm : m + 1 ≠ k + 1 := by omega
    have hs := SphereHomology.unitSphere_homology_subsingleton k (m + 1) (Nat.succ_ne_zero m) hm
    let e := (boundaryEquiv ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) (m + 1)
      (Nat.succ_pos m)).trans
      ((PeriodTorusHigherHomology.homeomorphHomologyEquiv (punctureCenter x) (m + 1)).trans
        (PeriodTorusHigherHomology.homotopyEquivHomologyEquiv
          (Smale.PuncturedRadial.sphereHomotopyEquiv (N := EuclideanSpace ℝ (Fin (k + 2))) 1
            zero_lt_one) (m + 1)).symm)
    exact e.injective.subsingleton

/-- **Convex excision to a point.** For compact convex `K ∋ x`, restriction
`H(ℝ^(k+2) | K) → H(ℝ^(k+2) | x)` is bijective in every degree. -/
theorem convex_toPoint_bijective (k : ℕ) {K : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    (hK : Convex ℝ K) (hKc : IsCompact K) {x : EuclideanSpace ℝ (Fin (k + 2))} (hx : x ∈ K)
    (n : ℕ) :
    Bijective (toPoint hx n : homology (Kᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) n →ₗ[ℤ]
      homology ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) n) := by
  have hf : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin (k + 2)))) Kᶜ {x}ᶜ :=
    fun _ hy => compl_subset_compl.mpr (singleton_subset_iff.mpr hx) hy
  have hS := compl_inclusion_bijective hK hKc.isBounded hx hf
  -- degrees `0` and `1`: both sides vanish
  have hlow : ∀ {j : ℕ}, j ≤ 1 → Bijective (toPoint hx j) := by
    intro j hj
    have hKbij : Bijective (SingularMayerVietoris.singularHomologyMap
        (subtypeMap (Kᶜ : Set (EuclideanSpace ℝ (Fin (k + 2))))) 0) := by
      have hcomp : subtypeMap (Kᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) =
          (subtypeMap ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2))))).comp
            (restrict (ContinuousMap.id _) Kᶜ {x}ᶜ hf) := rfl
      rw [hcomp, PeriodTorusHigherHomology.singularHomologyMap_comp]
      exact (point_subtypeMap_zero_bijective k x).comp (hS 0)
    have h1 := homology_low_subsingleton (Kᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) hKbij hj
    have h2 := homology_low_subsingleton ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2))))
      (point_subtypeMap_zero_bijective k x) hj
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩
  rcases n with _ | _ | m
  · exact hlow (Nat.zero_le 1)
  · exact hlow le_rfl
  · -- degree `m + 2`: compare the boundary isomorphisms onto `H_{m+1}` of the complements
    have hnat := boundary_naturality (ContinuousMap.id _) Kᶜ {x}ᶜ hf (m + 1)
    have hbK := boundary_bijective (Kᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) (m + 1)
      (Nat.succ_pos m)
    have hbx := boundary_bijective ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) (m + 1)
      (Nat.succ_pos m)
    rw [← hbx.of_comp_iff']
    have h : (boundary ({x}ᶜ : Set (EuclideanSpace ℝ (Fin (k + 2)))) (m + 1)) ∘
        (toPoint hx (m + 1 + 1)) =
        (SingularMayerVietoris.singularHomologyMap
          (restrict (ContinuousMap.id _) Kᶜ {x}ᶜ hf) (m + 1)) ∘ (boundary Kᶜ (m + 1)) :=
      funext fun a => (LinearMap.congr_fun hnat a).symm
    rw [h]
    exact (hS (m + 1)).comp hbK

end Submission.Obl.hs304_newman_cyclic_rigidity.Cyclic.Relative
