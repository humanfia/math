module

public import Mathlib
import all Submission.Obl.hs304_as_sphere_homology_detection.Straightening
import all Submission.Obl.hs304_as_sphere_homology_detection.Affine
import all Submission.Obl.hs304_as_sphere_homology_detection.Singular
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

namespace Submission.Obl.hs304_as_sphere_homology_detection

open Set Mathoverflow1973
open SingularMayerVietoris

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Affine straightening preserves the class of a small singular cycle.
The fillers stay in the convex hull of the original simplex. -/
theorem exists_straightening_filler (n : ℕ) :
    ∃ H : Chains (Punctured E) n →ₗ[ℤ] Chains (Punctured E) (n + 1),
      (∀ σ : C(Simplex n, Punctured E), simplexSafe σ →
        H (chainSimplex (Punctured E) n σ) ∈ supported (carrier σ) (n + 1)) ∧
      ∀ c : Chains (Punctured E) n, c ∈ goodChains n →
        ((chainComplex (Punctured E)).d n (n - 1)).hom c = 0 →
        boundary (Punctured E) n (H c) = c - straighten n c := by
  classical
  induction n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · intro σ hσ
      exact Submodule.zero_mem _
    · intro c hc hcycle
      simp only [LinearMap.zero_apply, map_zero, straighten_zero, sub_self]
  | succ n ih =>
    obtain ⟨H, hHsupport, hHcycle⟩ := ih
    have hfill : ∀ (σ : C(Simplex (n + 1), Punctured E)), simplexSafe σ →
        ∃ b : Chains (Punctured E) (n + 1 + 1),
          boundary (Punctured E) (n + 1) b =
            chainSimplex (Punctured E) (n + 1) σ - straightSimplex (n + 1) σ -
              H (boundary (Punctured E) n (chainSimplex (Punctured E) (n + 1) σ)) ∧
          b ∈ supported (carrier σ) (n + 1 + 1) := by
      intro σ hσ
      let a := chainSimplex (Punctured E) (n + 1) σ
      let z := a - straightSimplex (n + 1) σ - H (boundary (Punctured E) n a)
      have hgood : boundary (Punctured E) n a ∈ goodChains n :=
        good_boundary n (simplex_mem_good σ hσ)
      have hcycle : ((chainComplex (Punctured E)).d n (n - 1)).hom
          (boundary (Punctured E) n a) = 0 := by
        exact congrArg (fun f => ModuleCat.Hom.hom f a)
          ((chainComplex (Punctured E)).d_comp_d (n + 1) n (n - 1))
      have hzcycle : ((chainComplex (Punctured E)).d (n + 1) (n + 1 - 1)).hom z = 0 := by
        change boundary (Punctured E) n z = 0
        have hs := straighten_boundary_simplex n σ hσ
        rw [straighten_simplex] at hs
        dsimp only [z]
        rw [map_sub, map_sub, hs, hHcycle _ hgood hcycle]
        abel
      have hzsupport : z ∈ supported (carrier σ) (n + 1) := by
        apply Submodule.sub_mem _
        · exact Submodule.sub_mem _ (simplexChain_mem_supported _ _ σ (simplex_range_carrier σ))
            (straightSimplex_supported σ hσ)
        · dsimp only [a]
          rw [boundary, chainSimplex, FirstHurewicz.boundary_simplex, map_sum]
          apply Submodule.sum_mem
          intro i _
          rw [map_zsmul]
          apply (supported (carrier σ) (n + 1)).toAddSubgroup.zsmul_mem
          exact supported_mono (carrier_comp_subset σ (face n i)) (n + 1)
            (hHsupport (σ.comp (face n i)) (simplexSafe_face hσ i))
      letI := carrier_contractible σ hσ
      exact supported_cycle_bounds (carrier σ) (n + 1) (Nat.succ_ne_zero n) z hzsupport hzcycle
    let fill : C(Simplex (n + 1), Punctured E) → Chains (Punctured E) (n + 1 + 1) :=
      fun σ => if hσ : simplexSafe σ then (hfill σ hσ).choose else 0
    let H' : Chains (Punctured E) (n + 1) →ₗ[ℤ] Chains (Punctured E) (n + 1 + 1) :=
      FirstHurewicz.chainLift (Punctured E) (n + 1) fill
    have hH' (σ : C(Simplex (n + 1), Punctured E)) (hσ : simplexSafe σ) :
        H' (chainSimplex (Punctured E) (n + 1) σ) = (hfill σ hσ).choose := by
      simp only [H', chainSimplex, FirstHurewicz.chainLift_simplex, fill, dite_eq_left hσ]
    refine ⟨H', ?_, ?_⟩
    · intro σ hσ
      rw [hH' σ hσ]
      exact (hfill σ hσ).choose_spec.2
    · intro c hc hcycle
      let L : Chains (Punctured E) (n + 1) →ₗ[ℤ] Chains (Punctured E) (n + 1) :=
        (boundary (Punctured E) (n + 1)).comp H' - LinearMap.id + straighten (n + 1) +
          H.comp (boundary (Punctured E) n)
      have hker : goodChains (n + 1) ≤ LinearMap.ker L := by
        apply Submodule.span_le.mpr
        rintro _ ⟨σ, hσ, rfl⟩
        change L (chainSimplex (Punctured E) (n + 1) σ) = 0
        dsimp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.id_apply]
        rw [hH' σ hσ, (hfill σ hσ).choose_spec.1, straighten_simplex]
        abel
      have he := hker hc
      change L c = 0 at he
      have hzero : boundary (Punctured E) n c = 0 := hcycle
      dsimp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.id_apply] at he
      rw [hzero, map_zero, add_zero] at he
      apply eq_sub_iff_add_eq.mpr
      calc
        boundary (Punctured E) (n + 1) (H' c) + straighten (n + 1) c =
            (boundary (Punctured E) (n + 1) (H' c) - c + straighten (n + 1) c) + c := by abel
        _ = c := by rw [he, zero_add]

theorem cocycle_straightening (n : ℕ) (F : Chains (Punctured E) n →ₗ[ℤ] ℚ)
    (hF : ∀ b : Chains (Punctured E) (n + 1), F (boundary (Punctured E) n b) = 0)
    (c : Chains (Punctured E) n) (hc : c ∈ goodChains n)
    (hcycle : ((chainComplex (Punctured E)).d n (n - 1)).hom c = 0) :
    F c = F (straighten n c) := by
  obtain ⟨H, hHsupport, hHcycle⟩ := exists_straightening_filler (E := E) n
  have he := hF (H c)
  rw [hHcycle c hc hcycle, map_sub, sub_eq_zero] at he
  exact he

end

end Submission.Obl.hs304_as_sphere_homology_detection
