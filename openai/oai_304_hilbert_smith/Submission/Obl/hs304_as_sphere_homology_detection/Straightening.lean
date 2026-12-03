module

public import Mathlib
import all Submission.Obl.hs304_as_sphere_homology_detection.Affine
import all Submission.Obl.hs304_as_sphere_homology_detection.Singular
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

namespace Submission.Obl.hs304_as_sphere_homology_detection

open Set Mathoverflow1973
open SingularMayerVietoris

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def simplexSafe {n : ℕ} (σ : C(Simplex n, Punctured E)) : Prop :=
  Safe (fun t => (σ t : E))

def carrier {n : ℕ} (σ : C(Simplex n, Punctured E)) : Set (Punctured E) :=
  Subtype.val ⁻¹' convexHull ℝ (range (fun t => (σ t : E)))

theorem simplexSafe_face {n : ℕ} {σ : C(Simplex (n + 1), Punctured E)}
    (hσ : simplexSafe σ) (i : Fin (n + 2)) : simplexSafe (σ.comp (face n i)) :=
  hσ.comp (face n i)

theorem carrier_comp_subset {n m : ℕ} (σ : C(Simplex n, Punctured E))
    (f : C(Simplex m, Simplex n)) : carrier (σ.comp f) ⊆ carrier σ := by
  intro x hx
  exact convexHull_mono (range_comp_subset_range f (fun t => (σ t : E))) hx

theorem simplex_range_carrier {n : ℕ} (σ : C(Simplex n, Punctured E)) :
    range σ ⊆ carrier σ := by
  rintro _ ⟨t, rfl⟩
  exact subset_convexHull ℝ _ (mem_range_self t)

def carrierHomeomorph {n : ℕ} (σ : C(Simplex n, Punctured E)) (hσ : simplexSafe σ) :
    carrier σ ≃ₜ convexHull ℝ (range (fun t => (σ t : E))) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, hσ.ne_zero y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem carrier_contractible {n : ℕ} (σ : C(Simplex n, Punctured E))
    (hσ : simplexSafe σ) : ContractibleSpace (carrier σ) := by
  letI : ContractibleSpace (convexHull ℝ (range (fun t => (σ t : E)))) :=
    (convex_convexHull ℝ _).contractibleSpace
      ⟨σ (vertex n 0), subset_convexHull ℝ _ (mem_range_self (vertex n 0))⟩
  exact (carrierHomeomorph σ hσ).contractibleSpace

def straightSimplex (n : ℕ) (σ : C(Simplex n, Punctured E)) : Chains (Punctured E) n := by
  classical
  exact if hσ : simplexSafe σ then
    chainSimplex (Punctured E) n
      (puncturedAffine (fun i => (σ (vertex n i) : E)) (hσ.comp (vertex n))) else 0

def straighten (n : ℕ) : Chains (Punctured E) n →ₗ[ℤ] Chains (Punctured E) n :=
  FirstHurewicz.chainLift (Punctured E) n (straightSimplex n)

@[simp] theorem straighten_simplex (n : ℕ) (σ : C(Simplex n, Punctured E)) :
    straighten n (chainSimplex (Punctured E) n σ) = straightSimplex n σ :=
  FirstHurewicz.chainLift_simplex (Punctured E) n _ σ

theorem straightSimplex_of_safe {n : ℕ} (σ : C(Simplex n, Punctured E)) (hσ : simplexSafe σ) :
    straightSimplex n σ = chainSimplex (Punctured E) n
      (puncturedAffine (fun i => (σ (vertex n i) : E)) (hσ.comp (vertex n))) := by
  simp only [straightSimplex, dite_eq_left hσ]

def goodChains (n : ℕ) : Submodule ℤ (Chains (Punctured E) n) :=
  Submodule.span ℤ (chainSimplex (Punctured E) n '' {σ | simplexSafe σ})

theorem simplex_mem_good {n : ℕ} (σ : C(Simplex n, Punctured E)) (hσ : simplexSafe σ) :
    chainSimplex (Punctured E) n σ ∈ goodChains n :=
  Submodule.subset_span ⟨σ, hσ, rfl⟩

theorem good_boundary (n : ℕ) {c : Chains (Punctured E) (n + 1)}
    (hc : c ∈ goodChains (n + 1)) : boundary (Punctured E) n c ∈ goodChains n := by
  have h : goodChains (n + 1) ≤ (goodChains n).comap (boundary (Punctured E) n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨σ, hσ, rfl⟩
    change boundary (Punctured E) n (chainSimplex (Punctured E) (n + 1) σ) ∈ goodChains n
    rw [boundary, chainSimplex, FirstHurewicz.boundary_simplex]
    exact Submodule.sum_mem _ fun i _ => (goodChains n).toAddSubgroup.zsmul_mem
      (simplex_mem_good _ (simplexSafe_face hσ i)) _
  exact h hc

theorem straighten_boundary_simplex (n : ℕ) (σ : C(Simplex (n + 1), Punctured E))
    (hσ : simplexSafe σ) :
    boundary (Punctured E) n (straighten (n + 1) (chainSimplex (Punctured E) (n + 1) σ)) =
      straighten n (boundary (Punctured E) n (chainSimplex (Punctured E) (n + 1) σ)) := by
  rw [straighten_simplex, straightSimplex_of_safe σ hσ, boundary, chainSimplex,
    FirstHurewicz.boundary_simplex, FirstHurewicz.boundary_simplex, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, straighten_simplex, straightSimplex_of_safe _ (simplexSafe_face hσ i),
    puncturedAffine_face]
  congr 2
  ext t
  change affine _ t = affine _ t
  unfold affine
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [face_vertex]

theorem straightSimplex_supported {n : ℕ} (σ : C(Simplex n, Punctured E))
    (hσ : simplexSafe σ) : straightSimplex n σ ∈ supported (carrier σ) n := by
  rw [straightSimplex_of_safe σ hσ]
  apply simplexChain_mem_supported
  rintro _ ⟨t, rfl⟩
  exact convexHull_mono (range_comp_subset_range (vertex n) (fun t => (σ t : E)))
    (affine_mem_convexHull (fun i => (σ (vertex n i) : E)) t)

theorem straighten_zero (c : Chains (Punctured E) 0) : straighten 0 c = c := by
  have h : (straighten 0 : Chains (Punctured E) 0 →ₗ[ℤ] _) = LinearMap.id := by
    apply FirstHurewicz.chainMap_ext
    intro σ
    have hs : simplexSafe σ := by
      change 0 ∉ convexHull ℝ (range (fun t => (σ t : E)))
      have hconst : (fun t => (σ t : E)) = fun _ => (σ (vertex 0 0) : E) := by
        funext t
        exact congrArg (fun t => (σ t : E)) (FirstHurewicz.simplexZero_eq_vertex t)
      rw [hconst, range_const, convexHull_singleton]
      exact fun hz => (σ (vertex 0 0)).property (Set.mem_singleton_iff.mp hz).symm
    rw [straighten_simplex, straightSimplex_of_safe σ hs]
    apply congrArg (chainSimplex (Punctured E) 0)
    ext t
    rw [FirstHurewicz.simplexZero_eq_vertex t]
    exact affine_vertex _ 0
  exact LinearMap.congr_fun h c

end

end Submission.Obl.hs304_as_sphere_homology_detection
