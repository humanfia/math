-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CharacterDecomposition

/-!
# Canonical projectors onto arbitrary sets of characters

An algebraic direct sum permits selecting any subset of the character set,
even when that subset is infinite. The resulting projectors commute with
all intertwining linear maps. This is the naturality needed to apply the
stalk calculation of Lemma 6.1 to sheaves.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

open scoped BigOperators DirectSum Classical

section

variable {K V : Type*} [Field K] [DecidableEq K] [IsAlgClosed K] [CharZero K]
  [AddCommGroup V] [Module K V]
variable (p : ℕ) (hp : 0 < p) (T : Module.End K V)
  (hT : ∀ x : V, ∃ k : ℕ, (T ^ (p ^ k)) x = x)

/-- The inverse of summing the canonical inclusions of the character eigenspaces. -/
noncomputable def spectralDecomposition :
    V ≃ₗ[K] ⨁ a : PowerRoot K p, T.eigenspace a.1 :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap _)
    (powerRoot_eigenspaces_isInternal p hp T hT)).symm

@[simp]
theorem spectralDecomposition_apply_coe (a : PowerRoot K p) (x : T.eigenspace a.1) :
    spectralDecomposition p hp T hT (x : V) =
      DirectSum.lof K (PowerRoot K p) (fun a => T.eigenspace a.1) a x := by
  apply (LinearEquiv.symm_apply_eq _).mpr
  exact (DirectSum.coeLinearMap_lof (fun a : PowerRoot K p => T.eigenspace a.1) a x).symm

include hp hT in
/-- A linear map is determined by its values on all the character eigenspaces. -/
theorem linearMap_ext_on_powerRoot_eigenspaces {N : Type*} [AddCommGroup N] [Module K N]
    {f g : V →ₗ[K] N}
    (h : ∀ (a : PowerRoot K p) (x : V), T x = a.1 • x → f x = g x) : f = g := by
  have hle : (⨆ a : PowerRoot K p, T.eigenspace a.1) ≤ LinearMap.ker (f - g) := by
    refine iSup_le fun a x hx => ?_
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using
      h a x (Module.End.mem_eigenspace_iff.mp hx)
  rw [iSup_powerRoot_eigenspace_eq_top p hp T hT] at hle
  ext x
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using
    hle (Submodule.mem_top : x ∈ (⊤ : Submodule K V))

/-- Select the summands whose eigenvalues lie in `D`. -/
noncomputable def spectralProjector (D : Set (PowerRoot K p)) : Module.End K V := by
  classical
  exact (DirectSum.toModule K (PowerRoot K p) V
    (fun a => if a ∈ D then (T.eigenspace a.1).subtype else 0)).comp
    (spectralDecomposition p hp T hT).toLinearMap

/-- The defining action on an eigenspace determines the projector uniquely. -/
theorem spectralProjector_apply_of_eigen (D : Set (PowerRoot K p))
    (a : PowerRoot K p) (x : V) (hx : T x = a.1 • x) :
    spectralProjector p hp T hT D x = if a ∈ D then x else 0 := by
  classical
  have heig : x ∈ T.eigenspace a.1 := Module.End.mem_eigenspace_iff.mpr hx
  have heq := spectralDecomposition_apply_coe p hp T hT a ⟨x, heig⟩
  simp only [spectralProjector, LinearMap.comp_apply, LinearEquiv.coe_coe, heq,
    DirectSum.toModule_lof]
  split_ifs <;> rfl

@[simp]
theorem spectralProjector_univ : spectralProjector p hp T hT Set.univ = 1 := by
  apply linearMap_ext_on_powerRoot_eigenspaces p hp T hT
  intro a x hx
  simp [spectralProjector_apply_of_eigen p hp T hT Set.univ a x hx]

@[simp]
theorem spectralProjector_empty : spectralProjector p hp T hT ∅ = 0 := by
  apply linearMap_ext_on_powerRoot_eigenspaces p hp T hT
  intro a x hx
  simp [spectralProjector_apply_of_eigen p hp T hT ∅ a x hx]

/-- Intersection of character sets corresponds to multiplication of projectors. -/
theorem spectralProjector_mul (D E : Set (PowerRoot K p)) :
    spectralProjector p hp T hT D * spectralProjector p hp T hT E =
      spectralProjector p hp T hT (D ∩ E) := by
  classical
  apply linearMap_ext_on_powerRoot_eigenspaces p hp T hT
  intro a x hx
  simp only [Module.End.mul_apply, spectralProjector_apply_of_eigen p hp T hT E a x hx]
  by_cases hE : a ∈ E <;> simp [hE, spectralProjector_apply_of_eigen p hp T hT D a x hx,
    spectralProjector_apply_of_eigen p hp T hT (D ∩ E) a x hx]

theorem spectralProjector_idempotent (D : Set (PowerRoot K p)) :
    IsIdempotentElem (spectralProjector p hp T hT D) := by
  change _ * _ = _
  rw [spectralProjector_mul, Set.inter_self]

theorem spectralProjector_commute (D E : Set (PowerRoot K p)) :
    Commute (spectralProjector p hp T hT D) (spectralProjector p hp T hT E) := by
  change _ * _ = _ * _
  rw [spectralProjector_mul, spectralProjector_mul, Set.inter_comm]

theorem spectralProjector_mul_of_disjoint (D E : Set (PowerRoot K p)) (h : Disjoint D E) :
    spectralProjector p hp T hT D * spectralProjector p hp T hT E = 0 := by
  rw [spectralProjector_mul, Set.disjoint_iff_inter_eq_empty.mp h, spectralProjector_empty]

/-- A finite partition produces a complete orthogonal family of projectors. -/
theorem sum_spectralProjector_eq_one {ι : Type*} [Fintype ι]
    (D : ι → Set (PowerRoot K p)) (hD : ∀ a, ∃! i, a ∈ D i) :
    (∑ i, spectralProjector p hp T hT (D i)) = 1 := by
  classical
  apply linearMap_ext_on_powerRoot_eigenspaces p hp T hT
  intro a x hx
  simp only [LinearMap.sum_apply, Module.End.one_apply]
  obtain ⟨i, hi, hui⟩ := hD a
  rw [Finset.sum_eq_single i]
  · rw [spectralProjector_apply_of_eigen p hp T hT (D i) a x hx, ite_eq_left hi]
  · intro j _ hji
    rw [spectralProjector_apply_of_eigen p hp T hT (D j) a x hx,
      ite_eq_right (fun hj => hji (hui j hj))]
  · simp

section Naturality

variable {V' : Type*} [AddCommGroup V'] [Module K V']
variable (T' : Module.End K V') (hT' : ∀ y : V', ∃ k : ℕ, (T' ^ (p ^ k)) y = y)

/-- Character projectors are natural for every linear intertwiner. -/
theorem spectralProjector_natural (f : V →ₗ[K] V')
    (hf : f.comp T = T'.comp f) (D : Set (PowerRoot K p)) :
    f.comp (spectralProjector p hp T hT D) =
      (spectralProjector p hp T' hT' D).comp f := by
  classical
  apply linearMap_ext_on_powerRoot_eigenspaces p hp T hT
  intro a x hx
  have hfx : T' (f x) = a.1 • f x := by
    rw [← LinearMap.comp_apply, ← hf, LinearMap.comp_apply, hx, f.map_smul]
  simp only [LinearMap.comp_apply,
    spectralProjector_apply_of_eigen p hp T hT D a x hx,
    spectralProjector_apply_of_eigen p hp T' hT' D a (f x) hfx]
  split_ifs <;> simp

end Naturality

end

end Submission.Lib.HS304SheafCharacters
