/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 921bfed240d12d589ba770fc0ea8c1a92265b9a6.
Source: Submission/Obl/br3_selected_critical_information_profile/FiniteCoreCoordinateCode.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/FiniteCoreCoordinateCode.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 3bbce5cd8932204e7691f3a4f7847bd12acee9b6.
Source: Submission/Obl/br3_transport_of_cap_bounds/FiniteCoreCoordinateCode.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.FiniteProductCore

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3FiniteCore
open scoped Classical

variable {Ω Q Θ : Type*} [Fintype Ω] [DecidableEq Q] [DecidableEq Θ] {k : ℕ}

/-- One common finite alphabet for all coordinate observations, even
when the original symbols are integers or lie in any infinite type. -/
noncomputable def finiteCoreCoordinateAlphabet (C : Fin k → Ω → Q) : Finset Q :=
  univ.image (fun u : Fin k × Ω => C u.1 u.2)

abbrev FiniteCoreCoordinateCode (C : Fin k → Ω → Q) := ↥(finiteCoreCoordinateAlphabet C)

noncomputable def finiteCoreCoordinateCode (C : Fin k → Ω → Q) (j : Fin k) (ω : Ω) :
    FiniteCoreCoordinateCode C :=
  ⟨C j ω, mem_image.mpr ⟨(j, ω), mem_univ _, rfl⟩⟩

lemma finiteCore_fiberIn_injective_comp {S T : Type*} [DecidableEq S] [DecidableEq T]
    (p : Ω → ℝ) (A : Finset Ω) (x : Ω → S) (f : S → T) (hf : Function.Injective f) (s : S) :
    fiberIn p A (fun ω => f (x ω)) (f s) = fiberIn p A x s := by
  unfold fiberIn
  congr 1
  ext ω
  simp only [mem_filter, hf.eq_iff]

lemma finiteCoreCoordinateCode_joint_fiber (p : Ω → ℝ) (A : Finset Ω)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) (j : Fin k) (t : Θ) (q : FiniteCoreCoordinateCode C) :
    fiberIn p A (fun ω => (θ ω, finiteCoreCoordinateCode C j ω)) (t, q) =
      fiberIn p A (fun ω => (θ ω, C j ω)) (t, q.val) := by
  symm
  exact finiteCore_fiberIn_injective_comp p A (fun ω => (θ ω, finiteCoreCoordinateCode C j ω))
    (fun u : Θ × FiniteCoreCoordinateCode C => (u.1, u.2.val))
    (by
      intro a b h
      apply Prod.ext
      · exact congrArg (fun u : Θ × Q => u.1) h
      · exact Subtype.ext (congrArg (fun u : Θ × Q => u.2) h)) (t, q)

lemma finiteCoreCoordinateCode_tuple_fiber (p : Ω → ℝ) (A : Finset Ω)
    (θ : Ω → Θ) (C : Fin k → Ω → Q) (t : Θ) (q : Fin k → FiniteCoreCoordinateCode C) :
    fiberIn p A (fun ω => (θ ω, fun j => finiteCoreCoordinateCode C j ω)) (t, q) =
      fiberIn p A (fun ω => (θ ω, fun j => C j ω)) (t, fun j => (q j).val) := by
  symm
  apply finiteCore_fiberIn_injective_comp p A
    (fun ω => (θ ω, fun j => finiteCoreCoordinateCode C j ω))
    (fun u : Θ × (Fin k → FiniteCoreCoordinateCode C) => (u.1, fun j => (u.2 j).val)) _ (t, q)
  intro a b h
  apply Prod.ext
  · exact congrArg (fun u : Θ × (Fin k → Q) => u.1) h
  · funext j
    exact Subtype.ext (congrFun (congrArg (fun u : Θ × (Fin k → Q) => u.2) h) j)

/-- Decode the finite-alphabet coordinate product back to ALL original
coordinate symbols. Missing symbols have zero joint mass. -/
theorem finiteCoreCoordinateCode_product_decode (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (A : Finset Ω) (θ : Ω → Θ) (C : Fin k → Ω → Q) {K : ℝ} (hK : 0 ≤ K)
    (hprod : ∀ t (q : Fin k → FiniteCoreCoordinateCode C),
      fiberIn p A (fun ω => (θ ω, fun j => finiteCoreCoordinateCode C j ω)) (t, q) *
          fiberIn p A θ t ^ (k - 1) ≤
        K * ∏ j, fiberIn p A (fun ω => (θ ω, finiteCoreCoordinateCode C j ω)) (t, q j))
    (t : Θ) (q : Fin k → Q) :
    fiberIn p A (fun ω => (θ ω, fun j => C j ω)) (t, q) * fiberIn p A θ t ^ (k - 1) ≤
      K * ∏ j, fiberIn p A (fun ω => (θ ω, C j ω)) (t, q j) := by
  by_cases hpos : 0 < fiberIn p A (fun ω => (θ ω, fun j => C j ω)) (t, q)
  · obtain ⟨ω, _, hω, _⟩ := exists_of_fiberIn_pos hpos
    have hq : ∀ j, C j ω = q j := fun j => congrFun (congrArg Prod.snd hω) j
    let q' : Fin k → FiniteCoreCoordinateCode C := fun j =>
      ⟨q j, mem_image.mpr ⟨(j, ω), mem_univ _, hq j⟩⟩
    have h := hprod t q'
    simp only [finiteCoreCoordinateCode_tuple_fiber, finiteCoreCoordinateCode_joint_fiber] at h
    exact h
  · have hzero : fiberIn p A (fun ω => (θ ω, fun j => C j ω)) (t, q) = 0 :=
      le_antisymm (le_of_not_gt hpos) (fiberIn_nonneg hp _ _ _)
    rw [hzero, zero_mul]
    exact mul_nonneg hK (prod_nonneg (fun j _ => fiberIn_nonneg hp _ _ _))

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
