-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CharacterProjectors
import Submission.Lib.HS304Characters.Basic

/-!
# Locally constant functions under compact p-adic actions

Every locally constant function on a compact p-adic space is fixed by an
open subgroup. Applying the dimension-free algebraic decomposition gives
the character decomposition for such functions, including functions on
individual compact orbits.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

open Filter Set Topology
open scoped DirectSum

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Compactness

variable {G X Y : Type*} [AddGroup G] [TopologicalSpace G] [TopologicalSpace X]
  [AddAction G X] [ContinuousVAdd G X]

/-- Small group elements preserve a locally constant function near an entire compact set. -/
theorem locallyConstant_invariant_near_compact (f : LocallyConstant X Y)
    (C : Set X) (hC : IsCompact C) :
    ∃ (A : Set G) (V : Set X), A ∈ 𝓝 (0 : G) ∧ IsOpen V ∧ C ⊆ V ∧
      ∀ a ∈ A, ∀ x ∈ V, f (a +ᵥ x) = f x := by
  have hopen : IsOpen {z : G × X | f (z.1 +ᵥ z.2) = f z.2} := by
    exact ((f.isLocallyConstant.comp_continuous continuous_vadd).prodMk
      (f.isLocallyConstant.comp_continuous continuous_snd)) {z : Y × Y | z.1 = z.2}
  have hmem : {z : G × X | f (z.1 +ᵥ z.2) = f z.2} ∈
      𝓝 (0 : G) ×ˢ 𝓝ˢ C := by
    refine hC.mem_prod_nhdsSet_of_forall fun x _ => ?_
    rw [← nhds_prod_eq]
    exact hopen.mem_nhds (by simp)
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp hmem
  obtain ⟨V, hV, hCV, hVB⟩ := mem_nhdsSet_iff_exists.mp hB
  exact ⟨A, V, hA, hV, hCV, fun a ha x hx =>
    hAB (show (a, x) ∈ A ×ˢ B from ⟨ha, hVB hx⟩)⟩

/-- On a compact space, local constancy gives a common neighborhood of the identity
preserving the whole function. -/
theorem locallyConstant_eventually_invariant [CompactSpace X] (f : LocallyConstant X Y) :
    ∀ᶠ a in 𝓝 (0 : G), ∀ x : X, f (a +ᵥ x) = f x := by
  obtain ⟨A, V, hA, _, hXV, hf⟩ :=
    locallyConstant_invariant_near_compact (G := G) f univ isCompact_univ
  exact mem_of_superset hA fun a ha x => hf a ha x (hXV (mem_univ x))

end Compactness

section LinearAction

variable {G X K : Type*} [AddGroup G] [TopologicalSpace G] [TopologicalSpace X]
  [AddAction G X] [ContinuousVAdd G X] [Semiring K]

/-- Pullback along translation by `a` on locally constant functions. -/
def locallyConstantTranslate (a : G) : Module.End K (LocallyConstant X K) :=
  LocallyConstant.comapₗ K ⟨fun x => a +ᵥ x, continuous_const_vadd a⟩

@[simp]
theorem locallyConstantTranslate_apply (a : G) (f : LocallyConstant X K) (x : X) :
    locallyConstantTranslate (K := K) a f x = f (a +ᵥ x) := rfl

theorem locallyConstantTranslate_pow_apply (a : G) (m : ℕ)
    (f : LocallyConstant X K) (x : X) :
    (locallyConstantTranslate (K := K) a ^ m) f x = f ((m • a) +ᵥ x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', Module.End.mul_apply, locallyConstantTranslate_apply, ih]
      rw [succ_nsmul, add_vadd]

end LinearAction

section Padic

variable {p : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [AddAction (PadicInt p) X] [ContinuousVAdd (PadicInt p) X]

variable {K : Type*} [Field K]

/-- The inverse-generator operator on locally constant functions is locally p-power periodic. -/
theorem locallyConstantTranslate_locally_periodic (f : LocallyConstant X K) :
    ∃ k : ℕ, (locallyConstantTranslate (K := K) (-1 : PadicInt p) ^ (p ^ k)) f = f := by
  obtain ⟨k, hk⟩ :=
    Submission.Lib.HS304Characters.exists_pow_forall_vadd_eq (p := p) f.isLocallyConstant
  refine ⟨k, ?_⟩
  ext x
  rw [locallyConstantTranslate_pow_apply]
  change f.toFun ((p ^ k) • (-1 : PadicInt p) +ᵥ x) = f.toFun x
  simpa only [nsmul_eq_mul, Nat.cast_pow] using hk (-1) x

variable [DecidableEq K] [IsAlgClosed K] [CharZero K]

/-- The concrete character direct sum of locally constant functions on a compact p-adic space. -/
theorem locallyConstant_powerRoot_eigenspaces_isInternal :
    DirectSum.IsInternal (fun a : PowerRoot K p =>
      (locallyConstantTranslate (K := K) (-1 : PadicInt p) :
        Module.End K (LocallyConstant X K)).eigenspace a.1) :=
  powerRoot_eigenspaces_isInternal p (Fact.out : p.Prime).pos _
    locallyConstantTranslate_locally_periodic

end Padic

end Submission.Lib.HS304SheafCharacters
