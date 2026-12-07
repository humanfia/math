import Mathlib.LinearAlgebra.RootSystem.Hom
import Mathlib.LinearAlgebra.RootSystem.Irreducible

namespace Submission.RootPairingEquiv

open RootPairing

variable {R ι κ M N M₂ N₂ : Type*} [Field R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P : RootPairing ι R M N} {Q : RootPairing κ R M₂ N₂}

lemma coroot'_weightEquiv (e : P.Equiv Q) (i : ι) (x : M) :
    Q.coroot' (e.indexEquiv i) (e.weightEquiv P Q x) = P.coroot' i x := by
  have h := RootPairing.Hom.weight_coweight_transpose_apply P Q
    (Q.coroot (e.indexEquiv i)) e.toHom
  have hx := DFunLike.congr_fun h x
  rw [RootPairing.Hom.coroot_coweightMap_apply P Q (e.indexEquiv i) e.toHom] at hx
  simpa using hx

lemma weightEquiv_reflection (e : P.Equiv Q) (i : ι) (x : M) :
    e.weightEquiv P Q (P.reflection i x) =
      Q.reflection (e.indexEquiv i) (e.weightEquiv P Q x) := by
  rw [P.reflection_apply, Q.reflection_apply, map_sub, map_smul]
  rw [show e.weightEquiv P Q (P.root i) = Q.root (e.indexEquiv i) by
    exact RootPairing.Hom.root_weightMap_apply P Q i e.toHom]
  rw [coroot'_weightEquiv e]

variable [P.IsIrreducible]

/-- Irreducibility is invariant under equivalence of root pairings. -/
theorem isIrreducible (e : P.Equiv Q) : Q.IsIrreducible := by
  let E := e.weightEquiv P Q
  letI : Nontrivial M := RootPairing.IsIrreducible.nontrivial P
  letI : Nontrivial M₂ := E.symm.toEquiv.nontrivial
  apply RootPairing.IsIrreducible.mk' (K := R) Q
  intro q hq hq0
  let p : Submodule R M := q.comap E.toLinearMap
  have hp0 : p ≠ ⊥ := by
    intro hp
    apply hq0
    apply le_antisymm
    · intro y hy
      obtain ⟨x, rfl⟩ := E.surjective y
      have hx : x ∈ p := by
        change E x ∈ q
        exact hy
      rw [hp] at hx
      simpa using congrArg E (show x = 0 by simpa using hx)
    · exact bot_le
  have hp_inv : ∀ i, p ∈ Module.End.invtSubmodule (P.reflection i) := by
    intro i
    rw [Module.End.mem_invtSubmodule]
    intro x hx
    have hxq : E x ∈ q := hx
    change E (P.reflection i x) ∈ q
    rw [weightEquiv_reflection e]
    exact (Module.End.mem_invtSubmodule (Q.reflection (e.indexEquiv i))).mp
      (hq (e.indexEquiv i)) hxq
  have hp_top := RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection p hp_inv hp0
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := E.surjective y
  have hx : x ∈ p := by rw [hp_top]; simp
  exact hx

end Submission.RootPairingEquiv
