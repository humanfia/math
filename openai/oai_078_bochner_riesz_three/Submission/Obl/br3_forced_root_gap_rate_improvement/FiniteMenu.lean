import Mathlib

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

/-- A finite alphabet enumerating exactly the keys of a finite family. -/
structure FiniteMenu {I K : Type*} (key : I → K) where
  count : ℕ
  decode : Fin count → K
  index : I → Fin count
  decode_index : ∀ i, decode (index i) = key i
  decode_injective : Function.Injective decode

noncomputable def finiteMenu {I K : Type*} [Fintype I] (key : I → K) : FiniteMenu key := by
  classical
  let keys := Finset.univ.image key
  let KeyType := {k // k ∈ keys}
  let e : Fin (Fintype.card KeyType) ≃ KeyType := (Fintype.equivFin KeyType).symm
  refine ⟨Fintype.card KeyType, fun j => (e j).val,
    fun i => e.symm ⟨key i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, ?_, ?_⟩
  · intro i
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · intro i j h
    exact e.injective (Subtype.ext h)

namespace FiniteMenu

variable {I K : Type*} {key : I → K} (M : FiniteMenu key)

/-- Encode an occupied key, with an arbitrary completion away from the
finite menu. The completion is never used on actual physical keys. -/
noncomputable def encode [Nonempty (Fin M.count)] (k : K) : Fin M.count := by
  classical
  exact if h : ∃ q, M.decode q = k then Classical.choose h else Classical.choice inferInstance

@[simp] theorem encode_decode [Nonempty (Fin M.count)] (q : Fin M.count) :
    M.encode (M.decode q) = q := by
  classical
  have he : ∃ q', M.decode q' = M.decode q := ⟨q, rfl⟩
  unfold encode
  rw [dif_pos he]
  exact M.decode_injective (Classical.choose_spec he)

@[simp] theorem encode_key [Nonempty (Fin M.count)] (i : I) :
    M.encode (key i) = M.index i := by
  rw [← M.decode_index i, M.encode_decode]

theorem index_eq_iff (i j : I) : M.index i = M.index j ↔ key i = key j := by
  rw [← M.decode_index i, ← M.decode_index j]
  exact M.decode_injective.eq_iff.symm

end FiniteMenu

end Submission.Obl.br3_forced_root_gap_rate_improvement
