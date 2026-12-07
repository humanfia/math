import Submission.SimplexFaces

noncomputable section

namespace Submission.FlagChains

/-- A maximal chain of proper subsets of a set with `n + 1` elements,
recorded by the fact that its rank-`k` member has `k + 1` elements. -/
structure FullChain (n : ℕ) where
  sets : Fin n → Finset (Fin (n + 1))
  card_sets : ∀ k, (sets k).card = k.val + 1
  mono_sets : ∀ {i j}, i ≤ j → sets i ⊆ sets j

namespace FullChain

/-- Extend a maximal proper chain by its top element. -/
def extended {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  if hk : k.val < n then C.sets ⟨k.val, hk⟩ else Finset.univ

@[simp]
theorem card_extended {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    (C.extended k).card = k.val + 1 := by
  rw [extended]
  split_ifs with hk
  · exact C.card_sets ⟨k.val, hk⟩
  · rw [Finset.card_univ, Fintype.card_fin]
    omega

theorem extended_mono {n : ℕ} (C : FullChain n)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    C.extended i ⊆ C.extended j := by
  intro x hx
  by_cases hj : j.val < n
  · have hi : i.val < n := lt_of_le_of_lt hij hj
    have hsubset :=
      C.mono_sets
        (i := (⟨i.val, hi⟩ : Fin n))
        (j := (⟨j.val, hj⟩ : Fin n)) hij
    have hxj := hsubset (by simpa only [extended, dif_pos hi] using hx)
    simpa only [extended, dif_pos hj] using hxj
  · simp only [extended, dif_neg hj, Finset.mem_univ]

/-- The predecessor of an extended chain member, with the empty set
preceding rank zero. -/
def previous {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  if hk : k.val = 0 then ∅
  else C.extended ⟨k.val - 1, by omega⟩

@[simp]
theorem card_previous {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    (C.previous k).card = k.val := by
  rw [previous]
  split_ifs with hk
  · simp [hk]
  · rw [card_extended]
    change k.val - 1 + 1 = k.val
    omega

theorem previous_subset_extended {n : ℕ} (C : FullChain n)
    (k : Fin (n + 1)) :
    C.previous k ⊆ C.extended k := by
  by_cases hk : k.val = 0
  · simp [previous, hk]
  · rw [previous, dif_neg hk]
    apply C.extended_mono
    exact Fin.mk_le_mk.mpr (by omega)

/-- The singleton layer added at one step of a maximal chain. -/
def layer {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    Finset (Fin (n + 1)) :=
  C.extended k \ C.previous k

@[simp]
theorem card_layer {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    (C.layer k).card = 1 := by
  rw [layer, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (C.previous_subset_extended k),
    card_extended, card_previous]
  omega

theorem layer_nonempty {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    (C.layer k).Nonempty :=
  Finset.card_pos.mp (by simp)

/-- The unique vertex introduced at rank `k`. -/
noncomputable def vertex {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    Fin (n + 1) :=
  (C.layer_nonempty k).choose

theorem vertex_mem_layer {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    C.vertex k ∈ C.layer k :=
  (C.layer_nonempty k).choose_spec

theorem vertex_mem_extended {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    C.vertex k ∈ C.extended k :=
  (Finset.mem_sdiff.mp (C.vertex_mem_layer k)).1

theorem vertex_not_mem_previous {n : ℕ} (C : FullChain n)
    (k : Fin (n + 1)) :
    C.vertex k ∉ C.previous k :=
  (Finset.mem_sdiff.mp (C.vertex_mem_layer k)).2

theorem vertex_ne_of_lt {n : ℕ} (C : FullChain n)
    {i j : Fin (n + 1)} (hij : i < j) :
    C.vertex i ≠ C.vertex j := by
  intro heq
  have hj0 : j.val ≠ 0 := by omega
  have hiPrevious : C.vertex i ∈ C.previous j := by
    rw [previous, dif_neg hj0]
    apply C.extended_mono (i := i)
      (j := (⟨j.val - 1, by omega⟩ : Fin (n + 1)))
      (Fin.mk_le_mk.mpr (by omega))
    exact C.vertex_mem_extended i
  exact C.vertex_not_mem_previous j (heq ▸ hiPrevious)

theorem vertex_injective {n : ℕ} (C : FullChain n) :
    Function.Injective C.vertex := by
  intro i j hij
  apply Fin.ext
  by_contra hval
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · exact C.vertex_ne_of_lt hlt hij
  · exact C.vertex_ne_of_lt hgt hij.symm

/-- The ordering of the ground set induced by the successive singleton
layers of a maximal chain. -/
noncomputable def orderEquiv {n : ℕ} (C : FullChain n) :
    Fin (n + 1) ≃ Fin (n + 1) :=
  Equiv.ofBijective C.vertex
    ⟨C.vertex_injective, Finite.surjective_of_injective C.vertex_injective⟩

@[simp]
theorem orderEquiv_apply {n : ℕ} (C : FullChain n) (k : Fin (n + 1)) :
    C.orderEquiv k = C.vertex k :=
  rfl

/-- An extended chain member consists exactly of the vertices introduced
through its rank. -/
theorem extended_eq_image_Iic {n : ℕ} (C : FullChain n)
    (k : Fin (n + 1)) :
    C.extended k = (Finset.Iic k).image C.vertex := by
  have hsubset :
      (Finset.Iic k).image C.vertex ⊆ C.extended k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    exact C.extended_mono (Finset.mem_Iic.mp hj)
      (C.vertex_mem_extended j)
  apply (Finset.eq_of_subset_of_card_le hsubset ?_).symm
  rw [card_extended, Finset.card_image_of_injective _ C.vertex_injective,
    Fin.card_Iic]

/-- The permutation carrying one maximal chain to another rank by rank. -/
noncomputable def chainEquiv {n : ℕ} (C D : FullChain n) :
    Fin (n + 1) ≃ Fin (n + 1) :=
  C.orderEquiv.symm.trans D.orderEquiv

@[simp]
theorem chainEquiv_vertex {n : ℕ} (C D : FullChain n)
    (k : Fin (n + 1)) :
    chainEquiv C D (C.vertex k) = D.vertex k := by
  change D.orderEquiv (C.orderEquiv.symm (C.orderEquiv k)) = D.orderEquiv k
  rw [Equiv.symm_apply_apply]

theorem image_extended_chainEquiv {n : ℕ} (C D : FullChain n)
    (k : Fin (n + 1)) :
    (C.extended k).image (chainEquiv C D) = D.extended k := by
  rw [C.extended_eq_image_Iic, D.extended_eq_image_Iic,
    Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact chainEquiv_vertex C D i

end FullChain

end Submission.FlagChains
