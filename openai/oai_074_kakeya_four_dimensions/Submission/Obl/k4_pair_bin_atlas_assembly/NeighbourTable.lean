import Mathlib

namespace Submission.Obl.k4_pair_bin_atlas_assembly

open Finset

/-- The coordinatewise integer neighbours of one jet bin. -/
def binNeighbours {d : ℕ} (β : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => Finset.Icc (β i - 1) (β i + 1))

theorem mem_binNeighbours {d : ℕ} (β β' : Fin d → ℤ) :
    β' ∈ binNeighbours β ↔ ∀ i, |β' i - β i| ≤ 1 := by
  simp only [binNeighbours, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  constructor
  · intro h i
    have hi := h i
    omega
  · intro h i
    have hi := h i
    omega

theorem card_binNeighbours {d : ℕ} (β : Fin d → ℤ) :
    (binNeighbours β).card = 3 ^ d := by
  have hi (i : Fin d) : (Finset.Icc (β i - 1) (β i + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  simp [binNeighbours, Fintype.card_piFinset, hi]

/-- The finitely many keys compatible with one old witness source. -/
def witnessKeys {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (s : ι) : Finset (Φ × (Fin d → ℤ)) :=
  (bins s).biUnion fun β => (binNeighbours β).image (fun β' => (frame s, β'))

theorem mem_witnessKeys {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (s : ι) (key : Φ × (Fin d → ℤ)) :
    key ∈ witnessKeys frame bins s ↔
      key.1 = frame s ∧ ∃ β ∈ bins s, ∀ i, |key.2 i - β i| ≤ 1 := by
  simp only [witnessKeys, Finset.mem_biUnion, Finset.mem_image, mem_binNeighbours]
  constructor
  · rintro ⟨β, hβ, β', hnear, hkey⟩
    subst key
    exact ⟨rfl, β, hβ, hnear⟩
  · rintro ⟨hframe, β, hβ, hnear⟩
    exact ⟨β, hβ, key.2, hnear, Prod.ext hframe.symm rfl⟩

theorem witnessKeys_card_le {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (s : ι)
    (hcard : (bins s).card ≤ 2) : (witnessKeys frame bins s).card ≤ 2 * 3 ^ d := by
  calc
    _ ≤ ∑ β ∈ bins s, ((binNeighbours β).image (fun β' => (frame s, β'))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _β ∈ bins s, 3 ^ d := by
      apply Finset.sum_le_sum
      intro β _
      exact Finset.card_image_le.trans (card_binNeighbours β).le
    _ = (bins s).card * 3 ^ d := by simp
    _ ≤ 2 * 3 ^ d := Nat.mul_le_mul_right _ hcard

/-- Compose the original observation list with the finite neighbour table. -/
def composedKeyList {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ))
    (keys : Finset (Φ × (Fin d → ℤ))) (lst : Finset ι) : Finset (Φ × (Fin d → ℤ)) := by
  classical
  exact keys ∩ lst.biUnion (witnessKeys frame bins)

theorem mem_composedKeyList {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ))
    (keys : Finset (Φ × (Fin d → ℤ))) (lst : Finset ι) (key : Φ × (Fin d → ℤ)) :
    key ∈ composedKeyList frame bins keys lst ↔ key ∈ keys ∧
      ∃ s ∈ lst, key.1 = frame s ∧ ∃ β ∈ bins s, ∀ i, |key.2 i - β i| ≤ 1 := by
  classical
  simp only [composedKeyList, Finset.mem_inter, Finset.mem_biUnion, mem_witnessKeys]

theorem composedKeyList_card_le {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ))
    (hbins : ∀ s, (bins s).card ≤ 2) (keys : Finset (Φ × (Fin d → ℤ))) (lst : Finset ι) :
    (composedKeyList frame bins keys lst).card ≤ lst.card * (2 * 3 ^ d) := by
  classical
  calc
    _ ≤ (lst.biUnion (witnessKeys frame bins)).card := Finset.card_le_card Finset.inter_subset_right
    _ ≤ ∑ s ∈ lst, (witnessKeys frame bins s).card := Finset.card_biUnion_le
    _ ≤ ∑ _s ∈ lst, 2 * 3 ^ d := Finset.sum_le_sum fun s _ => witnessKeys_card_le frame bins s (hbins s)
    _ = _ := by simp

/-- All source bins, together with one harmless default key for each frame. -/
def atlasKeySet {ι Φ : Type*} [Fintype ι] [Fintype Φ] [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) : Finset (Φ × (Fin d → ℤ)) := by
  classical
  exact (Finset.univ.biUnion fun s => (bins s).image (fun β => (frame s, β))) ∪
    Finset.univ.image (fun b : Φ => (b, (0 : Fin d → ℤ)))

theorem source_mem_atlasKeySet {ι Φ : Type*} [Fintype ι] [Fintype Φ] [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (s : ι) (β : Fin d → ℤ)
    (hβ : β ∈ bins s) : (frame s, β) ∈ atlasKeySet frame bins := by
  classical
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr
    ⟨s, Finset.mem_univ _, Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩))

theorem default_mem_atlasKeySet {ι Φ : Type*} [Fintype ι] [Fintype Φ] [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (b : Φ) :
    (b, (0 : Fin d → ℤ)) ∈ atlasKeySet frame bins := by
  classical
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))

theorem atlasKeySet_card_le {ι Φ : Type*} [Fintype ι] [Fintype Φ] [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ))
    (hbins : ∀ s, (bins s).card ≤ 2) :
    (atlasKeySet frame bins).card ≤ 2 * Fintype.card ι + Fintype.card Φ := by
  classical
  have hs : (Finset.univ.biUnion fun s => (bins s).image (fun β => (frame s, β))).card ≤
      2 * Fintype.card ι := by
    calc
      _ ≤ ∑ s, ((bins s).image (fun β => (frame s, β))).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : ι, 2 := Finset.sum_le_sum fun s _ => Finset.card_image_le.trans (hbins s)
      _ = _ := by simp [Nat.mul_comm]
  exact Finset.card_union_le _ _ |>.trans
    (Nat.add_le_add hs (Finset.card_image_le.trans_eq Finset.card_univ))

/-- Every old source has a key; sources without a usable bin get their frame's
zero key. Such a source has no retained success event. -/
noncomputable def sourceKey {ι Φ : Type*} [Fintype ι] [Fintype Φ] [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (coin : ι → (Fin d → ℤ)) (s : ι) :
    ↥(atlasKeySet frame bins) := by
  classical
  exact if h : (frame s, coin s) ∈ atlasKeySet frame bins then
    ⟨(frame s, coin s), h⟩ else ⟨(frame s, 0), default_mem_atlasKeySet frame bins (frame s)⟩

theorem sourceKey_frame {ι Φ : Type*} [Fintype ι] [Fintype Φ] [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (coin : ι → (Fin d → ℤ)) (s : ι) :
    (sourceKey frame bins coin s).val.1 = frame s := by
  classical
  unfold sourceKey
  split_ifs <;> rfl

theorem sourceKey_val_of_mem {ι Φ : Type*} [Fintype ι] [Fintype Φ] [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ)) (coin : ι → (Fin d → ℤ)) (s : ι)
    (hcoin : coin s ∈ bins s) : (sourceKey frame bins coin s).val = (frame s, coin s) := by
  classical
  simp only [sourceKey, dite_eq_left (source_mem_atlasKeySet frame bins s (coin s) hcoin)]

/-- The composed original list indexed by actual chart keys. -/
noncomputable def indexedKeyList {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ))
    (keys : Finset (Φ × (Fin d → ℤ))) (lst : Finset ι) : Finset ↥keys := by
  classical
  exact Finset.univ.filter (fun k => k.val ∈ composedKeyList frame bins keys lst)

theorem mem_indexedKeyList {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ))
    (keys : Finset (Φ × (Fin d → ℤ))) (lst : Finset ι) (key : ↥keys) :
    key ∈ indexedKeyList frame bins keys lst ↔
      ∃ s ∈ lst, key.val.1 = frame s ∧ ∃ β ∈ bins s, ∀ i, |key.val.2 i - β i| ≤ 1 := by
  classical
  simp only [indexedKeyList, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_composedKeyList, key.property]

theorem indexedKeyList_card_le {ι Φ : Type*} [DecidableEq Φ] {d : ℕ}
    (frame : ι → Φ) (bins : ι → Finset (Fin d → ℤ))
    (hbins : ∀ s, (bins s).card ≤ 2) (keys : Finset (Φ × (Fin d → ℤ))) (lst : Finset ι) :
    (indexedKeyList frame bins keys lst).card ≤ lst.card * (2 * 3 ^ d) := by
  classical
  have hsub : (indexedKeyList frame bins keys lst).image Subtype.val ⊆
      composedKeyList frame bins keys lst := by
    intro key hk
    obtain ⟨k, hkin, hkey⟩ := Finset.mem_image.mp hk
    subst key
    exact (Finset.mem_filter.mp hkin).2
  calc
    _ = ((indexedKeyList frame bins keys lst).image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := composedKeyList_card_le frame bins hbins keys lst

end Submission.Obl.k4_pair_bin_atlas_assembly
