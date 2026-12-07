import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_dec
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackLD5.level_seg`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackLD5__level_seg`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackLD5__level_seg/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackLD5__level_seg

open Finset
open Submission.Obl.FoolingSlackOne__rigid_counts_dec

variable {n : ℕ}

/-! ## Index bounds for strictly monotone chains

A strictly increasing `Fin m → Fin n` sequence has `i ≤ f i` and
`f i ≤ n - 1 - (m - 1 - i)`; dually a strictly decreasing sequence has
`m - 1 - i ≤ f i` and `f i + i ≤ n - 1`. -/

lemma val_le_of_strictMono {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ i j : Fin m, i < j → f i < f j) (i : Fin m) : i.val ≤ (f i).val := by
  have hmono : Monotone f := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | h
    · exact le_rfl
    · exact le_of_lt (hf a b h)
  have hinj : Function.Injective f := fun a b h => by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd h (ne_of_lt (hf a b hlt))
    · exact heq
    · exact absurd h.symm (ne_of_lt (hf b a hgt))
  have hsub : (Finset.Iic i).image f ⊆ Finset.Iic (f i) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Iic.mpr (hmono (Finset.mem_Iic.mp ht))
  have h1 : ((Finset.Iic i).image f).card = i.val + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Fin.card_Iic]
  have h2 : (Finset.Iic (f i)).card = (f i).val + 1 := Fin.card_Iic _
  have h3 := Finset.card_le_card hsub
  omega

lemma val_add_le_of_strictMono {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ i j : Fin m, i < j → f i < f j) (i : Fin m) :
    (f i).val + (m - 1 - i.val) ≤ n - 1 := by
  have hmono : Monotone f := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | h
    · exact le_rfl
    · exact le_of_lt (hf a b h)
  have hinj : Function.Injective f := fun a b h => by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd h (ne_of_lt (hf a b hlt))
    · exact heq
    · exact absurd h.symm (ne_of_lt (hf b a hgt))
  have hsub : (Finset.Ici i).image f ⊆ Finset.Ici (f i) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ici.mpr (hmono (Finset.mem_Ici.mp ht))
  have h1 : ((Finset.Ici i).image f).card = m - i.val := by
    rw [Finset.card_image_of_injective _ hinj, Fin.card_Ici]
  have h2 : (Finset.Ici (f i)).card = n - (f i).val := Fin.card_Ici _
  have h3 := Finset.card_le_card hsub
  omega

lemma val_le_of_strictAnti {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ i j : Fin m, i < j → f j < f i) (i : Fin m) : m - 1 - i.val ≤ (f i).val := by
  have hanti : Antitone f := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | h
    · exact le_rfl
    · exact le_of_lt (hf a b h)
  have hinj : Function.Injective f := fun a b h => by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd h.symm (ne_of_lt (hf a b hlt))
    · exact heq
    · exact absurd h (ne_of_lt (hf b a hgt))
  have hsub : (Finset.Ici i).image f ⊆ Finset.Iic (f i) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Iic.mpr (hanti (Finset.mem_Ici.mp ht))
  have h1 : ((Finset.Ici i).image f).card = m - i.val := by
    rw [Finset.card_image_of_injective _ hinj, Fin.card_Ici]
  have h2 : (Finset.Iic (f i)).card = (f i).val + 1 := Fin.card_Iic _
  have h3 := Finset.card_le_card hsub
  omega

lemma val_add_le_of_strictAnti {m : ℕ} {f : Fin m → Fin n}
    (hf : ∀ i j : Fin m, i < j → f j < f i) (i : Fin m) :
    (f i).val + i.val ≤ n - 1 := by
  have hanti : Antitone f := fun a b hab => by
    rcases eq_or_lt_of_le hab with rfl | h
    · exact le_rfl
    · exact le_of_lt (hf a b h)
  have hinj : Function.Injective f := fun a b h => by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact absurd h.symm (ne_of_lt (hf a b hlt))
    · exact heq
    · exact absurd h (ne_of_lt (hf b a hgt))
  have hsub : (Finset.Iic i).image f ⊆ Finset.Ici (f i) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Ici.mpr (hanti (Finset.mem_Iic.mp ht))
  have h1 : ((Finset.Iic i).image f).card = i.val + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Fin.card_Iic]
  have h2 : (Finset.Ici (f i)).card = n - (f i).val := Fin.card_Ici _
  have h3 := Finset.card_le_card hsub
  omega

/-! ## Reading a filter cardinality as an index threshold -/

lemma filter_lt_eq {m : ℕ} {f : Fin m → ℕ}
    (hf : ∀ i j : Fin m, i < j → f i < f j) {a k : ℕ}
    (hk : (univ.filter (fun t : Fin m => f t < a)).card = k) :
    ∀ t : Fin m, f t < a ↔ t.val < k := by
  have hmono : Monotone f := fun x y hxy => by
    rcases eq_or_lt_of_le hxy with rfl | h
    · exact le_rfl
    · exact le_of_lt (hf x y h)
  intro t
  constructor
  · intro ht
    have hsub : Finset.Iic t ⊆ univ.filter (fun s : Fin m => f s < a) := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ s, lt_of_le_of_lt (hmono (mem_Iic.mp hs)) ht⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic, hk] at hcard
    omega
  · intro ht
    by_contra hcon
    push_neg at hcon
    have hsub : univ.filter (fun s : Fin m => f s < a) ⊆ Finset.Iio t := by
      intro s hs
      rw [mem_filter] at hs
      rw [mem_Iio]
      by_contra hge
      push_neg at hge
      have hle : f t ≤ f s := hmono hge
      omega
    have hcard := Finset.card_le_card hsub
    rw [hk, Fin.card_Iio] at hcard
    omega

lemma filter_gt_eq {m : ℕ} {f : Fin m → ℕ}
    (hf : ∀ i j : Fin m, i < j → f j < f i) {a k : ℕ}
    (hk : (univ.filter (fun t : Fin m => a < f t)).card = k) :
    ∀ t : Fin m, a < f t ↔ t.val < k := by
  have hanti : Antitone f := fun x y hxy => by
    rcases eq_or_lt_of_le hxy with rfl | h
    · exact le_rfl
    · exact le_of_lt (hf x y h)
  intro t
  constructor
  · intro ht
    have hsub : Finset.Iic t ⊆ univ.filter (fun s : Fin m => a < f s) := by
      intro s hs
      exact mem_filter.mpr ⟨mem_univ s, lt_of_lt_of_le ht (hanti (mem_Iic.mp hs))⟩
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic, hk] at hcard
    omega
  · intro ht
    by_contra hcon
    push_neg at hcon
    have hsub : univ.filter (fun s : Fin m => a < f s) ⊆ Finset.Iio t := by
      intro s hs
      rw [mem_filter] at hs
      rw [mem_Iio]
      by_contra hge
      push_neg at hge
      have hle : f s ≤ f t := hanti hge
      omega
    have hcard := Finset.card_le_card hsub
    rw [hk, Fin.card_Iio] at hcard
    omega

lemma val_lt_card_iff_mem {m : ℕ} (S : Finset (Fin m))
    (hS : ∀ i j : Fin m, i ≤ j → j ∈ S → i ∈ S) :
    ∀ i : Fin m, i.val < S.card ↔ i ∈ S := by
  intro i
  constructor
  · intro hi
    by_contra hmem
    have hsub : S ⊆ Finset.Iio i := by
      intro j hj
      rw [mem_Iio]
      by_contra hge
      push_neg at hge
      exact hmem (hS i j hge hj)
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iio] at hcard
    omega
  · intro hmem
    have hsub : Finset.Iic i ⊆ S := by
      intro j hj
      exact hS j i (mem_Iic.mp hj) hmem
    have hcard := Finset.card_le_card hsub
    rw [Fin.card_Iic] at hcard
    omega

/-! ## Monotonicity of the two level functions -/

/-- The level `a_i + p_i - (D + 2 i)` of the increasing chain is non-decreasing. -/
lemma level_mono {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hLD : L + D = n)
    (hC1 : ∀ i : Fin L,
      (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card
        = (row i).val - i.val)
    (hC3 : ∀ i : Fin L,
      (univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card
        = D + i.val - (col i).val)
    {i j : Fin L} (hij : i ≤ j) :
    (row i).val + (col i).val + 2 * j.val ≤ (row j).val + (col j).val + 2 * i.val := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · omega
  have hrowij : row i < row j := hrow i j hlt
  have hcolij : col i < col j := hcol i j hlt
  -- the `J`-rows below a cell only grow along the increasing chain
  have hsubA : (univ.filter (fun t : Fin D => (row2 t).val < (row i).val)) ⊆
      (univ.filter (fun t : Fin D => (row2 t).val < (row j).val)) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    omega
  have hA : (row i).val - i.val ≤ (row j).val - j.val := by
    have hcard := Finset.card_le_card hsubA
    rwa [hC1 i, hC1 j] at hcard
  -- the `J`-columns right of a cell only shrink along the increasing chain
  have hsubP : (univ.filter (fun t : Fin D => (col j).val < (col2 t).val)) ⊆
      (univ.filter (fun t : Fin D => (col i).val < (col2 t).val)) := by
    intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht ⊢
    omega
  have hP : D + j.val - (col j).val ≤ D + i.val - (col i).val := by
    have hcard := Finset.card_le_card hsubP
    rwa [hC3 i, hC3 j] at hcard
  have h1 : i.val ≤ (row i).val := val_le_of_strictMono hrow i
  have h2 : j.val ≤ (row j).val := val_le_of_strictMono hrow j
  have h3 : i.val ≤ (col i).val := val_le_of_strictMono hcol i
  have h4 : j.val ≤ (col j).val := val_le_of_strictMono hcol j
  have h5 : (col i).val + (L - 1 - i.val) ≤ n - 1 := val_add_le_of_strictMono hcol i
  have h6 : (col j).val + (L - 1 - j.val) ≤ n - 1 := val_add_le_of_strictMono hcol j
  omega

/-- The level `q_j + 2 j - (b_j + D - 1)` of the decreasing chain is non-increasing. -/
lemma elevel_mono {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hC2 : ∀ j : Fin D,
      (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card
        = (row2 j).val - j.val)
    (hC4 : ∀ j : Fin D,
      (univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card
        = (col2 j).val - (D - 1 - j.val))
    {j j' : Fin D} (hjj' : j < j') :
    (col2 j').val + 2 * j'.val + (row2 j).val
      ≤ (col2 j).val + 2 * j.val + (row2 j').val := by
  have hrow2jj' : row2 j < row2 j' := hrow2 j j' hjj'
  have hcol2jj' : col2 j' < col2 j := hcol2 j j' hjj'
  have hsubA : (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)) ⊆
      (univ.filter (fun i : Fin L => (row i).val < (row2 j').val)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  have hA : (row2 j).val - j.val ≤ (row2 j').val - j'.val := by
    have hcard := Finset.card_le_card hsubA
    rwa [hC2 j, hC2 j'] at hcard
  have hsubP : (univ.filter (fun i : Fin L => (col i).val < (col2 j').val)) ⊆
      (univ.filter (fun i : Fin L => (col i).val < (col2 j).val)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega
  have hP : (col2 j').val - (D - 1 - j'.val) ≤ (col2 j).val - (D - 1 - j.val) := by
    have hcard := Finset.card_le_card hsubP
    rwa [hC4 j, hC4 j'] at hcard
  have h1 : j.val ≤ (row2 j).val := val_le_of_strictMono hrow2 j
  have h2 : j'.val ≤ (row2 j').val := val_le_of_strictMono hrow2 j'
  have h3 : D - 1 - j.val ≤ (col2 j).val := val_le_of_strictAnti hcol2 j
  have h4 : D - 1 - j'.val ≤ (col2 j').val := val_le_of_strictAnti hcol2 j'
  omega


/-! ## A vanishing level of the increasing chain gives a longer decreasing chain -/

lemma dec_chain_succ_of_level_eq_zero {L D : ℕ} {all_black : Finset (Imo2025P6.Point n)}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hI_mem : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (hJ_mem : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black)
    (hrow_uniq : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q)
    (hcol_uniq : ∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))
    (hC1 : ∀ i : Fin L,
      (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card
        = (row i).val - i.val)
    (hC3 : ∀ i : Fin L,
      (univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card
        = D + i.val - (col i).val)
    (i : Fin L) (hzero : (row i).val + (col i).val = D + 2 * i.val) :
    ∃ (row' : Fin (D + 1) → Fin n) (col' : Fin (D + 1) → Fin n),
      (∀ t : Fin (D + 1), (row' t, col' t) ∈ all_black) ∧
      (∀ a b : Fin (D + 1), a < b → row' a < row' b) ∧
      (∀ a b : Fin (D + 1), a < b → col' b < col' a) := by
  have hC1i := hC1 i
  have hC3i := hC3 i
  have ha_ge : i.val ≤ (row i).val := val_le_of_strictMono hrow i
  have hp_ge : i.val ≤ (col i).val := val_le_of_strictMono hcol i
  set k : ℕ := (row i).val - i.val with hk
  have hk3 : D + i.val - (col i).val = k := by omega
  have hk_le : k ≤ D := by
    have hcard : (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card ≤ D := by
      simpa using Finset.card_le_card
        (Finset.subset_univ (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)))
    omega
  let kk : Fin (D + 1) := ⟨k, by omega⟩
  have hb : ∀ j : Fin D, (row2 j).val < (row i).val ↔ j.val < k := by
    intro j
    exact filter_lt_eq (f := fun j : Fin D => (row2 j).val) (fun a b h => hrow2 a b h) hC1i j
  have hq : ∀ j : Fin D, (col i).val < (col2 j).val ↔ j.val < k := by
    intro j
    have h := filter_gt_eq (f := fun j : Fin D => (col2 j).val)
      (fun a b h => hcol2 a b h) hC3i j
    rw [hk3] at h
    exact h
  have hr_left : ∀ j : Fin D, j.val < k → row2 j < row i := by
    intro j hj
    exact (hb j).mpr hj
  have hr_right : ∀ j : Fin D, k ≤ j.val → row i < row2 j := by
    intro j hj
    have h1 : ¬ (row2 j).val < (row i).val := by
      intro hlt
      have := (hb j).mp hlt
      omega
    have hne : (row2 j).val ≠ (row i).val := by
      intro heq
      exact hdisj i j (by
        have := hrow_uniq (row2 j, col2 j) (hJ_mem j) (row i, col i) (hI_mem i)
          (by simpa using heq)
        exact this.symm)
    omega
  have hc_left : ∀ j : Fin D, j.val < k → col i < col2 j := by
    intro j hj
    exact (hq j).mpr hj
  have hc_right : ∀ j : Fin D, k ≤ j.val → col2 j < col i := by
    intro j hj
    have h1 : ¬ (col i).val < (col2 j).val := by
      intro hlt
      have := (hq j).mp hlt
      omega
    have hne : (col2 j).val ≠ (col i).val := by
      intro heq
      exact hdisj i j (by
        have := hcol_uniq (row2 j, col2 j) (hJ_mem j) (row i, col i) (hI_mem i)
          (by simpa using heq)
        exact this.symm)
    omega
  have hchain := dec_chain_insertNth hrow2 hcol2 (k := kk) (ry := row i) (cy := col i)
    hr_left hr_right hc_left hc_right
  refine ⟨Fin.insertNth (α := fun _ => Fin n) kk (row i) row2,
    Fin.insertNth (α := fun _ => Fin n) kk (col i) col2, ?_, hchain.1, hchain.2⟩
  intro t
  rcases Fin.eq_self_or_eq_succAbove kk t with h | ⟨j, h⟩
  · rw [h]
    simpa using hI_mem i
  · rw [h]
    simpa using hJ_mem j

/-! ## A vanishing level of the decreasing chain gives a longer increasing chain -/

lemma inc_chain_succ_of_level_eq_zero {L D : ℕ} {all_black : Finset (Imo2025P6.Point n)}
    {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hI_mem : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (hJ_mem : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black)
    (hrow_uniq : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q)
    (hcol_uniq : ∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hdisj : ∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))
    (hC2 : ∀ j : Fin D,
      (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card
        = (row2 j).val - j.val)
    (hC4 : ∀ j : Fin D,
      (univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card
        = (col2 j).val - (D - 1 - j.val))
    (j : Fin D) (hzero : (row2 j).val + D - 1 = (col2 j).val + 2 * j.val) :
    ∃ (row' : Fin (L + 1) → Fin n) (col' : Fin (L + 1) → Fin n),
      (∀ t : Fin (L + 1), (row' t, col' t) ∈ all_black) ∧
      (∀ a b : Fin (L + 1), a < b → row' a < row' b) ∧
      (∀ a b : Fin (L + 1), a < b → col' a < col' b) := by
  have hC2j := hC2 j
  have hC4j := hC4 j
  have hb_ge : j.val ≤ (row2 j).val := val_le_of_strictMono hrow2 j
  have hq_ge : D - 1 - j.val ≤ (col2 j).val := val_le_of_strictAnti hcol2 j
  set k : ℕ := (row2 j).val - j.val with hk
  have hk4 : (col2 j).val - (D - 1 - j.val) = k := by omega
  have hk_le : k ≤ L := by
    have hcard : (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card ≤ L := by
      simpa using Finset.card_le_card
        (Finset.subset_univ (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)))
    omega
  let kk : Fin (L + 1) := ⟨k, by omega⟩
  have ha : ∀ i : Fin L, (row i).val < (row2 j).val ↔ i.val < k := by
    intro i
    exact filter_lt_eq (f := fun i : Fin L => (row i).val) (fun a b h => hrow a b h) hC2j i
  have hp : ∀ i : Fin L, (col i).val < (col2 j).val ↔ i.val < k := by
    intro i
    have h := filter_lt_eq (f := fun i : Fin L => (col i).val)
      (fun a b h => hcol a b h) hC4j i
    rw [hk4] at h
    exact h
  have hr_left : ∀ i : Fin L, i.val < k → row i < row2 j := by
    intro i hi
    exact (ha i).mpr hi
  have hr_right : ∀ i : Fin L, k ≤ i.val → row2 j < row i := by
    intro i hi
    have h1 : ¬ (row i).val < (row2 j).val := by
      intro hlt
      have := (ha i).mp hlt
      omega
    have hne : (row i).val ≠ (row2 j).val := by
      intro heq
      exact hdisj i j (by
        have := hrow_uniq (row i, col i) (hI_mem i) (row2 j, col2 j) (hJ_mem j)
          (by simpa using heq)
        exact this)
    omega
  have hc_left : ∀ i : Fin L, i.val < k → col i < col2 j := by
    intro i hi
    exact (hp i).mpr hi
  have hc_right : ∀ i : Fin L, k ≤ i.val → col2 j < col i := by
    intro i hi
    have h1 : ¬ (col i).val < (col2 j).val := by
      intro hlt
      have := (hp i).mp hlt
      omega
    have hne : (col i).val ≠ (col2 j).val := by
      intro heq
      exact hdisj i j (by
        have := hcol_uniq (row i, col i) (hI_mem i) (row2 j, col2 j) (hJ_mem j)
          (by simpa using heq)
        exact this)
    omega
  have hchain := inc_chain_insertNth hrow hcol (k := kk) (ry := row2 j) (cy := col2 j)
    hr_left hr_right hc_left hc_right
  refine ⟨Fin.insertNth (α := fun _ => Fin n) kk (row2 j) row,
    Fin.insertNth (α := fun _ => Fin n) kk (col2 j) col, ?_, hchain.1, hchain.2⟩
  intro t
  rcases Fin.eq_self_or_eq_succAbove kk t with h | ⟨i, h⟩
  · rw [h]
    simpa using hJ_mem j
  · rw [h]
    simpa using hI_mem i

end Submission.Obl.FoolingSlackLD5__level_seg

open Finset
open Submission.Obl.FoolingSlackLD5__level_seg

theorem Submission.FoolingSlackLD5.level_seg : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → 5 ≤ L ∧ 5 ≤ D → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card = (row i).val - i.val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card = (row2 j).val - j.val) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card = D + i.val - (col i).val) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card = (col2 j).val - (D - 1 - j.val)) → ∃ k m : ℕ, (∀ i : Fin L, (row i).val + (col i).val ≠ D + 2 * i.val) ∧ (∀ j : Fin D, (row2 j).val + D - 1 ≠ (col2 j).val + 2 * j.val) ∧ (∀ i : Fin L, (i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val)) ∧ (∀ j : Fin D, (j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)) := by
  intro n hn all_black hcard hrow_uniq hcol_uniq L D row col row2 col2
    hI_mem hI_row hI_col hJ_mem hJ_row hJ_col hLmax hDmax hLD hcover h5 hcounts
  obtain ⟨hdisj, hC1, hC2, hC3, hC4⟩ := hcounts
  refine ⟨(univ.filter (fun i : Fin L => (row i).val + (col i).val < D + 2 * i.val)).card,
    (univ.filter (fun j : Fin D => (row2 j).val + D - 1 < (col2 j).val + 2 * j.val)).card,
    ?_, ?_, ?_, ?_⟩
  · intro i hzero
    obtain ⟨row', col', hmem, hro, hco⟩ :=
      dec_chain_succ_of_level_eq_zero hI_mem hJ_mem hrow_uniq hcol_uniq hI_row hI_col
        hJ_row hJ_col hdisj hC1 hC3 i hzero
    have hle := hDmax (D + 1) row' col' hmem hro hco
    omega
  · intro j hzero
    obtain ⟨row', col', hmem, hro, hco⟩ :=
      inc_chain_succ_of_level_eq_zero hI_mem hJ_mem hrow_uniq hcol_uniq hI_row hI_col
        hJ_row hJ_col hdisj hC2 hC4 j hzero
    have hle := hLmax (L + 1) row' col' hmem hro hco
    omega
  · intro i
    rw [val_lt_card_iff_mem
      (univ.filter (fun i : Fin L => (row i).val + (col i).val < D + 2 * i.val))
      (fun a b hab hb => by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        have hmono := level_mono hI_row hI_col hJ_row hJ_col hLD hC1 hC3 hab
        omega) i]
    simp
  · intro j
    rw [val_lt_card_iff_mem
      (univ.filter (fun j : Fin D => (row2 j).val + D - 1 < (col2 j).val + 2 * j.val))
      (fun a b hab hb => by
        simp only [mem_filter, mem_univ, true_and] at hb ⊢
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact hb
        · have hmono := elevel_mono hI_row hI_col hJ_row hJ_col hC2 hC4 hlt
          omega) j]
    simp
