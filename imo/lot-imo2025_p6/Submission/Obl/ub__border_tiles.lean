import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.ub.border_tiles`

For a black set `B` of the `45x45 = 2025` board whose cells are
`(r, (45*r + 44) % 2026)`, we construct the `176 = 4 * 44` border tiles

* `L_t = [45t, 45t+44] × [0, 43-t]`
* `T_t = [t, t] × [45(t+1), 2024]`
* `R_t = [45(t+1), 45(t+2)-1] × [2024-t, 2024]`
* `D_t = [1981+t, 1981+t] × [0, 45(t+1)-1]`

for `t : Fin 44`.  They are `Matilda` tiles over `B` (so they avoid `B`),
pairwise disjoint, and have total area `178200 = 4 * 44550`.

The proof follows PROOF.md sections 2, 3, 4.3 and 5.
-/

namespace Submission.Obl.ub__border_tiles

open Imo2025P6

variable {B : Finset (Imo2025P6.Point 2025)}

/-- The black column attached to row `x`: `(45x + 44) mod 2026`. -/
def cc (x : ℕ) : ℕ := (45 * x + 44) % 2026

/-- For `x = 45*k + s` with `k, s ≤ 44` (so `x ≤ 2024`), the black column of
row `x` is `45*s + 44 - k`. -/
lemma cc_decomp (k s : ℕ) (hk : k ≤ 44) (hs : s ≤ 44) :
    cc (45 * k + s) = 45 * s + 44 - k := by
  unfold cc
  have h : 45 * (45 * k + s) + 44 = 2026 * k + (45 * s + 44 - k) := by omega
  rw [h]
  have hr : 45 * s + 44 - k < 2026 := by omega
  rw [show 2026 * k + (45 * s + 44 - k) = (45 * s + 44 - k) + k * 2026 by ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Two `Matilda` tiles with the same four coordinates are equal (the remaining
fields are proofs of propositions). -/
lemma matilda_eq_iff {m1 m2 : Matilda 2025 B} :
    m1 = m2 ↔
      m1.x_min = m2.x_min ∧ m1.x_max = m2.x_max ∧
        m1.y_min = m2.y_min ∧ m1.y_max = m2.y_max := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3, h4⟩
    cases m1
    cases m2
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl

/-- Left border tile `L_t = [45t, 45t+44] × [0, 43-t]`. -/
def L (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t : Fin 44) : Matilda 2025 B where
  x_min := 45 * t.val
  x_max := 45 * t.val + 44
  y_min := 0
  y_max := 43 - t.val
  h_x_le := by omega
  h_y_le := by omega
  h_x_bound := by omega
  h_y_bound := by omega
  h_disjoint := by
    intro p hp hmem
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
    have hpy : py p = cc (px p) := (hB p).mp hp
    obtain ⟨s, hs, hpx⟩ : ∃ s, s ≤ 44 ∧ px p = 45 * t.val + s :=
      ⟨px p - 45 * t.val, by omega, by omega⟩
    have hcc : cc (px p) = 45 * s + 44 - t.val := by
      rw [hpx]
      exact cc_decomp t.val s (by omega) hs
    omega

/-- Top border tile `T_t = [t, t] × [45(t+1), 2024]`. -/
def T (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t : Fin 44) : Matilda 2025 B where
  x_min := t.val
  x_max := t.val
  y_min := 45 * (t.val + 1)
  y_max := 2024
  h_x_le := by omega
  h_y_le := by omega
  h_x_bound := by omega
  h_y_bound := by omega
  h_disjoint := by
    intro p hp hmem
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
    have hpy : py p = cc (px p) := (hB p).mp hp
    have hpx : px p = t.val := by omega
    have hcc : cc (px p) = 45 * t.val + 44 := by
      rw [hpx]
      have h := cc_decomp 0 t.val (by omega) (by omega)
      simpa using h
    omega

/-- Right border tile `R_t = [45(t+1), 45(t+2)-1] × [2024-t, 2024]`. -/
def R (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t : Fin 44) : Matilda 2025 B where
  x_min := 45 * (t.val + 1)
  x_max := 45 * (t.val + 2) - 1
  y_min := 2024 - t.val
  y_max := 2024
  h_x_le := by omega
  h_y_le := by omega
  h_x_bound := by omega
  h_y_bound := by omega
  h_disjoint := by
    intro p hp hmem
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
    have hpy : py p = cc (px p) := (hB p).mp hp
    obtain ⟨s, hs, hpx⟩ : ∃ s, s ≤ 44 ∧ px p = 45 * (t.val + 1) + s :=
      ⟨px p - 45 * (t.val + 1), by omega, by omega⟩
    have hcc : cc (px p) = 45 * s + 44 - (t.val + 1) := by
      rw [hpx]
      exact cc_decomp (t.val + 1) s (by omega) hs
    omega

/-- Bottom border tile `D_t = [1981+t, 1981+t] × [0, 45(t+1)-1]`. -/
def Btm (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t : Fin 44) : Matilda 2025 B where
  x_min := 1981 + t.val
  x_max := 1981 + t.val
  y_min := 0
  y_max := 45 * (t.val + 1) - 1
  h_x_le := by omega
  h_y_le := by omega
  h_x_bound := by omega
  h_y_bound := by omega
  h_disjoint := by
    intro p hp hmem
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hmem
    have hpy : py p = cc (px p) := (hB p).mp hp
    have hpx : px p = 1981 + t.val := by omega
    have hcc : cc (px p) = 45 * (t.val + 1) := by
      rw [hpx]
      have h := cc_decomp 44 (t.val + 1) (by omega) (by omega)
      have h44 : 45 * 44 + (t.val + 1) = 1981 + t.val := by omega
      rw [← h44]
      simpa using h
    omega

/-- The finset of `L` tiles. -/
noncomputable def Lset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Finset (Matilda 2025 B) := by
  classical
  exact Finset.univ.image (L hB)

/-- The finset of `T` tiles. -/
noncomputable def Tset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Finset (Matilda 2025 B) := by
  classical
  exact Finset.univ.image (T hB)

/-- The finset of `R` tiles. -/
noncomputable def Rset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Finset (Matilda 2025 B) := by
  classical
  exact Finset.univ.image (R hB)

/-- The finset of bottom tiles. -/
noncomputable def Bset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Finset (Matilda 2025 B) := by
  classical
  exact Finset.univ.image (Btm hB)

/-- The finset of all `176` border tiles. -/
noncomputable def Dset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Finset (Matilda 2025 B) := by
  classical
  exact (Lset hB ∪ Tset hB) ∪ (Rset hB ∪ Bset hB)

/-- Coordinate description of the `L` tiles. -/
lemma L_eq_iff (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) (t : Fin 44) :
    L hB t = m ↔
      (m.x_min = 45 * t.val ∧ m.x_max = 45 * t.val + 44 ∧ m.y_min = 0 ∧
        m.y_max = 43 - t.val) := by
  rw [matilda_eq_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

/-- Coordinate description of the `T` tiles. -/
lemma T_eq_iff (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) (t : Fin 44) :
    T hB t = m ↔
      (m.x_min = t.val ∧ m.x_max = t.val ∧ m.y_min = 45 * (t.val + 1) ∧
        m.y_max = 2024) := by
  rw [matilda_eq_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

/-- Coordinate description of the `R` tiles. -/
lemma R_eq_iff (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) (t : Fin 44) :
    R hB t = m ↔
      (m.x_min = 45 * (t.val + 1) ∧ m.x_max = 45 * (t.val + 2) - 1 ∧
        m.y_min = 2024 - t.val ∧ m.y_max = 2024) := by
  rw [matilda_eq_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

/-- Coordinate description of the bottom tiles. -/
lemma Btm_eq_iff (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) (t : Fin 44) :
    Btm hB t = m ↔
      (m.x_min = 1981 + t.val ∧ m.x_max = 1981 + t.val ∧ m.y_min = 0 ∧
        m.y_max = 45 * (t.val + 1) - 1) := by
  rw [matilda_eq_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

lemma mem_Lset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) : m ∈ Lset hB ↔ ∃ t : Fin 44, L hB t = m := by
  classical
  rw [Lset, Finset.mem_image]
  simp

lemma mem_Tset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) : m ∈ Tset hB ↔ ∃ t : Fin 44, T hB t = m := by
  classical
  rw [Tset, Finset.mem_image]
  simp

lemma mem_Rset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) : m ∈ Rset hB ↔ ∃ t : Fin 44, R hB t = m := by
  classical
  rw [Rset, Finset.mem_image]
  simp

lemma mem_Bset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) : m ∈ Bset hB ↔ ∃ t : Fin 44, Btm hB t = m := by
  classical
  rw [Bset, Finset.mem_image]
  simp

lemma L_inj (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Function.Injective (L hB) := by
  intro t1 t2 h
  have hx : 45 * t1.val = 45 * t2.val := congrArg (fun m : Matilda 2025 B => m.x_min) h
  exact Fin.ext (by omega)

lemma T_inj (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Function.Injective (T hB) := by
  intro t1 t2 h
  have hx : t1.val = t2.val := congrArg (fun m : Matilda 2025 B => m.x_min) h
  exact Fin.ext hx

lemma R_inj (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Function.Injective (R hB) := by
  intro t1 t2 h
  have hx : 45 * (t1.val + 1) = 45 * (t2.val + 1) :=
    congrArg (fun m : Matilda 2025 B => m.x_min) h
  exact Fin.ext (by omega)

lemma Btm_inj (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Function.Injective (Btm hB) := by
  intro t1 t2 h
  have hx : 1981 + t1.val = 1981 + t2.val := congrArg (fun m : Matilda 2025 B => m.x_min) h
  exact Fin.ext (by omega)

/-- `L` tiles are distinct from `T` tiles. -/
lemma Lset_disjoint_Tset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Disjoint (Lset hB) (Tset hB) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmL hmT
  rw [mem_Lset] at hmL
  rw [mem_Tset] at hmT
  obtain ⟨t1, h1⟩ := hmL
  obtain ⟨t2, h2⟩ := hmT
  have hy : 45 * (t2.val + 1) = 0 :=
    congrArg (fun m : Matilda 2025 B => m.y_min) (h2.trans h1.symm)
  omega

/-- `L` tiles are distinct from `R` tiles. -/
lemma Lset_disjoint_Rset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Disjoint (Lset hB) (Rset hB) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmL hmR
  rw [mem_Lset] at hmL
  rw [mem_Rset] at hmR
  obtain ⟨t1, h1⟩ := hmL
  obtain ⟨t2, h2⟩ := hmR
  have ht2 : t2.val < 44 := t2.isLt
  have hy : 2024 - t2.val = 0 :=
    congrArg (fun m : Matilda 2025 B => m.y_min) (h2.trans h1.symm)
  omega

/-- `L` tiles are distinct from bottom tiles. -/
lemma Lset_disjoint_Bset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Disjoint (Lset hB) (Bset hB) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmL hmB
  rw [mem_Lset] at hmL
  rw [mem_Bset] at hmB
  obtain ⟨t1, h1⟩ := hmL
  obtain ⟨t2, h2⟩ := hmB
  have ht1 : t1.val < 44 := t1.isLt
  have hx : 1981 + t2.val = 45 * t1.val :=
    congrArg (fun m : Matilda 2025 B => m.x_min) (h2.trans h1.symm)
  omega

/-- `T` tiles are distinct from `R` tiles. -/
lemma Tset_disjoint_Rset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Disjoint (Tset hB) (Rset hB) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmT hmR
  rw [mem_Tset] at hmT
  rw [mem_Rset] at hmR
  obtain ⟨t1, h1⟩ := hmT
  obtain ⟨t2, h2⟩ := hmR
  have ht1 : t1.val < 44 := t1.isLt
  have hx : 45 * (t2.val + 1) = t1.val :=
    congrArg (fun m : Matilda 2025 B => m.x_min) (h2.trans h1.symm)
  omega

/-- `T` tiles are distinct from bottom tiles. -/
lemma Tset_disjoint_Bset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Disjoint (Tset hB) (Bset hB) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmT hmB
  rw [mem_Tset] at hmT
  rw [mem_Bset] at hmB
  obtain ⟨t1, h1⟩ := hmT
  obtain ⟨t2, h2⟩ := hmB
  have ht1 : t1.val < 44 := t1.isLt
  have hx : 1981 + t2.val = t1.val :=
    congrArg (fun m : Matilda 2025 B => m.x_min) (h2.trans h1.symm)
  omega

/-- `R` tiles are distinct from bottom tiles. -/
lemma Rset_disjoint_Bset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Disjoint (Rset hB) (Bset hB) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmR hmB
  rw [mem_Rset] at hmR
  rw [mem_Bset] at hmB
  obtain ⟨t1, h1⟩ := hmR
  obtain ⟨t2, h2⟩ := hmB
  have ht1 : t1.val < 44 := t1.isLt
  have hx : 1981 + t2.val = 45 * (t1.val + 1) :=
    congrArg (fun m : Matilda 2025 B => m.x_min) (h2.trans h1.symm)
  omega

lemma card_Lset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (Lset hB).card = 44 := by
  classical
  rw [Lset, Finset.card_image_of_injective _ (L_inj hB)]
  simp

lemma card_Tset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (Tset hB).card = 44 := by
  classical
  rw [Tset, Finset.card_image_of_injective _ (T_inj hB)]
  simp

lemma card_Rset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (Rset hB).card = 44 := by
  classical
  rw [Rset, Finset.card_image_of_injective _ (R_inj hB)]
  simp

lemma card_Bset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (Bset hB).card = 44 := by
  classical
  rw [Bset, Finset.card_image_of_injective _ (Btm_inj hB)]
  simp

/-- The finset of all border tiles is `176` in number. -/
lemma card_Dset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (Dset hB).card = 176 := by
  classical
  have hLRB : Disjoint (Lset hB ∪ Tset hB) (Rset hB ∪ Bset hB) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨Lset_disjoint_Rset hB, Lset_disjoint_Bset hB⟩,
       Finset.disjoint_union_right.mpr ⟨Tset_disjoint_Rset hB, Tset_disjoint_Bset hB⟩⟩
  rw [Dset]
  rw [Finset.card_union_of_disjoint hLRB]
  rw [Finset.card_union_of_disjoint (Lset_disjoint_Tset hB)]
  rw [Finset.card_union_of_disjoint (Rset_disjoint_Bset hB)]
  rw [card_Lset hB, card_Tset hB, card_Rset hB, card_Bset hB]

/-! ### Cell-level disjointness of the four families -/

lemma disjoint_L_L (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    {t1 t2 : Fin 44} (hne : t1 ≠ t2) :
    ∀ p : Imo2025P6.Point 2025, (L hB t1).mem p → (L hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [L] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have ht1 : t1.val < 44 := t1.isLt
  have ht2 : t2.val < 44 := t2.isLt
  have hv : t1.val ≠ t2.val := fun he => hne (Fin.ext he)
  omega

lemma disjoint_T_T (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    {t1 t2 : Fin 44} (hne : t1 ≠ t2) :
    ∀ p : Imo2025P6.Point 2025, (T hB t1).mem p → (T hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [T] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have ht1 : t1.val < 44 := t1.isLt
  have ht2 : t2.val < 44 := t2.isLt
  have hv : t1.val ≠ t2.val := fun he => hne (Fin.ext he)
  omega

lemma disjoint_R_R (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    {t1 t2 : Fin 44} (hne : t1 ≠ t2) :
    ∀ p : Imo2025P6.Point 2025, (R hB t1).mem p → (R hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [R] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have ht1 : t1.val < 44 := t1.isLt
  have ht2 : t2.val < 44 := t2.isLt
  have hv : t1.val ≠ t2.val := fun he => hne (Fin.ext he)
  omega

lemma disjoint_B_B (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    {t1 t2 : Fin 44} (hne : t1 ≠ t2) :
    ∀ p : Imo2025P6.Point 2025, (Btm hB t1).mem p → (Btm hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [Btm] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have ht1 : t1.val < 44 := t1.isLt
  have ht2 : t2.val < 44 := t2.isLt
  have hv : t1.val ≠ t2.val := fun he => hne (Fin.ext he)
  omega

lemma disjoint_L_T (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t1 t2 : Fin 44) :
    ∀ p : Imo2025P6.Point 2025, (L hB t1).mem p → (T hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [L, T] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  omega

lemma disjoint_L_R (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t1 t2 : Fin 44) :
    ∀ p : Imo2025P6.Point 2025, (L hB t1).mem p → (R hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [L, R] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have ht1 : t1.val < 44 := t1.isLt
  have ht2 : t2.val < 44 := t2.isLt
  omega

lemma disjoint_L_B (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t1 t2 : Fin 44) :
    ∀ p : Imo2025P6.Point 2025, (L hB t1).mem p → (Btm hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [L, Btm] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have ht1 : t1.val < 44 := t1.isLt
  omega

lemma disjoint_T_R (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t1 t2 : Fin 44) :
    ∀ p : Imo2025P6.Point 2025, (T hB t1).mem p → (R hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [T, R] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  omega

lemma disjoint_T_B (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t1 t2 : Fin 44) :
    ∀ p : Imo2025P6.Point 2025, (T hB t1).mem p → (Btm hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [T, Btm] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  omega

lemma disjoint_R_B (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (t1 t2 : Fin 44) :
    ∀ p : Imo2025P6.Point 2025, (R hB t1).mem p → (Btm hB t2).mem p → False := by
  intro p h1 h2
  simp only [Matilda.mem] at h1 h2
  dsimp only [R, Btm] at h1 h2
  obtain ⟨a1, b1, c1, d1⟩ := h1
  obtain ⟨a2, b2, c2, d2⟩ := h2
  have ht1 : t1.val < 44 := t1.isLt
  omega

/-- The membership description of the border tiles. -/
lemma mem_Dset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) :
    m ∈ Dset hB ↔ ∃ t : Fin 44,
      (m.x_min = 45 * t.val ∧ m.x_max = 45 * t.val + 44 ∧ m.y_min = 0 ∧
        m.y_max = 43 - t.val) ∨
      (m.x_min = t.val ∧ m.x_max = t.val ∧ m.y_min = 45 * (t.val + 1) ∧
        m.y_max = 2024) ∨
      (m.x_min = 45 * (t.val + 1) ∧ m.x_max = 45 * (t.val + 2) - 1 ∧
        m.y_min = 2024 - t.val ∧ m.y_max = 2024) ∨
      (m.x_min = 1981 + t.val ∧ m.x_max = 1981 + t.val ∧ m.y_min = 0 ∧
        m.y_max = 45 * (t.val + 1) - 1) := by
  classical
  rw [Dset]
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union]
  rw [mem_Lset, mem_Tset, mem_Rset, mem_Bset]
  constructor
  · rintro ((⟨t, ht⟩ | ⟨t, ht⟩) | (⟨t, ht⟩ | ⟨t, ht⟩))
    · exact ⟨t, Or.inl ((L_eq_iff hB m t).mp ht)⟩
    · exact ⟨t, Or.inr (Or.inl ((T_eq_iff hB m t).mp ht))⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inl ((R_eq_iff hB m t).mp ht)))⟩
    · exact ⟨t, Or.inr (Or.inr (Or.inr ((Btm_eq_iff hB m t).mp ht)))⟩
  · rintro ⟨t, h | h | h | h⟩
    · exact Or.inl (Or.inl ⟨t, (L_eq_iff hB m t).mpr h⟩)
    · exact Or.inl (Or.inr ⟨t, (T_eq_iff hB m t).mpr h⟩)
    · exact Or.inr (Or.inl ⟨t, (R_eq_iff hB m t).mpr h⟩)
    · exact Or.inr (Or.inr ⟨t, (Btm_eq_iff hB m t).mpr h⟩)

/-- Distinct border tiles have no common cell. -/
lemma Dset_pairwise_disjoint (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    ∀ m1 ∈ Dset hB, ∀ m2 ∈ Dset hB, m1 ≠ m2 →
      ∀ p : Imo2025P6.Point 2025, m1.mem p → m2.mem p → False := by
  intro m1 hm1 m2 hm2 hne p hp1 hp2
  classical
  rw [Dset] at hm1 hm2
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_union] at hm1 hm2
  rw [mem_Lset, mem_Tset, mem_Rset, mem_Bset] at hm1 hm2
  rcases hm1 with ((⟨t1, h1⟩ | ⟨t1, h1⟩) | (⟨t1, h1⟩ | ⟨t1, h1⟩)) <;>
    rcases hm2 with ((⟨t2, h2⟩ | ⟨t2, h2⟩) | (⟨t2, h2⟩ | ⟨t2, h2⟩))
  all_goals
    rw [← h1] at hp1
    rw [← h2] at hp2
  · exact disjoint_L_L hB (fun hh => hne (by rw [← h1, ← h2, hh])) p hp1 hp2
  · exact disjoint_L_T hB t1 t2 p hp1 hp2
  · exact disjoint_L_R hB t1 t2 p hp1 hp2
  · exact disjoint_L_B hB t1 t2 p hp1 hp2
  · exact disjoint_L_T hB t2 t1 p hp2 hp1
  · exact disjoint_T_T hB (fun hh => hne (by rw [← h1, ← h2, hh])) p hp1 hp2
  · exact disjoint_T_R hB t1 t2 p hp1 hp2
  · exact disjoint_T_B hB t1 t2 p hp1 hp2
  · exact disjoint_L_R hB t2 t1 p hp2 hp1
  · exact disjoint_T_R hB t2 t1 p hp2 hp1
  · exact disjoint_R_R hB (fun hh => hne (by rw [← h1, ← h2, hh])) p hp1 hp2
  · exact disjoint_R_B hB t1 t2 p hp1 hp2
  · exact disjoint_L_B hB t2 t1 p hp2 hp1
  · exact disjoint_T_B hB t2 t1 p hp2 hp1
  · exact disjoint_R_B hB t2 t1 p hp2 hp1
  · exact disjoint_B_B hB (fun hh => hne (by rw [← h1, ← h2, hh])) p hp1 hp2

/-! ### Total area -/

lemma area_L (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ t : Fin 44,
        ((L hB t).x_max - (L hB t).x_min + 1) *
          ((L hB t).y_max - (L hB t).y_min + 1)) = 44550 := by
  have h : ∀ t : Fin 44,
      ((L hB t).x_max - (L hB t).x_min + 1) *
        ((L hB t).y_max - (L hB t).y_min + 1) = 45 * (44 - t.val) := by
    intro t
    have hx : (L hB t).x_max - (L hB t).x_min + 1 = 45 := by
      dsimp only [L]
      omega
    have hy : (L hB t).y_max - (L hB t).y_min + 1 = 44 - t.val := by
      dsimp only [L]
      omega
    rw [hx, hy]
  simp_rw [h]
  decide

lemma area_T (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ t : Fin 44,
        ((T hB t).x_max - (T hB t).x_min + 1) *
          ((T hB t).y_max - (T hB t).y_min + 1)) = 44550 := by
  have h : ∀ t : Fin 44,
      ((T hB t).x_max - (T hB t).x_min + 1) *
        ((T hB t).y_max - (T hB t).y_min + 1) = 1980 - 45 * t.val := by
    intro t
    have hx : (T hB t).x_max - (T hB t).x_min + 1 = 1 := by
      dsimp only [T]
      omega
    have hy : (T hB t).y_max - (T hB t).y_min + 1 = 1980 - 45 * t.val := by
      dsimp only [T]
      omega
    rw [hx, hy]
    have ht : t.val < 44 := t.isLt
    omega
  simp_rw [h]
  decide

lemma area_R (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ t : Fin 44,
        ((R hB t).x_max - (R hB t).x_min + 1) *
          ((R hB t).y_max - (R hB t).y_min + 1)) = 44550 := by
  have h : ∀ t : Fin 44,
      ((R hB t).x_max - (R hB t).x_min + 1) *
        ((R hB t).y_max - (R hB t).y_min + 1) = 45 * (t.val + 1) := by
    intro t
    have hx : (R hB t).x_max - (R hB t).x_min + 1 = 45 := by
      dsimp only [R]
      omega
    have hy : (R hB t).y_max - (R hB t).y_min + 1 = t.val + 1 := by
      dsimp only [R]
      omega
    rw [hx, hy]
  simp_rw [h]
  decide

lemma area_Btm (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ t : Fin 44,
        ((Btm hB t).x_max - (Btm hB t).x_min + 1) *
          ((Btm hB t).y_max - (Btm hB t).y_min + 1)) = 44550 := by
  have h : ∀ t : Fin 44,
      ((Btm hB t).x_max - (Btm hB t).x_min + 1) *
        ((Btm hB t).y_max - (Btm hB t).y_min + 1) = 45 * (t.val + 1) := by
    intro t
    have hx : (Btm hB t).x_max - (Btm hB t).x_min + 1 = 1 := by
      dsimp only [Btm]
      omega
    have hy : (Btm hB t).y_max - (Btm hB t).y_min + 1 = 45 * (t.val + 1) := by
      dsimp only [Btm]
      omega
    rw [hx, hy]
    simp
  simp_rw [h]
  decide

lemma sum_Lset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ m ∈ Lset hB,
        (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 44550 := by
  classical
  rw [Lset]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact L_inj hB hxy)]
  exact area_L hB

lemma sum_Tset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ m ∈ Tset hB,
        (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 44550 := by
  classical
  rw [Tset]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact T_inj hB hxy)]
  exact area_T hB

lemma sum_Rset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ m ∈ Rset hB,
        (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 44550 := by
  classical
  rw [Rset]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact R_inj hB hxy)]
  exact area_R hB

lemma sum_Bset (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ m ∈ Bset hB,
        (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 44550 := by
  classical
  rw [Bset]
  rw [Finset.sum_image (by intro x _ y _ hxy; exact Btm_inj hB hxy)]
  exact area_Btm hB

lemma area_sum (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (∑ m ∈ Dset hB,
        (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 178200 := by
  classical
  have hLRB : Disjoint (Lset hB ∪ Tset hB) (Rset hB ∪ Bset hB) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨Lset_disjoint_Rset hB, Lset_disjoint_Bset hB⟩,
       Finset.disjoint_union_right.mpr ⟨Tset_disjoint_Rset hB, Tset_disjoint_Bset hB⟩⟩
  rw [Dset]
  rw [Finset.sum_union hLRB]
  rw [Finset.sum_union (Lset_disjoint_Tset hB)]
  rw [Finset.sum_union (Rset_disjoint_Bset hB)]
  rw [sum_Lset hB, sum_Tset hB, sum_Rset hB, sum_Bset hB]
  norm_num

end Submission.Obl.ub__border_tiles

open Imo2025P6
open Submission.Obl.ub__border_tiles

theorem Submission.ub.border_tiles : ∀ (B : Finset (Imo2025P6.Point 2025)), (∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) → ∃ D : Finset (Imo2025P6.Matilda 2025 B), D.card = 176 ∧ (∀ m : Imo2025P6.Matilda 2025 B, m ∈ D ↔ ∃ t : Fin 44, (m.x_min = 45 * t.val ∧ m.x_max = 45 * t.val + 44 ∧ m.y_min = 0 ∧ m.y_max = 43 - t.val) ∨ (m.x_min = t.val ∧ m.x_max = t.val ∧ m.y_min = 45 * (t.val + 1) ∧ m.y_max = 2024) ∨ (m.x_min = 45 * (t.val + 1) ∧ m.x_max = 45 * (t.val + 2) - 1 ∧ m.y_min = 2024 - t.val ∧ m.y_max = 2024) ∨ (m.x_min = 1981 + t.val ∧ m.x_max = 1981 + t.val ∧ m.y_min = 0 ∧ m.y_max = 45 * (t.val + 1) - 1)) ∧ (∀ m ∈ D, ∀ p : Imo2025P6.Point 2025, m.mem p → p ∉ B) ∧ (∀ m1 ∈ D, ∀ m2 ∈ D, m1 ≠ m2 → ∀ p : Imo2025P6.Point 2025, m1.mem p → m2.mem p → False) ∧ (∑ m ∈ D, (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 178200 := by
  intro B hB
  classical
  refine ⟨Dset hB, card_Dset hB, ?_, ?_, ?_, ?_⟩
  · intro m
    exact mem_Dset hB m
  · intro m hm p hmem hp
    exact m.h_disjoint p hp hmem
  · exact Dset_pairwise_disjoint hB
  · exact area_sum hB
