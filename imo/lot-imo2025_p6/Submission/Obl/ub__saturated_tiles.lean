import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.ub.saturated_tiles`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.ub__saturated_tiles`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/ub__saturated_tiles/`
belong to this obligation.
-/

namespace Submission.Obl.ub__saturated_tiles

open Imo2025P6

/-- Arithmetic core: a row `r` in `[45k+j+1, 45k+j+45]` has its black cell
`(45r+44) mod 2026` outside the saturated column window `[45(j+1)-1-k, 45(j+2)-2-k]`,
for `k, j < 44`. -/
lemma black_not_mem_window (B : Finset (Imo2025P6.Point 2025))
    (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    {k j : ℕ} (hk : k < 44) (hj : j < 44) {p : Imo2025P6.Point 2025}
    (h1 : 45 * k + j + 1 ≤ p.1.val) (h2 : p.1.val ≤ 45 * k + j + 45)
    (h3 : 45 * (j + 1) - 1 - k ≤ p.2.val) (h4 : p.2.val ≤ 45 * (j + 2) - 2 - k) :
    p ∉ B := by
  intro hp
  have hp2 : p.2.val = (45 * p.1.val + 44) % 2026 := (hB p).mp hp
  set Y : ℕ := 45 * p.1.val + 44 - 2026 * k with hY
  have hYeq : 45 * p.1.val + 44 = Y + 2026 * k := by omega
  have hYlow : 45 * j + 89 - k ≤ Y := by omega
  have hYhigh : Y ≤ 45 * j + 2069 - k := by omega
  have hYlt : Y < 4052 := by omega
  have hmod : (45 * p.1.val + 44) % 2026 = Y % 2026 := by
    rw [hYeq, Nat.add_mul_mod_self_left]
  rw [hmod] at hp2
  have hcases : Y % 2026 = Y ∨ Y % 2026 = Y - 2026 := by
    rcases Nat.lt_or_ge Y 2026 with hlt | hge
    · left; exact Nat.mod_eq_of_lt hlt
    · right
      have hlt : Y - 2026 < 2026 := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
  rcases hcases with hc | hc
  · rw [hc] at hp2; omega
  · rw [hc] at hp2; omega

/-- The `(k,j)`-th saturated tile: rows `[45k+j+1, 45k+j+45]` and columns
`[45(j+1)-1-k, 45(j+2)-2-k]`. -/
def satTile (B : Finset (Imo2025P6.Point 2025))
    (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (k j : Fin 44) : Matilda 2025 B where
  x_min := 45 * k.val + j.val + 1
  x_max := 45 * k.val + j.val + 45
  y_min := 45 * (j.val + 1) - 1 - k.val
  y_max := 45 * (j.val + 2) - 2 - k.val
  h_x_le := by have hk := k.isLt; have hj := j.isLt; omega
  h_y_le := by have hk := k.isLt; have hj := j.isLt; omega
  h_x_bound := by have hk := k.isLt; have hj := j.isLt; omega
  h_y_bound := by have hk := k.isLt; have hj := j.isLt; omega
  h_disjoint := by
    intro p hp hmem
    exact black_not_mem_window B hB k.isLt j.isLt hmem.1 hmem.2.1 hmem.2.2.1 hmem.2.2.2 hp

/-- The finset of the `1936` saturated tiles. -/
noncomputable def satSet (B : Finset (Imo2025P6.Point 2025))
    (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Finset (Matilda 2025 B) := by
  classical
  exact Finset.univ.image (fun kj : Fin 44 × Fin 44 => satTile B hB kj.1 kj.2)

/-- Membership in `satSet` is exactly the coordinate characterization. -/
lemma mem_satSet (B : Finset (Imo2025P6.Point 2025))
    (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    (m : Matilda 2025 B) :
    m ∈ satSet B hB ↔ ∃ k j : Fin 44,
      m.x_min = 45 * k.val + j.val + 1 ∧
      m.x_max = 45 * k.val + j.val + 45 ∧
      m.y_min = 45 * (j.val + 1) - 1 - k.val ∧
      m.y_max = 45 * (j.val + 2) - 2 - k.val := by
  classical
  constructor
  · intro hm
    rw [satSet] at hm
    obtain ⟨kj, -, hkj⟩ := Finset.mem_image.mp hm
    refine ⟨kj.1, kj.2, ?_, ?_, ?_, ?_⟩
    · rw [← hkj]; rfl
    · rw [← hkj]; rfl
    · rw [← hkj]; rfl
    · rw [← hkj]; rfl
  · rintro ⟨k, j, h1, h2, h3, h4⟩
    rw [satSet]
    refine Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, ?_⟩
    obtain ⟨a, b, c, d, ha, hb, hc, hd, he⟩ := m
    simp only at h1 h2 h3 h4
    subst h1 h2 h3 h4
    rfl

/-- The map `(k,j) ↦ satTile B hB k j` is injective. -/
lemma satTile_injective (B : Finset (Imo2025P6.Point 2025))
    (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    Function.Injective (fun kj : Fin 44 × Fin 44 => satTile B hB kj.1 kj.2) := by
  intro x y hxy
  have h1 : 45 * x.1.val + x.2.val + 1 = 45 * y.1.val + y.2.val + 1 :=
    congrArg Matilda.x_min hxy
  have hx1 := x.1.isLt
  have hx2 := x.2.isLt
  have hy1 := y.1.isLt
  have hy2 := y.2.isLt
  have hv1 : x.1.val = y.1.val := by omega
  have hv2 : x.2.val = y.2.val := by omega
  exact Prod.ext (Fin.ext hv1) (Fin.ext hv2)

/-- `satSet` has `1936 = 44 * 44` elements. -/
lemma satSet_card (B : Finset (Imo2025P6.Point 2025))
    (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) :
    (satSet B hB).card = 1936 := by
  classical
  rw [satSet, Finset.card_image_of_injective _ (satTile_injective B hB), Finset.card_univ]
  simp

/-- Every saturated tile has area `2025 = 45 * 45`. -/
lemma satSet_area (B : Finset (Imo2025P6.Point 2025))
    (hB : ∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026)
    {m : Matilda 2025 B} (hm : m ∈ satSet B hB) :
    (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1) = 2025 := by
  obtain ⟨k, j, h1, h2, h3, h4⟩ := (mem_satSet B hB m).mp hm
  have hk := k.isLt
  have hj := j.isLt
  have e1 : 45 * k.val + j.val + 45 - (45 * k.val + j.val + 1) + 1 = 45 := by omega
  have e2 : 45 * (j.val + 2) - 2 - k.val - (45 * (j.val + 1) - 1 - k.val) + 1 = 45 := by omega
  rw [h1, h2, h3, h4, e1, e2]

end Submission.Obl.ub__saturated_tiles

open Submission.Obl.ub__saturated_tiles in
theorem Submission.ub.saturated_tiles : ∀ (B : Finset (Imo2025P6.Point 2025)), (∀ p : Imo2025P6.Point 2025, p ∈ B ↔ p.2.val = (45 * p.1.val + 44) % 2026) → ∃ S : Finset (Imo2025P6.Matilda 2025 B), S.card = 1936 ∧ (∀ m : Imo2025P6.Matilda 2025 B, m ∈ S ↔ ∃ k j : Fin 44, m.x_min = 45 * k.val + j.val + 1 ∧ m.x_max = 45 * k.val + j.val + 45 ∧ m.y_min = 45 * (j.val + 1) - 1 - k.val ∧ m.y_max = 45 * (j.val + 2) - 2 - k.val) ∧ (∀ m ∈ S, ∀ p : Imo2025P6.Point 2025, m.mem p → p ∉ B) ∧ (∑ m ∈ S, (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 1936 * 2025 := by
  intro B hB
  classical
  refine ⟨satSet B hB, satSet_card B hB, ?_, ?_, ?_⟩
  · intro m
    exact mem_satSet B hB m
  · intro m hm p hp
    obtain ⟨k, j, h1, h2, h3, h4⟩ := (mem_satSet B hB m).mp hm
    obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
    rw [h1] at hp1
    rw [h2] at hp2
    rw [h3] at hp3
    rw [h4] at hp4
    exact black_not_mem_window B hB k.isLt j.isLt hp1 hp2 hp3 hp4
  · have hterm : ∀ m ∈ satSet B hB,
        (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1) = 2025 :=
      fun m hm => satSet_area B hB hm
    calc ∑ m ∈ satSet B hB, (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)
        = ∑ m ∈ satSet B hB, (2025 : ℕ) := Finset.sum_congr rfl hterm
      _ = (satSet B hB).card • (2025 : ℕ) := Finset.sum_const 2025
      _ = 1936 * 2025 := by rw [satSet_card, nsmul_eq_mul]; norm_num
