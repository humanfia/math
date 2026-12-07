import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.deficiency_identity`

In every valid configuration of the `2025 × 2025` board the number of tiles equals `2024` plus
the number of tiles whose left side is not adjacent to an uncovered (black) cell.

The proof is the bijection of the parent proof: for every `c : Fin 2024` let `w_c = (r_c, c)` be
the black cell of column `c` and let `e_c = (r_c, c+1)` be the cell immediately to its right.
The cell `e_c` is not black, so it is covered by a unique tile `R_c`. Since `R_c` contains `e_c`
but cannot contain the black cell `w_c`, its left column is exactly `c+1`, and `w_c` lies
immediately to the left of its left side: `R_c` has a supported left side. The map `c ↦ R_c` is
a bijection from `Fin 2024` onto the set of tiles with a supported left side, which therefore has
cardinality `2024`.
-/

namespace Submission.Obl.deficiency_identity

open Imo2025P6

variable {all_black : Finset (Imo2025P6.Point 2025)}
variable {partition : Finset (Imo2025P6.Matilda 2025 all_black)}

/-- `M` has a supported left side if some black cell `(r, c)` lies directly to the left of the
left side of `M`, within the row range of `M`. -/
def LeftSupported (M : Imo2025P6.Matilda 2025 all_black) : Prop :=
  ∃ (r c : Fin 2025),
    (r, c) ∈ all_black ∧ c.val + 1 = M.y_min ∧ M.x_min ≤ r.val ∧ r.val ≤ M.x_max

/-- Membership in a tile, with the coordinates of the point exposed. -/
theorem mem_pair (M : Imo2025P6.Matilda 2025 all_black) (r c : Fin 2025) :
    M.mem (r, c) ↔ M.x_min ≤ r.val ∧ r.val ≤ M.x_max ∧ M.y_min ≤ c.val ∧ c.val ≤ M.y_max := by
  simp [Imo2025P6.Matilda.mem]

/-- Every column contains exactly one black cell. -/
theorem existsUnique_black_col (hv : Imo2025P6.IsValidConfiguration 2025 all_black partition)
    (c : Fin 2025) : ∃! r : Fin 2025, (r, c) ∈ all_black := by
  have hcard : all_black.card = 2025 := hv.1
  have hinj : Set.InjOn (fun p : Imo2025P6.Point 2025 => p.2) (↑all_black : Set _) :=
    fun p hp q hq hpq => hv.2.2.1 p hp q hq (by simpa using congrArg Fin.val hpq)
  have himg : (all_black.image (fun p : Imo2025P6.Point 2025 => p.2)).card = 2025 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have huniv : all_black.image (fun p : Imo2025P6.Point 2025 => p.2) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    simpa using himg
  have hmem : c ∈ all_black.image (fun p : Imo2025P6.Point 2025 => p.2) := by
    rw [huniv]
    exact Finset.mem_univ c
  obtain ⟨p, hp, hpc⟩ := Finset.mem_image.mp hmem
  have hpeq : (p.1, c) = p := by
    ext <;> simp [hpc]
  have hp' : (p.1, c) ∈ all_black := hpeq ▸ hp
  refine ⟨p.1, hp', ?_⟩
  intro r' hr'
  exact congrArg Prod.fst (hv.2.2.1 (r', c) hr' (p.1, c) hp' rfl)

/-- Every row contains exactly one black cell. -/
theorem existsUnique_black_row (hv : Imo2025P6.IsValidConfiguration 2025 all_black partition)
    (r : Fin 2025) : ∃! c : Fin 2025, (r, c) ∈ all_black := by
  have hcard : all_black.card = 2025 := hv.1
  have hinj : Set.InjOn (fun p : Imo2025P6.Point 2025 => p.1) (↑all_black : Set _) :=
    fun p hp q hq hpq => hv.2.1 p hp q hq (by simpa using congrArg Fin.val hpq)
  have himg : (all_black.image (fun p : Imo2025P6.Point 2025 => p.1)).card = 2025 := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  have huniv : all_black.image (fun p : Imo2025P6.Point 2025 => p.1) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    simpa using himg
  have hmem : r ∈ all_black.image (fun p : Imo2025P6.Point 2025 => p.1) := by
    rw [huniv]
    exact Finset.mem_univ r
  obtain ⟨p, hp, hpr⟩ := Finset.mem_image.mp hmem
  have hpeq : (r, p.2) = p := by
    ext <;> simp [hpr]
  have hp' : (r, p.2) ∈ all_black := hpeq ▸ hp
  refine ⟨p.2, hp', ?_⟩
  intro c' hc'
  exact congrArg Prod.snd (hv.2.1 (r, c') hc' (r, p.2) hp' rfl)

theorem _root_.Submission.deficiency_identity : ∀ (all_black : Finset (Imo2025P6.Point 2025)) (partition : Finset (Imo2025P6.Matilda 2025 all_black)), Imo2025P6.IsValidConfiguration 2025 all_black partition → partition.card = 2024 + (@Finset.filter (Imo2025P6.Matilda 2025 all_black) (fun M => ¬ ∃ (r c : Fin 2025), (r, c) ∈ all_black ∧ c.val + 1 = M.y_min ∧ M.x_min ≤ r.val ∧ r.val ≤ M.x_max) (Classical.decPred _) partition).card := by
  intro all_black partition hv
  classical
  -- every column has a unique black cell
  have hcol : ∀ c : Fin 2025, ∃! r : Fin 2025, (r, c) ∈ all_black :=
    fun c => existsUnique_black_col hv c
  -- the row of the black cell of a column
  let rowOf : Fin 2025 → Fin 2025 := fun c => Classical.choose (hcol c)
  have rowOf_spec : ∀ c : Fin 2025, (rowOf c, c) ∈ all_black := fun c =>
    (Classical.choose_spec (hcol c)).1
  have rowOf_unique : ∀ (c : Fin 2025) (r : Fin 2025), (r, c) ∈ all_black → r = rowOf c :=
    fun c r hr => (Classical.choose_spec (hcol c)).2 r hr
  -- the cell immediately to the right of the black cell of column `c`, for `c : Fin 2024`
  let e : Fin 2024 → Imo2025P6.Point 2025 := fun c => (rowOf c.castSucc, c.succ)
  have e_not_black : ∀ c : Fin 2024, e c ∉ all_black := by
    intro c hmem
    have h1 : (rowOf c.castSucc, c.castSucc) ∈ all_black := rowOf_spec c.castSucc
    have h2 : (rowOf c.castSucc, c.succ) ∈ all_black := hmem
    have hrow_eq : (rowOf c.castSucc, c.castSucc) = (rowOf c.castSucc, c.succ) :=
      hv.2.1 _ h1 _ h2 rfl
    have hsucc : c.castSucc = c.succ :=
      congrArg (fun p : Imo2025P6.Point 2025 => p.2) hrow_eq
    have hval : (c.castSucc).val = (c.succ).val := congrArg Fin.val hsucc
    rw [Fin.val_castSucc, Fin.val_succ] at hval
    omega
  -- the tile covering `e c`
  let R : Fin 2024 → Imo2025P6.Matilda 2025 all_black := fun c =>
    Classical.choose (hv.2.2.2 (e c) (e_not_black c))
  have R_mem : ∀ c : Fin 2024, R c ∈ partition := fun c =>
    (Classical.choose_spec (hv.2.2.2 (e c) (e_not_black c))).1.1
  have R_mem_e : ∀ c : Fin 2024, (R c).mem (e c) := fun c =>
    (Classical.choose_spec (hv.2.2.2 (e c) (e_not_black c))).1.2
  have R_unique : ∀ (c : Fin 2024) (M : Imo2025P6.Matilda 2025 all_black),
      M ∈ partition → M.mem (e c) → M = R c := fun c M hM hm =>
    (Classical.choose_spec (hv.2.2.2 (e c) (e_not_black c))).2 M ⟨hM, hm⟩
  -- the left column of `R c` is exactly `c + 1`
  have R_y_min : ∀ c : Fin 2024, (R c).y_min = c.val + 1 := by
    intro c
    have hmem : (R c).mem (rowOf c.castSucc, c.succ) := R_mem_e c
    obtain ⟨hx1, hx2, hy1, hy2⟩ := (mem_pair (R c) (rowOf c.castSucc) c.succ).mp hmem
    have hsucc_val : (c.succ : Fin 2025).val = c.val + 1 := Fin.val_succ c
    have hle : (R c).y_min ≤ c.val + 1 := by
      rw [← hsucc_val]
      exact hy1
    have hge : c.val + 1 ≤ (R c).y_min := by
      by_contra hlt
      have hlt' : (R c).y_min ≤ c.val := by omega
      have hblack : (rowOf c.castSucc, c.castSucc) ∈ all_black := rowOf_spec c.castSucc
      have hmem_black : (R c).mem (rowOf c.castSucc, c.castSucc) := by
        rw [mem_pair]
        refine ⟨hx1, hx2, ?_, ?_⟩
        · exact hlt'.trans (le_of_eq (Fin.val_castSucc c).symm)
        · have h1 : (c.castSucc).val ≤ c.val + 1 := by
            rw [Fin.val_castSucc]
            exact Nat.le_succ c.val
          have h2 : c.val + 1 ≤ (R c).y_max := by
            rw [← hsucc_val]
            exact hy2
          exact h1.trans h2
      exact (R c).h_disjoint _ hblack hmem_black
    omega
  -- `R c` has a supported left side
  have R_supported : ∀ c : Fin 2024, LeftSupported (R c) := by
    intro c
    have hmem := (mem_pair (R c) (rowOf c.castSucc) c.succ).mp (R_mem_e c)
    refine ⟨rowOf c.castSucc, c.castSucc, rowOf_spec c.castSucc, ?_, ?_, ?_⟩
    · rw [R_y_min c, Fin.val_castSucc]
    · exact hmem.1
    · exact hmem.2.1
  -- `R` is injective
  have R_inj : Function.Injective R := by
    intro c1 c2 h
    have h1 : (R c1).y_min = c1.val + 1 := R_y_min c1
    have h2 : (R c2).y_min = c2.val + 1 := R_y_min c2
    rw [h] at h1
    have : c1.val + 1 = c2.val + 1 := by omega
    exact Fin.ext (by omega)
  -- `R` hits every tile with a supported left side
  have R_surj : ∀ M ∈ partition, LeftSupported M → ∃ c : Fin 2024, R c = M := by
    intro M hM hsup
    obtain ⟨r, c, hblack, hy, hx1, hx2⟩ := hsup
    have hc_lt : c.val < 2024 := by
      have hb := M.h_y_bound
      have hl := M.h_y_le
      omega
    let c' : Fin 2024 := ⟨c.val, hc_lt⟩
    have hcast : (c' : Fin 2024).castSucc = c := Fin.ext rfl
    have hsucc : (c'.succ : Fin 2025).val = c.val + 1 := by
      rw [Fin.val_succ]
    have hr : r = rowOf c := rowOf_unique c r hblack
    have hmemM : M.mem (e c') := by
      have he : e c' = (r, c'.succ) := by
        simp only [e, hcast]
        rw [← hr]
      rw [he, mem_pair]
      refine ⟨hx1, hx2, ?_, ?_⟩
      · exact le_of_eq (hy.symm.trans hsucc.symm)
      · have h1 : (c'.succ).val ≤ M.y_min := by
          rw [hsucc]
          exact hy.le
        exact h1.trans M.h_y_le
    exact ⟨c', (R_unique c' M hM hmemM).symm⟩
  -- the tiles with supported left side are exactly the image of `R`
  have hfilter : partition.filter (fun M => LeftSupported M) = Finset.univ.image R := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hM, hsup⟩
      exact R_surj M hM hsup
    · rintro ⟨c, hc⟩
      exact ⟨hc ▸ R_mem c, hc ▸ R_supported c⟩
  have hcard_supp : (partition.filter (fun M => LeftSupported M)).card = 2024 := by
    rw [hfilter]
    rw [Finset.card_image_of_injOn (f := R) (s := Finset.univ) (fun a _ b _ hab => R_inj hab)]
    simp
  -- split the tiles into supported and unsupported left sides
  have hsplit : partition.card =
      (partition.filter (fun M => LeftSupported M)).card +
        (partition.filter (fun M => ¬ LeftSupported M)).card := by
    rw [Finset.card_filter_add_card_filter_not]
  -- identify the unsupported count with the predicate of the goal
  have hq : (@Finset.filter (Imo2025P6.Matilda 2025 all_black)
      (fun M => ¬ ∃ (r c : Fin 2025), (r, c) ∈ all_black ∧ c.val + 1 = M.y_min ∧ M.x_min ≤ r.val ∧ r.val ≤ M.x_max)
      (Classical.decPred _) partition).card =
      (partition.filter (fun M => ¬ LeftSupported M)).card := by
    congr 1
    exact Finset.filter_congr_decidable partition (fun M => ¬ LeftSupported M) (Classical.decPred _)
  rw [hsplit, hcard_supp, hq]
