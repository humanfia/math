import Submission.Obl.br3_affine_block_law_closure_rules.FiniteLaw
import Submission.Obl.br3_affine_block_law_closure_rules.Clocks

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset

/-- Group the two coordinates observed at clock one. -/
def tiedGroups : Fin 4 → Fin 3 := ![0, 1, 1, 2]

abbrev TiedBlockLaw (x q z s σ ρ κ : ℝ) :=
  GroupedBlockLaw tiedGroups ![x, q, z] s σ ρ κ

abbrev TiedFamily (x q z s σ : ℝ) :=
  BlockLawFamily tiedGroups ![x, q, z] s σ

/-- The general sorted family reduces to the canonical tied family. -/
theorem tiedFamily_of_sorted {n : ℕ} {v : Fin n → ℝ} {r : Fin 4 → Fin n}
    (hv : StrictMono v) (hc : ∀ j, v (r j) = ![0, 1, (1 : ℝ), 1 + 1] j)
    (hr : ∀ i, ∃ j, r j = i) (A : Fin n → ℝ) {s σ : ℝ}
    (H : BlockLawFamily r A s σ) : TiedFamily (A (r 0)) (A (r 1)) (A (r 3)) s σ := by
  have hn := n_eq_three hv hc hr
  subst n
  have hr' := tied_indices hv hc
  subst r
  have hA : A = ![A 0, A 1, A 2] := by
    ext i
    fin_cases i <;> rfl
  change BlockLawFamily tiedGroups ![A 0, A 1, A 2] s σ
  change BlockLawFamily tiedGroups A s σ at H
  simpa only [← hA] using H

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

private theorem group_zero (P : Fin 4 → Prop) :
    (∀ j, tiedGroups j = 0 → P j) ↔ P 0 := by
  simp [tiedGroups, Fin.forall_fin_succ]

private theorem group_one (P : Fin 4 → Prop) :
    (∀ j, tiedGroups j = 1 → P j) ↔ P 1 ∧ P 2 := by
  simp [tiedGroups, Fin.forall_fin_succ]

private theorem group_two (P : Fin 4 → Prop) :
    (∀ j, tiedGroups j = 2 → P j) ↔ P 3 := by
  simp [tiedGroups, Fin.forall_fin_succ]

/-- The product assumption is a product of X, the joint middle symbol, and Z. -/
theorem product (k : Fin D.M) (hk : 0 < D.ν k) (t : Fin 4 → ℤ) :
    (∑ a ∈ univ.filter (fun a => ∀ j, ⌊D.o a k j / ρ⌋ = t j), D.π a k) * D.ν k ^ 2 ≤
      ρ ^ (-κ) *
        (∑ a ∈ univ.filter (fun a => ⌊D.o a k 0 / ρ⌋ = t 0), D.π a k) *
        (∑ a ∈ univ.filter (fun a =>
          ⌊D.o a k 1 / ρ⌋ = t 1 ∧ ⌊D.o a k 2 / ρ⌋ = t 2), D.π a k) *
        (∑ a ∈ univ.filter (fun a => ⌊D.o a k 3 / ρ⌋ = t 3), D.π a k) := by
  have h := (D.coordinate k hk).1 t
  rw [Fin.prod_univ_three] at h
  simpa only [group_zero, group_one, group_two, mul_assoc] using h

/-- A scalar X window has the x exponent. -/
theorem x_cap (k : Fin D.M) (hk : 0 < D.ν k) (t ℓ : ℝ) (hℓ : ρ ≤ ℓ) :
    ∑ a ∈ univ.filter (fun a => |D.o a k 0 - t| ≤ ℓ), D.π a k ≤
      ρ ^ (-κ) * ℓ ^ x * D.ν k := by
  have h := ((D.coordinate k hk).2 0 ℓ hℓ).1 (fun _ => t)
  simpa [group_zero] using h

/-- A square window of the joint middle coordinate has the q exponent. -/
theorem u_cap (k : Fin D.M) (hk : 0 < D.ν k) (t₁ t₂ ℓ : ℝ) (hℓ : ρ ≤ ℓ) :
    ∑ a ∈ univ.filter (fun a => |D.o a k 1 - t₁| ≤ ℓ ∧ |D.o a k 2 - t₂| ≤ ℓ), D.π a k ≤
      ρ ^ (-κ) * ℓ ^ q * D.ν k := by
  have h := ((D.coordinate k hk).2 1 ℓ hℓ).1 ![0, t₁, t₂, 0]
  simpa [group_one] using h

/-- A scalar Z window has the z exponent. -/
theorem z_cap (k : Fin D.M) (hk : 0 < D.ν k) (t ℓ : ℝ) (hℓ : ρ ≤ ℓ) :
    ∑ a ∈ univ.filter (fun a => |D.o a k 3 - t| ≤ ℓ), D.π a k ≤
      ρ ^ (-κ) * ℓ ^ z * D.ν k := by
  have h := ((D.coordinate k hk).2 2 ℓ hℓ).1 (fun _ => t)
  simpa [group_two] using h

/-- Scalar X support is bounded by the corresponding masked-group support. -/
theorem x_support (k : Fin D.M) (hk : 0 < D.ν k) (ℓ : ℝ) (hℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    (((univ.filter (fun a => 0 < D.π a k)).image
      (fun a => ⌊D.o a k 0 / ℓ⌋)).card : ℝ) ≤ ρ ^ (-κ) * ℓ ^ (-x) := by
  let S := univ.filter (fun a => 0 < D.π a k)
  let F := fun a j => if tiedGroups j = 0 then ⌊D.o a k j / ℓ⌋ else (0 : ℤ)
  have heq : S.image (fun a => ⌊D.o a k 0 / ℓ⌋) = (S.image F).image (fun f => f 0) := by
    simp [image_image, Function.comp_def, F, tiedGroups]
  change ((S.image (fun a => ⌊D.o a k 0 / ℓ⌋)).card : ℝ) ≤ _
  rw [heq]
  have hcard : (((S.image F).image (fun f => f 0)).card : ℝ) ≤ (S.image F).card := by
    exact_mod_cast card_image_le
  exact hcard.trans (by simpa [S, F] using ((D.coordinate k hk).2 0 ℓ hℓ).2 hℓ1)

/-- The middle support counts pairs of bins, with one common joint exponent. -/
theorem u_support (k : Fin D.M) (hk : 0 < D.ν k) (ℓ : ℝ) (hℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    (((univ.filter (fun a => 0 < D.π a k)).image
      (fun a => (⌊D.o a k 1 / ℓ⌋, ⌊D.o a k 2 / ℓ⌋))).card : ℝ) ≤
        ρ ^ (-κ) * ℓ ^ (-q) := by
  let S := univ.filter (fun a => 0 < D.π a k)
  let F := fun a j => if tiedGroups j = 1 then ⌊D.o a k j / ℓ⌋ else (0 : ℤ)
  have heq : S.image (fun a => (⌊D.o a k 1 / ℓ⌋, ⌊D.o a k 2 / ℓ⌋)) =
      (S.image F).image (fun f => (f 1, f 2)) := by
    simp [image_image, Function.comp_def, F, tiedGroups]
  change ((S.image (fun a => (⌊D.o a k 1 / ℓ⌋, ⌊D.o a k 2 / ℓ⌋))).card : ℝ) ≤ _
  rw [heq]
  have hcard : (((S.image F).image (fun f => (f 1, f 2))).card : ℝ) ≤ (S.image F).card := by
    exact_mod_cast card_image_le
  exact hcard.trans (by simpa [S, F] using ((D.coordinate k hk).2 1 ℓ hℓ).2 hℓ1)

/-- Scalar Z support is bounded by the corresponding masked-group support. -/
theorem z_support (k : Fin D.M) (hk : 0 < D.ν k) (ℓ : ℝ) (hℓ : ρ ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    (((univ.filter (fun a => 0 < D.π a k)).image
      (fun a => ⌊D.o a k 3 / ℓ⌋)).card : ℝ) ≤ ρ ^ (-κ) * ℓ ^ (-z) := by
  let S := univ.filter (fun a => 0 < D.π a k)
  let F := fun a j => if tiedGroups j = 2 then ⌊D.o a k j / ℓ⌋ else (0 : ℤ)
  have heq : S.image (fun a => ⌊D.o a k 3 / ℓ⌋) = (S.image F).image (fun f => f 3) := by
    simp [image_image, Function.comp_def, F, tiedGroups]
  change ((S.image (fun a => ⌊D.o a k 3 / ℓ⌋)).card : ℝ) ≤ _
  rw [heq]
  have hcard : (((S.image F).image (fun f => f 3)).card : ℝ) ≤ (S.image F).card := by
    exact_mod_cast card_image_le
  exact hcard.trans (by simpa [S, F] using ((D.coordinate k hk).2 2 ℓ hℓ).2 hℓ1)

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
