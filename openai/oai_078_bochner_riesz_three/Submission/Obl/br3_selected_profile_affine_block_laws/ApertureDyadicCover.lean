/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ApertureDyadicCover.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit 4a383b99e1e74ce3684d77a3eb25d0f4e324031b.
Source: Submission/Obl/br3_transport_of_cap_bounds/ApertureDyadicCover.lean. Written in this workspace by x0145.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
The output additionally retains the original label decoder and exact b/a shapes.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.DyadicRectangleCover
import Submission.Lib.BR3RootSupremum.RootScoreJoin

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset
open Submission.Lib.BR3Transport
open Submission.Lib.BR3RootSupremum

/-- Any fixed dyadic enlargement of both aperture rectangles can be removed
by refining its labels. The original particles, phase coordinates, marginal
and exact depths are retained. The score loses at most `N * log 16 / ell`. -/
theorem exists_aperture_of_dyadic_cover {n m : ℕ} {ρ γ t L : ℝ}
    (N : ℕ) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (p : Fin n → Fin m → ℝ) (μ : Fin n → ℝ) (V A₀ : Fin n → ℂ)
    (b a c : Fin m → ℝ) (R z w : Fin m → ℂ)
    (hp : ∀ i j, 0 ≤ p i j) (hprob : (∑ i, ∑ j, p i j) = 1)
    (hrow : ∀ i, μ i = ∑ j, p i j)
    (hnorm : ∀ i, ‖V i‖ ≤ 2 ∧ ‖A₀ i‖ ≤ 2)
    (hshape : ∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j + t ≤ L)
    (hc : ∀ j, c j ∈ Set.Icc (0 : ℝ) 1) (hR : ∀ j, ‖R j‖ = 1)
    (hsep : ∀ j k, c j ≠ c k → ρ ^ t ≤ |c j - c k|)
    (hcompat : ∀ i j, 0 < p i j →
      InRectangle (V i) (z j) (R j) ((2 : ℝ) ^ N * ρ ^ b j) ((2 : ℝ) ^ N * ρ ^ a j) ∧
      InRectangle (A₀ i + c j • V i) (w j) (R j)
        ((2 : ℝ) ^ N * ρ ^ (b j + t)) ((2 : ℝ) ^ N * ρ ^ (a j + t))) :
    ∃ F : ApertureData ρ t L,
      F.n = n ∧ HEq F.μ μ ∧ HEq F.V V ∧ HEq F.A₀ A₀ ∧
      (∃ π : Fin F.m → Fin m, (∀ j, F.b j = b (π j)) ∧ (∀ j, F.a j = a (π j))) ∧
      transportScore ρ (fun j => apertureWeight γ (b j) (a j)) p μ c ≤
        F.score γ + (N : ℝ) * Real.log 16 / Real.log (1 / ρ) := by
  classical
  let K := (Fin N → Bool × Bool) × (Fin N → Bool × Bool)
  let Zc (j : Fin m) (s : Fin N → Bool × Bool) :=
    dyadicRectangleCenter N (z j) (R j) (ρ ^ b j) (ρ ^ a j) s
  let Wc (j : Fin m) (s : Fin N → Bool × Bool) :=
    dyadicRectangleCenter N (w j) (R j) (ρ ^ (b j + t)) (ρ ^ (a j + t)) s
  have hcover (i : Fin n) (j : Fin m) (hij : 0 < p i j) :
      ∃ s : K, InRectangle (V i) (Zc j s.1) (R j) (ρ ^ b j) (ρ ^ a j) ∧
        InRectangle (A₀ i + c j • V i) (Wc j s.2) (R j) (ρ ^ (b j + t)) (ρ ^ (a j + t)) := by
    have hR0 : R j ≠ 0 := by intro hh; have hn := hR j; simp [hh] at hn
    obtain ⟨s, hs⟩ := rectangle_dyadic_cover N hR0 (hcompat i j hij).1
    obtain ⟨u, hu⟩ := rectangle_dyadic_cover N hR0 (hcompat i j hij).2
    exact ⟨(s, u), hs, hu⟩
  let tag (i : Fin n) (j : Fin m) : K :=
    if hij : 0 < p i j then Classical.choose (hcover i j hij) else default
  have htag (i : Fin n) (j : Fin m) (hij : 0 < p i j) :
      InRectangle (V i) (Zc j (tag i j).1) (R j) (ρ ^ b j) (ρ ^ a j) ∧
        InRectangle (A₀ i + c j • V i) (Wc j (tag i j).2) (R j) (ρ ^ (b j + t)) (ρ ^ (a j + t)) := by
    dsimp only [tag]
    rw [dite_eq_left hij]
    exact Classical.choose_spec (hcover i j hij)
  let E := (Fintype.equivFin (Fin m × K)).symm
  let F : ApertureData ρ t L := {
    n := n
    m := Fintype.card (Fin m × K)
    p := fun i j => refineTable p tag i (E j)
    μ := μ
    ν := fun j => ∑ i, refineTable p tag i (E j)
    V := V
    A₀ := A₀
    b := fun j => b (E j).1
    a := fun j => a (E j).1
    c := fun j => c (E j).1
    r := fun j => R (E j).1
    z := fun j => Zc (E j).1 (E j).2.1
    w := fun j => Wc (E j).1 (E j).2.2
    nonneg := fun i j => refineTable_nonneg p tag hp i (E j)
    prob := by simp_rw [E.sum_comp, sum_refineTable_row]; exact hprob
    row := fun i => by rw [E.sum_comp, sum_refineTable_row]; exact hrow i
    col := fun _ => rfl
    norm := hnorm
    shape := fun j => ⟨(hshape (E j).1).1, (hshape (E j).1).2.1,
      (hshape (E j).1).2.2, hc (E j).1, hR (E j).1⟩
    sep := fun j k => hsep (E j).1 (E k).1
    compat := by
      intro i j hij
      have heq : tag i (E j).1 = (E j).2 := by
        by_contra hh
        simp [refineTable, hh] at hij
      have hpos : 0 < p i (E j).1 := by simpa only [refineTable, ite_eq_left heq] using hij
      simpa only [heq] using htag i (E j).1 hpos
  }
  have hscore := transportScore_refineTable_le p tag μ c
    (fun j => apertureWeight γ (b j) (a j)) hρ hρ1 hp
  have heq : F.score γ =
      transportScore ρ (fun jk : Fin m × K => apertureWeight γ (b jk.1) (a jk.1))
        (refineTable p tag) μ (fun jk => c jk.1) := by
    rw [ApertureData.score_eq_transportScore]
    exact transportScore_comp_equiv E ρ
      (fun jk : Fin m × K => apertureWeight γ (b jk.1) (a jk.1)) (refineTable p tag) μ (fun jk => c jk.1)
  have hcost : Real.log (Fintype.card K : ℝ) = (N : ℝ) * Real.log 16 := by
    rw [dyadicRectangleCover_card, Nat.cast_pow, Real.log_pow]
    norm_num
  rw [hprob, one_mul, hcost, ← heq] at hscore
  exact ⟨F, rfl, HEq.rfl, HEq.rfl, HEq.rfl, ⟨fun j => (E j).1, fun _ => rfl, fun _ => rfl⟩, hscore⟩

end Submission.Obl.br3_selected_profile_affine_block_laws
