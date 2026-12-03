/-
The structure of this file (subclass bin count and the two candidate mass
bounds) is adapted from this LOT tree, obligation o149, session x0543,
branch x0543 at commit 67adfef, file
Submission/Obl/br3_forced_root_gap_rate_improvement/PreparedMass.lean
(the strip case `d = 1`). Here it is redone for the cell case `d = 2`, using
the two-coordinate fine velocity bins and the cell coherence of
`Cut/PacketCoherence.exists_cell_coherence` (Lemma 11.5, `d = 2`).
-/

import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PacketCoherence
import Submission.Obl.br3_packet_preliminary_rate.BoxBessel
import Submission.Lib.BR3PacketPreparation.FiberSubdivision

/-!
# Prepared candidate masses in the cell case (paper, Lemma 11.5 with `d = 2`)

For the actual numerical subdivision of a class by coarse cell and the fine
velocity bin (both coordinates at the root scale `ρ₀`), any candidate set inside
one coarse cell of a subclass uses at most `2^(b+1)` fine bins. Hence, for every
site `O` of one time box whose velocity and candidate velocities lie in one
`R₁ ρ_t` patch:

* the total candidate mass on a query fiber is at most `C |cand| m` (Bessel);
* the one-site candidate mass is at most `C 2^(b+1) (ρ₀/ρ_t)^2 |cand| m` (cell
  coherence).

No candidate energy, coherence inequality or bin count is assumed.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

open scoped BigOperators
open Submission.Lib.BR3PacketPreparation

/-- Any candidate subset in one coarse cell uses at most the fine-bin count of its
globally fixed numerical subdivision. The coarse cell stays variable. -/
theorem cell_subclass_candidate_bin_count
    {T P W : Type*} [DecidableEq P] [DecidableEq W]
    (F : Finset T) (coarse : T → P) (fine : T → W) (a b : ℕ)
    (Q : Finset T) (p : P)
    (hQ : Q ⊆ (FiberSubdivision.subclass 2 F coarse fine a b).filter
      (fun i => coarse i = p)) :
    (Q.image fine).card ≤ 2 ^ (b + 1) := by
  classical
  by_cases hne : Q.Nonempty
  · obtain ⟨i, hi⟩ := hne
    obtain ⟨hiS, hip⟩ := Finset.mem_filter.mp (hQ hi)
    have hreg := (FiberSubdivision.subclass_regularity (by norm_num : 1 < 2)
      F coarse fine hiS).2.2
    apply le_trans ?_ hreg.le
    apply Finset.card_le_card
    apply Finset.image_subset_image
    intro j hj
    obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp (hQ hj)
    exact Finset.mem_filter.mpr ⟨hjS, hjp.trans hip.symm⟩
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty,
      Finset.card_empty, Nat.zero_le]

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate

/-- The two-coordinate fine velocity bin of a root atom in the frame `U`, with a grid
offset `off` (so that bins of different local systems can be absolute bins). -/
noncomputable def cellBin (S : PacketSystem) (U : E2 →ₗᵢ[ℝ] E2) (off : Fin 2 → ℝ)
    (i : Fin S.n) : ℤ × ℤ :=
  (⌊((U (S.V i)) 0 + off 0) / S.ρ0⌋, ⌊((U (S.V i)) 1 + off 1) / S.ρ0⌋)

/-- An unshifted floor index is one of two values determined by a shifted one. -/
theorem floor_mem_of_shift {ρ x o : ℝ} (hρ : 0 < ρ) :
    ⌊x / ρ⌋ ∈ ({⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ - 1, ⌊(x + o) / ρ⌋ - ⌊o / ρ⌋} : Finset ℤ) := by
  have h1 := Int.floor_le ((x + o) / ρ)
  have h2 := Int.lt_floor_add_one ((x + o) / ρ)
  have h3 := Int.floor_le (o / ρ)
  have h4 := Int.lt_floor_add_one (o / ρ)
  have h5 := Int.floor_le (x / ρ)
  have h6 := Int.lt_floor_add_one (x / ρ)
  have hsum : (x + o) / ρ = x / ρ + o / ρ := by rw [add_div]
  have hlo : ⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ - 1 ≤ ⌊x / ρ⌋ := by
    have : ((⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ - 1 : ℤ) : ℝ) < ((⌊x / ρ⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.mp this
    omega
  have hhi : ⌊x / ρ⌋ ≤ ⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ := by
    have : ((⌊x / ρ⌋ : ℤ) : ℝ) < ((⌊(x + o) / ρ⌋ - ⌊o / ρ⌋ + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have := Int.cast_lt.mp this
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The number of unshifted bins of a family is at most four times its number of
shifted bins. -/
theorem card_image_unshifted_le {ι : Type*} (𝒯 : Finset ι) (x y : ι → ℝ) (o₀ o₁ ρ : ℝ)
    (hρ : 0 < ρ) :
    (𝒯.image fun i => (⌊x i / ρ⌋, ⌊y i / ρ⌋)).card ≤
      4 * (𝒯.image fun i => (⌊(x i + o₀) / ρ⌋, ⌊(y i + o₁) / ρ⌋)).card := by
  classical
  set B := 𝒯.image fun i => (⌊(x i + o₀) / ρ⌋, ⌊(y i + o₁) / ρ⌋)
  let around : ℤ × ℤ → Finset (ℤ × ℤ) := fun b =>
    ({b.1 - ⌊o₀ / ρ⌋ - 1, b.1 - ⌊o₀ / ρ⌋} : Finset ℤ) ×ˢ
      ({b.2 - ⌊o₁ / ρ⌋ - 1, b.2 - ⌊o₁ / ρ⌋} : Finset ℤ)
  have hsub : (𝒯.image fun i => (⌊x i / ρ⌋, ⌊y i / ρ⌋)) ⊆ B.biUnion around := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    refine Finset.mem_biUnion.mpr ⟨(⌊(x i + o₀) / ρ⌋, ⌊(y i + o₁) / ρ⌋),
      Finset.mem_image_of_mem _ hi, ?_⟩
    exact Finset.mem_product.mpr ⟨floor_mem_of_shift hρ, floor_mem_of_shift hρ⟩
  have hcard : ∀ b, (around b).card ≤ 4 := by
    intro b
    simp only [around, Finset.card_product]
    have h1 : ({b.1 - ⌊o₀ / ρ⌋ - 1, b.1 - ⌊o₀ / ρ⌋} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    have h2 : ({b.2 - ⌊o₁ / ρ⌋ - 1, b.2 - ⌊o₁ / ρ⌋} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    nlinarith
  calc _ ≤ (B.biUnion around).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ B, (around b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B, 4 := Finset.sum_le_sum fun b _ => hcard b
    _ = 4 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Both physical candidate estimates in the cell case.** The total estimate is
the accepted analysis Bessel bound; the one-site estimate is the cell coherence
bound with the literal two-coordinate numerical subdivision. -/
theorem exists_prepared_cell_mass_bounds (hH : MovingCoherence)
    (B : ClassBounds) (hB : B.Valid) (R₁ : ℝ) (hR₁ : 0 ≤ R₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ S : PacketSystem, S.InClass B →
      ∀ (P : Type) [DecidableEq P] (coarse : Fin S.n → P) (U : E2 →ₗᵢ[ℝ] E2)
        (off : Fin 2 → ℝ) (F : Finset (Fin S.n)) (a b : ℕ),
      let prepared := FiberSubdivision.subclass 2 F coarse (cellBin S U off) a b
      ∀ (Queries : Type) [DecidableEq Queries] (query : Fin S.m → Queries)
        (selected : Queries → P) (cand : Queries → Finset (Fin S.n))
        (patch : Queries → E2) (box : Queries → ℤ) (mass : ℝ), 0 ≤ mass →
      (∀ i ∈ F, ‖S.co i‖ ^ 2 ≤ mass) →
      (∀ q, cand q ⊆ prepared.filter (fun i => coarse i = selected q)) →
      (∀ O, S.box (S.c O) = box (query O) ∧ ‖S.W O - patch (query O)‖ ≤ R₁ * S.ρt) →
      (∀ q i, i ∈ cand q → ‖S.V i - patch q‖ ≤ R₁ * S.ρt) →
      let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query O = q), tm O) ≤
        C * ((cand q).card : ℝ) * mass) ∧
      ∀ O, tm O ≤ 4 * C * (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) ^ 2 *
        ((cand (query O)).card : ℝ) * mass := by
  classical
  obtain ⟨C₀, hC₀, htotal⟩ := boxBessel_of_valid B hB
  obtain ⟨C₁, hC₁, hcell⟩ := exists_cell_coherence hH hB R₁ hR₁
  let C := max 1 (max C₀ C₁)
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀C : C₀ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁C : C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro S hS P _ coarse U off F a b
  dsimp only
  intro Queries _ query selected cand patch box mass hmass hco hsubset hsites hsources
  let tm := fun O => ‖S.pairing O (S.superpos (cand (query O)) S.co)‖ ^ 2
  have henergy (q : Queries) : (∑ i ∈ cand q, ‖S.co i‖ ^ 2) ≤
      ((cand q).card : ℝ) * mass := by
    calc
      _ ≤ ∑ i ∈ cand q, mass := by
        apply Finset.sum_le_sum
        intro i hi
        exact hco i (Finset.mem_filter.mp (Finset.mem_filter.mp (hsubset q hi)).1).1
      _ = _ := by simp
  have hρ₀ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hratio : 0 ≤ S.ρ0 / S.ρt := div_nonneg hρ₀.le hρt.le
  constructor
  · intro q
    have hbessel := htotal S hS (box q) (Finset.univ.filter (fun O => query O = q))
      (fun O hO => by rw [(hsites O).1, (Finset.mem_filter.mp hO).2]) (cand q) S.co
    have hsum : (∑ O ∈ Finset.univ.filter (fun O => query O = q), tm O) =
        ∑ O ∈ Finset.univ.filter (fun O => query O = q),
          ‖S.pairing O (S.superpos (cand q) S.co)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro O hO
      dsimp only [tm]
      rw [(Finset.mem_filter.mp hO).2]
    rw [hsum]
    calc
      _ ≤ C₀ * ∑ i ∈ cand q, ‖S.co i‖ ^ 2 := hbessel
      _ ≤ C₀ * (((cand q).card : ℝ) * mass) :=
        mul_le_mul_of_nonneg_left (henergy q) hC₀
      _ ≤ _ := by nlinarith [mul_nonneg (Nat.cast_nonneg (cand q).card) hmass]
  · intro O
    have hcard : (((cand (query O)).image fun i =>
        (⌊(U (S.V i)) 0 / S.ρ0⌋, ⌊(U (S.V i)) 1 / S.ρ0⌋)).card : ℝ) ≤
        4 * (2 : ℝ) ^ (b + 1) := by
      have h1 := card_image_unshifted_le (cand (query O)) (fun i => (U (S.V i)) 0)
        (fun i => (U (S.V i)) 1) (off 0) (off 1) S.ρ0 hρ₀
      have h2 := cell_subclass_candidate_bin_count F coarse (cellBin S U off) a b
        (cand (query O)) (selected (query O)) (hsubset (query O))
      have h3 : (((cand (query O)).image fun i =>
          (⌊(U (S.V i)) 0 / S.ρ0⌋, ⌊(U (S.V i)) 1 / S.ρ0⌋)).card : ℝ) ≤
          4 * (((cand (query O)).image (cellBin S U off)).card : ℝ) := by
        exact_mod_cast h1
      have h4 : (((cand (query O)).image (cellBin S U off)).card : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
        exact_mod_cast h2
      linarith
    have hbound := hcell S hS (box (query O)) {O} (cand (query O)) S.co U (S.refPos O)
      (patch (query O)) (fun O' hO' => by
        have hO : O' = O := Finset.mem_singleton.mp hO'
        subst O'
        refine ⟨(hsites O).1, (hsites O).2, ?_⟩
        simp only [InRect, sub_self, map_zero, PiLp.zero_apply, abs_zero]
        exact ⟨(Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS).le,
          (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS).le⟩)
      (hsources (query O))
    simp only [Finset.sum_singleton] at hbound
    calc
      _ ≤ C₁ * _ * (S.ρ0 / S.ρt) ^ 2 * (∑ i ∈ cand (query O), ‖S.co i‖ ^ 2) := hbound
      _ ≤ C₁ * (4 * (2 : ℝ) ^ (b + 1)) * (S.ρ0 / S.ρt) ^ 2 *
          (((cand (query O)).card : ℝ) * mass) := by
        gcongr
        exact henergy (query O)
      _ ≤ _ := by
        have hfactor : 0 ≤ (2 : ℝ) ^ (b + 1) * (S.ρ0 / S.ρt) ^ 2 *
            (((cand (query O)).card : ℝ) * mass) := by positivity
        nlinarith

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
