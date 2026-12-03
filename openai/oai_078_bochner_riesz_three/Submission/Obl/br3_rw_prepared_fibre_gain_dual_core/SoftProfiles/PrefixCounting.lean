/-
Adapted from this LOT tree, o005, session x0114, commit 00d0a13c298df97ae07d05c68ae0ed41bcc29f15.
Source: Submission/Obl/br3_ren_wang/SoftProfiles/PrefixCounting.lean.
Only the owned module and namespace prefix changes. Existing provenance is retained below.
-/
import Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles.CardFreePruning

namespace Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles

open Finset
open scoped BigOperators

/-- Summing actual retained cell masses controls the ORIGINAL prefix
count appearing in their weights. The covering labels need not coincide
with any single row's occupied cells. -/
theorem prefix_count_le_of_retained_mass {X Y B : Type*}
    [DecidableEq X] [DecidableEq Y] [DecidableEq B]
    (P : Finset X) (G : X → Finset Y) (q : Y → B) (S : Finset B)
    {E a F C : ℝ} (hE : 0 < E) (hF : 0 ≤ F)
    (hcover : ∀ x ∈ P, ∀ l ∈ G x, q l ∈ S)
    (hmass : a * E ≤ ∑ x ∈ P, ((G x).card : ℝ))
    (hcell : ∀ b ∈ S,
      F * (∑ x ∈ P, (((G x).filter (fun l => q l = b)).card : ℝ)) ≤ C * E) :
    a * F ≤ C * S.card := by
  have hsum : (∑ b ∈ S, ∑ x ∈ P,
      (((G x).filter (fun l => q l = b)).card : ℝ)) = ∑ x ∈ P, ((G x).card : ℝ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    exact_mod_cast (card_eq_sum_card_fiberwise (s := G x) (f := q) (t := S)
      (hcover x hx)).symm
  have htotal := sum_le_sum hcell
  rw [← mul_sum, hsum] at htotal
  have hscaled := mul_le_mul_of_nonneg_left hmass hF
  apply (mul_le_mul_iff_of_pos_right hE).mp
  calc
    (a * F) * E = F * (a * E) := by ring
    _ ≤ F * (∑ x ∈ P, ((G x).card : ℝ)) := hscaled
    _ ≤ ∑ _b ∈ S, C * E := htotal
    _ = (C * S.card) * E := by simp only [sum_const, nsmul_eq_mul]; ring

namespace CardFree

open Submission.Obl.br3_rw_sharp_joint_reverse_pruning
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh)

/-- Every original pencil prefix satisfies the summed incidence bound.
There is no sparse degree cap and no point-prefix hypothesis. In a dual
configuration its ambient union is the original point set, which gives
the reverse-fibre bound at the ORIGINAL occupied prefix population. -/
theorem original_prefix_bound {s d t ε : ℝ}
    (hs : 0 ≤ s) (hs2 : s ≤ 2) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (ht : 0 ≤ t) (hε : 0 < ε) (hR : RWBound s d t) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ N : ℕ, 0 < N →
      ∃ D : ℝ, 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D → ρ < 1 →
      ∀ n : ℕ, 1 / (2 : ℝ) ^ (N * n) ≤ ρ / 4 →
        ρ / 4 < 1 / (2 : ℝ) ^ (N * (n - 1)) →
      ∀ q : ℕ → Plane → Fin 2 → ℤ,
        (∀ k x i, q k x i = ⌊(2 : ℝ) ^ (N * k) * x i⌋) →
      ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
        Cfg ρ η s d P m T →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P,
          (P.filter (fun z => q k z = q k x)).card =
            (P.filter (fun z => q k z = q k y)).card) →
        (∀ k : ℕ, k ≤ n → ∀ x ∈ P, ∀ y ∈ P, ∀ l ∈ T x, ∀ l' ∈ T y,
          ((T x).filter (fun z => q k z = q k l)).card =
            ((T y).filter (fun z => q k z = q k l')).card) →
      ∀ k : ℕ, k ≤ n → ∀ x₀ ∈ P,
        (3 / 4 : ℝ) * (((T x₀).image (q k)).card : ℝ) ≤
          ρ ^ (-ε) * ((2 : ℝ) ^ (N * k)) ^ (-t) * ((P.biUnion T).image (q k)).card := by
  classical
  obtain ⟨η, hη, hη1, hprune⟩ := forward_pruning_q hs hs2 hd hd2 ht hε hR
  refine ⟨η, hη, hη1, ?_⟩
  intro N hN
  obtain ⟨D, hD, h⟩ := hprune N hN
  refine ⟨D, hD, ?_⟩
  intro ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hregP hregT
  obtain ⟨G, hGT, hmass, _, hcell, _⟩ :=
    h ρ hρ hρD hρ1 n hscale hprev q hq P m T hcfg hregP hregT
  intro k hkn x₀ hx₀
  apply prefix_count_le_of_retained_mass P G (q k) ((P.biUnion T).image (q k))
    (E := (P.card : ℝ) * m) (a := 3 / 4)
    (by exact mul_pos (Nat.cast_pos.mpr hcfg.1.card_pos) (Nat.cast_pos.mpr hcfg.2.2.2.2.1))
    (Nat.cast_nonneg _)
  · intro x hx l hl
    exact mem_image_of_mem _ (mem_biUnion.mpr ⟨x, hx, hGT x hx hl⟩)
  · convert hmass using 1 <;> ring
  · intro b _
    convert hcell k hkn x₀ hx₀ b using 1 <;> ring

/-- An ambient prefix cap converts the summed bound into the sharp
reverse exponent. All quantities are the actual original populations. -/
theorem prefix_bound_of_ambient {Y B : Type*} [DecidableEq Y] [DecidableEq B]
    {ρ h ε ψ t b F : ℝ} {U Q : Finset Y} (q : Y → B)
    (hρ : 0 < ρ) (hh : 0 < h) (hUQ : U ⊆ Q)
    (hprefix : (3 / 4 : ℝ) * F ≤ ρ ^ (-ε) * h ^ t * (U.image q).card)
    (hambient : ((Q.image q).card : ℝ) ≤ ρ ^ (-ψ) * h ^ (-b)) :
    F ≤ (4 / 3 : ℝ) * ρ ^ (-(ε + ψ)) * h ^ (t - b) := by
  have hcard : ((U.image q).card : ℝ) ≤ ρ ^ (-ψ) * h ^ (-b) :=
    (Nat.cast_le.mpr (card_le_card (image_subset_image hUQ))).trans hambient
  have hscaled := hprefix.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  have heq : ρ ^ (-ε) * h ^ t * (ρ ^ (-ψ) * h ^ (-b)) =
      ρ ^ (-(ε + ψ)) * h ^ (t - b) := by
    rw [show -(ε + ψ) = -ε + -ψ by ring, Real.rpow_add hρ,
      show t - b = t + -b by ring, Real.rpow_add hh]
    ring
  rw [heq] at hscaled
  linarith

end CardFree

end Submission.Obl.br3_rw_prepared_fibre_gain_dual_core.SoftProfiles
