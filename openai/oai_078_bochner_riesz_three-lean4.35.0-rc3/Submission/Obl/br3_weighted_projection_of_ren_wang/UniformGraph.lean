import Mathlib
import Submission.Obl.br3_weighted_projection_of_ren_wang.RWApply
import Submission.Obl.br3_weighted_projection_of_ren_wang.Finite

/-!
# The projection bound for a separated uniform graph

`uniform_graph_projection`: from the frozen RW hypothesis, the projection bound for
`ρ`-separated point and slope sets `P`, `C` with normalized counting Frostman bounds
of loss `ρ^(-ε)` and an incidence graph `G` of density at least `ρ^ε`.  Low-degree
points are pruned, every remaining point keeps exactly `m` neighbors, and `rw_apply`
finishes.
-/

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

open scoped BigOperators

/-- Double counting the edges of a finite graph between `P` and `C`. -/
theorem sum_card_neighbors_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (P : Finset X) (C : Finset Y) (G : Finset (X × Y)) :
    ∑ x ∈ P, (C.filter (fun b => (x, b) ∈ G)).card =
      (G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C)).card := by
  have h1 : G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C) = (P ×ˢ C).filter (fun p => p ∈ G) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product]
    tauto
  rw [h1, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.card_filter]

/-- The projection bound for a separated graph of density `ρ^ε` between populations with
normalized counting Frostman bounds. -/
theorem uniform_graph_projection (hRW : RWHyp) : ∀ d s α : ℝ, 0 < d → d ≤ 2 → 0 < s → s ≤ 1 → 0 < α → ∃ ε ρ₀ : ℝ, 0 < ε ∧ 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (C : Finset ℕ) (a : ℕ → ℝ) (G : Finset (EuclideanSpace ℝ (Fin 2) × ℕ)) (M : ℕ), P.Nonempty → C.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ b ∈ C, |a b| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ b ∈ C, ∀ b' ∈ C, b ≠ b' → ρ ≤ |a b - a b'|) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ d * P.card) → (∀ t r : ℝ, ρ ≤ r → r ≤ 1 → ((C.filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤ ρ ^ (-ε) * r ^ s * C.card) → ρ ^ ε * (P.card : ℝ) * C.card ≤ ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C)).card : ℝ) → (∀ b ∈ C, ∃ S : Finset ℝ, S.card ≤ M ∧ ∀ x ∈ P, (x, b) ∈ G → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) → ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ) := by
  intro d s α hd hd2 hs hs1 hα
  obtain ⟨κ, hκ, hfin⟩ := rw_apply hRW d s α hd hd2 hs hs1 hα
  obtain ⟨ρ₂, hρ₂, happ⟩ := hfin 2 two_pos
  refine ⟨κ / 2, min ρ₂ 1, by positivity, by positivity, ?_⟩
  intro ρ hρ hρ₀ P C a G M hPne hCne hPbd hab hPsep hCsep hPfr hCfr hdens hS
  have hρ1 : ρ ≤ 1 := (hρ₀.trans_le (min_le_right _ _)).le
  have hρ₂' : ρ < ρ₂ := hρ₀.trans_le (min_le_left _ _)
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ρ ^ (κ / 2) := ⟨_, rfl⟩
  have hq : 0 < q := hqdef ▸ Real.rpow_pos_of_pos hρ _
  -- `ρ^(-κ/2) * q = 1` and `ρ^(-κ/2) * ρ^(-κ/2) = ρ^(-κ)`
  have hinv : ρ ^ (-(κ / 2)) * q = 1 := by
    rw [hqdef, ← Real.rpow_add hρ]; simp
  have hsq : ρ ^ (-(κ / 2)) * ρ ^ (-(κ / 2)) = ρ ^ (-κ) := by
    rw [← Real.rpow_add hρ]; ring_nf
  have hneg : 0 < ρ ^ (-(κ / 2)) := Real.rpow_pos_of_pos hρ _
  have hE : q * (P.card : ℝ) * C.card ≤
      ∑ x ∈ P, ((C.filter (fun b => (x, b) ∈ G)).card : ℝ) := by
    have h := sum_card_neighbors_eq P C G
    have h' : (∑ x ∈ P, ((C.filter (fun b => (x, b) ∈ G)).card : ℝ)) =
        ((G.filter (fun p => p.1 ∈ P ∧ p.2 ∈ C)).card : ℝ) := by
      exact_mod_cast h
    rw [h', hqdef]
    exact hdens
  obtain ⟨P', m, F, hP'P, hP'ne, hP'card, hmC, hF⟩ :=
    prune_to_common_degree P C (fun x b => (x, b) ∈ G) hq hPne hCne hE
  have hCpos : (0 : ℝ) < C.card := Nat.cast_pos.mpr hCne.card_pos
  have hm : 0 < m := by
    have : (0 : ℝ) < m := (by positivity : (0 : ℝ) < q / 2 * C.card).trans_le hmC
    exact_mod_cast this
  -- `#P ≤ 2 ρ^(-κ/2) #P'` and `#C ≤ 2 ρ^(-κ/2) m`
  have hPP' : (P.card : ℝ) ≤ 2 * ρ ^ (-(κ / 2)) * P'.card := by
    have h := mul_le_mul_of_nonneg_left hP'card (by positivity : (0 : ℝ) ≤ 2 * ρ ^ (-(κ / 2)))
    have e : 2 * ρ ^ (-(κ / 2)) * (q / 2 * P.card) = (ρ ^ (-(κ / 2)) * q) * P.card := by ring
    rw [e, hinv, one_mul] at h
    exact h
  have hCm : (C.card : ℝ) ≤ 2 * ρ ^ (-(κ / 2)) * m := by
    have h := mul_le_mul_of_nonneg_left hmC (by positivity : (0 : ℝ) ≤ 2 * ρ ^ (-(κ / 2)))
    have e : 2 * ρ ^ (-(κ / 2)) * (q / 2 * C.card) = (ρ ^ (-(κ / 2)) * q) * C.card := by ring
    rw [e, hinv, one_mul] at h
    exact h
  refine happ ρ hρ hρ₂' P' C a F m M hP'ne (fun x hx => hPbd x (hP'P hx))
    (fun x hx y hy hxy => hPsep x (hP'P hx) y (hP'P hy) hxy) hab hCsep ?_ ?_ ?_ hm ?_ ?_
  · -- point Frostman for `P'`
    intro z r hr hr1
    have hr0 : 0 < r := hρ.trans_le hr
    have h1 : ((P'.filter (fun x => dist x z ≤ r)).card : ℝ) ≤
        (P.filter (fun x => dist x z ≤ r)).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hP'P)
    have h2 := hPfr z r hr hr1
    have hrd : 0 ≤ ρ ^ (-(κ / 2)) * r ^ d := by positivity
    have h3 : ρ ^ (-(κ / 2)) * r ^ d * P.card ≤
        ρ ^ (-(κ / 2)) * r ^ d * (2 * ρ ^ (-(κ / 2)) * P'.card) :=
      mul_le_mul_of_nonneg_left hPP' hrd
    have e : ρ ^ (-(κ / 2)) * r ^ d * (2 * ρ ^ (-(κ / 2)) * P'.card) =
        2 * (ρ ^ (-(κ / 2)) * ρ ^ (-(κ / 2))) * r ^ d * P'.card := by ring
    rw [e, hsq] at h3
    linarith
  · intro x hx
    obtain ⟨hFsub, hFcard⟩ := hF x hx
    exact ⟨hFsub.trans (Finset.filter_subset _ _), hFcard⟩
  · -- slope Frostman for each `F x`
    intro x hx t r hr hr1
    obtain ⟨hFsub, -⟩ := hF x hx
    have hr0 : 0 < r := hρ.trans_le hr
    have h1 : (((F x).filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤
        (C.filter (fun b => |a b - t| ≤ r)).card := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter _ (hFsub.trans (Finset.filter_subset _ _)))
    have h2 := hCfr t r hr hr1
    have hrs : 0 ≤ ρ ^ (-(κ / 2)) * r ^ s := by positivity
    have h3 : ρ ^ (-(κ / 2)) * r ^ s * C.card ≤
        ρ ^ (-(κ / 2)) * r ^ s * (2 * ρ ^ (-(κ / 2)) * m) :=
      mul_le_mul_of_nonneg_left hCm hrs
    have e : ρ ^ (-(κ / 2)) * r ^ s * (2 * ρ ^ (-(κ / 2)) * m) =
        2 * (ρ ^ (-(κ / 2)) * ρ ^ (-(κ / 2))) * r ^ s * m := by ring
    rw [e, hsq] at h3
    linarith
  · -- `ρ^κ #C ≤ 2 m`
    have h1 : ρ ^ κ ≤ q := by
      rw [hqdef]; exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    have h2 : ρ ^ κ * C.card ≤ q * C.card :=
      mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
    linarith
  · intro b hb
    obtain ⟨S, hScard, hSw⟩ := hS b hb
    refine ⟨S, hScard, fun x hx hbx => hSw x (hP'P hx) ?_⟩
    have := (hF x hx).1 hbx
    exact (Finset.mem_filter.mp this).2

end Submission.Obl.br3_weighted_projection_of_ren_wang
