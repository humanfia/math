import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.imo23p3_arith_of_eventually_constant`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.imo23p3_arith_of_eventually_constant`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/imo23p3_arith_of_eventually_constant/`
belong to this obligation.
-/

namespace Submission.Obl.imo23p3_arith_of_eventually_constant

open Polynomial

/-- The polynomial `∏_{i<k} (X + (i+1)d)`. -/
noncomputable def P0 (k d : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C (((i : ℤ) + 1) * (d : ℤ)))

lemma P0_eval (k d : ℕ) (z : ℤ) :
    (P0 k d).eval z = ∏ i ∈ Finset.range k, (z + ((i : ℤ) + 1) * (d : ℤ)) := by
  rw [P0, Polynomial.eval_prod]
  simp

/-- On `{x | 0 < x + d}` the product `∏_{i<n} (x + (i+1)d)` is strictly increasing. -/
lemma prod_range_add_lt (k : ℕ) {d : ℤ} (hd : 0 < d) {x y : ℤ}
    (hxy : x < y) (hx : 0 < x + d) :
    ∏ i ∈ Finset.range (k + 1), (x + ((i : ℤ) + 1) * d) <
      ∏ i ∈ Finset.range (k + 1), (y + ((i : ℤ) + 1) * d) := by
  apply Finset.prod_lt_prod_of_nonempty₀
  · intro i _
    have hi : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    nlinarith [hd, hx]
  · intro i _
    linarith
  · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

/-- From constant gaps onwards, an arithmetic progression. -/
lemma ap_of_gaps (b : ℕ → ℕ) (d m : ℕ) (h : ∀ j, m ≤ j → b (j + 1) = b j + d) :
    ∀ i : ℕ, b (m + i) = b m + i * d := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    have hstep := h (m + i) (Nat.le_add_right m i)
    rw [show m + (i + 1) = (m + i) + 1 from rfl, hstep, ih]
    ring

end Submission.Obl.imo23p3_arith_of_eventually_constant

open Submission.Obl.imo23p3_arith_of_eventually_constant

theorem Submission.imo23p3_arith_of_eventually_constant : ∀ (k : ℕ) (hk : 2 ≤ k) (a : ℕ+ → ℕ+) (P : Polynomial ℤ) (d : ℕ), 1 ≤ d → (∀ n : ℕ+, P.eval ((a n) : ℤ) = ∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩) → (∀ m : ℕ, a ⟨m + 1, Nat.succ_pos m⟩ < a ⟨m + 2, Nat.succ_pos (m + 1)⟩) → (∃ N : ℕ, ∀ m : ℕ, N ≤ m → (a ⟨m + 2, Nat.succ_pos (m + 1)⟩).val = (a ⟨m + 1, Nat.succ_pos m⟩).val + d) → a ∈ Imo2023P3.SolutionSet hk := by
  intro k hk a P d hd hR hmono hgaps
  -- Write `b m` for the value of the `(m+1)`-st term of `a`.
  let b : ℕ → ℕ := fun m => (a ⟨m + 1, Nat.succ_pos m⟩).val
  have hbmono : ∀ m, b m < b (m + 1) := by
    intro m
    exact hmono m
  have hbstrict : StrictMono b := strictMono_nat_of_lt_succ hbmono
  obtain ⟨N, hN⟩ := hgaps
  have hNb : ∀ m : ℕ, N ≤ m → b (m + 1) = b m + d := by
    intro m hm
    exact hN m hm
  -- 1. Pointwise identification: `P` and `P0` agree at all `b m`, `m ≥ N`.
  have hPSeval : ∀ m : ℕ, N ≤ m → P.eval ((b m : ℕ) : ℤ) = (P0 k d).eval ((b m : ℕ) : ℤ) := by
    intro m hm
    have hgapm : b (m + 1) = b m + d := hNb m hm
    have hAP : ∀ i : ℕ, b ((m + 1) + i) = b (m + 1) + i * d :=
      ap_of_gaps b d (m + 1) (fun j hj => hNb j (le_trans hm (le_trans (Nat.le_succ m) hj)))
    have h1 := hR ⟨m + 1, Nat.succ_pos m⟩
    have h2 : ((∏ i ∈ Finset.range k,
          a ⟨(m + 1) + i + 1, Nat.succ_pos ((m + 1) + i)⟩ : ℕ+) : ℤ)
        = ∏ i ∈ Finset.range k, ((b ((m + 1) + i) : ℕ) : ℤ) := by
      push_cast
      rfl
    have h3 : ∀ i : ℕ, ((b ((m + 1) + i) : ℕ) : ℤ) =
        (((b m : ℕ) : ℤ) + ((i : ℤ) + 1) * (d : ℤ)) := by
      intro i
      rw [hAP i, hgapm]
      push_cast
      ring
    calc P.eval ((b m : ℕ) : ℤ)
        = ((∏ i ∈ Finset.range k,
            a ⟨(m + 1) + i + 1, Nat.succ_pos ((m + 1) + i)⟩ : ℕ+) : ℤ) := h1
      _ = ∏ i ∈ Finset.range k, ((b ((m + 1) + i) : ℕ) : ℤ) := h2
      _ = ∏ i ∈ Finset.range k, (((b m : ℕ) : ℤ) + ((i : ℤ) + 1) * (d : ℤ)) := by
            apply Finset.prod_congr rfl
            intro i hi
            exact h3 i
      _ = (P0 k d).eval ((b m : ℕ) : ℤ) := (P0_eval k d _).symm
  -- 2. Hence `P = P0`.
  have hPP0 : P = P0 k d := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun t : ℕ => ((b (N + t) : ℕ) : ℤ)) := by
      intro x y hxy
      have h2 : ((b (N + x) : ℕ) : ℤ) = ((b (N + y) : ℕ) : ℤ) := hxy
      have h3 : b (N + x) = b (N + y) := Nat.cast_injective h2
      have h4 : N + x = N + y := hbstrict.injective h3
      omega
    have hrange : (Set.range (fun t : ℕ => ((b (N + t) : ℕ) : ℤ))).Infinite :=
      (Set.infinite_range_iff hinj).mpr inferInstance
    refine hrange.mono ?_
    intro z hz
    obtain ⟨t, rfl⟩ := hz
    exact hPSeval (N + t) (Nat.le_add_right N t)
  -- 3. `P0` is strictly increasing on the region where all its factors are positive.
  have hstepP0 : ∀ x y : ℤ, x < y → 0 < x + (d : ℤ) → (P0 k d).eval x < (P0 k d).eval y := by
    intro x y hxy hx
    have hk1 : 1 ≤ k := by omega
    have hkeq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    rw [P0_eval, P0_eval, ← hkeq]
    exact prod_range_add_lt (k - 1) (by exact_mod_cast hd) hxy hx
  -- 4. Downward induction: all gaps are `d`.
  have hfinal : ∀ m : ℕ, b (m + 1) = b m + d := by
    have key : ∀ t : ℕ, ∀ m : ℕ, N - m ≤ t → b (m + 1) = b m + d := by
      intro t
      induction t with
      | zero =>
        intro m hm
        exact hNb m (by omega)
      | succ t ih =>
        intro m hm
        by_cases hNm : N ≤ m
        · exact hNb m hNm
        · have hgaps' : ∀ j, m < j → b (j + 1) = b j + d := by
            intro j hj
            exact ih j (by omega)
          have hAP : ∀ i : ℕ, b ((m + 1) + i) = b (m + 1) + i * d :=
            ap_of_gaps b d (m + 1) (fun j hj => hgaps' j (by omega))
          have h1 := hR ⟨m + 1, Nat.succ_pos m⟩
          have h2 : ((∏ i ∈ Finset.range k,
              a ⟨(m + 1) + i + 1, Nat.succ_pos ((m + 1) + i)⟩ : ℕ+) : ℤ)
              = ∏ i ∈ Finset.range k, ((b ((m + 1) + i) : ℕ) : ℤ) := by
            push_cast
            rfl
          have h3 : ∀ i : ℕ, ((b ((m + 1) + i) : ℕ) : ℤ) =
              (((b (m + 1) : ℕ) : ℤ) + (i : ℤ) * (d : ℤ)) := by
            intro i
            rw [hAP i]
            push_cast
            ring
          have hgoal : (P0 k d).eval ((b m : ℕ) : ℤ) =
              (P0 k d).eval (((b (m + 1) : ℕ) : ℤ) - (d : ℤ)) := by
            calc (P0 k d).eval ((b m : ℕ) : ℤ)
                = P.eval ((b m : ℕ) : ℤ) := by rw [hPP0]
              _ = ((∏ i ∈ Finset.range k,
                  a ⟨(m + 1) + i + 1, Nat.succ_pos ((m + 1) + i)⟩ : ℕ+) : ℤ) := h1
              _ = ∏ i ∈ Finset.range k, ((b ((m + 1) + i) : ℕ) : ℤ) := h2
              _ = ∏ i ∈ Finset.range k, (((b (m + 1) : ℕ) : ℤ) + (i : ℤ) * (d : ℤ)) := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    exact h3 i
              _ = ∏ i ∈ Finset.range k,
                    ((((b (m + 1) : ℕ) : ℤ) - (d : ℤ)) + ((i : ℤ) + 1) * (d : ℤ)) := by
                    apply Finset.prod_congr rfl
                    intro i hi
                    ring
              _ = (P0 k d).eval (((b (m + 1) : ℕ) : ℤ) - (d : ℤ)) :=
                    (P0_eval k d _).symm
          rcases lt_trichotomy ((b m : ℕ) : ℤ) (((b (m + 1) : ℕ) : ℤ) - (d : ℤ)) with hlt | heq | hgt
          · have hx : 0 < ((b m : ℕ) : ℤ) + (d : ℤ) := by
              have hpos : (0 : ℕ) < b m := (a ⟨m + 1, Nat.succ_pos m⟩).2
              have hpos' : (0 : ℤ) < ((b m : ℕ) : ℤ) := by exact_mod_cast hpos
              linarith
            have hcontra := hstepP0 _ _ hlt hx
            rw [hgoal] at hcontra
            exact absurd hcontra (lt_irrefl _)
          · omega
          · have hx : 0 < (((b (m + 1) : ℕ) : ℤ) - (d : ℤ)) + (d : ℤ) := by
              have hpos : (0 : ℕ) < b (m + 1) := (a ⟨(m + 1) + 1, Nat.succ_pos (m + 1)⟩).2
              have hpos' : (0 : ℤ) < ((b (m + 1) : ℕ) : ℤ) := by exact_mod_cast hpos
              linarith
            have hcontra := hstepP0 _ _ hgt hx
            rw [hgoal] at hcontra
            exact absurd hcontra (lt_irrefl _)
    intro m
    exact key (N - m) m le_rfl
  -- 5. Conclude: `a` is the arithmetic progression `b 0, b 0 + d, b 0 + 2d, ...`.
  have hbm : ∀ m : ℕ, b m = b 0 + d * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hfinal m, ih]
      ring
  refine ⟨b 0, d, ?_⟩
  intro m
  exact hbm m
