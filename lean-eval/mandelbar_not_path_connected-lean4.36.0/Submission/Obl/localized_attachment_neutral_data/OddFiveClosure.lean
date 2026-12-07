import Submission.Port.RealIrreducible
import Submission.Obl.relative_characteristic_wake.AttractingOpen
import Submission.Obl.relative_characteristic_wake.GreenRayContinuity
import Submission.Obl.simple_parabolic_five_component_gate.Dynamics

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Exact odd-five cycles cannot collapse to fixed points

The divided difference of the second iterate yields a continuous quotient
of `f^10(z)-z` by `f^2(z)-z`. At an `f`-fixed point it is a geometric sum
with nonnegative real ratio, and therefore cannot vanish. This makes the
locus of nonrepelling exact-five cycles closed.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake

noncomputable def secondDividedDifference (c x y : ℂ) : ℂ :=
  (x + y) * (x ^ 2 + y ^ 2 + 2 * conj c)

lemma secondDividedDifference_spec (c x y : ℂ) :
    (Tantibar c)^[2] x - (Tantibar c)^[2] y =
      (x - y) * secondDividedDifference c x y := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq,
    tantibar_two, secondDividedDifference]
  ring

noncomputable def evenOrbitQuotient (c : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 0
  | n + 1, z => 1 + secondDividedDifference c ((Tantibar c)^[2 * n] z) z *
      evenOrbitQuotient c n z

lemma evenOrbitQuotient_spec (c z : ℂ) (n : ℕ) :
    (Tantibar c)^[2 * n] z - z =
      ((Tantibar c)^[2] z - z) * evenOrbitQuotient c n z := by
  induction n with
  | zero => simp [evenOrbitQuotient]
  | succ n ih =>
    have hs : 2 * (n + 1) = 2 + 2 * n := by omega
    rw [hs, Function.iterate_add_apply]
    calc
      (Tantibar c)^[2] ((Tantibar c)^[2 * n] z) - z =
          ((Tantibar c)^[2] ((Tantibar c)^[2 * n] z) - (Tantibar c)^[2] z) +
            ((Tantibar c)^[2] z - z) := by ring
      _ = ((Tantibar c)^[2 * n] z - z) *
          secondDividedDifference c ((Tantibar c)^[2 * n] z) z +
            ((Tantibar c)^[2] z - z) := by rw [secondDividedDifference_spec]
      _ = ((Tantibar c)^[2] z - z) * evenOrbitQuotient c (n + 1) z := by
        rw [ih, evenOrbitQuotient]
        ring

lemma continuous_evenOrbitQuotient (n : ℕ) :
    Continuous (fun x : ℂ × ℂ => evenOrbitQuotient x.1 n x.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [evenOrbitQuotient, secondDividedDifference]
    exact continuous_const.add
      ((((continuous_iterate_tantibar _).add continuous_snd).mul
        (((continuous_iterate_tantibar _).pow 2).add (continuous_snd.pow 2) |>.add
          (continuous_const.mul (Complex.continuous_conj.comp continuous_fst)))).mul ih)

lemma secondDividedDifference_fixed {c p : ℂ} (hp : Tantibar c p = p) :
    secondDividedDifference c p p = ((4 * ‖p‖ ^ 2 : ℝ) : ℂ) := by
  have hbar : p ^ 2 + conj c = conj p := by
    have h := congrArg conj hp
    simpa only [Tantibar, map_add, map_pow, conj_conj] using h
  calc
    secondDividedDifference c p p = 4 * (p * (p ^ 2 + conj c)) := by
      unfold secondDividedDifference
      ring
    _ = 4 * (p * conj p) := by rw [hbar]
    _ = ((4 * ‖p‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl

lemma evenOrbitQuotient_five_ne_zero_at_fixed {c p : ℂ} (hp : Tantibar c p = p) :
    evenOrbitQuotient c 5 p ≠ 0 := by
  have hi (n : ℕ) : (Tantibar c)^[n] p = p := (show IsFixedPt (Tantibar c) p from hp).iterate n
  have hq : evenOrbitQuotient c 5 p =
      (((1 + (4 * ‖p‖ ^ 2) + (4 * ‖p‖ ^ 2) ^ 2 +
        (4 * ‖p‖ ^ 2) ^ 3 + (4 * ‖p‖ ^ 2) ^ 4 : ℝ)) : ℂ) := by
    simp only [evenOrbitQuotient, hi, secondDividedDifference_fixed hp]
    push_cast
    ring
  rw [hq]
  exact_mod_cast (ne_of_gt (show (0 : ℝ) < 1 + (4 * ‖p‖ ^ 2) + (4 * ‖p‖ ^ 2) ^ 2 +
    (4 * ‖p‖ ^ 2) ^ 3 + (4 * ‖p‖ ^ 2) ^ 4 by positivity))

lemma evenOrbitQuotient_five_zero {c p : ℂ} (hp : (Tantibar c)^[5] p = p)
    (hper : ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p) :
    evenOrbitQuotient c 5 p = 0 := by
  have h10 : (Tantibar c)^[2 * 5] p = p := by
    rw [show 2 * 5 = 5 + 5 by rfl, Function.iterate_add_apply, hp, hp]
  have he := evenOrbitQuotient_spec c p 5
  rw [h10, sub_self] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (sub_ne_zero.mpr (hper 2 (by norm_num) (by norm_num)))

lemma exact_five_of_quotient_zero {c p : ℂ} (hp : (Tantibar c)^[5] p = p)
    (hq : evenOrbitQuotient c 5 p = 0) :
    ∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p := by
  have hn : Tantibar c p ≠ p := fun h => evenOrbitQuotient_five_ne_zero_at_fixed h hq
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmin : minimalPeriod (Tantibar c) p = 5 := minimalPeriod_eq_prime hp hn
  intro n hn hn5 hper
  have hh := (show IsPeriodicPt (Tantibar c) n p from hper).minimalPeriod_le hn
  omega

def NonrepellingFive : Set ℂ := {c | ∃ p : ℂ, (Tantibar c)^[5] p = p ∧
  (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] p ≠ p) ∧
  ‖deriv ((Tantibar c)^[10]) p‖ ≤ 1}

lemma nonrepellingFive_subset_mandelbar : NonrepellingFive ⊆ Mandelbar := by
  rintro c ⟨p, hp, _, hmul⟩
  by_contra hc
  have hh := periodic_repelling_of_not_mem hc (by norm_num : 0 < 5) hp
  exact (not_lt_of_ge hmul) hh

lemma periodic_five_norm_bound {c p : ℂ} (hc : c ∈ Mandelbar)
    (hp : (Tantibar c)^[5] p = p) : ‖p‖ ≤ max 6 (Real.exp 1) := by
  have hg : green c p = 0 := by
    have hh := green_iterate c p 5
    rw [hp] at hh
    norm_num at hh
    linarith
  have hcn : ‖c‖ ≤ 2 := by simpa only [mem_closedBall, dist_zero_right] using
    mandelbar_subset_closedBall hc
  have h := green_sublevel_norm_bound hcn (le_of_eq hg)
  norm_num at h ⊢
  exact h

theorem isClosed_nonrepellingFive : IsClosed NonrepellingFive := by
  let K : Set (ℂ × ℂ) := {x | x.1 ∈ Mandelbar ∧ ‖x.2‖ ≤ max 6 (Real.exp 1) ∧
    (Tantibar x.1)^[5] x.2 = x.2 ∧ evenOrbitQuotient x.1 5 x.2 = 0 ∧
      ‖deriv ((Tantibar x.1)^[10]) x.2‖ ≤ 1}
  have hKclosed : IsClosed K := by
    apply (isClosed_mandelbar.preimage continuous_fst).and
    apply (isClosed_le continuous_snd.norm continuous_const).and
    apply (isClosed_eq (continuous_iterate_tantibar 5) continuous_snd).and
    exact (isClosed_eq (continuous_evenOrbitQuotient 5) continuous_const).and
      (isClosed_le (Submission.Obl.simple_parabolic_five_component_gate.continuous_deriv_even 5).norm
        continuous_const)
  have hK : IsCompact K :=
    (isCompact_mandelbar.prod (isCompact_closedBall (0 : ℂ) (max 6 (Real.exp 1)))).of_isClosed_subset
      hKclosed (fun x hx => ⟨hx.1, by simpa only [mem_closedBall, dist_zero_right] using hx.2.1⟩)
  have heq : Prod.fst '' K = NonrepellingFive := by
    ext c
    constructor
    · rintro ⟨⟨a, p⟩, ha, rfl⟩
      exact ⟨p, ha.2.2.1, exact_five_of_quotient_zero ha.2.2.1 ha.2.2.2.1, ha.2.2.2.2⟩
    · intro hc
      have hcM := nonrepellingFive_subset_mandelbar hc
      obtain ⟨p, hp, hper, hmul⟩ := hc
      exact ⟨(c, p), ⟨hcM, periodic_five_norm_bound hcM hp, hp,
        evenOrbitQuotient_five_zero hp hper, hmul⟩, rfl⟩
  rw [← heq]
  exact (hK.image continuous_fst).isClosed

theorem closure_attractingFive_subset_nonrepellingFive : closure AttractingFive ⊆ NonrepellingFive :=
  closure_minimal (fun _ ⟨p, hp, hper, hmul⟩ => ⟨p, hp, hper, hmul.le⟩)
    isClosed_nonrepellingFive

end Submission.Obl.localized_attachment_neutral_data
