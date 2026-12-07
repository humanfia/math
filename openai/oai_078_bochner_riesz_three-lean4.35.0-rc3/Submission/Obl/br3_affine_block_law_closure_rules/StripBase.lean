import Submission.Obl.br3_affine_block_law_closure_rules.MiddleProj
import Submission.Obl.br3_affine_block_law_closure_rules.MiddleClass

/-!
# Finite projection tests with a fixed point dimension, and sliced pins

Written by session x0840 for o211 (Mathlib and this tree's own code only).

* `FiniteTest ρ η d s e`: one finite configuration for PROJ at precision `ρ`,
  loss `η`, point dimension `d`, slope dimension `s`, and at most
  `ρ^(-(e+η))` covering intervals per slope. External point and slope weights
  are allowed (x0484's `projection_finite_types`).
* `rate_of_finite_tests`: such tests at arbitrarily small precision and loss
  give `projExp d s ≤ e`.
* `exists_sliced_pin`: inside a class of incidences of mass `m`, a pinned
  label `k₀`, a slice value `t` of a label-dependent slice map, and points of
  that slice incident to `k₀` in the class, carrying half the share `m` of the
  slice, each with a class share `m/2`.
-/

namespace Submission.Obl.br3_affine_block_law_closure_rules

open Finset Submission.Lib.BR3RateModel

/-- One finite projection configuration with external weights. -/
def FiniteTest (ρ η d s e : ℝ) : Prop :=
  ∃ (Pt : Type) (Lb : Type) (_ : Fintype Pt) (_ : Fintype Lb)
    (ν x y : Pt → ℝ) (lam a : Lb → ℝ) (G : Pt → Lb → Prop)
    (_ : ∀ P θ, Decidable (G P θ)) (M : ℕ),
    (∀ P, 0 ≤ ν P) ∧ ∑ P, ν P = 1 ∧ (∀ P, |x P| ≤ 1 ∧ |y P| ≤ 1) ∧
    (∀ θ, 0 ≤ lam θ) ∧ ∑ θ, lam θ = 1 ∧ (∀ θ, |a θ| ≤ 1) ∧
    (∀ z₀ z₁ r : ℝ, ρ ≤ r → r ≤ 1 →
      ∑ P ∈ univ.filter (fun P => |x P - z₀| ≤ r ∧ |y P - z₁| ≤ r), ν P ≤
        ρ ^ (-η) * r ^ d) ∧
    (∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
      ∑ θ ∈ univ.filter (fun θ => |a θ - t| ≤ r), lam θ ≤ ρ ^ (-η) * r ^ s) ∧
    ρ ^ η ≤ ∑ P, ∑ θ, (if G P θ then ν P * lam θ else 0) ∧
    (∀ θ, ∃ S : Finset ℝ, S.card ≤ M ∧
      ∀ P, G P θ → ∃ c ∈ S, |y P - a θ * x P - c| ≤ ρ) ∧
    (M : ℝ) ≤ ρ ^ (-(e + η))

/-- Finite tests at arbitrarily small precision and loss bound PROJ's exponent. -/
theorem rate_of_finite_tests (H : ProjectionHypothesis) {d s e : ℝ} (hd : 0 < d)
    (hd2 : d ≤ 2) (hs : 0 < s) (hs1 : s ≤ 1)
    (htests : ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ ρ₁ : ℝ, 0 < ρ₁ →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧ FiniteTest ρ η d s e) :
    projExp d s ≤ e := by
  refine le_of_forall_pos_le_add fun α hα => ?_
  obtain ⟨η₁, ρ₁, hη₁, hρ₁, HP⟩ :=
    projection_finite_types.{0, 0} H hd hd2 hs hs1 (half_pos hα)
  set η := min η₁ 1 with hηdef
  have hη : 0 < η := lt_min hη₁ one_pos
  have hηη₁ : η ≤ η₁ := min_le_left _ _
  obtain ⟨ρ, hρ, hρlt, Pt, Lb, _, _, ν, x, y, lam, a, G, _, M, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11⟩ := htests (min η (α / 2)) (lt_min hη (half_pos hα))
      ((min_le_left _ _).trans (min_le_right _ _)) (min ρ₁ 1)
      (lt_min hρ₁ one_pos)
  have hρρ₁ : ρ < ρ₁ := hρlt.trans_le (min_le_left _ _)
  have hρ1 : ρ < 1 := hρlt.trans_le (min_le_right _ _)
  have hmono : ρ ^ (-min η (α / 2)) ≤ ρ ^ (-η₁) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith [min_le_left η (α / 2)])
  have hlow := HP ρ hρ hρρ₁ Pt Lb ν x y lam a G M h1 h2 h3 h4 h5 h6
    (fun z₀ z₁ r hr hr1 => (h7 z₀ z₁ r hr hr1).trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (hρ.le.trans hr) _)))
    (fun t r hr hr1 => (h8 t r hr hr1).trans
      (mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg (hρ.le.trans hr) _)))
    ((Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
      ((min_le_left η (α / 2)).trans hηη₁)).trans h9) h10
  have hle := hlow.trans h11
  rw [Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1] at hle
  unfold projExp
  have := min_le_right η (α / 2)
  linarith

namespace TiedBlockLaw

variable {x q z s σ ρ κ : ℝ} (D : TiedBlockLaw x q z s σ ρ κ)

/-- A pinned label, a slice, and points of the slice incident to the pin inside a
class of incidences. -/
theorem exists_sliced_pin {β : Type*} [DecidableEq β] (sl : Fin D.M → Fin D.N → β)
    (Ω : Finset (Fin D.N × Fin D.M)) (hΩ : ∀ p ∈ Ω, 0 < D.pm p) {m : ℝ}
    (hm : 0 < m) (hmass : m ≤ ∑ p ∈ Ω, D.pm p) :
    ∃ (k₀ : Fin D.M) (t : β) (pts : Finset (Fin D.N)),
      (∀ a ∈ pts, (a, k₀) ∈ Ω ∧ sl k₀ a = t) ∧
      0 < ∑ a ∈ pts, D.π a k₀ ∧
      m / 2 * ∑ a ∈ univ.filter (fun a => sl k₀ a = t), D.π a k₀ ≤ ∑ a ∈ pts, D.π a k₀ ∧
      (∀ a ∈ pts, m / 2 * ∑ k, D.π a k ≤
        ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k) := by
  classical
  let w : Fin D.N → ℝ := fun a => ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k
  let P : Fin D.N → ℝ := fun a => ∑ k, D.π a k
  have hsumw : ∑ a, w a = ∑ p ∈ Ω, D.pm p := by
    have e : ∑ p ∈ Ω, D.pm p = ∑ p, if p ∈ Ω then D.pm p else 0 := by
      rw [← sum_filter]; congr 1; ext p; simp
    rw [e, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    show ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k = _
    rw [sum_filter]; rfl
  have hsumP : ∑ a, P a = 1 := D.total
  let Pstar := univ.filter (fun a => m / 2 * P a ≤ w a)
  have hPstar : m / 2 ≤ ∑ a ∈ Pstar, w a := by
    have hsplit := sum_filter_add_sum_filter_not univ (fun a => m / 2 * P a ≤ w a) w
    have hlow : ∑ a ∈ univ.filter (fun a => ¬ m / 2 * P a ≤ w a), w a ≤ m / 2 := by
      calc ∑ a ∈ univ.filter (fun a => ¬ m / 2 * P a ≤ w a), w a
          ≤ ∑ a ∈ univ.filter (fun a => ¬ m / 2 * P a ≤ w a), m / 2 * P a :=
            sum_le_sum fun a ha => le_of_lt (not_le.mp (mem_filter.mp ha).2)
        _ ≤ ∑ a, m / 2 * P a :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun a _ _ => mul_nonneg (by linarith) (sum_nonneg fun k _ => D.nonneg a k))
        _ = m / 2 := by rw [← mul_sum, hsumP, mul_one]
    rw [hsumw] at hsplit
    linarith
  -- the cells (label, slice value)
  let L : Fin D.M × β → ℝ := fun c =>
    ∑ a ∈ Pstar.filter (fun a => (a, c.1) ∈ Ω ∧ sl c.1 a = c.2), D.π a c.1
  let W : Fin D.M × β → ℝ := fun c => ∑ a ∈ univ.filter (fun a => sl c.1 a = c.2), D.π a c.1
  let cells : Finset (Fin D.M × β) :=
    (univ : Finset (Fin D.M × Fin D.N)).image (fun p => (p.1, sl p.1 p.2))
  have hL0 : ∀ c, 0 ≤ L c := fun c => sum_nonneg fun a _ => D.nonneg a c.1
  have hsumL : ∑ c ∈ cells, L c = ∑ a ∈ Pstar, w a := by
    have h1 : ∀ k : Fin D.M, ∑ c ∈ cells.filter (fun c => c.1 = k), L c =
        ∑ a ∈ Pstar.filter (fun a => (a, k) ∈ Ω), D.π a k := by
      intro k
      rw [← sum_fiberwise_of_maps_to (s := Pstar.filter (fun a => (a, k) ∈ Ω))
        (t := cells.filter (fun c => c.1 = k)) (g := fun a => (k, sl k a))]
      · refine sum_congr rfl fun c hc => ?_
        obtain ⟨-, hck⟩ := mem_filter.mp hc
        obtain ⟨k', b⟩ := c
        simp only at hck
        subst hck
        show ∑ a ∈ Pstar.filter (fun a => (a, k') ∈ Ω ∧ sl k' a = b), D.π a k' = _
        rw [filter_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext a
        simp only [mem_filter, Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨mem_filter.mpr ⟨h1, h2⟩, h3⟩, h4⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨mem_univ a, (mem_filter.mp h1).2, h2, h3⟩
      · intro a _
        refine mem_filter.mpr ⟨mem_image.mpr ⟨(k, a), mem_univ _, rfl⟩, rfl⟩
    have h2 : ∑ c ∈ cells, L c = ∑ k, ∑ c ∈ cells.filter (fun c => c.1 = k), L c :=
      (sum_fiberwise_of_maps_to (fun c _ => mem_univ c.1) L).symm
    rw [h2]
    simp_rw [h1]
    have e1 : ∀ k, ∑ a ∈ Pstar.filter (fun a => (a, k) ∈ Ω), D.π a k =
        ∑ a, if a ∈ Pstar then (if (a, k) ∈ Ω then D.π a k else 0) else 0 := by
      intro k
      rw [sum_filter, ← sum_filter (fun a => a ∈ Pstar)]
      congr 1; ext a; simp
    have e2 : ∑ a ∈ Pstar, w a = ∑ a, if a ∈ Pstar then w a else 0 := by
      rw [← sum_filter]; congr 1; ext a; simp
    rw [e2]
    simp_rw [e1]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · show ∑ k, (if (a, k) ∈ Ω then D.π a k else 0) =
        ∑ k ∈ univ.filter (fun k => (a, k) ∈ Ω), D.π a k
      rw [sum_filter]
    · simp
  have hsumW : ∑ c ∈ cells, W c = 1 := by
    have h1 : ∀ k : Fin D.M, ∑ c ∈ cells.filter (fun c => c.1 = k), W c = D.ν k := by
      intro k
      rw [D.marginal k]
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := cells.filter (fun c => c.1 = k))
        (g := fun a => (k, sl k a)) (fun a _ => mem_filter.mpr
          ⟨mem_image.mpr ⟨(k, a), mem_univ _, rfl⟩, rfl⟩) (fun a => D.π a k)]
      refine sum_congr rfl fun c hc => ?_
      obtain ⟨-, hck⟩ := mem_filter.mp hc
      obtain ⟨k', b⟩ := c
      simp only at hck
      subst hck
      show ∑ a ∈ univ.filter (fun a => sl k' a = b), D.π a k' = _
      refine sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    rw [← sum_fiberwise_of_maps_to (fun c _ => mem_univ c.1) W]
    simp_rw [h1]
    exact D.label_total
  set S := cells.filter (fun c => 0 < L c) with hS
  have hSsum : ∑ c ∈ S, L c = ∑ c ∈ cells, L c := by
    rw [hS, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.mp h) (hL0 c)).symm
  have hSne : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sum_empty, hsumL] at hSsum
    linarith
  have hle : ∑ c ∈ S, m / 2 * W c ≤ ∑ c ∈ S, L c := by
    calc ∑ c ∈ S, m / 2 * W c ≤ ∑ c ∈ cells, m / 2 * W c :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun c _ _ => mul_nonneg (by linarith) (sum_nonneg fun a _ => D.nonneg a c.1))
      _ = m / 2 := by rw [← mul_sum, hsumW, mul_one]
      _ ≤ ∑ c ∈ S, L c := by rw [hSsum, hsumL]; exact hPstar
  obtain ⟨c, hcS, hc⟩ := exists_le_of_sum_le hSne hle
  refine ⟨c.1, c.2, Pstar.filter (fun a => (a, c.1) ∈ Ω ∧ sl c.1 a = c.2),
    fun a ha => (mem_filter.mp ha).2, (mem_filter.mp hcS).2, hc, fun a ha => ?_⟩
  exact (mem_filter.mp (mem_filter.mp ha).1).2

end TiedBlockLaw

end Submission.Obl.br3_affine_block_law_closure_rules
