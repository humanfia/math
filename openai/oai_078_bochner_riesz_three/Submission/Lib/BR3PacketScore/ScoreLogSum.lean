/-
Adapted from: here:o044

Finite packet-score calculus of Sections 9-10, developed by x0159 on o044 branch x0159.
-/

import Mathlib
import Submission.Lib.BR3Packet.LogSum

/-!
# Coarsening packet scores by log-sum (Section 9, (packet-coarsen-mass))

For a finite law `p` on indices `i ∈ s` with positive masses `m` on its support,
and a coarsening map `κ`, aggregating the masses over each fiber of `κ` can
only increase `𝔼 log m - 𝔼 log p`:

  `∑ p (log m - log p) ≤ ∑ p (log m_κ - log p_κ)`,

where `m_κ`, `p_κ` are the fiber sums.  Applied once to the observation law and
once to the joint law with the aperture label (whose fibers are the pairs
`(Z, D)`), this is the coarsening inequality

  `H(O) + ½ H(O|D) + (3/2) 𝔼 log m_O ≤ H(Z) + ½ H(Z|D) + (3/2) 𝔼 log m_Z`

of the proof of Proposition 9.6, used again in Lemma 10.3 and Section 11.
All entropies here are in natural units; dividing by `log (1/ε)` is left to the
caller.
-/

namespace Submission.Lib.BR3PacketScore

open Finset

variable {I K : Type*} [DecidableEq K]

/-- Sum of `f` over the fiber `κ = k` inside `s`. -/
noncomputable def fiberSum (s : Finset I) (κ : I → K) (f : I → ℝ) (k : K) : ℝ :=
  ∑ j ∈ s.filter (fun j => κ j = k), f j

theorem fiberSum_nonneg {s : Finset I} {κ : I → K} {f : I → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (k : K) : 0 ≤ fiberSum s κ f k :=
  Finset.sum_nonneg fun i hi => hf i (Finset.mem_filter.mp hi).1

theorem le_fiberSum {s : Finset I} {κ : I → K} {f : I → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) {i : I} (hi : i ∈ s) : f i ≤ fiberSum s κ f (κ i) :=
  Finset.single_le_sum (f := f) (fun j hj => hf j (Finset.mem_filter.mp hj).1)
    (Finset.mem_filter.mpr ⟨hi, rfl⟩)

/-- Summing over `s` is summing the fiber sums over the image of `κ`. -/
theorem sum_eq_sum_fiberSum (s : Finset I) (κ : I → K) (f : I → ℝ) :
    ∑ i ∈ s, f i = ∑ k ∈ s.image κ, fiberSum s κ f k := by
  unfold fiberSum
  exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem κ hi) f).symm

/-- A function constant on fibers can be summed fiberwise. -/
theorem sum_mul_fiber_eq (s : Finset I) (κ : I → K) (f : I → ℝ) (g : K → ℝ) :
    ∑ i ∈ s, f i * g (κ i) = ∑ k ∈ s.image κ, fiberSum s κ f k * g k := by
  rw [sum_eq_sum_fiberSum s κ (fun i => f i * g (κ i))]
  apply Finset.sum_congr rfl
  intro k _
  unfold fiberSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [(Finset.mem_filter.mp hi).2]

/-- **Fiber log-sum.**  Aggregating masses over the fibers of a coarsening
increases the log-sum functional `∑ p (log m - log p)`. -/
theorem fiber_log_sum_le (s : Finset I) (p m : I → ℝ) (κ : I → K)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hpsum : ∑ i ∈ s, p i = 1)
    (hm : ∀ i ∈ s, 0 ≤ m i) (hpos : ∀ i ∈ s, 0 < p i → 0 < m i) :
    ∑ i ∈ s, p i * (Real.log (m i) - Real.log (p i)) ≤
      ∑ i ∈ s, p i * (Real.log (fiberSum s κ m (κ i)) -
        Real.log (fiberSum s κ p (κ i))) := by
  set w : I → ℝ := fun i => m i * fiberSum s κ p (κ i) / fiberSum s κ m (κ i) with hwdef
  have hw : ∀ i ∈ s, 0 ≤ w i := fun i hi =>
    div_nonneg (mul_nonneg (hm i hi) (fiberSum_nonneg hp _)) (fiberSum_nonneg hm _)
  have hwpos : ∀ i ∈ s, 0 < p i → 0 < w i := by
    intro i hi hpi
    have hmi := hpos i hi hpi
    exact div_pos (mul_pos hmi (lt_of_lt_of_le hpi (le_fiberSum hp hi)))
      (lt_of_lt_of_le hmi (le_fiberSum hm hi))
  have hwsum : ∑ i ∈ s, w i ≤ 1 := by
    have h1 : ∑ i ∈ s, w i =
        ∑ k ∈ s.image κ, fiberSum s κ m k * (fiberSum s κ p k / fiberSum s κ m k) := by
      rw [← sum_mul_fiber_eq s κ m (fun k => fiberSum s κ p k / fiberSum s κ m k)]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hwdef]
      ring
    rw [h1, ← hpsum, sum_eq_sum_fiberSum s κ p]
    apply Finset.sum_le_sum
    intro k _
    rcases (fiberSum_nonneg hm k).eq_or_lt with h0 | hpos'
    · rw [← h0, zero_mul]
      exact fiberSum_nonneg hp k
    · rw [mul_div_cancel₀ _ hpos'.ne']
  have hG := Submission.Lib.BR3Packet.finite_log_sum_le_log_bound s p w hp hpsum hw hwpos
    hwsum
  rw [Real.log_one] at hG
  have hexp : ∀ i ∈ s, p i * (Real.log (w i) - Real.log (p i)) =
      p i * (Real.log (m i) - Real.log (p i)) -
        p i * (Real.log (fiberSum s κ m (κ i)) - Real.log (fiberSum s κ p (κ i))) := by
    intro i hi
    rcases (hp i hi).eq_or_lt with h0 | hpi
    · rw [← h0]
      ring
    · have hmi := hpos i hi hpi
      have hP : 0 < fiberSum s κ p (κ i) := lt_of_lt_of_le hpi (le_fiberSum hp hi)
      have hM : 0 < fiberSum s κ m (κ i) := lt_of_lt_of_le hmi (le_fiberSum hm hi)
      simp only [hwdef]
      rw [Real.log_div (mul_pos hmi hP).ne' hM.ne', Real.log_mul hmi.ne' hP.ne']
      ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib] at hG
  linarith

section Table

/-! ### Joint tables of observations and aperture labels -/

variable {O D Z : Type*} [Fintype O] [Fintype D] [Fintype Z] [DecidableEq Z]

/-- The observation marginal of a joint table. -/
noncomputable def rowMass (p : O → D → ℝ) (o : O) : ℝ := ∑ d, p o d

/-- The aperture-label marginal of a joint table. -/
noncomputable def colMass (p : O → D → ℝ) (d : D) : ℝ := ∑ o, p o d

/-- Push a joint table forward along a coarsening of the observation. -/
noncomputable def coarsenTable (ζ : O → Z) (p : O → D → ℝ) (z : Z) (d : D) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o => ζ o = z), p o d

/-- Aggregate masses along a coarsening of the observation. -/
noncomputable def coarsenMass (ζ : O → Z) (m : O → ℝ) (z : Z) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o => ζ o = z), m o

/-- `H(O) + 𝔼 log m_O` in natural units. -/
noncomputable def obsLogSum (p : O → D → ℝ) (m : O → ℝ) : ℝ :=
  ∑ o, rowMass p o * (Real.log (m o) - Real.log (rowMass p o))

/-- `H(O | D) + 𝔼 log m_O` in natural units. -/
noncomputable def condLogSum (p : O → D → ℝ) (m : O → ℝ) : ℝ :=
  ∑ o, ∑ d, p o d * (Real.log (m o) - Real.log (p o d / colMass p d))

/-- The packet score `H(O) + ½ H(O|D) + (3/2) 𝔼 log m_O + (ℓ/2) 𝔼 w(D)`
in natural units; the paper's `P_t` is this divided by `ℓ = log (1/ε)`. -/
noncomputable def packetScoreNat (p : O → D → ℝ) (m : O → ℝ) (wt : D → ℝ) (ℓ : ℝ) : ℝ :=
  obsLogSum p m + (1 / 2 : ℝ) * condLogSum p m + (ℓ / 2) * ∑ o, ∑ d, p o d * wt d

omit [Fintype Z] in
theorem rowMass_coarsenTable (ζ : O → Z) (p : O → D → ℝ) (z : Z) :
    rowMass (coarsenTable ζ p) z = fiberSum Finset.univ ζ (rowMass p) z := by
  unfold rowMass coarsenTable fiberSum
  exact Finset.sum_comm

omit [Fintype D] in
theorem colMass_coarsenTable (ζ : O → Z) (p : O → D → ℝ) (d : D) :
    colMass (coarsenTable ζ p) d = colMass p d := by
  unfold colMass coarsenTable
  exact Finset.sum_fiberwise Finset.univ ζ (fun o => p o d)

/-- A function of the coarse label, summed against the row marginal. -/
theorem sum_rowMass_mul_comp (ζ : O → Z) (p : O → D → ℝ) (g : Z → ℝ) :
    ∑ o, rowMass p o * g (ζ o) = ∑ z, rowMass (coarsenTable ζ p) z * g z := by
  rw [sum_mul_fiber_eq Finset.univ ζ (rowMass p) g]
  simp_rw [rowMass_coarsenTable]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  have hempty : Finset.univ.filter (fun o => ζ o = z) = ∅ := by
    apply Finset.filter_false_of_mem
    intro o _ hoz
    exact hz (hoz ▸ Finset.mem_image_of_mem ζ (Finset.mem_univ o))
  simp [fiberSum, hempty]

/-- The table sum of a function of `(coarse label, aperture label)`. -/
theorem sum_table_mul_comp (ζ : O → Z) (p : O → D → ℝ) (g : Z → D → ℝ) :
    ∑ o, ∑ d, p o d * g (ζ o) d = ∑ z, ∑ d, coarsenTable ζ p z d * g z d := by
  unfold coarsenTable
  rw [← Finset.sum_fiberwise Finset.univ ζ (fun o => ∑ d, p o d * g (ζ o) d)]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro o ho
  rw [(Finset.mem_filter.mp ho).2]

omit [Fintype O] [Fintype Z] [DecidableEq Z] in
theorem rowMass_nonneg {p : O → D → ℝ} (hp : ∀ o d, 0 ≤ p o d) (o : O) :
    0 ≤ rowMass p o :=
  Finset.sum_nonneg fun d _ => hp o d

/-- **Unconditional coarsening.** `H(O) + 𝔼 log m_O ≤ H(Z) + 𝔼 log m_Z`. -/
theorem obsLogSum_le_coarsen (ζ : O → Z) (p : O → D → ℝ) (m : O → ℝ)
    (hp : ∀ o d, 0 ≤ p o d) (hpsum : ∑ o, ∑ d, p o d = 1) (hm : ∀ o, 0 ≤ m o)
    (hpos : ∀ o d, 0 < p o d → 0 < m o) :
    obsLogSum p m ≤ obsLogSum (coarsenTable ζ p) (coarsenMass ζ m) := by
  have hrow : ∀ o, 0 < rowMass p o → 0 < m o := by
    intro o ho
    obtain ⟨d, _, hd⟩ := (Finset.sum_pos_iff_of_nonneg (fun d _ => hp o d)).mp ho
    exact hpos o d hd
  have h := fiber_log_sum_le Finset.univ (rowMass p) m ζ
    (fun o _ => rowMass_nonneg hp o) hpsum (fun o _ => hm o) (fun o _ => hrow o)
  unfold obsLogSum
  refine h.trans (le_of_eq ?_)
  have : ∀ o, rowMass p o * (Real.log (fiberSum Finset.univ ζ m (ζ o)) -
      Real.log (fiberSum Finset.univ ζ (rowMass p) (ζ o))) =
      rowMass p o * (fun z => Real.log (coarsenMass ζ m z) -
        Real.log (rowMass (coarsenTable ζ p) z)) (ζ o) := by
    intro o
    simp only [rowMass_coarsenTable]
    rfl
  rw [Finset.sum_congr rfl (fun o _ => this o)]
  exact sum_rowMass_mul_comp ζ p
    (fun z => Real.log (coarsenMass ζ m z) - Real.log (rowMass (coarsenTable ζ p) z))

/-- **Conditional coarsening.** `H(O|D) + 𝔼 log m_O ≤ H(Z|D) + 𝔼 log m_Z`. -/
theorem condLogSum_le_coarsen (ζ : O → Z) (p : O → D → ℝ) (m : O → ℝ)
    (hp : ∀ o d, 0 ≤ p o d) (hpsum : ∑ o, ∑ d, p o d = 1) (hm : ∀ o, 0 ≤ m o)
    (hpos : ∀ o d, 0 < p o d → 0 < m o) :
    condLogSum p m ≤ condLogSum (coarsenTable ζ p) (coarsenMass ζ m) := by
  classical
  -- work on pairs `(o, d)`, coarsened to `(ζ o, d)`
  let s : Finset (O × D) := Finset.univ
  let P : O × D → ℝ := fun x => p x.1 x.2
  let Mm : O × D → ℝ := fun x => m x.1
  let κ : O × D → Z × D := fun x => (ζ x.1, x.2)
  have hPsum : ∑ x ∈ s, P x = 1 := by
    rw [← hpsum, ← Finset.sum_product']
    rfl
  have h := fiber_log_sum_le s P Mm κ (fun x _ => hp x.1 x.2) hPsum (fun x _ => hm x.1)
    (fun x _ hx => hpos x.1 x.2 hx)
  -- fiber sums over pairs
  have hfibP : ∀ o d, fiberSum s κ P (κ (o, d)) = coarsenTable ζ p (ζ o) d := by
    intro o d
    unfold fiberSum coarsenTable
    rw [show s.filter (fun x => κ x = κ (o, d)) =
        (Finset.univ.filter (fun o' => ζ o' = ζ o)) ×ˢ {d} by
      ext ⟨o', d'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, s, κ, Prod.mk.injEq]]
    rw [Finset.sum_product]
    simp [P]
  have hfibM : ∀ o d, fiberSum s κ Mm (κ (o, d)) = coarsenMass ζ m (ζ o) := by
    intro o d
    unfold fiberSum coarsenMass
    rw [show s.filter (fun x => κ x = κ (o, d)) =
        (Finset.univ.filter (fun o' => ζ o' = ζ o)) ×ˢ {d} by
      ext ⟨o', d'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, s, κ, Prod.mk.injEq]]
    rw [Finset.sum_product]
    simp [Mm]
  -- the two sides in pair form
  have hs : ∀ f : O × D → ℝ, ∑ x ∈ s, f x = ∑ o, ∑ d, f (o, d) := fun f => by
    simp only [s]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hL : condLogSum p m = ∑ x ∈ s, P x * (Real.log (Mm x) - Real.log (P x)) +
      ∑ o, ∑ d, p o d * Real.log (colMass p d) := by
    rw [hs]
    unfold condLogSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro o _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    simp only [P, Mm]
    rcases (hp o d).eq_or_lt with h0 | hpd
    · rw [← h0]
      ring
    · have hc : 0 < colMass p d :=
        lt_of_lt_of_le hpd (Finset.single_le_sum (fun o' _ => hp o' d) (Finset.mem_univ o))
      rw [Real.log_div hpd.ne' hc.ne']
      ring
  have hpZ : ∀ z d, 0 ≤ coarsenTable ζ p z d := fun z d =>
    Finset.sum_nonneg fun o _ => hp o d
  let G : Z → D → ℝ := fun z d => Real.log (coarsenMass ζ m z) -
    Real.log (coarsenTable ζ p z d) + Real.log (colMass p d)
  have hR : condLogSum (coarsenTable ζ p) (coarsenMass ζ m) =
      ∑ x ∈ s, P x * (Real.log (fiberSum s κ Mm (κ x)) - Real.log (fiberSum s κ P (κ x))) +
      ∑ o, ∑ d, p o d * Real.log (colMass p d) := by
    calc
      _ = ∑ z, ∑ d, coarsenTable ζ p z d * G z d := by
        unfold condLogSum
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro d _
        rw [colMass_coarsenTable]
        rcases (hpZ z d).eq_or_lt with h0 | hpd
        · rw [← h0]
          ring
        · have hc : 0 < colMass p d := by
            rw [← colMass_coarsenTable ζ p d]
            exact lt_of_lt_of_le hpd
              (Finset.single_le_sum (fun z' _ => hpZ z' d) (Finset.mem_univ z))
          simp only [G]
          rw [Real.log_div hpd.ne' hc.ne']
          ring
      _ = ∑ o, ∑ d, p o d * G (ζ o) d := (sum_table_mul_comp ζ p G).symm
      _ = ∑ o, ∑ d, (P (o, d) * (Real.log (fiberSum s κ Mm (κ (o, d))) -
            Real.log (fiberSum s κ P (κ (o, d)))) + p o d * Real.log (colMass p d)) := by
        apply Finset.sum_congr rfl
        intro o _
        apply Finset.sum_congr rfl
        intro d _
        rw [hfibM o d, hfibP o d]
        simp only [G, P]
        ring
      _ = _ := by
        rw [hs]
        simp_rw [Finset.sum_add_distrib]
  rw [hL, hR]
  linarith

/-- **Score coarsening (packet-coarsen-mass).**  Aggregating observation masses
along a coarsening `ζ` does not decrease the packet score. -/
theorem packetScoreNat_le_coarsen (ζ : O → Z) (p : O → D → ℝ) (m : O → ℝ) (wt : D → ℝ)
    (ℓ : ℝ) (hp : ∀ o d, 0 ≤ p o d) (hpsum : ∑ o, ∑ d, p o d = 1) (hm : ∀ o, 0 ≤ m o)
    (hpos : ∀ o d, 0 < p o d → 0 < m o) :
    packetScoreNat p m wt ℓ ≤
      packetScoreNat (coarsenTable ζ p) (coarsenMass ζ m) wt ℓ := by
  have h1 := obsLogSum_le_coarsen ζ p m hp hpsum hm hpos
  have h2 := condLogSum_le_coarsen ζ p m hp hpsum hm hpos
  have hw : ∑ o, ∑ d, p o d * wt d = ∑ z, ∑ d, coarsenTable ζ p z d * wt d :=
    sum_table_mul_comp ζ p (fun _ d => wt d)
  unfold packetScoreNat
  rw [hw]
  linarith

end Table

end Submission.Lib.BR3PacketScore
