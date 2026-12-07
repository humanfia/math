import Mathlib

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves

open Set

/-- For two differences of transverse positions, a tie on one axis in the first
section has a consistent strict order on the other axis in both sections. -/
def sameSide (a b : ℝ × ℝ) : Prop :=
  (a.1 = 0 → 0 < a.2 * b.2) ∧ (a.2 = 0 → 0 < a.1 * b.1)

private theorem sameSide_smul {a : ℝ × ℝ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : a ≠ 0) : sameSide (s • a) (t • a) := by
  constructor
  · change s * a.1 = 0 → 0 < s * a.2 * (t * a.2)
    intro h
    have h₁ := (mul_eq_zero.mp h).resolve_left hs.ne'
    have h₂ : a.2 ≠ 0 := fun eq => ha (Prod.ext h₁ eq)
    nlinarith [mul_pos (mul_pos hs ht) (sq_pos_of_ne_zero h₂)]
  · change s * a.2 = 0 → 0 < s * a.1 * (t * a.1)
    intro h
    have h₂ := (mul_eq_zero.mp h).resolve_left hs.ne'
    have h₁ : a.1 ≠ 0 := fun eq => ha (Prod.ext eq h₂)
    nlinarith [mul_pos (mul_pos hs ht) (sq_pos_of_ne_zero h₁)]

/-- A nonvanishing relative position has uniform clearance on a compact family
of sections. Only ties on a coordinate axis require a comparison. -/
theorem uniform_sameSide {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [Nonempty X]
    (f : X → ℝ × ℝ) (hf : Continuous f) (h₀ : ∀ x, f x ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ x y, dist x y < ε → sameSide (f x) (f y) := by
  let mag (x : X) := |(f x).1| + |(f x).2|
  have hm : Continuous mag := hf.fst.abs.add hf.snd.abs
  obtain ⟨x₀, _, min₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hm.continuousOn
  have pos : 0 < mag x₀ := by
    dsimp [mag]
    by_contra! h
    have h₁ : |(f x₀).1| = 0 := by linarith [abs_nonneg (f x₀).1, abs_nonneg (f x₀).2]
    have h₂ : |(f x₀).2| = 0 := by linarith [abs_nonneg (f x₀).1, abs_nonneg (f x₀).2]
    exact h₀ _ (Prod.ext (abs_eq_zero.mp h₁) (abs_eq_zero.mp h₂))
  obtain ⟨ε,hε,hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) _ pos
  refine ⟨ε,hε,?_⟩
  intro x y hxy
  have hc := hclose hxy
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hc
  have lower := isMinOn_univ_iff.mp min₀ x
  have sign (a b : ℝ) (h : |a-b| < mag x₀) (hle : mag x₀ ≤ |a|) : 0 < a*b := by
    have hlt := lt_of_lt_of_le h hle
    rw [abs_lt] at hlt
    rcases le_or_gt 0 a with ha | ha
    · rw [abs_of_nonneg ha] at hlt
      exact mul_pos (by linarith) (by linarith)
    · rw [abs_of_neg ha] at hlt
      exact mul_pos_of_neg_of_neg ha (by linarith)
  constructor
  · intro eq
    exact sign _ _ hc.2 (by simpa [mag,eq] using lower)
  · intro eq
    exact sign _ _ hc.1 (by simpa [mag,eq] using lower)

/-- Difference of two straight transverse tracks at fractional height `h`.
The two ends of the tracks may move during the movie. -/
def slabDifference {T : Type*} (lo hi : T → ℝ × ℝ) (t : T) (h : unitInterval) : ℝ × ℝ :=
  (1 - (h : ℝ)) • lo t + (h : ℝ) • hi t

/-- For two straight strands in a height slab, either their ends stay apart or
a pair of ends is the very same vertex (a cap). Interior points stay apart.
There is one mesh size working for the whole movie and for both transverse axes.
At a common endpoint the caller uses a shared-end exchange instead. -/
theorem uniform_slab_clearance {T : Type*} [PseudoMetricSpace T] [CompactSpace T] [Nonempty T]
    (lo hi : T → ℝ × ℝ) (hl : Continuous lo) (hh : Continuous hi)
    (bot : (∀ t, lo t = 0) ∨ ∀ t, lo t ≠ 0)
    (top : (∀ t, hi t = 0) ∨ ∀ t, hi t ≠ 0)
    (inside : ∀ t (h : unitInterval), 0 < (h : ℝ) → (h : ℝ) < 1 → slabDifference lo hi t h ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ t u v, dist u v < ε → slabDifference lo hi t u ≠ 0 →
      slabDifference lo hi t v ≠ 0 → sameSide (slabDifference lo hi t u) (slabDifference lo hi t v) := by
  rcases bot with eq | bot
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t u v _ hu hv
    simp only [slabDifference, eq, smul_zero, zero_add] at hu hv ⊢
    exact sameSide_smul (lt_of_le_of_ne u.2.1 (fun e => hu (by rw [← e, zero_smul])))
      (lt_of_le_of_ne v.2.1 (fun e => hv (by rw [← e, zero_smul])))
      (fun e => hu (by rw [e, smul_zero]))
  rcases top with eq | top
  · refine ⟨1, zero_lt_one, ?_⟩
    intro t u v _ hu hv
    simp only [slabDifference, eq, smul_zero, add_zero] at hu hv ⊢
    apply sameSide_smul
    · have H : 1 - (u : ℝ) ≠ 0 := fun e => hu (by rw [e, zero_smul])
      exact lt_of_le_of_ne (sub_nonneg.mpr u.2.2) H.symm
    · have H : 1 - (v : ℝ) ≠ 0 := fun e => hv (by rw [e, zero_smul])
      exact lt_of_le_of_ne (sub_nonneg.mpr v.2.2) H.symm
    · exact fun e => hu (by rw [e, smul_zero])
  let f (p : T × unitInterval) := slabDifference lo hi p.1 p.2
  have hc : Continuous f := by dsimp [f, slabDifference]; fun_prop
  have nz (p : T × unitInterval) : f p ≠ 0 := by
    rcases p with ⟨t,h⟩
    rcases eq_or_lt_of_le h.2.1 with zero | pos
    · simpa [f, slabDifference, ← zero] using bot t
    rcases eq_or_lt_of_le h.2.2 with one | lt
    · simpa [f, slabDifference, one] using top t
    exact inside t h pos lt
  obtain ⟨ε,hε,works⟩ := uniform_sameSide f hc nz
  exact ⟨ε,hε,fun t u v h _ _ => works (t,u) (t,v) (by simpa using h)⟩

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves
