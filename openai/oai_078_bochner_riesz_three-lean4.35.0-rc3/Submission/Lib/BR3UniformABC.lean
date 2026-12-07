-- Adapted from: here:o154
-- UniformABC.lean, session x0550, commit 3dd64df.
-- The proposition-valued ABC interfaces restate o124 Interface.lean;
-- the monotonicity and compactness proofs are the work of this session.
import Mathlib

set_option autoImplicit false

namespace Submission.Lib.BR3UniformABC

open scoped BigOperators

/-- The precise weighted tagged ABC estimate at fixed parameters. -/
def ABCAt (a b g e h D : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < D →
  ∀ (A : Finset ℝ) (B C : Finset ℕ) (v w ν ω : ℕ → ℝ),
    A.Nonempty → (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) →
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x - y|) →
    (A.card : ℝ) ≤ δ ^ (-a) →
    (∀ j ∈ B, 0 ≤ ν j ∧ v j ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k ∈ C, 0 ≤ ω k ∧ w k ∈ Set.Icc (0 : ℝ) 1) →
    (∑ j ∈ B, ν j) = 1 → (∑ k ∈ C, ω k) = 1 →
    (∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      ∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j ≤ δ ^ (-h) * R ^ b) →
    (∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      ∑ k ∈ C.filter (fun k => |w k - z| ≤ R), ω k ≤ δ ^ (-h) * R ^ g) →
    ∃ k ∈ C, 0 < ω k ∧ ∀ H : Finset (ℝ × ℕ), H ⊆ A.product B →
      δ ^ e * A.card ≤ ∑ p ∈ H, ν p.2 →
      δ ^ (-e) * A.card ≤ ((H.image (fun p => ⌊(p.1 + w k * v p.2) / δ⌋)).card : ℝ)

/-- The hypothesis of the frozen theorem, with its quantifier order retained. -/
def WeightedABC : Prop :=
  ∀ a b g : ℝ, 0 < b → b ≤ a → a < 1 → a - b < g → g ≤ 1 →
    ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧ ABCAt a b g e h D

/-- Weighted ABC is monotone in the population exponent, the two mass exponents,
the gain, the Frostman tolerance and the scale cutoff. -/
theorem abcAt_mono {a b g e h D a' b' g' e' h' D' : ℝ}
    (H : ABCAt a b g e h D) (ha : a' ≤ a) (hb : b ≤ b') (hg : g ≤ g')
    (he : e' ≤ e) (hh : h' ≤ h) (hD : D' ≤ D) (hD1 : D' ≤ 1) :
    ABCAt a' b' g' e' h' D' := by
  intro δ hδ hδD A B C v w ν ω hA hAI hAS hAc hB hC hν hω hBF hCF
  have hδ1 : δ ≤ 1 := (hδD.trans_le hD1).le
  have hAc' : (A.card : ℝ) ≤ δ ^ (-a) :=
    hAc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg ha))
  have hBF' : ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      ∑ j ∈ B.filter (fun j => |v j - z| ≤ R), ν j ≤ δ ^ (-h) * R ^ b := by
    intro z R hδR hR1
    exact (hBF z R hδR hR1).trans (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hh))
      (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hδR) hR1 hb)
      (Real.rpow_nonneg (hδ.le.trans hδR) _)
      (Real.rpow_nonneg hδ.le _))
  have hCF' : ∀ z R : ℝ, δ ≤ R → R ≤ 1 →
      ∑ k ∈ C.filter (fun k => |w k - z| ≤ R), ω k ≤ δ ^ (-h) * R ^ g := by
    intro z R hδR hR1
    exact (hCF z R hδR hR1).trans (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg hh))
      (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hδR) hR1 hg)
      (Real.rpow_nonneg (hδ.le.trans hδR) _)
      (Real.rpow_nonneg hδ.le _))
  obtain ⟨k, hk, hkω, hproj⟩ := H δ hδ (hδD.trans_le hD)
    A B C v w ν ω hA hAI hAS hAc' hB hC hν hω hBF' hCF'
  refine ⟨k, hk, hkω, ?_⟩
  intro G hG hmass
  have hmass' : δ ^ e * A.card ≤ ∑ p ∈ G, ν p.2 :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he) (Nat.cast_nonneg _)).trans hmass
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (neg_le_neg he))
    (Nat.cast_nonneg _)).trans (hproj G hG hmass')

/-- A fixed margin in the ABC inequalities gives common witnesses on the entire
admissible parameter region, including its boundary `a = b`. -/
theorem weightedABC_uniform (H : WeightedABC) {κ : ℝ} (hκ : 0 < κ) :
    ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧
      ∀ a b g : ℝ, κ ≤ b → b ≤ a → a ≤ 1 - κ → a - b + κ ≤ g → g ≤ 1 →
        ABCAt a b g e h (min D 1) := by
  classical
  let K : Set (ℝ × ℝ × ℝ) := {x | κ ≤ x.2.1 ∧ x.2.1 ≤ x.1 ∧
    x.1 ≤ 1 - κ ∧ x.1 - x.2.1 + κ ≤ x.2.2 ∧ x.2.2 ≤ 1}
  have hclosed : IsClosed K := by
    exact (isClosed_le continuous_const continuous_snd.fst).inter
      ((isClosed_le continuous_snd.fst continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le ((continuous_fst.sub continuous_snd.fst).add continuous_const)
        continuous_snd.snd).inter (isClosed_le continuous_snd.snd continuous_const))))
  have hKbox : K ⊆ Set.Icc ((0, 0, 0) : ℝ × ℝ × ℝ) (1, 1, 1) := by
    intro x hx
    rcases hx with ⟨hb, hba, ha, hg, hg1⟩
    change (0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2) ∧
      (x.1 ≤ 1 ∧ x.2.1 ≤ 1 ∧ x.2.2 ≤ 1)
    exact ⟨⟨by linarith, by linarith, by linarith⟩,
      ⟨by linarith, by linarith, hg1⟩⟩
  have hcompact : IsCompact K := isCompact_Icc.of_isClosed_subset hclosed hKbox
  by_cases hKne : K.Nonempty
  · let τ : ℝ := κ / 4
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hlocal (t : K) : ∃ e h D : ℝ, 0 < e ∧ 0 < h ∧ 0 < D ∧
        ABCAt (t.val.1 + τ) (t.val.2.1 - τ) (t.val.2.2 - τ) e h D := by
      obtain ⟨hb, hba, ha, hg, hg1⟩ := t.property
      exact H _ _ _ (by dsimp [τ]; linarith) (by linarith)
        (by dsimp [τ]; linarith) (by dsimp [τ]; linarith) (by linarith)
    choose e h D he hh hD habc using hlocal
    obtain ⟨F, hcover⟩ := hcompact.elim_finite_subcover
      (fun t : K => Metric.ball t.val τ) (fun _ => Metric.isOpen_ball) (by
        intro t ht
        exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, by simpa using hτ⟩)
    have hF : F.Nonempty := by
      obtain ⟨t, ht⟩ := hKne
      obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hcover ht)
      obtain ⟨huF, _⟩ := Set.mem_iUnion.mp hu
      exact ⟨u, huF⟩
    let e₀ := F.inf' hF e
    let h₀ := F.inf' hF h
    let D₀ := F.inf' hF D
    refine ⟨e₀, h₀, D₀,
      (Finset.lt_inf'_iff _).mpr (fun t _ => he t),
      (Finset.lt_inf'_iff _).mpr (fun t _ => hh t),
      (Finset.lt_inf'_iff _).mpr (fun t _ => hD t), ?_⟩
    intro a b g hb hba ha hg hg1
    have hx : (a, b, g) ∈ K := ⟨hb, hba, ha, hg, hg1⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨htF, hnear⟩ := Set.mem_iUnion.mp ht
    have hcoords : |a - t.val.1| < τ ∧ |b - t.val.2.1| < τ ∧
        |g - t.val.2.2| < τ := by
      simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hnear
    apply abcAt_mono (habc t) (by linarith [(abs_lt.mp hcoords.1).2])
      (by linarith [(abs_lt.mp hcoords.2.1).1])
      (by linarith [(abs_lt.mp hcoords.2.2).1])
      (Finset.inf'_le _ htF) (Finset.inf'_le _ htF)
      ((min_le_left _ _).trans (Finset.inf'_le _ htF)) (min_le_right _ _)
  · refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, ?_⟩
    intro a b g hb hba ha hg hg1
    exact False.elim (hKne ⟨(a, b, g), hb, hba, ha, hg, hg1⟩)

end Submission.Lib.BR3UniformABC
