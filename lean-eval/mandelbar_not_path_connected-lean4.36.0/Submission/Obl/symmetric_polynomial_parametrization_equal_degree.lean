import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

set_option linter.unusedVariables false

/-!
An infinite symmetric part of a polynomial image forces the whole image to be
symmetric, by elimination with a resultant. Unequal degrees would then make
the larger coordinate bounded: the smaller coordinate has a global bound
`C + (1/2) * norm(larger)`, and symmetry lets us apply this estimate twice.
The finite-exception injectivity hypothesis is therefore unnecessary.
-/

namespace Submission.Obl.symmetric_polynomial_parametrization_equal_degree

open Polynomial Filter
open scoped Topology

/-- Over the complex numbers a resultant vanishes exactly when there is a common root. -/
lemma resultant_zero_iff (P Q : Polynomial ℂ) (hP : P ≠ 0) :
    P.resultant Q = 0 ↔ ∃ t : ℂ, P.eval t = 0 ∧ Q.eval t = 0 := by
  rw [Polynomial.resultant_eq_zero_iff,
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  push Not
  simp [Polynomial.aeval_def, hP]

/-- An infinite intersection pulls back to the entire second polynomial curve. -/
lemma extend_image (P Q A B : Polynomial ℂ) (hP : 0 < P.natDegree)
    (h : Set.Infinite {s : ℂ | ∃ t : ℂ, P.eval t = A.eval s ∧ Q.eval t = B.eval s}) :
    ∀ s : ℂ, ∃ t : ℂ, P.eval t = A.eval s ∧ Q.eval t = B.eval s := by
  let F : Polynomial (Polynomial ℂ) := P.map C - C A
  let G : Polynomial (Polynomial ℂ) := Q.map C - C B
  let R : Polynomial ℂ := F.resultant G P.natDegree Q.natDegree
  have hmap (s : ℂ) :
      F.map (evalRingHom s) = P - C (A.eval s) ∧
      G.map (evalRingHom s) = Q - C (B.eval s) := by
    have hc : (evalRingHom s).comp C = RingHom.id ℂ := by ext; simp
    simp [F, G, Polynomial.map_sub, Polynomial.map_map, hc]
  have heval (s : ℂ) : R.eval s = 0 ↔
      ∃ t : ℂ, P.eval t = A.eval s ∧ Q.eval t = B.eval s := by
    have hn : P - C (A.eval s) ≠ 0 := by
      intro he
      have hd := congrArg Polynomial.natDegree he
      simp only [natDegree_sub_C, natDegree_zero] at hd
      omega
    have hr := Polynomial.resultant_map_map F G P.natDegree Q.natDegree (evalRingHom s)
    rw [(hmap s).1, (hmap s).2] at hr
    change _ = R.eval s at hr
    rw [← hr, ← natDegree_sub_C (p := P) (a := A.eval s),
      ← natDegree_sub_C (p := Q) (a := B.eval s), resultant_zero_iff _ _ hn]
    simp only [eval_sub, eval_C, sub_eq_zero]
  have hz : R = 0 := R.eq_zero_of_infinite_isRoot <| h.mono fun s hs => (heval s).2 hs
  intro s
  exact (heval s).1 (by simp [hz])

/-- A lower-degree polynomial is globally bounded by a constant plus half the larger one. -/
lemma global_bound (P Q : Polynomial ℂ) (hd : Q.degree < P.degree) :
    ∃ C : ℝ, ∀ z : ℂ, ‖Q.eval z‖ ≤ C + (1 / 2 : ℝ) * ‖P.eval z‖ := by
  have hsmall := (Polynomial.isLittleO_cobounded_of_degree_lt hd).bound (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Metric.cobounded_eq_cocompact] at hsmall
  obtain ⟨K, hK, houtside⟩ := Filter.mem_cocompact.mp hsmall
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn Q.continuous.continuousOn
  refine ⟨max C 0, fun z => ?_⟩
  by_cases hz : z ∈ K
  · have hc := hC z hz
    have hm := le_max_left C 0
    have hn := norm_nonneg (P.eval z)
    linarith
  · have hc : ‖Q.eval z‖ ≤ (1 / 2 : ℝ) * ‖P.eval z‖ := houtside hz
    have hm := le_max_right C 0
    linarith

/-- Symmetry of the polynomial image rules out a larger first degree. -/
lemma degree_le_of_symmetry (P Q : Polynomial ℂ)
    (hs : ∀ s : ℂ, ∃ t : ℂ,
      P.eval t = starRingEnd ℂ (Q.eval s) ∧ Q.eval t = starRingEnd ℂ (P.eval s)) :
    P.natDegree ≤ Q.natDegree := by
  by_contra! hd
  have hdeg : Q.degree < P.degree := Polynomial.degree_lt_degree hd
  obtain ⟨C, hC⟩ := global_bound P Q hdeg
  have hb (s : ℂ) : ‖P.eval s‖ ≤ 2 * C := by
    obtain ⟨t, ht₁, ht₂⟩ := hs s
    have h₁ := hC s
    have h₂ := hC t
    rw [ht₁, ht₂] at h₂
    simp only [Complex.norm_conj] at h₂
    linarith
  have hp : 0 < P.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have ht := P.tendsto_norm_atTop hp tendsto_norm_cobounded_atTop
  obtain ⟨s, hs⟩ := (ht.eventually (eventually_gt_atTop (2 * C))).exists
  exact (not_lt_of_ge (hb s)) hs

/-- Extend the given graph symmetry to every point of the polynomial image. -/
lemma symmetry_of_graph (P Q : Polynomial ℂ) (W : Set ℂ) (e : ℂ → ℂ)
    (hP : 0 < P.natDegree) (hW : W.Infinite)
    (hgraph : ∀ w ∈ W, ∃ t : ℂ, P.eval t = w ∧ Q.eval t = e w)
    (hsym : ∀ w ∈ W,
      starRingEnd ℂ (e w) ∈ W ∧ e (starRingEnd ℂ (e w)) = starRingEnd ℂ w) :
    ∀ s : ℂ, ∃ t : ℂ,
      P.eval t = starRingEnd ℂ (Q.eval s) ∧ Q.eval t = starRingEnd ℂ (P.eval s) := by
  let A := Q.map (starRingEnd ℂ)
  let B := P.map (starRingEnd ℂ)
  have hinf : Set.Infinite {s : ℂ | ∃ t : ℂ,
      P.eval t = A.eval s ∧ Q.eval t = B.eval s} := by
    intro hfin
    apply hW
    refine (hfin.image (fun s => P.eval (starRingEnd ℂ s))).subset ?_
    intro w hw
    obtain ⟨s, hs₁, hs₂⟩ := hgraph w hw
    obtain ⟨hw', he⟩ := hsym w hw
    obtain ⟨t, ht₁, ht₂⟩ := hgraph _ hw'
    refine ⟨starRingEnd ℂ s, ?_, ?_⟩
    · refine ⟨t, ?_, ?_⟩
      · simpa [A, hs₂] using ht₁
      · simpa [B, hs₁, he] using ht₂
    · simpa using hs₁
  intro s
  obtain ⟨t, ht₁, ht₂⟩ := extend_image P Q A B hP hinf (starRingEnd ℂ s)
  exact ⟨t, by simpa [A] using ht₁, by simpa [B] using ht₂⟩

end Submission.Obl.symmetric_polynomial_parametrization_equal_degree

theorem Submission.symmetric_polynomial_parametrization_equal_degree : ∀ (Q₁ Q₂ : Polynomial ℂ) (W : Set ℂ) (e : ℂ → ℂ), 0 < Polynomial.natDegree Q₁ → Set.Infinite W → (∀ w : ℂ, w ∈ W → ∃ t : ℂ, Polynomial.eval t Q₁ = w ∧ Polynomial.eval t Q₂ = e w) → (∀ w : ℂ, w ∈ W → starRingEnd ℂ (e w) ∈ W ∧ e (starRingEnd ℂ (e w)) = starRingEnd ℂ w) → (∃ T : Finset ℂ, ∀ s t : ℂ, s ∉ T → t ∉ T → Polynomial.eval s Q₁ = Polynomial.eval t Q₁ → Polynomial.eval s Q₂ = Polynomial.eval t Q₂ → s = t) → Polynomial.natDegree Q₁ = Polynomial.natDegree Q₂ := by
  intro Q₁ Q₂ W e hQ₁ hW hgraph hsym _
  have hs := Submission.Obl.symmetric_polynomial_parametrization_equal_degree.symmetry_of_graph
    Q₁ Q₂ W e hQ₁ hW hgraph hsym
  apply Nat.le_antisymm
    (Submission.Obl.symmetric_polynomial_parametrization_equal_degree.degree_le_of_symmetry Q₁ Q₂ hs)
  apply Submission.Obl.symmetric_polynomial_parametrization_equal_degree.degree_le_of_symmetry Q₂ Q₁
  intro s
  obtain ⟨t, ht₁, ht₂⟩ := hs s
  exact ⟨t, ht₂, ht₁⟩
