import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.HamiltonAlgebra
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Comparison

/-!
# Hamilton's gradient bound from scalar evolution inequalities

This module proves the analytic maximum-principle step. Its inputs are stated explicitly;
in particular the gradient and traceless-Ricci evolution inequalities must be supplied
by the geometry of the flow.
-/

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The shifted Bernstein quantity yields `G ≤ η S³ + B` on a finite time interval.
Here `G`, `U`, and `H` stand for the scalar-gradient, traceless-Ricci, and derivative
norms squared. `lS`, `lU`, `lG`, and `P` encode the diffusion and product-rule terms. -/
theorem hamilton_gradient_estimate
    (S U G H N lS lU lG P : ℝ → X → ℝ) {T C : ℝ}
    (hT : 0 < T) (hC : 0 ≤ C)
    (hcS : ContinuousOn (fun p : ℝ × X => S p.1 p.2) (Ico 0 T ×ˢ univ))
    (hcU : ContinuousOn (fun p : ℝ × X => U p.1 p.2) (Ico 0 T ×ˢ univ))
    (hcG : ContinuousOn (fun p : ℝ × X => G p.1 p.2) (Ico 0 T ×ˢ univ))
    (hS : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ S t x)
    (hU : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ U t x)
    (hH : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ H t x)
    (hNlow : ∀ t ∈ Ico 0 T, ∀ x, S t x ^ 2 ≤ 3 * N t x)
    (hNup : ∀ t ∈ Ico 0 T, ∀ x, N t x ≤ S t x ^ 2)
    (hbianchi : ∀ t ∈ Ico 0 T, ∀ x, G t x ≤ 108 * H t x)
    (hprod : ∀ t ∈ Ico 0 T, ∀ x, P t x ^ 2 ≤ 16 * G t x * U t x * H t x)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico 0 T, ∀ x, U t x ≤ ε * S t x ^ 2 + B)
    (hevolution : ∀ t ∈ Ioo 0 T, ∀ x, ∃ dS dU dG : ℝ,
      HasDerivAt (fun s => S s x) dS t ∧
      HasDerivAt (fun s => U s x) dU t ∧
      HasDerivAt (fun s => G s x) dG t ∧
      dS - lS t x = 2 * N t x ∧
      dU - lU t x ≤ C * S t x * U t x - 2 * H t x ∧
      dG - lG t x ≤ 592 * S t x * H t x)
    (hdiffusion : ∀ K η : ℝ, 0 ≤ K → 0 < η → η ≤ 1 →
      ∀ t ∈ Ioo 0 T, ∀ x,
      (∀ y, G t y + 1240 * (S t y + K) * U t y - η * S t y ^ 3 ≤
        G t x + 1240 * (S t x + K) * U t x - η * S t x ^ 3) →
      lG t x + 1240 * ((S t x + K) * lU t x + U t x * lS t x + P t x) -
        η * (3 * S t x ^ 2 * lS t x + 6 * S t x * G t x) ≤ 0) :
    ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t ∈ Ico 0 T, ∀ x, G t x ≤ η * S t x ^ 3 + B := by
  intro η hη
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεη : ε ≤ η := min_le_left _ _
  let s : Set (ℝ × X) := Ico 0 T ×ˢ univ
  have hsmall' : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 ≤ B ∧
      ∀ p : s, U p.1.1 p.1.2 ≤ δ * S p.1.1 p.1.2 ^ 2 + B := by
    intro δ hδ
    obtain ⟨B, hB, hb⟩ := hsmall δ hδ
    exact ⟨B, hB, fun p => hb _ p.2.1 _⟩
  obtain ⟨K, hK, hk⟩ := hamilton_shift
    (fun p : s => S p.1.1 p.1.2) (fun p : s => U p.1.1 p.1.2)
    (fun p => hS _ p.2.1 _) hsmall'
  obtain ⟨D, hD, hd⟩ := hamilton_reaction_bound
    (fun p : s => S p.1.1 p.1.2) (fun p : s => U p.1.1 p.1.2)
    (fun p => hS _ p.2.1 _) (fun p => hU _ p.2.1 _) hsmall'
    (L := 1240 * (C + 2)) (K := K) (η := ε) (by positivity) hK hε
  let F : ℝ → X → ℝ := fun t x =>
    G t x + 1240 * (S t x + K) * U t x - ε * S t x ^ 3
  have hcF : ContinuousOn (fun p : ℝ × X => F p.1 p.2) s :=
    (hcG.add ((continuousOn_const.mul (hcS.add continuousOn_const)).mul hcU)).sub
      (continuousOn_const.mul (hcS.pow 3))
  have hcF0 : Continuous (F 0) := by
    have hc := hcF.comp
      ((continuous_const.prodMk continuous_id).continuousOn (s := (univ : Set X)))
      (fun x _ => show ((0 : ℝ), x) ∈ s from ⟨⟨le_rfl, hT⟩, mem_univ _⟩)
    exact continuousOn_univ.mp hc
  obtain ⟨A, hA⟩ := isCompact_univ.bddAbove_image hcF0.continuousOn
  have hA' : ∀ x, F 0 x ≤ A := fun x => hA ⟨x, mem_univ _, rfl⟩
  refine ⟨max 0 A + D * T, by positivity, ?_⟩
  intro t ht x
  have hinterval : Icc 0 t ×ˢ (univ : Set X) ⊆ s := by
    rintro ⟨r, y⟩ ⟨hr, hy⟩
    exact ⟨⟨hr.1, hr.2.trans_lt ht.2⟩, hy⟩
  have hF : F t x ≤ A + D * t := by
    have h := compact_linear_upper F ht.1 (hcF.mono hinterval) (c := -D)
      (A := A) ?_ hA' x
    · simpa only [neg_mul, sub_zero, sub_neg_eq_add] using h
    · intro r hr y hmax
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans_lt ht.2⟩
      have hrT' : r ∈ Ico 0 T := ⟨hr.1.le, hrT.2⟩
      obtain ⟨dS, dU, dG, hdS, hdU, hdG, heS, heU, heG⟩ := hevolution r hrT y
      have hder : HasDerivAt (fun a => F a y)
          (dG + 1240 * ((S r y + K) * dU + U r y * dS) -
            ε * (3 * S r y ^ 2 * dS)) r := by
        convert (hdG.add (((hdS.add_const K).mul hdU).const_mul 1240)).sub
          ((hdS.pow 3).const_mul ε) using 1 <;> first | (ext a; dsimp [F]; ring) | (dsimp [F]; ring)
      refine ⟨_, hder.hasDerivWithinAt, ?_⟩
      have hpinch := hk ⟨(r, y), ⟨hrT', mem_univ _⟩⟩
      have hreact := hd ⟨(r, y), ⟨hrT', mem_univ _⟩⟩
      have hev := hamilton_pointwise_evolution
        (hS r hrT' y) (hU r hrT' y) (hH r hrT' y) hK hε.le hε1
        (hNlow r hrT' y) (hNup r hrT' y) (hbianchi r hrT' y) hpinch
        (hprod r hrT' y) heS heU heG
      have hdiff := hdiffusion K ε hK hε hε1 r hrT y hmax
      dsimp only at hreact hev
      linarith
  have hnonneg : 0 ≤ 1240 * (S t x + K) * U t x := by
    have := hS t ht x
    have := hU t ht x
    positivity
  have hpower : ε * S t x ^ 3 ≤ η * S t x ^ 3 :=
    mul_le_mul_of_nonneg_right hεη (pow_nonneg (hS t ht x) _)
  have htime : D * t ≤ D * T := mul_le_mul_of_nonneg_left ht.2.le hD
  dsimp only [F] at hF
  linarith [le_max_right (0 : ℝ) A]

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
