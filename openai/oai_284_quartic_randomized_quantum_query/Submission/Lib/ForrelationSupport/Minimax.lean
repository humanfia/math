/-
Adapted from: here:o001
Checked workspace proofs by sessions x0011, x0018 and x0021.
-/

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic

/-!
Finite minimax in the form used for distributions on promised inputs.
The strategy type need not be finite: convex hulls use only finite mixtures.
-/

namespace Submission.Lib.ForrelationSupport

private theorem dual_apply_eq_sum {X : Type*} [Fintype X] [DecidableEq X]
    (f : (X → ℝ) →L[ℝ] ℝ) (v : X → ℝ) :
    f v = ∑ x, v x * f (Pi.single x 1) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- A separating functional gives a distribution whenever no convex combination
of strategies has every coordinate strictly greater than the target value. -/
theorem hard_weights_of_convexHull {X S : Type*} [Fintype X] [Nonempty X] [Nonempty S]
    (A : S → X → ℝ) (β : ℝ)
    (h : ∀ v ∈ convexHull ℝ (Set.range A), ∃ x, v x ≤ β) :
    ∃ μ : X → ℝ, (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
      ∀ s, (∑ x, μ x * A s x) ≤ β := by
  classical
  let U : Set (X → ℝ) := {v | ∀ x, β < v x}
  let C := convexHull ℝ (Set.range A)
  have hUconv : Convex ℝ U := by
    have hh : Convex ℝ (Set.univ.pi (fun _ : X => Set.Ioi β)) :=
      convex_pi (fun _ _ => convex_Ioi (𝕜 := ℝ) β)
    simpa [U, Set.pi] using hh
  have hUopen : IsOpen U := by
    have heq : U = ⋂ x : X, {v : X → ℝ | β < v x} := by ext; simp [U]
    rw [heq]
    exact isOpen_iInter_of_finite fun x => isOpen_lt continuous_const (continuous_apply x)
  have hdisj : Disjoint U C := by
    apply Set.disjoint_left.mpr
    intro v hvU hvC
    obtain ⟨x, hx⟩ := h v hvC
    exact (hvU x).not_ge hx
  obtain ⟨f, u, hfU, hfC⟩ := geometric_hahn_banach_open hUconv hUopen
    (convex_convexHull ℝ (Set.range A)) hdisj
  let b : X → ℝ := fun _ => β + 1
  have hb : b ∈ U := fun _ => by dsimp [b]; linarith
  have hfne : f ≠ 0 := by
    intro heq
    have h₁ := hfU b hb
    have h₂ := hfC (A (Classical.arbitrary S)) (subset_convexHull ℝ _ (Set.mem_range_self _))
    simp only [heq, zero_apply] at h₁ h₂
    linarith
  have hcoeff : ∀ x, f (Pi.single x 1) ≤ 0 := by
    intro x
    by_contra hn
    have hp : 0 < f (Pi.single x 1) := lt_of_not_ge hn
    obtain ⟨n, hn⟩ := exists_nat_gt ((u - f b) / f (Pi.single x 1))
    have hn := (div_lt_iff₀ hp).mp hn
    have hmem : b + (n : ℝ) • Pi.single x 1 ∈ U := by
      intro y
      change β < b y + (n : ℝ) * Pi.single (M := fun _ : X => ℝ) x (1 : ℝ) y
      have hs : 0 ≤ Pi.single (M := fun _ : X => ℝ) x (1 : ℝ) y := by
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hs
      dsimp [b]
      linarith
    have hh := hfU _ hmem
    rw [map_add, map_smul, smul_eq_mul] at hh
    linarith
  let c : X → ℝ := fun x => -f (Pi.single x 1)
  have hc : ∀ x, 0 ≤ c x := fun x => neg_nonneg.mpr (hcoeff x)
  have hcs : 0 < ∑ x, c x := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hc x)
    intro hz
    have hcz : ∀ x, c x = 0 :=
      fun x => (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hc x)).mp hz.symm x (Finset.mem_univ x)
    apply hfne
    ext v
    rw [dual_apply_eq_sum]
    have hfc : ∀ x, f (Pi.single x 1) = 0 := fun x => neg_eq_zero.mp (hcz x)
    simp [hfc]
  have hbound : ∀ s, (∑ x, c x * A s x) ≤ β * ∑ x, c x := by
    intro s
    have hA := hfC (A s) (subset_convexHull ℝ _ (Set.mem_range_self s))
    by_contra hn
    have hpos : 0 < (∑ x, c x * A s x) - β * ∑ x, c x := by linarith
    let ε := ((∑ x, c x * A s x) - β * ∑ x, c x) / (2 * ∑ x, c x)
    have hε : 0 < ε := div_pos hpos (by positivity)
    have hεU : (fun _ : X => β + ε) ∈ U := fun _ => by linarith
    have hεf := hfU _ hεU
    rw [dual_apply_eq_sum] at hA hεf
    have heqA : (∑ x, A s x * f (Pi.single x 1)) = -(∑ x, c x * A s x) := by
      simp [c, mul_comm]
    have heqε : (∑ x : X, (β + ε) * f (Pi.single x 1)) = -(β + ε) * ∑ x, c x := by
      simp only [c, Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [heqA] at hA
    rw [heqε] at hεf
    have hεeq : ε * (2 * ∑ x, c x) = (∑ x, c x * A s x) - β * ∑ x, c x :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith
  refine ⟨fun x => c x / (∑ y, c y), fun x => div_nonneg (hc x) hcs.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self (ne_of_gt hcs)
  · intro s
    have heq : (∑ x, c x / (∑ y, c y) * A s x) =
        (∑ x, c x * A s x) / (∑ y, c y) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [heq, div_le_iff₀ hcs]
    exact hbound s

/-- Finite minimax, stated only using probabilities on finitely many strategies. -/
theorem hard_weights_of_finite_mixtures {X S : Type*} [Fintype X] [Nonempty X] [Nonempty S]
    (A : S → X → ℝ) (β : ℝ)
    (h : ∀ (m : ℕ) (s : Fin m → S) (w : Fin m → ℝ),
      (∀ j, 0 ≤ w j) → (∑ j, w j) = 1 → ∃ x, (∑ j, w j * A (s j) x) ≤ β) :
    ∃ μ : X → ℝ, (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
      ∀ s, (∑ x, μ x * A s x) ≤ β := by
  classical
  apply hard_weights_of_convexHull A β
  intro v hv
  obtain ⟨I, hI, w, z, hw, hws, hz, hv⟩ := mem_convexHull_iff_exists_fintype.mp hv
  choose s hs using hz
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hwse : (∑ j, w (e j)) = 1 := by
    rw [Equiv.sum_comp e]
    exact hws
  obtain ⟨x, hx⟩ := h (Fintype.card I) (fun j => s (e j)) (fun j => w (e j))
    (fun j => hw (e j)) hwse
  refine ⟨x, ?_⟩
  have hvx : v x = ∑ i, w i * A (s i) x := by
    rw [← hv]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i]
  rw [hvx]
  have heq : (∑ j, w (e j) * A (s (e j)) x) = ∑ i, w i * A (s i) x :=
    Equiv.sum_comp e (fun i => w i * A (s i) x)
  rw [heq] at hx
  exact hx

end Submission.Lib.ForrelationSupport
