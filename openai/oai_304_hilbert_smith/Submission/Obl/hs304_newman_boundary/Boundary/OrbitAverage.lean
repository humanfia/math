-- HS port (seed package oai_304_hilbert_smith, 2026-10-19). Source: our own LOT tree
-- hilbert_smith_padic_dimension_three, lib 73afa41051ce, obligation o009 `newman_boundary_setup` (accepted at 7765fbf302ed),
-- file Submission/Obl/newman_boundary_setup/OrbitAverage.lean. Proved there under the same toolchain and pins (Lean v4.35.0-rc3,
-- Mathlib 5e0c4e5, lean-pool e9d53e9c). Changes: names and module paths renamed
-- Submission.Obl.* -> Submission.Seed.HSPort.*, Submission.Seed.HilbertSmith ->
-- Submission.Seed.HSPort.HilbertSmith, Submission.<obligation> ->
-- Submission.Seed.HSPort.<obligation>; nothing else. Authors: the LOT sessions of that
-- tree (<team>); license: ours.
-- Dimension-generic adaptation of Submission.Seed.HSPort.newman_boundary_setup.OrbitAverage
-- from Submission/Seed/HSPort/newman_boundary_setup/OrbitAverage.lean.
import Submission.Obl.hs304_newman_boundary.Boundary.MaximalBall

open Set Metric Topology
open scoped BigOperators

namespace Submission.Obl.hs304_newman_boundary.Boundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The average of a periodic orbit agrees with coordinates on the fixed locus;
if the moved locus is inside the unit ball, so is its average. -/
theorem orbit_average (A : Set E) (g : A ≃ₜ A) (n : ℕ) (hn : 0 < n)
    (hperiod : (g : A → A)^[n] = id)
    (houter : ∀ x : A, 1 ≤ ‖(x : E)‖ → g x = x) :
    ∃ f : A → E, Continuous f ∧ (∀ x, f (g x) = f x) ∧
      (∀ x, g x = x → f x = (x : E)) ∧
      (∀ x, g x ≠ x → ‖f x‖ < 1) ∧
      (∀ z : A, 1 ≤ ‖(z : E)‖ → ∀ x, f x = f z → x = z) := by
  classical
  let f : A → E := birkhoffAverage ℝ g Subtype.val n
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcont : Continuous f := by
    have hs : Continuous (fun x : A =>
        ∑ i ∈ Finset.range n, ((g : A → A)^[i] x : E)) :=
      continuous_finsetSum _ fun i _ =>
        continuous_subtype_val.comp (g.continuous.iterate i)
    change Continuous (fun x : A => (n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, ((g : A → A)^[i] x : E))
    convert! hs.const_smul (n : ℝ)⁻¹ using 1
  have hinv : ∀ x, f (g x) = f x := by
    intro x
    apply sub_eq_zero.mp
    simpa only [hperiod, id_eq, sub_self, smul_zero] using
      birkhoffAverage_apply_sub_birkhoffAverage (R := ℝ) g Subtype.val n x
  have hfixed : ∀ x, g x = x → f x = (x : E) := by
    intro x hx
    exact Function.IsFixedPt.birkhoffAverage_eq ℝ hx Subtype.val hnR.ne'
  have hsmall : ∀ x, g x ≠ x → ‖f x‖ < 1 := by
    intro x hx
    have hi : ∀ i : ℕ, ‖((g : A → A)^[i] x : E)‖ < 1 := by
      intro i
      by_contra! hi
      have hfix := houter _ hi
      apply hx
      apply g.injective.iterate i
      exact (Function.Commute.iterate_self (g : A → A) i x).trans hfix
    have hsum : ‖∑ i ∈ Finset.range n, ((g : A → A)^[i] x : E)‖ < (n : ℝ) := by
      calc
        _ ≤ ∑ i ∈ Finset.range n, ‖((g : A → A)^[i] x : E)‖ := norm_sum_le _ _
        _ < ∑ _i ∈ Finset.range n, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn⟩ (fun i _ => hi i)
        _ = n := by simp
    change ‖(n : ℝ)⁻¹ • _‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnR)]
    rw [← div_eq_inv_mul, div_lt_one hnR]
    exact hsum
  refine ⟨f, hcont, hinv, hfixed, hsmall, ?_⟩
  intro z hz x hx
  have hfz := hfixed z (houter z hz)
  have hxfix : g x = x := by
    by_contra hxm
    have := hsmall x hxm
    rw [hx, hfz] at this
    exact (not_lt_of_ge hz) this
  exact Subtype.ext ((hfixed x hxfix).symm.trans (hx.trans hfz))

end Submission.Obl.hs304_newman_boundary.Boundary
