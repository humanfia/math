import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology Function

namespace Submission.Obl.root_characteristic_loop_common_access

/-- Increasing left half-planes used to extend an inverse Fatou coordinate. -/
def leftDomain (a : ℝ) (n : ℕ) : Set ℂ := {w | w.re < a + n}

lemma leftDomain_open (a : ℝ) (n : ℕ) : IsOpen (leftDomain a n) :=
  isOpen_lt Complex.continuous_re continuous_const

lemma leftDomain_mono (a : ℝ) {n m : ℕ} (h : n ≤ m) :
    leftDomain a n ⊆ leftDomain a m := by
  intro w hw
  have hn : (n : ℝ) ≤ m := by exact_mod_cast h
  change w.re < a + n at hw
  change w.re < a + m
  linarith

lemma exists_mem_leftDomain (a : ℝ) (w : ℂ) : ∃ n : ℕ, w ∈ leftDomain a n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (w.re - a)
  refine ⟨n, ?_⟩
  change w.re < a + n
  linarith

/-- The extension obtained by translating back `n` times and applying `F` `n` times. -/
def extensionStage (F ψ : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  F^[n] (ψ (w - (n : ℂ)))

lemma extensionStage_succ_eq {F ψ : ℂ → ℂ} {a : ℝ}
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1))
    {n : ℕ} {w : ℂ} (hw : w ∈ leftDomain a n) :
    extensionStage F ψ (n + 1) w = extensionStage F ψ n w := by
  have hm : w - ((n + 1 : ℕ) : ℂ) ∈ leftDomain a 0 := by
    change w.re < a + n at hw
    simp only [leftDomain, mem_ofPred_eq, Complex.sub_re, Complex.natCast_re,
      Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, Complex.add_re, Complex.one_re]
    linarith
  have he : w - ((n + 1 : ℕ) : ℂ) + 1 = w - (n : ℂ) := by
    push_cast
    ring
  simp only [extensionStage, Function.iterate_succ_apply, hshift _ hm, he]

lemma extensionStage_eq_of_le {F ψ : ℂ → ℂ} {a : ℝ}
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1))
    {n m : ℕ} (hnm : n ≤ m) {w : ℂ} (hw : w ∈ leftDomain a n) :
    extensionStage F ψ m w = extensionStage F ψ n w := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
      exact (extensionStage_succ_eq hshift (leftDomain_mono a hnm hw)).trans ih

lemma extensionStage_compatible {F ψ : ℂ → ℂ} {a : ℝ}
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1))
    {n m : ℕ} {w : ℂ} (hn : w ∈ leftDomain a n) (hm : w ∈ leftDomain a m) :
    extensionStage F ψ n w = extensionStage F ψ m w := by
  rcases le_total n m with h | h
  · exact (extensionStage_eq_of_le hshift h hn).symm
  · exact extensionStage_eq_of_le hshift h hm

/-- The entire extension, initially defined by any sufficiently large backward shift. -/
noncomputable def entireExtension (F ψ : ℂ → ℂ) (a : ℝ) (w : ℂ) : ℂ :=
  extensionStage F ψ (Classical.choose (exists_mem_leftDomain a w)) w

lemma entireExtension_eq_stage {F ψ : ℂ → ℂ} {a : ℝ}
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1))
    {n : ℕ} {w : ℂ} (hw : w ∈ leftDomain a n) :
    entireExtension F ψ a w = extensionStage F ψ n w :=
  extensionStage_compatible hshift (Classical.choose_spec (exists_mem_leftDomain a w)) hw

lemma entireExtension_eqOn {F ψ : ℂ → ℂ} {a : ℝ}
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1)) :
    EqOn (entireExtension F ψ a) ψ (leftDomain a 0) := by
  intro w hw
  simpa only [extensionStage, Nat.cast_zero, sub_zero, Function.iterate_zero,
    id_eq] using entireExtension_eq_stage hshift hw

lemma extensionStage_differentiableOn {F ψ : ℂ → ℂ} {a : ℝ}
    (hF : Differentiable ℂ F) (hψ : DifferentiableOn ℂ ψ (leftDomain a 0)) (n : ℕ) :
    DifferentiableOn ℂ (extensionStage F ψ n) (leftDomain a n) := by
  have hm : MapsTo (fun w : ℂ => w - (n : ℂ)) (leftDomain a n) (leftDomain a 0) := by
    intro w hw
    change w.re < a + n at hw
    simp only [leftDomain, mem_ofPred_eq, Complex.sub_re, Complex.natCast_re,
      Nat.cast_zero, add_zero]
    linarith
  exact (hF.iterate n).differentiableOn.comp
    (hψ.comp (differentiable_id.sub_const (n : ℂ)).differentiableOn hm)
    (mapsTo_univ _ _)

lemma entireExtension_differentiable {F ψ : ℂ → ℂ} {a : ℝ}
    (hF : Differentiable ℂ F) (hψ : DifferentiableOn ℂ ψ (leftDomain a 0))
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1)) :
    Differentiable ℂ (entireExtension F ψ a) := by
  intro w
  obtain ⟨n, hn⟩ := exists_mem_leftDomain a w
  have he : entireExtension F ψ a =ᶠ[𝓝 w] extensionStage F ψ n :=
    Filter.mem_of_superset ((leftDomain_open a n).mem_nhds hn)
      (fun _ hx => entireExtension_eq_stage hshift hx)
  exact ((extensionStage_differentiableOn hF hψ n).differentiableAt
    ((leftDomain_open a n).mem_nhds hn)).congr_of_eventuallyEq he

lemma entireExtension_shift {F ψ : ℂ → ℂ} {a : ℝ}
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1)) (w : ℂ) :
    entireExtension F ψ a (w + 1) = F (entireExtension F ψ a w) := by
  obtain ⟨n, hn⟩ := exists_mem_leftDomain a (w + 1)
  have hw : w ∈ leftDomain a n := by
    change (w + 1).re < a + n at hn
    change w.re < a + n
    simp only [Complex.add_re, Complex.one_re] at hn
    linarith
  have hm : w - (n : ℂ) ∈ leftDomain a 0 := by
    change w.re < a + n at hw
    simp only [leftDomain, mem_ofPred_eq, Complex.sub_re, Complex.natCast_re,
      Nat.cast_zero, add_zero]
    linarith
  rw [entireExtension_eq_stage hshift hn, entireExtension_eq_stage hshift hw]
  simp only [extensionStage]
  rw [← Function.iterate_succ_apply' F n, Function.iterate_succ_apply, hshift _ hm]
  congr 2
  ring

lemma entireExtension_add_nat {F ψ : ℂ → ℂ} {a : ℝ}
    (hshift : ∀ w ∈ leftDomain a 0, F (ψ w) = ψ (w + 1)) (w : ℂ) (n : ℕ) :
    entireExtension F ψ a (w + (n : ℂ)) = F^[n] (entireExtension F ψ a w) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, entireExtension_shift hshift,
        ih, Function.iterate_succ_apply']

end Submission.Obl.root_characteristic_loop_common_access
