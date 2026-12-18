import Submission.Obl.Clifford__collarJetBounds.CollarMax.Calculus
import Submission.Obl.Clifford__collarJetBounds.Collar.Energy

/-! # Pointwise Bernstein estimate at a one-sided maximum -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordSamples Filter Set
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
open Submission.Lib.CliffordCollarForm
namespace Submission.Obl.Clifford__collarJetBounds.CollarMax
open Submission.Lib
open Submission.Obl.Clifford__collarJetBounds.Collar
variable {V F G : Profile} {p : Point} {n : ℕ} {A : Form} {b : ℝ}


theorem energy_compares (h : ContDiffAt ℝ ∞ V p) (n : ℕ) {c : ℝ}
    (hc : 1 + (words n).card ≤ c) (hc' : ((6:ℝ)^n)^2 ≤ c) :
    Compares n V p (energy n V p) c := by
  have h₁ := energy_one n V p
  have h₂ : 1 ≤ c := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hc
  refine ⟨⟨one_le_mul_of_one_le_of_one_le h₂ h₁,fun j hj =>
    (energy_controls h hj).trans (mul_le_mul_of_nonneg_right hc' (zero_le_one.trans h₁))⟩,?_⟩
  intro M hM
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hM.1))
  rw [add_mul,one_mul,← nsmul_eq_mul,← Finset.sum_const]
  refine add_le_add hM.1 (Finset.sum_le_sum fun w hw => ?_)
  have hs := norm_word h w 0
  rw [norm_iteratedFDeriv_zero,zero_add] at hs
  have hh := pow_le_pow_left₀ (norm_nonneg _) hs 2
  rw [Real.norm_eq_abs,sq_abs] at hh
  exact hh.trans (hM.2 _ (mem_words.mp hw))

/-- The cross term is estimated at a scale chosen so the gradient energies cancel. -/
theorem squares (s : Finset Word) (f g : Word → ℝ) (C : ℝ) :
    0 ≤ C^2 * (∑ w ∈ s, f w ^ 2) + 4*C * (∑ w ∈ s, f w * g w) +
        4 * (∑ w ∈ s, g w ^ 2) := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_nonneg fun w _ => by
    convert sq_nonneg (C * f w + 2 * g w) using 1
    ring

theorem combine {a d C T D E R L : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hc : 1 ≤ C) (hb : 1 ≤ b * C) (he : 1 ≤ E) (hr : R ≤ C)
    (hs : 0 ≤ C^2 * (E - 1) + 4*C*T + 4*L)
    (hl : L ≤ C * (E + D))
    (hm : 2 * (T + D) + (b * d - 2 * a * R) ≤ 0) :
    d ≤ (2*C^2 + 2*C) * (1 + a + E) := by
  have hC := zero_le_one.trans hc
  have hE := zero_le_one.trans he
  linarith only [hs,hl,mul_le_mul_of_nonneg_left hm hC,mul_le_mul_of_nonneg_left hb hd,
    mul_le_mul_of_nonneg_left hr (mul_nonneg hC ha),sq_nonneg C,
    mul_nonneg (sq_nonneg C) hE,hC,mul_nonneg hC ha]

theorem contact (h : ContDiffAt ℝ ∞ V p) (hp : p ∈ half)
    {C : ℝ} (hc : 1 ≤ C) (he : Estimate n C V p) (x : X) :
    ContactBound x (2*C^2 + 2*C) (energy n V) p := by
  obtain ⟨A,b,hA,hz,ht,hb,hl⟩ := he
  have hb' : 0 ≤ b := by
    by_contra! hn
    linarith only [hb,mul_nonpos_of_nonpos_of_nonneg hn.le (zero_le_one.trans hc)]
  rw [Fintype.sum_option] at ht
  have hr : (∑ i : Idx, A (some i) (some i)) ≤ C :=
    (le_add_of_nonneg_left hA.diag_nonneg).trans ht
  intro a d ha hd hm
  have hpen : ContDiffAt ℝ ∞ (penalty x a d) p := by delta penalty dot; fun_prop
  have hmax : op A b (energy n V + penalty x a d) p ≤ 0 := op_max ((energy_smooth h n).add hpen) hp hm hA hz hb'
  rw [op_add (energy_smooth h n) hpen,op_penalty,op_energy h] at hmax
  refine combine ha hd hc hb (energy_one n V p) hr ?_ hl hmax
  delta energy
  rw [add_sub_cancel_left]
  exact squares (words n) (fun w => partials V w p) (fun w => op A b (partials V w) p) C

theorem bernstein (n : ℕ) (C : ℝ) (x : X) (hc : 1 ≤ C) :
    ∃ K c : ℝ, 1 ≤ c ∧ 0 ≤ K ∧ ∀ (V : Profile) (p : Point), ContDiffAt ℝ ∞ V p →
      p ∈ half → Estimate n C V p → ContinuousAt (energy n V) p ∧
        Compares n V p (energy n V p) c ∧ ContactBound x K (energy n V) p := by
  have hC := zero_le_one.trans hc
  refine ⟨2*C^2 + 2*C, max (1 + (words n).card : ℝ) ((6^n)^2), ?_, by positivity,
    fun _ _ h hp he => ⟨(energy_smooth h n).continuousAt,
      energy_compares h n (le_max_left _ _) (le_max_right _ _),contact h hp hc he x⟩⟩
  exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_max_left _ _)

end Submission.Obl.Clifford__collarJetBounds.CollarMax
