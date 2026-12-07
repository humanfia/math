import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Convert

open Set

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

variable {X : Type*} (S : Subalgebra ℝ (X → ℝ)) (K : Set X) (τ : X → ℝ)
    (hτ : ∀ x ∈ K, 0 ≤ τ x)

/-- Uniform exponential decay on a set is a real vector space. Rates are
allowed to depend on the element. -/
def exponentialModule : Submodule ℝ S where
  carrier := {f | ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ x ∈ K, |(f : X → ℝ) x| ≤ B*Real.exp (-δ*τ x)}
  zero_mem' := by
    refine ⟨0,1,le_rfl,zero_lt_one,?_⟩
    intro x hx
    simp
  add_mem' := by
    rintro f g ⟨B,δ,hB,hδ,hf⟩ ⟨C,ε,hC,hε,hg⟩
    refine ⟨B+C,min δ ε,add_nonneg hB hC,lt_min hδ hε,?_⟩
    intro x hx
    have h₁ : Real.exp (-δ*τ x) ≤ Real.exp (-(min δ ε)*τ x) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left δ ε,hτ x hx])
    have h₂ : Real.exp (-ε*τ x) ≤ Real.exp (-(min δ ε)*τ x) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right δ ε,hτ x hx])
    change |(f : X → ℝ) x+(g : X → ℝ) x| ≤ _
    refine (abs_add_le _ _).trans ?_
    have hf' := (hf x hx).trans (mul_le_mul_of_nonneg_left h₁ hB)
    have hg' := (hg x hx).trans (mul_le_mul_of_nonneg_left h₂ hC)
    nlinarith
  smul_mem' := by
    rintro a f ⟨B,δ,hB,hδ,hf⟩
    refine ⟨|a| * B,δ,mul_nonneg (abs_nonneg _) hB,hδ,?_⟩
    intro x hx
    change |a*(f : X → ℝ) x| ≤ _
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg _)

lemma mem_exponentialModule {f : S} : f ∈ exponentialModule S K τ hτ ↔
    ∃ B δ : ℝ, 0 ≤ B ∧ 0 < δ ∧ ∀ x ∈ K, |(f : X → ℝ) x| ≤ B*Real.exp (-δ*τ x) :=
  Iff.rfl

lemma exponentialModule_le_bounded {f : S} (hf : f ∈ exponentialModule S K τ hτ) :
    f ∈ cvtBd S K := by
  obtain ⟨B,δ,hB,hδ,hf⟩ := hf
  refine ⟨B,fun x hx => (hf x hx).trans ?_⟩
  have he : Real.exp (-δ*τ x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hτ x hx])
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he hB

/-- Multiplication by a uniformly bounded coefficient preserves exponential decay. -/
lemma bounded_mul_exponential {f g : S} (hf : f ∈ cvtBd S K)
    (hg : g ∈ exponentialModule S K τ hτ) : f*g ∈ exponentialModule S K τ hτ := by
  obtain ⟨C,hf⟩ := hf
  obtain ⟨B,δ,hB,hδ,hg⟩ := hg
  refine ⟨max C 0*B,δ,mul_nonneg (le_max_right _ _) hB,hδ,?_⟩
  intro x hx
  change |(f : X → ℝ) x*(g : X → ℝ) x| ≤ _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul ((hf x hx).trans (le_max_left _ _)) (hg x hx)
    (abs_nonneg _) (le_max_right _ _)

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
