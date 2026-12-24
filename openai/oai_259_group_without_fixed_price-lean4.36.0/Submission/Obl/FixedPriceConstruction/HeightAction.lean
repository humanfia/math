import Mathlib.Probability.Distributions.Uniform
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import ChallengeDeps
import Submission.Obl.FixedPriceConstruction.Bernoulli

namespace Submission.Obl.FixedPriceConstruction

open MeasureTheory Set

noncomputable def uniformHeightMeasure (M : ℕ) [NeZero M] : Measure (ZMod M) :=
  Measure.uniformOfFinset Finset.univ

theorem uniformHeight_probability (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (uniformHeightMeasure M) := by
  constructor
  rw [uniformHeightMeasure, Measure.uniformOfFinset_apply]
  simp [ENNReal.div_self, NeZero.ne M]

@[simp] theorem uniformHeight_singleton (M : ℕ) [NeZero M] (a : ZMod M) :
    uniformHeightMeasure M {a} = (M : ENNReal)⁻¹ := by
  rw [uniformHeightMeasure, Measure.uniformOfFinset_apply]
  simp [one_div]
  have h : (Finset.univ.filter (fun x : ZMod M => x = a)) = {a} := by
    ext x
    simp
  rw [h]
  simp [one_div]

theorem uniformHeight_add (M : ℕ) [NeZero M] (c : ZMod M) :
    MeasurePreserving (fun r : ZMod M => r + c)
      (uniformHeightMeasure M) (uniformHeightMeasure M) := by
  refine ⟨by fun_prop, ?_⟩
  apply Measure.ext_of_singleton
  intro r
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton r)]
  have hs : (fun s : ZMod M => s + c) ⁻¹' {r} = {r - c} := by
    ext s
    simp only [mem_preimage, mem_singleton_iff, eq_sub_iff_add_eq]
  rw [hs]
  simp

variable (Γ : Type*) [Group Γ]

/-- Bernoulli shift with a finite height coordinate. Right translation increases height. -/
abbrev finiteHeightAction (χ : Γ →* Multiplicative ℤ) (M : ℕ) :
    MulAction Γ ((Γ → unitInterval) × ZMod M) where
  smul g x := ((bernoulliAction Γ).smul g x.1, x.2 - ((Multiplicative.toAdd (χ g) : ℤ) : ZMod M))
  one_smul x := by
    apply Prod.ext
    · exact (bernoulliAction Γ).one_smul x.1
    · change x.2 - ((Multiplicative.toAdd (χ 1) : ℤ) : ZMod M) = x.2
      simp
  mul_smul g h x := by
    apply Prod.ext
    · exact (bernoulliAction Γ).mul_smul g h x.1
    · change x.2 - ((Multiplicative.toAdd (χ (g * h)) : ℤ) : ZMod M) =
        x.2 - ((Multiplicative.toAdd (χ h) : ℤ) : ZMod M) - ((Multiplicative.toAdd (χ g) : ℤ) : ZMod M)
      simp only [map_mul, toAdd_mul, Int.cast_add]
      abel

noncomputable def finiteHeightMeasure (M : ℕ) [NeZero M] :
    Measure ((Γ → unitInterval) × ZMod M) :=
  (bernoulliMeasure Γ).prod (uniformHeightMeasure M)

omit [Group Γ] in
theorem finiteHeight_probability (M : ℕ) [NeZero M] :
    IsProbabilityMeasure (finiteHeightMeasure Γ M) := by
  let _ := bernoulli_probability Γ
  let _ := uniformHeight_probability M
  unfold finiteHeightMeasure
  infer_instance

section

variable (χ : Γ →* Multiplicative ℤ) (M : ℕ) [NeZero M]

local instance : IsProbabilityMeasure (bernoulliMeasure Γ) := bernoulli_probability Γ
local instance : IsProbabilityMeasure (uniformHeightMeasure M) := uniformHeight_probability M

omit [NeZero M] in
@[simp] theorem finiteHeight_smul_fst (g : Γ) (x : (Γ → unitInterval) × ZMod M) (h : Γ) :
    ((finiteHeightAction Γ χ M).smul g x).1 h = x.1 (g⁻¹ * h) := rfl

omit [NeZero M] in
@[simp] theorem finiteHeight_smul_snd (g : Γ) (x : (Γ → unitInterval) × ZMod M) :
    ((finiteHeightAction Γ χ M).smul g x).2 = x.2 - ((Multiplicative.toAdd (χ g) : ℤ) : ZMod M) := rfl

theorem finiteHeight_pmp :
    let _ := finiteHeightAction Γ χ M
    FixedPrice.IsPMPAction Γ (finiteHeightMeasure Γ M) := by
  let _ := finiteHeightAction Γ χ M
  dsimp only
  intro g
  have hp := (bernoulli_pmp Γ g).prod
    (uniformHeight_add M (-((Multiplicative.toAdd (χ g) : ℤ) : ZMod M)))
  have hf : (fun x : ((Γ → unitInterval) × ZMod M) => g • x) =
      Prod.map ((bernoulliAction Γ).smul g)
        (fun r : ZMod M => r + -((Multiplicative.toAdd (χ g) : ℤ) : ZMod M)) := by
    funext x
    apply Prod.ext
    · rfl
    · exact sub_eq_add_neg _ _
  rw [hf]
  exact hp

omit χ [Group Γ] in
theorem finiteHeight_fst_preserving :
    MeasurePreserving (Prod.fst : ((Γ → unitInterval) × ZMod M) → (Γ → unitInterval))
      (finiteHeightMeasure Γ M) (bernoulliMeasure Γ) := measurePreserving_fst

theorem finiteHeight_free [Countable Γ] :
    let _ := finiteHeightAction Γ χ M
    FixedPrice.IsEssentiallyFree Γ (finiteHeightMeasure Γ M) := by
  let _ := finiteHeightAction Γ χ M
  dsimp only
  have hb := (finiteHeight_fst_preserving Γ M).quasiMeasurePreserving.ae (bernoulli_free Γ)
  filter_upwards [hb] with x hx
  intro g hg
  exact hx g (congrArg Prod.fst hg)

omit χ [Group Γ] in
theorem finiteHeight_fibers (S : Finset (ZMod M)) :
    finiteHeightMeasure Γ M {x | x.2 ∈ S} = (S.card : ENNReal) / M := by
  have hs : ({x : ((Γ → unitInterval) × ZMod M) | x.2 ∈ S} : Set _) =
      Set.univ ×ˢ (S : Set (ZMod M)) := by ext x; simp
  rw [hs, finiteHeightMeasure, Measure.prod_prod]
  simp only [measure_univ, one_mul, uniformHeightMeasure]
  rw [Measure.uniformOfFinset_apply]
  simp

end

end Submission.Obl.FixedPriceConstruction

namespace Submission.Obl.FixedPriceConstruction

/-- The finite-height extension, with the closed interface used in the construction. -/
theorem exists_height_extension :
    ∀ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (χ : Γ →* Multiplicative ℤ)
      (μ : MeasureTheory.Measure (Γ → unitInterval)) (_ : MeasureTheory.IsProbabilityMeasure μ)
      (_ : MulAction Γ (Γ → unitInterval)),
      μ = MeasureTheory.Measure.infinitePi
        (fun _ : Γ => (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) →
      (∀ (g : Γ) (x : Γ → unitInterval) (h : Γ), (g • x) h = x (g⁻¹ * h)) →
      FixedPrice.IsPMPAction Γ μ → FixedPrice.IsEssentiallyFree Γ μ →
      ∀ M : ℕ, 100 < M →
      ∃ (ν : MeasureTheory.Measure ((Γ → unitInterval) × ZMod M))
        (_ : MeasureTheory.IsProbabilityMeasure ν) (_ : MulAction Γ ((Γ → unitInterval) × ZMod M)),
        StandardBorelSpace ((Γ → unitInterval) × ZMod M) ∧
        MeasureTheory.Measure.map (fun z : (Γ → unitInterval) × ZMod M => z.1) ν = μ ∧
        (∀ (g : Γ) (z : (Γ → unitInterval) × ZMod M) (h : Γ),
          (g • z).1 h = z.1 (g⁻¹ * h)) ∧
        (∀ (g : Γ) (z : (Γ → unitInterval) × ZMod M),
          (g • z).2 = z.2 - ((Multiplicative.toAdd (χ g) : ℤ) : ZMod M)) ∧
        (∀ s : Finset (ZMod M), ν {z : (Γ → unitInterval) × ZMod M | z.2 ∈ s} =
          ENNReal.ofReal ((s.card : ℝ) / (M : ℝ))) ∧
        FixedPrice.IsPMPAction Γ ν ∧ FixedPrice.IsEssentiallyFree Γ ν := by
  intro Γ hΓ hcount χ μ hprob hact hμ _ _ _ M hM
  let _ := hΓ
  let _ := hcount
  let _ : NeZero M := ⟨by omega⟩
  let _ := finiteHeightAction Γ χ M
  refine ⟨finiteHeightMeasure Γ M, finiteHeight_probability Γ M, finiteHeightAction Γ χ M,
    inferInstance, ?_, (fun _ _ _ => rfl), (fun _ _ => rfl), ?_,
    finiteHeight_pmp Γ χ M, finiteHeight_free Γ χ M⟩
  · exact (finiteHeight_fst_preserving Γ M).map_eq.trans hμ.symm
  · intro s
    rw [finiteHeight_fibers]
    simp [ENNReal.ofReal_div_of_pos, show (0 : ℝ) < M by exact_mod_cast (by omega : 0 < M)]

end Submission.Obl.FixedPriceConstruction
