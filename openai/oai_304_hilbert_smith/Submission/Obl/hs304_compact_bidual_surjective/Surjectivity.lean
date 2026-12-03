import Submission.Obl.hs304_compact_bidual_surjective.Haar
import Mathlib.Topology.UrysohnsLemma

/-!
# Surjectivity of evaluation for compact abelian groups

The evaluation image is a compact subgroup of the product of circles. Haar
averages on this subgroup and on its translate by a bidual character coincide:
this holds for compatible circle characters by translation invariance, and
then for every continuous complex function by Stone–Weierstrass. Urysohn's
lemma rules out disjoint cosets, so the bidual character belongs to the image.
-/

namespace Submission.Obl.hs304_compact_bidual_surjective

open Set MeasureTheory TopologicalSpace

noncomputable section

variable {I : Type*}

/-- A coordinate character on a product of circles. -/
def coordinateCharacter (i : I) : PontryaginDual (I → Circle) where
  toFun z := z i
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_apply i

variable (K : Type*) [CommGroup K] [TopologicalSpace K]

/-- Evaluation into the full product of circles indexed by characters. -/
def evaluationMap : K →ₜ* (PontryaginDual K → Circle) where
  toFun k χ := χ k
  map_one' := by funext χ; exact map_one χ
  map_mul' k l := by funext χ; exact map_mul χ k l
  continuous_toFun := continuous_pi fun χ => map_continuous χ

variable {K}

/-- Characters on the product that respect the prescribed bidual value. -/
def compatibleCharacters (ψ : PontryaginDual (PontryaginDual K)) :
    Subgroup (PontryaginDual (PontryaginDual K → Circle)) where
  carrier := {φ | φ (fun χ => ψ χ) = ψ (PontryaginDual.map (evaluationMap K) φ)}
  one_mem' := by simp
  mul_mem' := by
    intro φ θ hφ hθ
    change φ (fun χ => ψ χ) * θ (fun χ => ψ χ) =
      ψ (PontryaginDual.map (evaluationMap K) (φ * θ))
    rw [map_mul, map_mul, hφ, hθ]
  inv_mem' := by
    intro φ hφ
    change (φ (fun χ => ψ χ))⁻¹ = ψ (PontryaginDual.map (evaluationMap K) φ⁻¹)
    rw [map_inv, map_inv, hφ]

theorem coordinate_mem_compatible (ψ : PontryaginDual (PontryaginDual K))
    (χ : PontryaginDual K) : coordinateCharacter χ ∈ compatibleCharacters ψ := by
  change ψ χ = ψ (PontryaginDual.map (evaluationMap K) (coordinateCharacter χ))
  congr 1

theorem compatible_separatesPoints (ψ : PontryaginDual (PontryaginDual K))
    (x y : PontryaginDual K → Circle) (hxy : x ≠ y) :
    ∃ φ : compatibleCharacters ψ,
      (φ : PontryaginDual (PontryaginDual K → Circle)) x ≠
        (φ : PontryaginDual (PontryaginDual K → Circle)) y := by
  obtain ⟨χ, hχ⟩ := Function.ne_iff.mp hxy
  exact ⟨⟨coordinateCharacter χ, coordinate_mem_compatible ψ χ⟩, hχ⟩

variable [IsTopologicalGroup K] [CompactSpace K]

/-- A bidual character belongs to the compact evaluation image. -/
theorem exists_evaluation (ψ : PontryaginDual (PontryaginDual K)) :
    ∃ k : K, evaluationMap K k = fun χ => ψ χ := by
  classical
  let X := PontryaginDual K → Circle
  let e := evaluationMap K
  let y : X := fun χ => ψ χ
  let a : C(K, X) := e.toContinuousMap
  let b : C(K, X) := ⟨fun k => y * e k, continuous_const.mul e.continuous⟩
  let Γ := compatibleCharacters ψ
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let μ : Measure K := Measure.haarMeasure (⊤ : PositiveCompacts K)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have heq : ∀ φ : Γ,
      (∫ k, ((φ : PontryaginDual X) (a k) : ℂ) ∂μ) =
        ∫ k, ((φ : PontryaginDual X) (b k) : ℂ) ∂μ := by
    intro φ
    let α : PontryaginDual K := PontryaginDual.map e (φ : PontryaginDual X)
    have hfactor : (∫ k, ((φ : PontryaginDual X) (b k) : ℂ) ∂μ) =
        ((φ : PontryaginDual X) y : ℂ) * (∫ k, (α k : ℂ) ∂μ) := by
      simp only [b, ContinuousMap.coe_mk, map_mul, Circle.coe_mul, integral_const_mul]
      rfl
    change (∫ k, (α k : ℂ) ∂μ) = _
    rw [hfactor]
    by_cases hα : α = 1
    · have hy : (φ : PontryaginDual X) y = 1 := by
        calc
          (φ : PontryaginDual X) y = ψ α := φ.property
          _ = 1 := by rw [hα, map_one]
      rw [hy, Circle.coe_one, one_mul]
    · rw [integral_character_eq_zero α hα, mul_zero]
  have havg (f : C(X, ℂ)) : (∫ k, f (a k) ∂μ) = ∫ k, f (b k) ∂μ :=
    integral_comp_eq_of_characters μ a b Γ (compatible_separatesPoints ψ) heq f
  by_contra hnot
  have hy : y ∉ range e := hnot
  have hA : IsClosed (range a) := (isCompact_range a.continuous).isClosed
  have hB : IsClosed (range b) := (isCompact_range b.continuous).isClosed
  have hd : Disjoint (range a) (range b) := by
    rw [Set.disjoint_left]
    rintro z ⟨k, rfl⟩ ⟨l, hl⟩
    apply hy
    refine ⟨k * l⁻¹, ?_⟩
    change y * e l = e k at hl
    rw [map_mul, map_inv, ← hl]
    simp [mul_assoc]
  obtain ⟨f, hfA, hfB, _⟩ := exists_continuous_zero_one_of_isClosed hA hB hd
  let F : C(X, ℂ) := ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hiA : (∫ k, F (a k) ∂μ) = 0 := by
    apply integral_eq_const
    apply Filter.Eventually.of_forall
    intro k
    change (f (a k) : ℂ) = 0
    rw [hfA (mem_range_self k)]
    rfl
  have hiB : (∫ k, F (b k) ∂μ) = 1 := by
    apply integral_eq_const
    apply Filter.Eventually.of_forall
    intro k
    change (f (b k) : ℂ) = 1
    rw [hfB (mem_range_self k)]
    rfl
  exact zero_ne_one (hiA.symm.trans ((havg F).trans hiB))

end

end Submission.Obl.hs304_compact_bidual_surjective
