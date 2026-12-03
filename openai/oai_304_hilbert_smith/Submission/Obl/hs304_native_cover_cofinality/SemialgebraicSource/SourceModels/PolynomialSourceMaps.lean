-- Adapted from LOT tree oai_304_hilbert_smith, obligation o194, session x0692,
-- commit 82d9ccc9b6cdf264ed30d48474226111fc67ce75, file Submission/Obl/hs304_geometric_pole_rows/SemialgebraicSource/SourceModels/PolynomialSourceMaps.lean.
-- Earlier source attribution is preserved below.
-- Adapted from this LOT tree oai_304_hilbert_smith, obligation o173, session x0756,
-- commit db2b3e7, file Submission/Obl/hs304_semialgebraic_sphere_comparison/SourceModels/PolynomialSourceMaps.lean.
-- Existing source credits, including x0610 source-model provenance, are retained below.
-- Adapted from LOT tree oai_304_hilbert_smith, obligation o165, session x0610,
-- commit 7f573f3, file Submission/Obl/hs304_concrete_sphere_lattice/PolynomialSourceMaps.lean.
-- Original attribution comments, where present, are retained below.
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.PolyhedralRescale
import Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels.HalfspaceNormalization
import Mathlib.Analysis.Convex.GaugeRescale

set_option autoImplicit false

namespace Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels

open Set MvPolynomial
open Submission.Lib.HS304SphereWittInputs
open Submission.Obl.hs304_simplex_dual_semialgebraic_image

noncomputable section

/-- Change the source coordinates of a graph formula and retain its target
coordinates. -/
def mapSourceCoordinates {m n : ℕ} {σ : Type}
    (f : (Fin m → ℝ) → (Fin n → ℝ)) (x : (Fin m ⊕ σ) → ℝ) : (Fin n ⊕ σ) → ℝ :=
  Sum.elim (f (fun k => x (Sum.inl k))) (fun k => x (Sum.inr k))

/-- A source parametrization preserves every literal polynomial graph
predicate, with an arbitrary family of target coordinates. -/
def PreservesPolynomialGraphs {m n : ℕ} (f : (Fin m → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (σ : Type) (s : Set ((Fin n ⊕ σ) → ℝ)), PolynomialSet (Fin n ⊕ σ) s →
    PolynomialSet (Fin m ⊕ σ) ((mapSourceCoordinates f) ⁻¹' s)

theorem preservesPolynomialGraphs_comp {m n p : ℕ}
    {f : (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin p → ℝ)}
    (hf : PreservesPolynomialGraphs f) (hg : PreservesPolynomialGraphs g) :
    PreservesPolynomialGraphs (g ∘ f) := by
  intro σ s hs
  exact hf σ _ (hg σ s hs)

theorem preservesPolynomialGraphs_affine {m n : ℕ}
    (f : (Fin m → ℝ) →ᵃ[ℝ] (Fin n → ℝ)) : PreservesPolynomialGraphs f := by
  intro σ s hs
  choose p hp using (fun i : Fin n => PolynomialSets.affine_polynomial
    ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp f))
  let q : (Fin n ⊕ σ) → MvPolynomial (Fin m ⊕ σ) ℝ :=
    Sum.elim (fun i => MvPolynomial.rename Sum.inl (p i)) (fun k => X (Sum.inr k))
  have hq : ∀ x, mapSourceCoordinates f x = (fun k => MvPolynomial.eval x (q k)) := by
    intro x
    funext k
    cases k with
    | inl i =>
        simp only [mapSourceCoordinates, Sum.elim_inl, q, MvPolynomial.eval_rename,
          Function.comp_def, hp, AffineMap.comp_apply, LinearMap.coe_toAffineMap,
          LinearMap.proj_apply]
    | inr i => simp only [mapSourceCoordinates, q, Sum.elim_inr, MvPolynomial.eval_X]
  convert PolynomialSets.preimage q hs using 1
  ext x
  rw [Set.mem_preimage, Set.mem_preimage, ← hq]

/-- This applies to the ACTUAL Mathlib gauge rescale map of two finite
halfspace bodies, before or after it is bundled as a homeomorphism. -/
theorem preservesPolynomialGraphs_gaugeRescale {ι κ : Type} [Fintype ι] [Fintype κ]
    {n : ℕ} (a : ι → (Fin n → ℝ) →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (b : κ → (Fin n → ℝ) →ₗ[ℝ] ℝ) (d : κ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, 0 ≤ d i)
    (hS : Absorbent ℝ {x : Fin n → ℝ | ∀ i, a i x ≤ c i})
    (hT : Absorbent ℝ {x : Fin n → ℝ | ∀ i, b i x ≤ d i}) :
    PreservesPolynomialGraphs
      (gaugeRescale {x : Fin n → ℝ | ∀ i, a i x ≤ c i}
        {x : Fin n → ℝ | ∀ i, b i x ≤ d i}) := by
  intro σ s hs
  have h := polynomialSet_polyhedralRescaleLeft_preimage
    (fun i => (c i)⁻¹ • a i) (fun i => (d i)⁻¹ • b i) hs
  convert h using 1
  ext x
  apply Iff.of_eq
  apply congrArg (fun y => y ∈ s)
  funext k
  cases k with
  | inl k =>
      simp only [mapSourceCoordinates, polyhedralRescaleLeft, Sum.elim_inl, gaugeRescale,
        gauge_halfspace_normalization a c hc hS, gauge_halfspace_normalization b d hd hT,
        Pi.smul_apply, smul_eq_mul]
  | inr k => rfl

end

end Submission.Obl.hs304_native_cover_cofinality.SemialgebraicSource.SourceModels
