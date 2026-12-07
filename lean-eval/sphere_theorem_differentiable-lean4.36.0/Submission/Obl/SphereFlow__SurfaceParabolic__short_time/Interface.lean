import Mathlib

/-!
# Interface for the short-time existence proof

The proof of `Submission.SphereFlow.SurfaceParabolic.short_time` is split into

* a metric-free *analytic core* `ACT`: short-time existence of a smooth solution of
  `w_t = k + exp (-2 w) (L w - K)` on a compact space with a finite smooth atlas by open subsets
  of `ℝ²`, where `L` is a second-order elliptic operator given chartwise by smooth coefficients;
* a *geometric layer*, which builds such an atlas and operator from the surface, the metric and
  the Levi-Civita connection, and identifies the frozen orthonormal-frame expression with `L - K`.

This file only fixes the shared definitions and the statement `ACT`.
-/

open Set Filter Topology
open scoped ContDiff

universe u

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- The model plane. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The standard basis vectors of `R2`. -/
noncomputable abbrev eb (j : Fin 2) : R2 := EuclideanSpace.single j 1

/-- A finite smooth atlas of a space by open subsets of `R2`, together with a quadratic
partition of unity `∑ σ i ^ 2 = 1` subordinate to it. -/
structure Atlas (M : Type*) [TopologicalSpace M] where
  /-- The index type of the charts. -/
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  /-- The charts. -/
  ch : ι → OpenPartialHomeomorph M R2
  /-- Smooth transition maps. -/
  trans_smooth : ∀ i j, ContDiffOn ℝ ∞ (ch j ∘ (ch i).symm)
    ((ch i).target ∩ (ch i).symm ⁻¹' (ch j).source)
  /-- The partition functions. -/
  σ : ι → M → ℝ
  σ_smooth : ∀ i j, ContDiffOn ℝ ∞ (σ j ∘ (ch i).symm) (ch i).target
  σ_supp : ∀ i, tsupport (σ i) ⊆ (ch i).source
  σ_nonneg : ∀ i x, 0 ≤ σ i x
  σ_sum : ∀ x, ∑ i, σ i x ^ 2 = 1

scoped instance {M : Type*} [TopologicalSpace M] (A : Atlas M) : Fintype A.ι := A.instFintype
scoped instance {M : Type*} [TopologicalSpace M] (A : Atlas M) : DecidableEq A.ι := A.instDecEq

variable {M : Type*} [TopologicalSpace M]

/-- Smoothness of a real function, read in every chart of the atlas. -/
def Atlas.Smooth (A : Atlas M) (f : M → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (f ∘ (A.ch i).symm) (A.ch i).target

/-- A second-order elliptic operator, given in every chart `i` by smooth coefficients
`a i z j l` (second order) and `b i z j` (first order) on the chart target. -/
structure EllOp (A : Atlas M) where
  a : A.ι → R2 → Fin 2 → Fin 2 → ℝ
  b : A.ι → R2 → Fin 2 → ℝ
  a_smooth : ∀ i j l, ContDiffOn ℝ ∞ (fun z => a i z j l) (A.ch i).target
  b_smooth : ∀ i j, ContDiffOn ℝ ∞ (fun z => b i z j) (A.ch i).target
  a_symm : ∀ i z j l, a i z j l = a i z l j
  a_pos : ∀ i, ∀ z ∈ (A.ch i).target, ∀ ξ : Fin 2 → ℝ, ξ ≠ 0 →
    0 < ∑ j, ∑ l, a i z j l * ξ j * ξ l

namespace EllOp

variable {A : Atlas M}

/-- The operator read in chart `i` at the point `x` (meaningful for `x` in the chart source). -/
noncomputable def loc (P : EllOp A) (i : A.ι) (f : M → ℝ) (x : M) : ℝ :=
  ∑ j, ∑ l, P.a i (A.ch i x) j l *
      fderiv ℝ (fun y => fderiv ℝ (f ∘ (A.ch i).symm) y (eb l)) (A.ch i x) (eb j) +
    ∑ j, P.b i (A.ch i x) j * fderiv ℝ (f ∘ (A.ch i).symm) (A.ch i x) (eb j)

/-- The chartwise expressions agree on overlaps, for smooth functions. -/
def Compatible (P : EllOp A) : Prop :=
  ∀ f : M → ℝ, A.Smooth f → ∀ i i', ∀ x ∈ (A.ch i).source ∩ (A.ch i').source,
    P.loc i f x = P.loc i' f x

/-- The global operator, glued with the partition of unity. -/
noncomputable def op (P : EllOp A) (f : M → ℝ) (x : M) : ℝ :=
  ∑ i, A.σ i x ^ 2 * P.loc i f x

end EllOp

/-- The analytic core: short-time existence of a solution of `w_t = k + e^{-2w} (L w - K)`,
smooth up to the initial time, on a compact space with a finite smooth `ℝ²`-atlas. -/
def ACT : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M) (P : EllOp A),
    P.Compatible → ∀ K : M → ℝ, A.Smooth K → ∀ (k : ℝ) (φ : M → ℝ), A.Smooth φ →
    ∃ T > (0 : ℝ), ∃ w : ℝ → M → ℝ, (∀ x, w 0 x = φ x) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × R2 => w p.1 ((A.ch i).symm p.2))
        (Set.Ico 0 T ×ˢ (A.ch i).target)) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x, HasDerivAt (fun s => w s x)
        (k + Real.exp (-2 * w t x) * (P.op (w t) x - K x)) t)

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
