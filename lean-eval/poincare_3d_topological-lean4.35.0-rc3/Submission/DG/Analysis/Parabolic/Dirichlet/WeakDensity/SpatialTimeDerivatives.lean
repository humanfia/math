-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/WeightedGradientSource.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/WeightedDivergenceSource.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialUniqueness.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/Restriction.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/Extension.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityTimeDerivative.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityRegularity.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityTimeRegularity.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityGradientEquation.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/SpatialDerivatives.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/SpatialTimeDerivatives.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Euclidean.WeakPartialTree.SmoothFiniteSource
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative
import Submission.DG.Analysis.Integration.Lp.Product
import Submission.DG.Analysis.Sobolev.Euclidean.WeakPartialTree
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletChartMassPairing
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletChartSourceIdentification
import Submission.DG.Analysis.Parabolic.TimeSobolev.TimeWeakDual
import Submission.DG.Analysis.Parabolic.WeakEquationTensor
import Submission.DG.Analysis.Sobolev.WeakDerivativeWeight
import Submission.DG.Analysis.Parabolic.Dirichlet.LocalSecondDerivative
import Submission.DG.Analysis.Parabolic.Dirichlet.CutoffScalarSource
import Submission.DG.Analysis.Integration.Lp.Pairing
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Submission.DG.Analysis.Sobolev.Euclidean.DivergenceForm
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Commutation
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivativeProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/WeightedGradientSource.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_of_weighted_gradient_source
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {I T : Set ℝ} (hI : IsOpen I) (hT : IsCompact T) (hTI : T ⊆ I)
    {O Ω : Set E} (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩO : closure Ω ⊆ O) (m : ℕ)
    (ρ : ℝ × E → ℝ) (A : Fin d → Fin d → ℝ × E → ℝ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (I ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (I ×ˢ O))
    (V F R : ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (S : Fin d → Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (hV : ∀ n, n < m + 2 → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => V (n + 1) (Fin.cons i α) (t, x))
        (fun x => V n α (t, x)) Ω)
    (hF : ∀ n, n < m + 1 → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => F (n + 1) (Fin.cons i α) (t, x))
        (fun x => F n α (t, x)) Ω)
    (hR : ∀ n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => R (n + 1) (Fin.cons i α) (t, x))
        (fun x => R n α (t, x)) Ω)
    (hS :
      let e : Fin 0 → Fin d := fun i => Fin.elim0 i
      ∀ k, S k =ᵐ[(volume.restrict T).prod (volume.restrict Ω)] fun q =>
        F 1 (Fin.cons k e) q +
          (∑ i, ∑ j, (fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1) *
            V 2 (Fin.cons j (Fin.cons i e)) q +
            fderiv ℝ (fun w => fderiv ℝ (A i j) w (0, EuclideanSpace.single k 1)) q
              (0, EuclideanSpace.single j 1) * V 1 (Fin.cons i e) q)) -
          (fderiv ℝ ρ q (0, EuclideanSpace.single k 1) * R 0 e q +
            fderiv ℝ (fun w => fderiv ℝ ρ w (0, EuclideanSpace.single k 1)) q (1, 0) *
              V 0 e q)) :
    ∃ W : Fin d → ∀ n : ℕ, (Fin n → Fin d) →
        Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)),
      (∀ k, W k 0 (fun i => Fin.elim0 i) = S k) ∧
        ∀ k n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => W k (n + 1) (Fin.cons i α) (t, x))
            (fun x => W k n α (t, x)) Ω := by
  classical
  let ν := (volume.restrict T).prod (volume.restrict Ω)
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  let B := fun k i j (q : ℝ × E) => fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1)
  let C := fun k i j (q : ℝ × E) => fderiv ℝ (B k i j) q (0, EuclideanSpace.single j 1)
  let r := fun k (q : ℝ × E) => fderiv ℝ ρ q (0, EuclideanSpace.single k 1)
  let s := fun k (q : ℝ × E) => fderiv ℝ (r k) q (1, 0)
  have hd (f : ℝ × E → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (I ×ˢ O)) (v : ℝ × E) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ f q v) (I ×ˢ O) :=
    (hf.fderiv_of_isOpen (hI.prod hO) (by simp)).clm_apply contDiffOn_const
  have hB (k i j) : ContDiffOn ℝ (⊤ : ℕ∞) (B k i j) (I ×ˢ O) := hd _ (hA i j) _
  have hC (k i j) : ContDiffOn ℝ (⊤ : ℕ∞) (C k i j) (I ×ˢ O) := hd _ (hB k i j) _
  have hr (k) : ContDiffOn ℝ (⊤ : ℕ∞) (r k) (I ×ˢ O) := hd _ hρ _
  have hs (k) : ContDiffOn ℝ (⊤ : ℕ∞) (s k) (I ×ˢ O) := hd _ (hr k) _
  let ι := ((Fin d × Fin d) ⊕ (Fin d × Fin d)) ⊕ (Unit ⊕ Bool)
  let Y : Fin d → ι → ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p ν := fun k =>
    Sum.elim
      (Sum.elim (fun ij n α => V (n + 2) (Fin.snoc (Fin.snoc α ij.2) ij.1))
        (fun ij n α => V (n + 1) (Fin.snoc α ij.1)))
      (Sum.elim (fun _ n α => F (n + 1) (Fin.snoc α k))
        (fun z => if z then R else V))
  let D : Fin d → ι → ℝ × E → ℝ := fun k =>
    Sum.elim (Sum.elim (fun ij => B k ij.1 ij.2) (fun ij => C k ij.1 ij.2))
      (Sum.elim (fun _ _ => 1) (fun z q => if z then -r k q else -s k q))
  have hD (k) (j : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (D k j) (I ×ˢ O) := by
    rcases j with (⟨i, j⟩ | ⟨i, j⟩) | (_ | z)
    · exact hB k i j
    · exact hC k i j
    · exact contDiffOn_const
    · cases z
      · exact (hs k).neg
      · exact (hr k).neg
  have hY (k) (j : ι) (n : ℕ) (hn : n < m) (α : Fin n → Fin d) (l : Fin d) :
      ∀ᵐ t ∂volume.restrict T, DeGiorgi.HasWeakPartialDeriv l
        (fun x => Y k j (n + 1) (Fin.cons l α) (t, x))
        (fun x => Y k j n α (t, x)) Ω := by
    rcases j with (⟨i, j⟩ | ⟨i, j⟩) | (_ | z)
    · simpa only [Y, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 2) (by omega) (Fin.snoc (Fin.snoc α j) i) l
    · simpa only [Y, Sum.elim_inl, Sum.elim_inr, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 1) (by omega) (Fin.snoc α i) l
    · simpa only [Y, Sum.elim_inl, Sum.elim_inr, Fin.cons_snoc_eq_snoc_cons] using
        hF (n + 1) (by omega) (Fin.snoc α k) l
    · cases z
      · exact hV n (by omega) α l
      · exact hR n hn α l
  have hsingle (i : Fin d) : Fin.snoc e i = (Fin.cons i e : Fin 1 → Fin d) := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl
  have hdouble (i j : Fin d) :
      Fin.snoc (Fin.cons j e) i = (Fin.cons j (Fin.cons i e) : Fin 2 → Fin d) := by
    rw [← Fin.cons_snoc_eq_snoc_cons, hsingle]
  have hSsum (k) : S k =ᵐ[ν] fun q => ∑ j, D k j q * Y k j 0 e q := by
    filter_upwards [hS k] with q hq
    change S k q = F 1 (Fin.cons k e) q +
      (∑ i, ∑ j, (B k i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
        C k i j q * V 1 (Fin.cons i e) q)) -
      (r k q * R 0 e q + s k q * V 0 e q) at hq
    rw [hq]
    change _ = ∑ j : ((Fin d × Fin d) ⊕ (Fin d × Fin d)) ⊕ (Unit ⊕ Bool),
      D k j q * Y k j 0 e q
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [D, Y, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique,
      Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, hsingle, hdouble,
      one_mul, neg_mul, Finset.sum_add_distrib]
    ring
  choose W hroot hweak using fun k =>
    exists_lp_weak_partial_tree_of_smooth_finite_sum hp hI.uniqueDiffOn hT hTI
      hO hΩ hΩc hΩO m (S k) (D k) (Y k) (hD k) (hY k) (hSsum k)
  exact ⟨W, hroot, hweak⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/WeightedGradientSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/WeightedDivergenceSource.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_of_weighted_divergence_source
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    {I T : Set ℝ} (hI : IsOpen I) (hT : IsCompact T) (hTI : T ⊆ I)
    {O Ω : Set E} (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩc : IsCompact (closure Ω)) (hΩO : closure Ω ⊆ O) (m : ℕ)
    (ρ : ℝ × E → ℝ) (A : Fin d → Fin d → ℝ × E → ℝ)
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (I ×ˢ O))
    (hρne : ∀ q ∈ I ×ˢ O, ρ q ≠ 0)
    (hA : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (I ×ˢ O))
    (V F : ∀ n : ℕ, (Fin n → Fin d) →
      Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (R : Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)))
    (hV : ∀ n, n < m + 2 → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => V (n + 1) (Fin.cons i α) (t, x))
        (fun x => V n α (t, x)) Ω)
    (hF : ∀ n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => F (n + 1) (Fin.cons i α) (t, x))
        (fun x => F n α (t, x)) Ω)
    (hR :
      let e : Fin 0 → Fin d := fun i => Fin.elim0 i
      R =ᵐ[(volume.restrict T).prod (volume.restrict Ω)] fun q => (ρ q)⁻¹ *
        ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
          fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
            V 1 (Fin.cons i e) q)) +
          F 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q)) :
    ∃ W : ∀ n : ℕ, (Fin n → Fin d) →
        Lp ℝ p ((volume.restrict T).prod (volume.restrict Ω)),
      W 0 (fun i => Fin.elim0 i) = R ∧
        ∀ n, n < m → ∀ α i, ∀ᵐ t ∂volume.restrict T,
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => W (n + 1) (Fin.cons i α) (t, x))
            (fun x => W n α (t, x)) Ω := by
  classical
  let ν := (volume.restrict T).prod (volume.restrict Ω)
  let e : Fin 0 → Fin d := fun i => Fin.elim0 i
  let DA := fun i j (q : ℝ × E) =>
    fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1)
  have hρinv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (ρ q)⁻¹) (I ×ˢ O) := hρ.inv hρne
  have hDA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (DA i j) (I ×ˢ O) :=
    (DifferentialGeometry.Analysis.spatialFDeriv_contDiffOn
      (G := fun t x => A i j (t, x)) hI.uniqueDiffOn hO (hA i j)).clm_apply
      contDiffOn_const
  have hρt : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => fderiv ℝ ρ q (1, 0)) (I ×ˢ O) :=
    (hρ.fderiv_of_isOpen (hI.prod hO) (by simp)).clm_apply contDiffOn_const
  let ι := (Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ Bool)
  let Y : ι → ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p ν :=
    Sum.elim (fun ij n α => V (n + 2) (Fin.snoc (Fin.snoc α ij.2) ij.1))
      (Sum.elim (fun ij n α => V (n + 1) (Fin.snoc α ij.1))
        (fun z => if z then F else V))
  let B : ι → ℝ × E → ℝ :=
    Sum.elim (fun ij q => (ρ q)⁻¹ * A ij.1 ij.2 q)
      (Sum.elim (fun ij q => (ρ q)⁻¹ * DA ij.1 ij.2 q)
        (fun z q => if z then (ρ q)⁻¹ else -((ρ q)⁻¹ * fderiv ℝ ρ q (1, 0))))
  have hB (j : ι) : ContDiffOn ℝ (⊤ : ℕ∞) (B j) (I ×ˢ O) := by
    rcases j with ⟨i, j⟩ | (⟨i, j⟩ | z)
    · exact hρinv.mul (hA i j)
    · exact hρinv.mul (hDA i j)
    · cases z
      · exact (hρinv.mul hρt).neg
      · exact hρinv
  have hY (j : ι) (n : ℕ) (hn : n < m) (α : Fin n → Fin d) (k : Fin d) :
      ∀ᵐ t ∂volume.restrict T, DeGiorgi.HasWeakPartialDeriv k
        (fun x => Y j (n + 1) (Fin.cons k α) (t, x))
        (fun x => Y j n α (t, x)) Ω := by
    rcases j with ⟨i, j⟩ | (⟨i, j⟩ | z)
    · simpa only [Y, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 2) (by omega) (Fin.snoc (Fin.snoc α j) i) k
    · simpa only [Y, Sum.elim_inr, Sum.elim_inl, Fin.cons_snoc_eq_snoc_cons] using
        hV (n + 1) (by omega) (Fin.snoc α i) k
    · cases z
      · exact hV n (by omega) α k
      · exact hF n hn α k
  have hsingle (i : Fin d) : Fin.snoc e i = (Fin.cons i e : Fin 1 → Fin d) := by
    funext j
    refine Fin.cases ?_ (fun k => Fin.elim0 k) j
    rfl
  have hdouble (i j : Fin d) :
      Fin.snoc (Fin.cons j e) i = (Fin.cons j (Fin.cons i e) : Fin 2 → Fin d) := by
    rw [← Fin.cons_snoc_eq_snoc_cons, hsingle]
  have hRsum : R =ᵐ[ν] fun q => ∑ j, B j q * Y j 0 e q := by
    filter_upwards [hR] with q hq
    change R q = (ρ q)⁻¹ *
      ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
        DA i j q * V 1 (Fin.cons i e) q)) +
          F 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q) at hq
    rw [hq]
    change _ = ∑ j : (Fin d × Fin d) ⊕ ((Fin d × Fin d) ⊕ Bool), B j q * Y j 0 e q
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [B, Y, Fintype.sum_prod_type, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, ↓reduceIte, hsingle, hdouble]
    simp only [mul_sub, mul_add, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    ring
  exact exists_lp_weak_partial_tree_of_smooth_finite_sum hp hI.uniqueDiffOn hT hTI
    hO hΩ hΩc hΩO m R B Y hB hY hRsum

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/WeightedDivergenceSource.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialUniqueness.lean ======
section


noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

theorem lp_eq_of_ae_hasWeakPartialDeriv
    {Z : Type*} [MeasurableSpace Z] {d : ℕ} {μ : Measure Z}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (i : Fin d) (P : Z → EuclideanSpace ℝ (Fin d) → ℝ)
    (H H' : Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hH : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => H (t, x)) (P t) Ω)
    (hH' : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => H' (t, x)) (P t) Ω) :
    H = H' := by
  apply Lp.ext_curry
  have hslice (G : Lp ℝ p (μ.prod (volume.restrict Ω))) :
      ∀ᵐ t ∂μ, MemLp (fun x => G (t, x)) p (volume.restrict Ω) := by
    by_cases hpt : p = ⊤
    · subst p
      exact (Lp.memLp G).prodMk_left_top
    · exact (Lp.memLp G).prodMk_left hpt
  filter_upwards [hH, hH', hslice H, hslice H'] with t ht ht' hHt hHt'
  exact DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ ht ht'
    (hHt.locallyIntegrable hp) (hHt'.locallyIntegrable hp)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialUniqueness.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/Restriction.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_restrict
    {Z : Type*} [MeasurableSpace Z] {μ μ' : Measure Z} (hμ : μ' ≤ μ)
    {p : ℝ≥0∞} {Ω Ω' : Set E} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) (K : ℕ)
    (V : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hV : ∀ n, n < K → ∀ α i, ∀ᵐ t ∂μ,
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => V (n + 1) (Fin.cons i α) (t, x)) (fun x => V n α (t, x)) Ω) :
    ∃ W : ∀ n : ℕ, (Fin n → Fin d) → Lp ℝ p (μ'.prod (volume.restrict Ω')),
      (∀ n α, W n α =ᵐ[μ'.prod (volume.restrict Ω')] V n α) ∧
        ∀ n, n < K → ∀ α i, ∀ᵐ t ∂μ',
          DeGiorgi.HasWeakPartialDeriv i
            (fun x => W (n + 1) (Fin.cons i α) (t, x)) (fun x => W n α (t, x)) Ω' := by
  have hν : μ'.prod (volume.restrict Ω') ≤ μ.prod (volume.restrict Ω) :=
    Measure.prod_mono hμ (Measure.restrict_mono hsub le_rfl)
  have hmem (n : ℕ) (α : Fin n → Fin d) :
      MemLp (V n α) p (μ'.prod (volume.restrict Ω')) := (Lp.memLp (V n α)).mono_measure hν
  let W := fun n α => (hmem n α).toLp (V n α)
  have hW (n : ℕ) (α : Fin n → Fin d) :
      W n α =ᵐ[μ'.prod (volume.restrict Ω')] V n α := (hmem n α).coeFn_toLp
  refine ⟨W, hW, ?_⟩
  intro n hn α i
  filter_upwards [(hV n hn α i).filter_mono (ae_mono hμ),
    Measure.ae_ae_of_ae_prod (hW n α),
    Measure.ae_ae_of_ae_prod (hW (n + 1) (Fin.cons i α))] with t ht hroot hchild
  exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ' hsub ht).congr_ae
    (Filter.EventuallyEq.symm hroot) (Filter.EventuallyEq.symm hchild)

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/Restriction.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/Extension.lean ======
section


noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_lp_weak_partial_tree_succ_of_weak_partials
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {p : ℝ≥0∞} {Ω : Set E} (K : ℕ)
    (f : Lp ℝ p (μ.prod (volume.restrict Ω)))
    (g : Fin d → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (V : Fin d → ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)))
    (hroot : ∀ i, V i 0 (fun j : Fin 0 => Fin.elim0 j) = g i)
    (hfirst : ∀ i, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => g i (t, x)) (fun x => f (t, x)) Ω)
    (hweak : ∀ i m, m < K → ∀ α j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => V i (m + 1) (Fin.cons j α) (t, x)) (fun x => V i m α (t, x)) Ω) :
    ∃ W : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω)),
      W 0 (fun j : Fin 0 => Fin.elim0 j) = f ∧
      (∀ i, W 1 (Fin.cons i (fun j : Fin 0 => Fin.elim0 j)) = g i) ∧
      ∀ m, m < K + 1 → ∀ α j, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun x => W (m + 1) (Fin.cons j α) (t, x)) (fun x => W m α (t, x)) Ω := by
  let W : ∀ m : ℕ, (Fin m → Fin d) → Lp ℝ p (μ.prod (volume.restrict Ω))
    | 0, _ => f
    | m + 1, α => V (α (Fin.last m)) m (Fin.init α)
  have hrootV (i : Fin d) (α : Fin 0 → Fin d) : V i 0 α = g i := by
    have he : α = (fun j : Fin 0 => Fin.elim0 j) := Subsingleton.elim _ _
    rw [he]
    exact hroot i
  have hWone (i : Fin d) (α : Fin 0 → Fin d) : W 1 (Fin.cons i α) = g i := by
    change V i 0 (Fin.init (Fin.cons i α : Fin 1 → Fin d)) = g i
    exact hrootV i _
  have hinit (m : ℕ) (j : Fin d) (α : Fin (m + 1) → Fin d) :
      Fin.init (Fin.cons j α : Fin (m + 2) → Fin d) =
        (Fin.cons j (Fin.init α) : Fin (m + 1) → Fin d) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · rfl
  refine ⟨W, rfl, (fun i => hWone i _), ?_⟩
  intro m hm α j
  cases m with
  | zero =>
      change ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
        (fun x => W 1 (Fin.cons j α) (t, x)) (fun x => f (t, x)) Ω
      rw [hWone]
      exact hfirst j
  | succ m =>
      have hmK : m < K := Nat.lt_of_succ_lt_succ hm
      simpa only [W, Fin.cons_last, hinit] using hweak (α (Fin.last m)) m hmK (Fin.init α) j

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakPartialTree/Extension.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityTimeDerivative.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_timeH1_cutoff_mass_of_weighted_weak_equation
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω)
    {a b : ℝ} (hab : a < b) (μ : Measure ℝ)
    (hμ : μ = volume.restrict (Icc a b))
    {S : Set (ℝ × EuStd)} (hS : IsOpen S)
    (hSsub : Icc a b ×ˢ closure Ω ⊆ S)
    {r : ℝ × EuStd → ℝ} (hr : ContDiffOn ℝ (⊤ : ℕ∞) r S)
    (hrne : ∀ p ∈ S, r p ≠ 0)
    (U F : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (P : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (v : Lp (H1ComplDirichlet q) 2 μ)
    (hv : ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun x => η x * U (t, x)))
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, r p * (MetricExtension.densityOnEuclid q α p.2 * U p) *
        fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
          ∂μ.prod (volume.restrict Ω)) -
          ∫ p, F p * φ p ∂μ.prod (volume.restrict Ω)) :
    let ν := μ.prod (volume.restrict Ω)
    let σ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid q α p.2
    let C := fun p => (r p)⁻¹ * F p -
      ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * U p)
    let Q := fun j p => (η p.2 / r p) * P j p
    let B := fun p => η p.2 * C p - ∑ j, P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
    (∀ j, MemLp (Q j) 2 ν) ∧ MemLp B 2 ν ∧
      ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
        ∃ w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a),
          (∀ᵐ s ∂timeMeasure (b - a), ∀ z : H1ComplDirichlet q,
            w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s)))
              (H1ComplDirichletToLp q z)) ∧
          (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) ∧
          (∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
            (∫ t, τ t * ℓ t z ∂μ) =
              (∫ p, τ p.1 * B p * H1ComplDirichletToLp q z
                ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
              ∑ j, ∫ p, τ p.1 * Q j p *
                dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2 ∂ν) ∧
          ∀ ζ : timeH1 (H1ComplDirichlet q) (b - a),
            ζ.toFun 0 = 0 → ζ.toFun (b - a) = 0 →
            (∫ s, inner ℝ (H1ComplDirichletToLp q (v (a + s)))
              (H1ComplDirichletToLp q (ζ.deriv s)) ∂timeMeasure (b - a)) +
              (∫ s, ℓ (a + s) (ζ.toFun s) ∂timeMeasure (b - a)) = 0 := by
  subst μ
  intro ν σ C Q B
  classical
  let μ := volume.restrict (Icc a b)
  let : IsFiniteMeasure (volume.restrict Ω) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact (measure_mono subset_closure).trans_lt hΩc.measure_lt_top
  have hlift (f : ℝ × EuStd → ℝ) (hf : ContinuousOn f S) : MemLp f ∞ ν := by
    have h := (hf.mono hSsub).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at h
    exact h
  have hσsp : MemLp (MetricExtension.densityOnEuclid q α) ∞ (volume.restrict Ω) :=
    ((MetricExtension.densityOnEuclid_contDiffOn q α).continuousOn.mono
      (hΩs.trans (image_mono interior_subset))).memLp_top_of_subset_isCompact
        hΩc hΩ.measurableSet subset_closure
  have hσ : MemLp σ ∞ ν := hσsp.comp_snd μ
  have hηsp : MemLp η ∞ (volume.restrict Ω) :=
    hη.continuous.memLp_top_of_hasCompactSupport hηc _
  have hηp : MemLp (fun p : ℝ × EuStd => η p.2) ∞ ν := hηsp.comp_snd μ
  have hηS : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × EuStd => η p.2) S :=
    (hη.comp contDiff_snd).contDiffOn
  have hrinv : MemLp (fun p => (r p)⁻¹) ∞ ν := hlift _ (hr.inv hrne).continuousOn
  have hrt : MemLp (fun p => fderiv ℝ r p (1, 0)) ∞ ν :=
    hlift _ (((hr.fderiv_of_isOpen hS (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      contDiffOn_const).continuousOn)
  have hηr : MemLp (fun p => η p.2 / r p) ∞ ν :=
    hlift _ (hηS.div hr hrne).continuousOn
  have hdηr (j : Fin (Module.finrank ℝ EuN)) :
      MemLp (fun p => fderiv ℝ (fun z : ℝ × EuStd => η z.2 / r z) p
        (0, EuclideanSpace.single j 1)) ∞ ν :=
    hlift _ ((((hηS.div hr hrne).fderiv_of_isOpen hS (m := (⊤ : ℕ∞))
      (by simp)).clm_apply contDiffOn_const).continuousOn)
  have hW : MemLp (fun p => σ p * U p) 2 ν := hσ.fun_mul (r := 2) (Lp.memLp U)
  have hC : MemLp C 2 ν :=
    (hrinv.fun_mul (r := 2) (Lp.memLp F)).sub
      ((hrinv.fun_mul (r := ∞) hrt).fun_mul (r := 2) hW)
  have hQ (j : Fin (Module.finrank ℝ EuN)) : MemLp (Q j) 2 ν :=
    hηr.fun_mul (r := 2) (Lp.memLp (P j))
  have hB : MemLp B 2 ν := by
    apply (hηp.fun_mul (r := 2) hC).sub
    apply memLp_finsetSum
    intro j _
    exact (Lp.memLp (P j)).fun_mul (r := 2) (hdηr j)
  have hI : Ioo a b ×ˢ Ω ⊆ S :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hSsub
  have hfixed : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, (σ p * U p) * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ (fun z => φ z / r z) p
          (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, C p * φ p ∂ν := by
    intro φ hφ hφc hφs
    exact DifferentialGeometry.Analysis.Sobolev.integral_fderiv_eq_of_weighted_identity
      (isOpen_Ioo.prod hΩ) (1, 0)
      (hW.integrable (by norm_num)).locallyIntegrable
      ((Lp.memLp F).integrable (by norm_num)).locallyIntegrable
      (hr.mono hI) (fun p hp => hrne p (hI hp))
      (fun ψ => ∑ j, ∫ p, P j p * fderiv ℝ ψ p
        (0, EuclideanSpace.single j 1) ∂ν)
      hweak hφ hφc hφs
  obtain ⟨ℓ, hℓ⟩ := exists_lp_chart_source_sub_divergence_dual
    α hΩ hΩc hΩs hB hQ
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict Ω)) := Lp.SecondCountableTopology
  obtain ⟨Ut, hUt, _⟩ := Lp.exists_curry (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) U
  have hUsection : ∀ᵐ t ∂μ,
      (fun x => U (t, x)) =ᵐ[volume.restrict Ω] (Ut t : EuStd → ℝ) :=
    hUt.mono fun _ ht => ht.symm
  have hvUt : ∀ᵐ t ∂μ,
      (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
        chartPullback I_hs α (fun x => η x * Ut t x) := by
    filter_upwards [hv, hUsection] with t hvt ht
    apply hvt.trans
    apply chartPullback_ae_eq_of_ae_eq q α
    have hall := (ae_restrict_iff' hΩ.measurableSet).mp ht
    filter_upwards [hall] with x hx
    by_cases hx' : x ∈ tsupport η
    · exact congrArg (fun y => η x * y) (hx (hηs hx'))
    · simp only [image_eq_zero_of_notMem_tsupport hx', zero_mul]
  let mass : H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (H1ComplDirichletToLp q) (H1ComplDirichletToLp q)
  have hmass (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q) :
      (∫ t, τ t * mass (v t) z ∂μ) =
        ∫ p, τ p.1 * (η p.2 * (σ p * U p)) * H1ComplDirichletToLp q z
          ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν := by
    apply (integral_mass_inner_eq_integral_chart_prod q α hΩ hΩc hΩs
      hη hηc hηs τ v Ut U hUsection z hvUt).trans
    apply integral_congr_ae
    filter_upwards with p
    dsimp only [σ]
    ring
  have htensor (z : SmoothScalarDirichlet q) (τ : ℝ → ℝ)
      (hτ : ContDiff ℝ (⊤ : ℕ∞) τ) (hτc : HasCompactSupport τ)
      (hτs : tsupport τ ⊆ Ioo a b) :
      let ψ := fun x => z.toFun ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x))
      (∫ p, deriv τ p.1 * (η p.2 * (σ p * U p)) * ψ p.2 ∂ν) =
        (∑ j, ∫ p, τ p.1 * Q j p * fderiv ℝ ψ p.2 (EuclideanSpace.single j 1) ∂ν) -
          ∫ p, τ p.1 * B p * ψ p.2 ∂ν := by
    intro ψ
    let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
    have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
    have hψO : ContDiffOn ℝ (⊤ : ℕ∞) ψ O := by
      apply (DifferentialGeometry.Integral.DivergenceTheorem.scalarOnE_contDiffOn α z.smooth).comp
        (toEuclidean (E := EuN)).symm.contDiff.contDiffOn
      rintro x ⟨y, hy, rfl⟩
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using interior_subset hy
    have hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ Ω := hψO.mono (subset_closure.trans hΩs)
    have hψmem : MemLp ψ ∞ (volume.restrict Ω) :=
      (hψO.continuousOn.mono hΩs).memLp_top_of_subset_isCompact
        hΩc hΩ.measurableSet subset_closure
    have hdψmem (j : Fin (Module.finrank ℝ EuN)) :
        MemLp (fun x => fderiv ℝ ψ x (EuclideanSpace.single j 1)) ∞ (volume.restrict Ω) :=
      ((((hψO.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).clm_apply
        contDiffOn_const).continuousOn).mono hΩs).memLp_top_of_subset_isCompact
          hΩc hΩ.measurableSet subset_closure
    have hτmem : MemLp τ ∞ μ := hτ.continuous.memLp_top_of_hasCompactSupport hτc _
    have hint (A : ℝ × EuStd → ℝ) (hA : MemLp A 2 ν)
        (χ : EuStd → ℝ) (hχ : MemLp χ ∞ (volume.restrict Ω)) :
        Integrable (fun p => τ p.1 * A p * χ p.2) ν :=
      (((hτmem.comp_fst (volume.restrict Ω)).fun_mul (r := 2) hA).fun_mul
        (r := 2) (hχ.comp_snd μ)).integrable (by norm_num)
    have hmain (j) : Integrable (fun p => τ p.1 * ((η p.2 / r p) * P j p) *
        fderiv ℝ ψ p.2 (EuclideanSpace.single j 1)) ν :=
      hint (Q j) (hQ j) _ (hdψmem j)
    have herr (j) : Integrable (fun p => τ p.1 * (P j p *
        fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)) * ψ p.2) ν :=
      hint _ ((Lp.memLp (P j)).fun_mul (r := 2) (hdηr j)) ψ hψmem
    have hsource : Integrable (fun p => τ p.1 * (η p.2 * C p) * ψ p.2) ν :=
      hint _ (hηp.fun_mul (r := 2) hC) ψ hψmem
    have hmem : ∀ᵐ p ∂ν, p.1 ∈ Icc a b ∧ p.2 ∈ Ω := by
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hΩ.measurableSet)).mpr
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
      exact ⟨ht, hx⟩
    have hgood : ∀ᵐ p ∂ν,
        DifferentiableAt ℝ ψ p.2 ∧ DifferentiableAt ℝ r p ∧ r p ≠ 0 := by
      filter_upwards [hmem] with p hp
      have hpS : p ∈ S := hSsub ⟨hp.1, subset_closure hp.2⟩
      exact ⟨(hψ.contDiffAt (hΩ.mem_nhds hp.2)).differentiableAt (by simp),
        (hr.contDiffAt (hS.mem_nhds hpS)).differentiableAt (by simp), hrne p hpS⟩
    exact integral_fixed_density_tensor_test (fun j => EuclideanSpace.single j 1)
      hΩ hη hηc hηs hψ hgood hfixed hτ hτc hτs hmain herr hsource
  obtain ⟨w, hwmass, hwderiv⟩ := exists_timeH1_dual_of_tensor_integrals_on
    (ν := volume.restrict Ω) (X := H1ComplDirichlet q) (S := SmoothScalarDirichlet q)
    hab μ rfl (smoothToH1ComplDirichlet q) (denseRange_smoothToH1ComplDirichlet q)
    (mass.comp_memLp v) (Lp.memLp ℓ)
    (W := fun p => η p.2 * (σ p * U p)) (B := B) (Q := Q)
    (R := fun z x => H1ComplDirichletToLp q (smoothToH1ComplDirichlet q z)
      ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm x)))
    (D := fun z j => dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j
      (smoothToH1ComplDirichlet q z))
    (fun τ z => hmass τ (smoothToH1ComplDirichlet q z))
    (fun τ z => hℓ τ (smoothToH1ComplDirichlet q z))
    (fun z τ hτ hτc hτs => integral_chart_tensor_test_of_smooth q α hΩ hΩc hΩs
      μ z τ (htensor z τ hτ hτc hτs))
  have hw : ∀ᵐ s ∂timeMeasure (b - a), ∀ z : H1ComplDirichlet q,
      w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s)))
        (H1ComplDirichletToLp q z) := by
    filter_upwards [hwmass] with s hs
    intro z
    exact (congrArg (fun L : H1ComplDirichlet q →L[ℝ] ℝ => L z) hs).symm
  refine ⟨hQ, hB, ℓ, w, hw, hwderiv, hℓ, ?_⟩
  intro ζ hζ0 hζ1
  exact integral_timeH1_test_of_mass_dual hab.le mass v w ℓ hw hwderiv ζ hζ0 hζ1

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_timeH1_cutoff_mass_of_joint_weak_partials
    (q : SmoothRiemannianMetric I_hs M) (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    {η : EuStd → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω)
    {a b : ℝ} (hab : a < b) (μ : Measure ℝ)
    (hμ : μ = volume.restrict (Icc a b))
    {S : Set (ℝ × EuStd)} (hS : IsOpen S)
    (hSsub : Icc a b ×ˢ closure Ω ⊆ S)
    {r : ℝ × EuStd → ℝ} (hr : ContDiffOn ℝ (⊤ : ℕ∞) r S)
    (hrne : ∀ p ∈ S, r p ≠ 0)
    (U F : Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (P : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 (μ.prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, r p * (MetricExtension.densityOnEuclid q α p.2 * U p) *
        fderiv ℝ φ p (1, 0) ∂μ.prod (volume.restrict Ω)) =
        (∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1)
          ∂μ.prod (volume.restrict Ω)) -
          ∫ p, F p * φ p ∂μ.prod (volume.restrict Ω)) :
    let ν := μ.prod (volume.restrict Ω)
    let σ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid q α p.2
    let C := fun p => (r p)⁻¹ * F p -
      ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * U p)
    let Q := fun j p => (η p.2 / r p) * P j p
    let B := fun p => η p.2 * C p - ∑ j, P j p *
      fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
    ∃ v : Lp (H1ComplDirichlet q) 2 μ,
      (∀ᵐ t ∂μ,
        (H1ComplDirichletToLp q (v t) : M → ℝ) =ᵐ[riemannianVolumeMeasure (I := I_hs) (M := M) q]
          chartPullback I_hs α (fun x => η x * U (t, x))) ∧
      (∀ j, ∀ᵐ t ∂μ,
        (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (v t) : EuStd → ℝ) =ᵐ[volume.restrict Ω]
          fun x => η x * K j (t, x) +
            fderiv ℝ η x (EuclideanSpace.single j 1) * U (t, x)) ∧
      (∀ j, MemLp (Q j) 2 ν) ∧ MemLp B 2 ν ∧
      ∃ ℓ : Lp (H1ComplDirichlet q →L[ℝ] ℝ) 2 μ,
        ∃ w : timeH1 (H1ComplDirichlet q →L[ℝ] ℝ) (b - a),
          (∀ᵐ s ∂timeMeasure (b - a), ∀ z : H1ComplDirichlet q,
            w.toFun s z = inner ℝ (H1ComplDirichletToLp q (v (a + s)))
              (H1ComplDirichletToLp q z)) ∧
          (w.deriv =ᵐ[timeMeasure (b - a)] fun s => ℓ (a + s)) ∧
          (∀ (τ : Lp ℝ 2 μ) (z : H1ComplDirichlet q),
            (∫ t, τ t * ℓ t z ∂μ) =
              (∫ p, τ p.1 * B p * H1ComplDirichletToLp q z
                ((extChartAt I_hs α).symm ((toEuclidean (E := EuN)).symm p.2)) ∂ν) -
              ∑ j, ∫ p, τ p.1 * Q j p *
                dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j z p.2 ∂ν) ∧
          ∀ ζ : timeH1 (H1ComplDirichlet q) (b - a),
            ζ.toFun 0 = 0 → ζ.toFun (b - a) = 0 →
            (∫ s, inner ℝ (H1ComplDirichletToLp q (v (a + s)))
              (H1ComplDirichletToLp q (ζ.deriv s)) ∂timeMeasure (b - a)) +
              (∫ s, ℓ (a + s) (ζ.toFun s) ∂timeMeasure (b - a)) = 0 := by
  intro ν σ C Q B
  obtain ⟨v, hv⟩ := exists_lp_h1ComplDirichlet_chartPullback_mul_of_joint_weak_partials
    q α hΩ hΩc hΩs hη hηc hηs U K hspatial
  refine ⟨v, hv, ?_, ?_⟩
  · intro j
    exact ae_dirichletLocalWeakPartialLp_eq_of_chartPullback_mul
      q α hΩ hΩc hΩs v hv (Lp.memLp U) (Lp.memLp (K j)) j (hspatial j) hη
  · exact exists_timeH1_cutoff_mass_of_weighted_weak_equation
      q α hΩ hΩc hΩs hη hηc hηs hab μ hμ hS hSsub hr hrne U F P v hv hweak

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityTimeDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

private local instance h1ComplDirichletBilinearSeminormed
    {q : SmoothRiemannianMetric I_hs M} :
    SeminormedAddCommGroup (H1ComplDirichlet q →L[ℝ] H1ComplDirichlet q →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toSeminormedAddCommGroup ℝ ℝ
    (H1ComplDirichlet q) (H1ComplDirichlet q →L[ℝ] ℝ)
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (RingHom.id ℝ) inferInstance

theorem exists_local_dirichlet_second_weak_derivative_of_weighted_weak_equation
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) →
        Lp ℝ 2 (((volume.restrict (Icc a b)).restrict (Icc c d)).prod
          (volume.restrict Ω₀)),
      (∀ i k, ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv k (fun x => H i k (t, x))
          (fun x => K i (t, x)) Ω₀) ∧
      ∀ᵐ t ∂(volume.restrict (Icc a b)).restrict (Icc c d),
        Sobolev.Euclidean.MemWkp 2 2 (fun x => U (t, x)) Ω₀ := by
  classical
  let q := G.metric a
  let μ := volume.restrict (Icc a b)
  let ν := μ.prod (volume.restrict Ω)
  let ρ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric p.1) α p.2
  let σ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid q α p.2
  let r := fun p => ρ p / σ p
  let A := fun i j (p : ℝ × EuStd) =>
    MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
  let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hOt : O ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    image_mono interior_subset
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hOt)
  have hσ : ContDiffOn ℝ (⊤ : ℕ∞) σ (D.regular ×ˢ O) :=
    (MetricExtension.densityOnEuclid_contDiffOn q α).comp contDiff_snd.contDiffOn
      (fun _ hp => hOt hp.2)
  have hσne (p : ℝ × EuStd) (hp : p.2 ∈ O) : σ p ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos q α (hOt hp)).ne'
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ O) : ρ p ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos (G.metric p.1) α (hOt hp)).ne'
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r (D.regular ×ˢ O) :=
    hρ.div hσ (fun p hp => hσne p hp.2)
  have hrne (p : ℝ × EuStd) (hp : p ∈ D.regular ×ˢ O) : r p ≠ 0 :=
    div_ne_zero (hρne p hp.2) (hσne p hp.2)
  have hA (i j : Fin (Module.finrank ℝ EuN)) : MemLp (A i j) ∞ ν := by
    have hm := (MetricExtension.weightedInvGramOnEuclid_family_contDiffOn
      hG hreg α hΩs i j).continuousOn.memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩc) (measurableSet_Icc.prod hΩ.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm
  have hPmem (j) : MemLp (fun p => ∑ i, A i j p * K i p) 2 ν :=
    memLp_finsetSum Finset.univ fun i _ => (hA i j).fun_mul (r := 2) (Lp.memLp (K i))
  let P := fun j => (hPmem j).toLp (fun p => ∑ i, A i j p * K i p)
  have hP (j) : P j =ᵐ[ν] fun p => ∑ i, A i j p * K i p := (hPmem j).coeFn_toLp
  have hmem : ∀ᵐ p ∂ν, p.2 ∈ Ω :=
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := volume.restrict Ω)).ae
      (ae_restrict_mem hΩ.measurableSet)
  have hweak' : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, r p * (σ p * U p) * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, P j p * fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
          ∫ p, F p * φ p ∂ν := by
    intro φ hφ hφc hφs
    have hl : (∫ p, r p * (σ p * U p) * fderiv ℝ φ p (1, 0) ∂ν) =
        ∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hmem] with p hp
      dsimp only [r]
      field_simp [hσne p (hΩs (subset_closure hp))]
    rw [hl, hweak φ hφ hφc hφs]
    apply congrArg₂ (fun x y : ℝ => x - y) ?_ rfl
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    filter_upwards [hP j] with p hp
    rw [hp]
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  obtain ⟨δ, η, _, _, hη, hηc, _, hηone, hηs⟩ :=
    Sobolev.Euclidean.exists_smooth_cutoff_with_neighborhood hΩ₀c hΩ hΩ₀Ω
  let C := fun p => (r p)⁻¹ * F p -
    ((r p)⁻¹ * fderiv ℝ r p (1, 0)) * (σ p * U p)
  let Q := fun j p => (η p.2 / r p) * P j p
  let B := fun p => η p.2 * C p - ∑ j, P j p *
    fderiv ℝ (fun z => η z.2 / r z) p (0, EuclideanSpace.single j 1)
  obtain ⟨v, hv, hDv, hQ, hB, ℓ, w, hwmass, hwderiv, hℓ, _⟩ :=
    exists_timeH1_cutoff_mass_of_joint_weak_partials q α hΩ hΩc hΩs hη hηc hηs
      hab μ rfl (D.regular_isOpen.prod hO) (Set.prod_mono hreg hΩs)
      hr hrne U F P K hspatial hweak'
  let coeff := fun i j (p : ℝ × EuStd) =>
    σ p * MetricExtension.invGramOnEuclid (G.metric p.1) α i j p.2
  let error := fun j (p : ℝ × EuStd) => ∑ i,
    coeff i j p * fderiv ℝ η p.2 (EuclideanSpace.single i 1) * U p
  have hflux (j) : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict Ω,
      Q j (t, x) = (∑ i, coeff i j (t, x) *
        dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) x) - error j (t, x) := by
    filter_upwards [ae_all_iff.mpr hDv, Measure.ae_ae_of_ae_prod (hP j)] with t ht hPt
    filter_upwards [ae_all_iff.mpr ht, hPt, ae_restrict_mem hΩ.measurableSet]
      with x hx hPx hxΩ
    have hcoeff (i) : A i j (t, x) / r (t, x) = coeff i j (t, x) :=
      weightedInvGramOnEuclid_div_density_ratio q (G.metric t) α i j x
        (hOt (hΩs (subset_closure hxΩ)))
    change (η x / r (t, x)) * P j (t, x) = _
    rw [hPx, Finset.mul_sum]
    change _ = (∑ i, coeff i j (t, x) *
      dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) x) -
        ∑ i, coeff i j (t, x) * fderiv ℝ η x (EuclideanSpace.single i 1) * U (t, x)
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hx i, ← hcoeff i]
    simp only [div_eq_mul_inv]
    ring
  have hexForm := exists_local_dirichlet_bilinear_form_family q hG
    isCompact_Icc hreg α hΩ hΩc hΩs
  let form := Classical.choose hexForm
  have hform := (Classical.choose_spec hexForm).1
  change ∀ t u z, form t u z = _ at hform
  obtain ⟨Lm, hβ, hLm⟩ := exists_cutoff_forcing_dual q hG isCompact_Icc hreg
    α hΩ hΩc hΩs (μ := μ) le_rfl U (Lp.memLp U) hη v ℓ form hform
    Q B hQ hℓ hflux
  have hspatial' (j) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => K j (t, x)) (fun x => (Lp.memLp U).toLp U (t, x)) Ω := by
    simpa only [Lp.toLp_coeFn] using hspatial j
  obtain ⟨f, _, hfsource⟩ := exists_lp_scalar_source_of_cutoff_pairing q hG
    isCompact_Icc hreg α hΩ hΩc hΩs (μ := μ) le_rfl hη hηs hB
    (Lp.memLp U) K hspatial' (ℓ + Lm) hβ
  have hpair (z : Lp (H1ComplDirichlet q) 2 μ) :
      (∫ t, ℓ t (z t) ∂μ) = (∫ t, (ℓ + Lm) t (z t) ∂μ) -
        ∫ t, (∑ i, ∑ j, ∫ x in Ω,
          dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) x *
            (MetricExtension.densityOnEuclid q α x *
              MetricExtension.invGramOnEuclid (G.metric t) α i j x) *
            dirichletLocalWeakPartialLp q α hΩ hΩc hΩs j (z t) x) ∂μ := by
    have he := Lp.integral_add_apply ℓ Lm z
    rw [hLm] at he
    simp only [hform] at he
    change _ = _ + _ at he
    exact eq_sub_of_add_eq he.symm
  obtain ⟨H, hH, _⟩ := exists_local_dirichlet_second_weak_derivative_of_timeH1_interior
    hG hab.le hreg q α hΩ hΩc hΩs hac hdb v f ℓ (ℓ + Lm) w
    hwmass hwderiv hpair hfsource hΩ₀ hΩ₀Ω
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hηone' (x : EuStd) (hx : x ∈ Ω₀) : η x = 1 :=
    hηone x (Metric.self_subset_cthickening (closure Ω₀) (subset_closure hx))
  have hηderiv (x : EuStd) (hx : x ∈ Ω₀) : fderiv ℝ η x = 0 := by
    have he : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hΩ₀.mem_nhds hx] with y hy
      exact hηone' y hy
    rw [he.fderiv_eq]
    simp
  have hDvK (i) : ∀ᵐ t ∂μ.restrict (Icc c d),
      (dirichletLocalWeakPartialLp q α hΩ hΩc hΩs i (v t) : EuStd → ℝ) =ᵐ[volume.restrict Ω₀]
        fun x => K i (t, x) := by
    filter_upwards [(hDv i).filter_mono (ae_mono Measure.restrict_le_self)] with t ht
    filter_upwards [ht.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)),
      ae_restrict_mem hΩ₀.measurableSet] with x hx hxΩ
    simpa only [hηone' x hxΩ, hηderiv x hxΩ, one_mul,
      zero_apply, zero_mul, add_zero] using hx
  have hHK (i k) : ∀ᵐ t ∂μ.restrict (Icc c d),
      DeGiorgi.HasWeakPartialDeriv k (fun x => H i k (t, x)) (fun x => K i (t, x)) Ω₀ := by
    filter_upwards [hH i k, hDvK i] with t ht hKt
    exact Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae hΩ₀ k hKt ht
  refine ⟨H, hHK, ?_⟩
  have hν : (μ.restrict (Icc c d)).prod (volume.restrict Ω₀) ≤ ν :=
    Measure.prod_mono Measure.restrict_le_self (Measure.restrict_mono hsub le_rfl)
  apply Sobolev.Euclidean.ae_memWkp_two_of_hasWeakPartialDeriv
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ₀ ((Lp.memLp U).mono_measure hν)
    (fun i => (Lp.memLp (K i)).mono_measure hν) (fun i k => Lp.memLp (H i k)) ?_ hHK
  intro i
  filter_upwards [(hspatial i).filter_mono (ae_mono Measure.restrict_le_self)] with t ht
  exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityTimeRegularity.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_lp_time_weak_derivative_of_weighted_weak_equation
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    let ρ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ R : Lp ℝ 2 ν,
        (∀ i j, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv j (fun x => H i j (t, x)) (fun x => K i (t, x)) Ω₀) ∧
        (∀ᵐ t ∂volume.restrict (Icc c d),
          Sobolev.Euclidean.MemWkp 2 2 (fun x => U (t, x)) Ω₀) ∧
        (R =ᵐ[ν] fun p => (ρ p)⁻¹ *
          ((∑ i, ∑ j, (A i j p * H i j p +
            fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K i p)) +
              F p - fderiv ℝ ρ p (1, 0) * U p)) ∧
        ∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν := by
  intro ν ρ A
  classical
  let μ := volume.restrict (Icc c d)
  let νouter := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
  have hI : Icc c d ⊆ Icc a b := fun _ ht => ⟨hac.le.trans ht.1, ht.2.trans hdb.le⟩
  have hIoo : Ioo c d ⊆ Ioo a b := fun _ ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩
  have hreg₀ : Icc c d ⊆ D.regular := hI.trans hreg
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  have hν : ν ≤ νouter :=
    Measure.prod_mono (Measure.restrict_mono hI le_rfl) (Measure.restrict_mono hsub le_rfl)
  have hexH := exists_local_dirichlet_second_weak_derivative_of_weighted_weak_equation
    hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  rw [Measure.restrict_restrict_of_subset hI] at hexH
  obtain ⟨H, hH, hUtwo⟩ := hexH
  have hU : MemLp U 2 ν := (Lp.memLp U).mono_measure hν
  have hF : MemLp F 2 ν := (Lp.memLp F).mono_measure hν
  have hK (i) : MemLp (K i) 2 ν := (Lp.memLp (K i)).mono_measure hν
  let V := fun i => (hK i).toLp (K i)
  have hV (i) : V i =ᵐ[ν] K i := (hK i).coeFn_toLp
  have hHV (i j) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t, x)) (fun x => V i (t, x)) Ω₀ := by
    filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (hV i)] with t ht hVt
    exact Sobolev.Euclidean.hasWeakPartialDeriv_congr_ae hΩ₀ j (Filter.EventuallyEq.symm hVt) ht
  let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hOt : O ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    image_mono interior_subset
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
    MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α Subset.rfl i j
  have hlift (f : ℝ × EuStd → ℝ) (hf : ContinuousOn f (D.regular ×ˢ O)) : MemLp f ∞ ν := by
    have hm := (hf.mono (Set.prod_mono hreg₀ hΩ₀s)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm
  have hAmem (i j) : MemLp (A i j) ∞ ν := hlift _ (hA i j).continuousOn
  have hDA (i j) : MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1)) ∞ ν :=
    hlift _ ((spatialFDeriv_contDiffOn (G := fun t x => A i j (t, x))
      D.regular_isOpen.uniqueDiffOn hO (hA i j)).clm_apply contDiffOn_const).continuousOn
  have hAsmooth (i j) : ∀ᵐ t ∂μ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => A i j (t, x)) Ω₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hA i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x hx => ⟨hreg₀ ht, hΩ₀s (subset_closure hx)⟩)
  obtain ⟨Div, hDiv, hDivtest⟩ := Sobolev.Euclidean.exists_lp_divergence_of_weakPartials
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) hΩ₀ V H hAmem hDA hAsmooth hHV
  have hDivK : Div =ᵐ[ν] fun p => ∑ i, ∑ j,
      (A i j p * H i j p +
        fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K i p) := by
    filter_upwards [hDiv, ae_all_iff.mpr hV] with p hp hVp
    simpa only [hVp] using hp
  have hrestrict (f ψ : ℝ × EuStd → ℝ) (hs : tsupport ψ ⊆ Icc c d ×ˢ Ω₀) :
      (∫ p, f p * ψ p ∂νouter) = ∫ p, f p * ψ p ∂ν := by
    dsimp only [νouter, ν, μ]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Icc.prod hΩ.measurableSet) (Set.prod_mono hI hsub)
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun h => hp.2 (hs h)), mul_zero]
  have hweakInner (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, (∑ i, A i j p * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, F p * φ p ∂ν := by
    have hs : tsupport φ ⊆ Icc c d ×ˢ Ω₀ :=
      hφs.trans (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hd (v : ℝ × EuStd) : tsupport (fun p => fderiv ℝ φ p v) ⊆ Icc c d ×ˢ Ω₀ :=
      (tsupport_fderiv_apply_subset ℝ v).trans hs
    calc
      _ = ∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂νouter :=
        (hrestrict (fun p => ρ p * U p) (fun p => fderiv ℝ φ p (1, 0)) (hd (1, 0))).symm
      _ = _ := by
        rw [hweak φ hφ hφc (hφs.trans (Set.prod_mono hIoo hsub))]
        apply congrArg₂ (fun x y : ℝ => x - y) ?_ (hrestrict F φ hs)
        apply Finset.sum_congr rfl
        intro j _
        exact hrestrict (fun p => ∑ i, A i j p * K i p)
          (fun p => fderiv ℝ φ p (0, EuclideanSpace.single j 1)) (hd (0, EuclideanSpace.single j 1))
  let Source := fun p => Div p + F p
  have hSource : MemLp Source 2 ν := (Lp.memLp Div).add hF
  have hweighted : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, Source p * φ p ∂ν := by
    intro φ hφ hφc hφs
    have hint (i j) : Integrable (fun p => A i j p * V i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1)) ν :=
      (((hAmem i j).fun_mul (r := 2) (Lp.memLp (V i))).locallyIntegrable
        (by norm_num)).integrable_smul_right_of_hasCompactSupport
          ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
          (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1))
    have hflux : (∑ j, ∫ p, (∑ i, A i j p * K i p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) =
        ∑ i, ∑ j, ∫ p, A i j p * V i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∫ p, ∑ i, A i j p * V i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := by
          apply integral_congr_ae
          filter_upwards [ae_all_iff.mpr hV] with p hp
          simp only [hp, Finset.sum_mul]
        _ = _ := integral_finsetSum _ (fun i _ => hint i j)
    have hD := hDivtest φ hφ hφc (hφs.trans (Set.prod_mono (subset_univ _) Subset.rfl))
    have he := hweakInner φ hφ hφc hφs
    rw [hflux] at he
    have hDi : Integrable (fun p => Div p * φ p) ν :=
      ((Lp.memLp Div).locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
    have hFi : Integrable (fun p => F p * φ p) ν :=
      (hF.locallyIntegrable (by norm_num)).integrable_smul_right_of_hasCompactSupport
        hφ.continuous hφc
    dsimp only [Source]
    simp_rw [add_mul]
    rw [integral_add hDi hFi]
    linarith only [hD, he]
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hOt)
  have hρne (p : ℝ × EuStd) (hp : p.2 ∈ O) : ρ p ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos (G.metric p.1) α (hOt hp)).ne'
  have hρinv : MemLp (fun p => (ρ p)⁻¹) ∞ ν :=
    hlift _ (hρ.inv (fun p hp => hρne p hp.2)).continuousOn
  have hρt : MemLp (fun p => fderiv ℝ ρ p (1, 0)) ∞ ν :=
    hlift _ (((hρ.fderiv_of_isOpen (D.regular_isOpen.prod hO)
      (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const).continuousOn)
  let T := fun p => (ρ p)⁻¹ * Source p - ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * U p
  have hT : MemLp T 2 ν :=
    (hρinv.fun_mul (r := 2) hSource).sub
      ((hρinv.fun_mul (r := ∞) hρt).fun_mul (r := 2) hU)
  refine ⟨H, hT.toLp T, hH, hUtwo, ?_, ?_⟩
  · filter_upwards [hT.coeFn_toLp, hDivK] with p hp hDp
    rw [hp]
    dsimp only [T, Source]
    rw [hDp]
    ring
  · intro φ hφ hφc hφs
    have hdomain : Ioo c d ×ˢ Ω₀ ⊆ D.regular ×ˢ O :=
      Set.prod_mono (Ioo_subset_Icc_self.trans hreg₀) (subset_closure.trans hΩ₀s)
    have he := Sobolev.integral_fderiv_eq_neg_of_weighted_identity
      (μ := ν) (isOpen_Ioo.prod hΩ₀) (1, 0)
      (hU.locallyIntegrable (by norm_num)) (hSource.locallyIntegrable (by norm_num))
      (hρ.mono hdomain) (fun p hp => hρne p (hdomain hp).2)
      hweighted hφ hφc hφs
    apply he.trans
    apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [hT.coeFn_toLp] with p hp
    exact congrArg (fun y => y * φ p) hp.symm

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityTimeRegularity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityGradientEquation.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace M := borel _
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_lp_weak_gradient_equation_of_weighted_weak_equation
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (DF : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hFspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => DF k (t, x)) (fun x => F (t, x)) Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    let ρ := fun p : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric p.1) α p.2
    let A := fun i j (p : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (G.metric p.1) α i j p.2
    ∃ H : Fin (Module.finrank ℝ EuN) → Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
      ∃ R : Lp ℝ 2 ν, ∃ S : Fin (Module.finrank ℝ EuN) → Lp ℝ 2 ν,
        (∀ i k, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv k (fun x => H i k (t, x)) (fun x => K i (t, x)) Ω₀) ∧
        (∀ i k, ∀ᵐ t ∂volume.restrict (Icc c d),
          DeGiorgi.HasWeakPartialDeriv i (fun x => H i k (t, x)) (fun x => K k (t, x)) Ω₀) ∧
        (∀ φ : ℝ × EuStd → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, U p * fderiv ℝ φ p (1, 0) ∂ν) = -∫ p, R p * φ p ∂ν) ∧
        (R =ᵐ[ν] fun p => (ρ p)⁻¹ *
          ((∑ i, ∑ j, (A i j p * H i j p +
            fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * K i p)) +
              F p - fderiv ℝ ρ p (1, 0) * U p)) ∧
        (∀ k, S k =ᵐ[ν] fun p => DF k p +
          (∑ i, ∑ j, (fderiv ℝ (A i j) p (0, EuclideanSpace.single k 1) * H i j p +
            fderiv ℝ (fun q => fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1)) p
              (0, EuclideanSpace.single j 1) * K i p)) -
          (fderiv ℝ ρ p (0, EuclideanSpace.single k 1) * R p +
            fderiv ℝ (fun q => fderiv ℝ ρ q (0, EuclideanSpace.single k 1)) p (1, 0) * U p)) ∧
        ∀ k (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
          (∫ p, ρ p * K k p * fderiv ℝ φ p (1, 0) ∂ν) =
            (∑ j, ∫ p, (∑ i, A i j p * H i k p) *
              fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) -
              ∫ p, S k p * φ p ∂ν := by
  intro ν ρ A
  classical
  let μ := volume.restrict (Icc c d)
  let νouter := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
  have hI : Icc c d ⊆ Icc a b := fun _ ht => ⟨hac.le.trans ht.1, ht.2.trans hdb.le⟩
  have hIoo : Ioo c d ⊆ Ioo a b := fun _ ht => ⟨hac.trans ht.1, ht.2.trans hdb⟩
  have hreg₀ : Icc c d ⊆ D.regular := hI.trans hreg
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s : closure Ω₀ ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target :=
    hΩ₀Ω.trans (subset_closure.trans hΩs)
  have hμ : μ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI le_rfl
  have hν : ν ≤ νouter :=
    Measure.prod_mono hμ (Measure.restrict_mono hsub le_rfl)
  obtain ⟨H, R, hH, _, hRformula, hR⟩ :=
    exists_local_lp_time_weak_derivative_of_weighted_weak_equation
      hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  have hU : MemLp U 2 ν := (Lp.memLp U).mono_measure hν
  have hF : MemLp F 2 ν := (Lp.memLp F).mono_measure hν
  have hK (i) : MemLp (K i) 2 ν := (Lp.memLp (K i)).mono_measure hν
  have hDF (i) : MemLp (DF i) 2 ν := (Lp.memLp (DF i)).mono_measure hν
  have hfirst (k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω₀ := by
    filter_upwards [(hspatial k).filter_mono (ae_mono hμ)] with t ht
    exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht
  have hDFweak (k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv k
      (fun x => DF k (t, x)) (fun x => F (t, x)) Ω₀ := by
    filter_upwards [(hFspatial k).filter_mono (ae_mono hμ)] with t ht
    exact DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht
  have hHcomm (i k) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => H i k (t, x)) (fun x => K k (t, x)) Ω₀ := by
    filter_upwards [hfirst k, hfirst i, hH i k] with t hk hi hik
    exact hk.comm hi hik
  let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hOt : O ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
    image_mono interior_subset
  have hA (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
    MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α Subset.rfl i j
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (Set.prod_mono Subset.rfl hOt)
  have hd (f : ℝ × EuStd → ℝ) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (D.regular ×ˢ O))
      (v : ℝ × EuStd) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ f p v) (D.regular ×ˢ O) :=
    (hf.fderiv_of_isOpen (D.regular_isOpen.prod hO) (by simp)).clm_apply contDiffOn_const
  have hlift (f : ℝ × EuStd → ℝ) (hf : ContinuousOn f (D.regular ×ˢ O)) : MemLp f ∞ ν := by
    have hm := (hf.mono (Set.prod_mono hreg₀ hΩ₀s)).memLp_top_of_subset_isCompact
      (isCompact_Icc.prod hΩ₀c) (measurableSet_Icc.prod hΩ₀.measurableSet)
      (Set.prod_mono Subset.rfl subset_closure) (μ := (volume : Measure ℝ).prod volume)
    rw [← Measure.prod_restrict] at hm
    exact hm
  have hAmem (i j) : MemLp (A i j) ∞ ν := hlift _ (hA i j).continuousOn
  have hflux_sum (V : Fin (Module.finrank ℝ EuN) → ℝ × EuStd → ℝ)
      (hV : ∀ i, MemLp (V i) 2 ν) (φ : ℝ × EuStd → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
      (∑ j, ∫ p, (∑ i, A i j p * V i p) *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) =
      ∑ i, ∑ j, ∫ p, A i j p * V i p *
        fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp_rw [Finset.sum_mul]
    apply integral_finsetSum
    intro i _
    exact (((hAmem i j).fun_mul (r := 2) (hV i)).locallyIntegrable
      (by norm_num)).integrable_smul_right_of_hasCompactSupport
        ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        (hφc.fderiv_apply ℝ (0, EuclideanSpace.single j 1))
  have hrestrict (f ψ : ℝ × EuStd → ℝ) (hs : tsupport ψ ⊆ Icc c d ×ˢ Ω₀) :
      (∫ p, f p * ψ p ∂νouter) = ∫ p, f p * ψ p ∂ν := by
    dsimp only [νouter, ν, μ]
    rw [Measure.prod_restrict, Measure.prod_restrict]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Icc.prod hΩ.measurableSet) (Set.prod_mono hI hsub)
    intro p hp
    rw [image_eq_zero_of_notMem_tsupport (fun h => hp.2 (hs h)), mul_zero]
  have hweakInner (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ j, ∫ p, (∑ i, A i j p * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂ν) - ∫ p, F p * φ p ∂ν := by
    have hs : tsupport φ ⊆ Icc c d ×ˢ Ω₀ :=
      hφs.trans (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hd (v : ℝ × EuStd) : tsupport (fun p => fderiv ℝ φ p v) ⊆ Icc c d ×ˢ Ω₀ :=
      (tsupport_fderiv_apply_subset ℝ v).trans hs
    calc
      _ = ∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂νouter :=
        (hrestrict (fun p => ρ p * U p) (fun p => fderiv ℝ φ p (1, 0)) (hd (1, 0))).symm
      _ = _ := by
        rw [hweak φ hφ hφc (hφs.trans (Set.prod_mono hIoo hsub))]
        apply congrArg₂ (fun x y : ℝ => x - y) ?_ (hrestrict F φ hs)
        apply Finset.sum_congr rfl
        intro j _
        exact hrestrict (fun p => ∑ i, A i j p * K i p)
          (fun p => fderiv ℝ φ p (0, EuclideanSpace.single j 1)) (hd (0, EuclideanSpace.single j 1))
  have hbase (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂ν) =
        (∑ ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN),
          ∫ p, A ij.1 ij.2 p * K ij.1 p *
            fderiv ℝ φ p (0, EuclideanSpace.single ij.2 1) ∂ν) -
          ∫ p, F p * φ p ∂ν := by
    rw [hweakInner φ hφ hφc hφs, hflux_sum (fun i => K i) hK φ hφ hφc]
    simp only [Fintype.sum_prod_type]
  have hdomain : Ioo c d ×ˢ Ω₀ ⊆ D.regular ×ˢ O :=
    Set.prod_mono (Ioo_subset_Icc_self.trans hreg₀) (subset_closure.trans hΩ₀s)
  have hliftWeak (V W : ℝ × EuStd → ℝ) (hV : MemLp V 2 ν) (hW : MemLp W 2 ν)
      (i : Fin (Module.finrank ℝ EuN))
      (hw : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
        (fun x => W (t, x)) (fun x => V (t, x)) Ω₀)
      (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ p, V p * fderiv ℝ φ p (0, EuclideanSpace.single i 1) ∂ν) =
        -∫ p, W p * φ p ∂ν :=
    Sobolev.Euclidean.integral_fderiv_prod_eq_neg_of_hasWeakPartialDeriv
      (hV.locallyIntegrable (by norm_num)) (hW.locallyIntegrable (by norm_num)) i hw
      φ hφ hφc (hφs.trans (Set.prod_mono (subset_univ _) Subset.rfl))
  have hex (k : Fin (Module.finrank ℝ EuN)) :=
    Sobolev.exists_lp_weak_deriv_weighted_divergence
      (μ := ν) (Ω := Ioo c d ×ˢ Ω₀)
      (U := U) (W := K k) (R := R) (ρ := ρ) (F := F) (DF := DF k)
      (V := fun ij : Fin (Module.finrank ℝ EuN) × Fin (Module.finrank ℝ EuN) => K ij.1)
      (H := fun ij => H ij.1 k) (J := fun ij => H ij.1 ij.2)
      (A := fun ij => A ij.1 ij.2)
      Finset.univ (isOpen_Ioo.prod hΩ₀) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (0, EuclideanSpace.single k 1) (1, 0) (fun ij => (0, EuclideanSpace.single ij.2 1))
      hU ((hK k).locallyIntegrable (by norm_num)) (Lp.memLp R) (hDF k)
      (fun ij _ => hK ij.1)
      (fun ij _ => (Lp.memLp (H ij.1 k)).locallyIntegrable (by norm_num))
      (fun ij _ => Lp.memLp (H ij.1 ij.2)) (hρ.mono hdomain)
      (fun ij _ => (hA ij.1 ij.2).mono hdomain)
      (fun ij _ => hlift _ (hd _ (hA ij.1 ij.2) _).continuousOn)
      (fun ij _ => hlift _ (hd _ (hd _ (hA ij.1 ij.2) _) _).continuousOn)
      (hlift _ (hd _ hρ _).continuousOn)
      (hlift _ (hd _ (hd _ hρ _) _).continuousOn)
      (hliftWeak U (K k) hU (hK k) k (hfirst k)) hR
      (fun ij _ => hliftWeak (K ij.1) (H ij.1 k)
        (hK ij.1) (Lp.memLp (H ij.1 k)) k (hH ij.1 k))
      (fun ij _ => hliftWeak (K ij.1) (H ij.1 ij.2)
        (hK ij.1) (Lp.memLp (H ij.1 ij.2)) ij.2 (hH ij.1 ij.2))
      (hliftWeak F (DF k) hF (hDF k) k (hDFweak k)) hbase
  choose S hS hSeq using hex
  refine ⟨H, R, S, hH, hHcomm, hR, hRformula, ?_, ?_⟩
  · intro k
    simpa only [Fintype.sum_prod_type] using hS k
  · intro k φ hφ hφc hφs
    rw [hflux_sum (fun i => H i k) (fun i => Lp.memLp (H i k)) φ hφ hφc]
    simpa only [Fintype.sum_prod_type] using hSeq k φ hφ hφc hφs

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensityGradientEquation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/SpatialDerivatives.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

private theorem exists_local_lp_second_partial_tree
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    ∃ V : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (V 0 (fun i => Fin.elim0 i) =ᵐ[ν] U) ∧
      (∀ k, V 1 (Fin.cons k (fun i => Fin.elim0 i)) =ᵐ[ν] K k) ∧
      ∀ j, j < 2 → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => V (j + 1) (Fin.cons i β) (t, x)) (fun x => V j β (t, x)) Ω₀ := by
  intro ν
  classical
  let μ := volume.restrict (Icc c d)
  have hI : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hμ : μ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI le_rfl
  have hν : ν ≤ (volume.restrict (Icc a b)).prod (volume.restrict Ω) :=
    Measure.prod_mono hμ (Measure.restrict_mono hsub le_rfl)
  obtain ⟨H, _, hH, _, _, _⟩ :=
    exists_local_lp_time_weak_derivative_of_weighted_weak_equation
      hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  have hUmem : MemLp U 2 ν := (Lp.memLp U).mono_measure hν
  have hKmem (i) : MemLp (K i) 2 ν := (Lp.memLp (K i)).mono_measure hν
  let U₀ := hUmem.toLp U
  let K₀ := fun i => (hKmem i).toLp (K i)
  have hU₀ : U₀ =ᵐ[ν] U := hUmem.coeFn_toLp
  have hK₀ (i) : K₀ i =ᵐ[ν] K i := (hKmem i).coeFn_toLp
  have hfirst (i) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => K₀ i (t, x)) (fun x => U₀ (t, x)) Ω₀ := by
    filter_upwards [(hspatial i).filter_mono (ae_mono hμ),
      Measure.ae_ae_of_ae_prod hU₀, Measure.ae_ae_of_ae_prod (hK₀ i)] with t ht hu hk
    exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ hsub ht).congr_ae
      (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hk)
  have hsecond (i j) : ∀ᵐ t ∂μ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => H i j (t, x)) (fun x => K₀ i (t, x)) Ω₀ := by
    filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (hK₀ i)] with t ht hk
    exact ht.congr_ae (Filter.EventuallyEq.symm hk) Filter.EventuallyEq.rfl
  choose W hroot _ hW using fun i =>
    Sobolev.Euclidean.exists_lp_weak_partial_tree_succ_of_weak_partials
      0 (K₀ i) (H i) (fun j _ _ => H i j) (fun _ => rfl) (hsecond i)
      (fun _ j hj => (Nat.not_lt_zero j hj).elim)
  obtain ⟨V, hVroot, hVone, hVweak⟩ :=
    Sobolev.Euclidean.exists_lp_weak_partial_tree_succ_of_weak_partials
      1 U₀ K₀ W hroot hfirst hW
  refine ⟨V, ?_, ?_, hVweak⟩
  · simpa only [hVroot] using hU₀
  · intro i
    simpa only [hVone] using hK₀ i

theorem exists_local_lp_spatial_weak_partial_tree_of_weighted_weak_equation
    (m : ℕ)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (FTree : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hFroot : FTree 0 (fun i => Fin.elim0 i) = F)
    (hFweak : ∀ j, j < m → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => FTree (j + 1) (Fin.cons i β) (t, x))
        (fun x => FTree j β (t, x)) Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    ∃ V : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (V 0 (fun i => Fin.elim0 i) =ᵐ[ν] U) ∧
      (∀ k, V 1 (Fin.cons k (fun i => Fin.elim0 i)) =ᵐ[ν] K k) ∧
      ∀ j, j < m + 2 → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => V (j + 1) (Fin.cons i β) (t, x)) (fun x => V j β (t, x)) Ω₀ := by
  dsimp only
  classical
  induction m generalizing a b Ω U F K c d Ω₀ with
  | zero =>
      exact exists_local_lp_second_partial_tree hG hab hreg α hΩ hΩc hΩs
        U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  | succ m ih =>
      by_cases hcd : c ≤ d
      swap
      · refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩ <;>
          simp [Icc_eq_empty_of_lt (lt_of_not_ge hcd), Filter.EventuallyEq]
      let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
      let ρ := fun q : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric q.1) α q.2
      let A := fun i j (q : ℝ × EuStd) =>
        MetricExtension.weightedInvGramOnEuclid (G.metric q.1) α i j q.2
      have hΩ₀c : IsCompact (closure Ω₀) :=
        hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
      obtain ⟨Ω₁, hΩ₁, hΩ₀₁, hΩ₁Ω⟩ :=
        hΩ₀c.exists_isOpen_closure_subset (hΩ.mem_nhdsSet.mpr hΩ₀Ω)
      have hΩ₁c : IsCompact (closure Ω₁) :=
        hΩc.of_isClosed_subset isClosed_closure (hΩ₁Ω.trans subset_closure)
      have hΩ₁s := hΩ₁Ω.trans (subset_closure.trans hΩs)
      let c₁ := (a + c) / 2
      let d₁ := (d + b) / 2
      have hac₁ : a < c₁ := by dsimp [c₁]; linarith
      have hc₁c : c₁ < c := by dsimp [c₁]; linarith
      have hdd₁ : d < d₁ := by dsimp [d₁]; linarith
      have hd₁b : d₁ < b := by dsimp [d₁]; linarith
      have hc₁d₁ : c₁ < d₁ := hc₁c.trans_le (hcd.trans hdd₁.le)
      have hI₁ : Icc c₁ d₁ ⊆ Icc a b := Icc_subset_Icc hac₁.le hd₁b.le
      have hI₀ : Icc c d ⊆ Icc c₁ d₁ := Icc_subset_Icc hc₁c.le hdd₁.le
      have hsub₁ : Ω₁ ⊆ Ω := subset_closure.trans hΩ₁Ω
      have hsub₀ : Ω₀ ⊆ Ω₁ := subset_closure.trans hΩ₀₁
      let μ₁ := volume.restrict (Icc c₁ d₁)
      let ν₁ := μ₁.prod (volume.restrict Ω₁)
      let ν₀ := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
      have hμ₁ : μ₁ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI₁ le_rfl
      have hμ₀ : volume.restrict (Icc c d) ≤ μ₁ := Measure.restrict_mono hI₀ le_rfl
      have hν₀ : ν₀ ≤ ν₁ :=
        Measure.prod_mono hμ₀ (Measure.restrict_mono hsub₀ le_rfl)
      have hν₁ : ν₁ ≤ (volume.restrict (Icc a b)).prod (volume.restrict Ω) :=
        Measure.prod_mono hμ₁ (Measure.restrict_mono hsub₁ le_rfl)
      obtain ⟨V, hVzero, hVone, hVweak⟩ :=
        ih hab hreg hΩ hΩc hΩs U F K hspatial hweak FTree hFroot
          (fun j hj => hFweak j (by omega)) hac₁ hd₁b hΩ₁ hΩ₁Ω
      have hFroot' : FTree 0 e = F := hFroot
      let DF := fun k => FTree 1 (Fin.cons k e)
      have hDF (k) : ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
          (fun x => DF k (t, x)) (fun x => F (t, x)) Ω := by
        simpa only [DF, hFroot'] using hFweak 0 (by omega) e k
      obtain ⟨H, R, S, hH, hHcomm, _, hRformula, hSformula, hSeq⟩ :=
        exists_local_lp_weak_gradient_equation_of_weighted_weak_equation
          hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak DF hDF
          hac₁ hd₁b hΩ₁ hΩ₁Ω
      have hHmatch (i j) : H i j = V 2 (Fin.cons j (Fin.cons i e)) := by
        apply Sobolev.Euclidean.lp_eq_of_ae_hasWeakPartialDeriv hΩ₁ (by norm_num) j
          (fun t x => K i (t, x)) (H i j) (V 2 (Fin.cons j (Fin.cons i e))) (hH i j)
        filter_upwards [hVweak 1 (by omega) (Fin.cons i e) j,
          Measure.ae_ae_of_ae_prod (hVone i)] with t ht he
        exact ht.congr_ae he Filter.EventuallyEq.rfl
      obtain ⟨F₁, hF₁eq, hF₁weak⟩ :=
        Sobolev.Euclidean.exists_lp_weak_partial_tree_restrict
          hμ₁ hΩ₁ hsub₁ (m + 1) FTree hFweak
      have hF₁root : F₁ 0 e =ᵐ[ν₁] F := by
        simpa only [hFroot'] using hF₁eq 0 e
      let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
      have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
      have hOt : O ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α :=
        image_mono interior_subset
      have hAsmooth (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
        MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α
          Subset.rfl i j
      have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
        (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
          (prod_mono Subset.rfl hOt)
      have hρne (q : ℝ × EuStd) (hq : q ∈ D.regular ×ˢ O) : ρ q ≠ 0 :=
        (MetricExtension.densityOnEuclid_pos (G.metric q.1) α (hOt hq.2)).ne'
      have hRformulaV : R =ᵐ[ν₁] fun q => (ρ q)⁻¹ *
          ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
            fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
              V 1 (Fin.cons i e) q)) +
                F₁ 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q) := by
        filter_upwards [hRformula, hVzero, ae_all_iff.mpr hVone, hF₁root]
          with q hq hu hk hf
        simpa only [hHmatch, ← hu, ← hk, ← hf] using hq
      obtain ⟨RTree, hRroot, hRweak⟩ :=
        Sobolev.Euclidean.exists_lp_weak_partial_tree_of_weighted_divergence_source
          (by norm_num) D.regular_isOpen isCompact_Icc (hI₁.trans hreg) hO hΩ₁ hΩ₁c hΩ₁s m
          ρ A hρsmooth hρne hAsmooth V F₁ R hVweak
          (fun j hj => hF₁weak j (by omega)) hRformulaV
      have hRroot' : RTree 0 e = R := hRroot
      have hSformulaV (k) : S k =ᵐ[ν₁] fun q => F₁ 1 (Fin.cons k e) q +
          (∑ i, ∑ j, (fderiv ℝ (A i j) q (0, EuclideanSpace.single k 1) *
            V 2 (Fin.cons j (Fin.cons i e)) q +
            fderiv ℝ (fun w => fderiv ℝ (A i j) w (0, EuclideanSpace.single k 1)) q
              (0, EuclideanSpace.single j 1) * V 1 (Fin.cons i e) q)) -
          (fderiv ℝ ρ q (0, EuclideanSpace.single k 1) * RTree 0 e q +
            fderiv ℝ (fun w => fderiv ℝ ρ w (0, EuclideanSpace.single k 1)) q (1, 0) *
              V 0 e q) := by
        filter_upwards [hSformula k, hVzero, ae_all_iff.mpr hVone,
          hF₁eq 1 (Fin.cons k e)] with q hq hu hk hf
        simpa only [hHmatch, ← hu, ← hk, hRroot', DF, ← hf] using hq
      obtain ⟨STree, hSroot, hSweak⟩ :=
        Sobolev.Euclidean.exists_lp_weak_partial_tree_of_weighted_gradient_source
          (by norm_num) D.regular_isOpen isCompact_Icc (hI₁.trans hreg) hO hΩ₁ hΩ₁c hΩ₁s m
          ρ A hρsmooth hAsmooth V F₁ RTree S hVweak hF₁weak hRweak hSformulaV
      have hKspatial (k i) : ∀ᵐ t ∂μ₁, DeGiorgi.HasWeakPartialDeriv i
          (fun x => H i k (t, x)) (fun x => V 1 (Fin.cons k e) (t, x)) Ω₁ := by
        filter_upwards [hHcomm i k, Measure.ae_ae_of_ae_prod (hVone k)] with t ht he
        exact ht.congr_ae (Filter.EventuallyEq.symm he) Filter.EventuallyEq.rfl
      have hKweak (k) (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
          (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c₁ d₁ ×ˢ Ω₁) :
          (∫ q, ρ q * V 1 (Fin.cons k e) q * fderiv ℝ φ q (1, 0) ∂ν₁) =
            (∑ j, ∫ q, (∑ i, A i j q * H i k q) *
              fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν₁) -
              ∫ q, S k q * φ q ∂ν₁ := by
        calc
          _ = ∫ q, ρ q * K k q * fderiv ℝ φ q (1, 0) ∂ν₁ := by
            apply integral_congr_ae
            filter_upwards [hVone k] with q hq
            rw [hq]
          _ = _ := hSeq k φ hφ hφc hφs
      have hKregular (k) :=
        ih hc₁d₁ (hI₁.trans hreg) hΩ₁ hΩ₁c hΩ₁s
          (V 1 (Fin.cons k e)) (S k) (fun i => H i k) (hKspatial k) (hKweak k)
          (STree k) (hSroot k) (hSweak k) hc₁c hdd₁ hΩ₀ hΩ₀₁
      choose W hWzero _ hWweak using hKregular
      have hUmem : MemLp U 2 ν₀ := (Lp.memLp U).mono_measure (hν₀.trans hν₁)
      let U₀ := hUmem.toLp U
      have hU₀ : U₀ =ᵐ[ν₀] U := hUmem.coeFn_toLp
      have hK₀ (k) : W k 0 e =ᵐ[ν₀] K k :=
        (hWzero k).trans ((hVone k).filter_mono (ae_mono hν₀))
      have hfirst (k) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv k
          (fun x => W k 0 e (t, x)) (fun x => U₀ (t, x)) Ω₀ := by
        filter_upwards [(hspatial k).filter_mono (ae_mono (hμ₀.trans hμ₁)),
          Measure.ae_ae_of_ae_prod hU₀, Measure.ae_ae_of_ae_prod (hK₀ k)] with t ht hu hk
        exact (DeGiorgi.HasWeakPartialDeriv.restrict hΩ₀ (hsub₀.trans hsub₁) ht).congr_ae
          (Filter.EventuallyEq.symm hu) (Filter.EventuallyEq.symm hk)
      obtain ⟨Y, hYroot, hYone, hYweak⟩ :=
        Sobolev.Euclidean.exists_lp_weak_partial_tree_succ_of_weak_partials
          (m + 2) U₀ (fun k => W k 0 e) W (fun _ => rfl) hfirst hWweak
      refine ⟨Y, ?_, ?_, ?_⟩
      · simpa only [hYroot] using hU₀
      · intro k
        simpa only [hYone] using hK₀ k
      · simpa only [Nat.add_assoc, Nat.add_comm 1 2] using hYweak

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/SpatialDerivatives.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/SpatialTimeDerivatives.lean ======
section


noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

local notation "I_hs" => modelWithCornersEuclideanHalfSpace n
local notation "EuN" => EuclideanSpace ℝ (Fin n)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ EuN))

private local instance : MeasurableSpace EuStd :=
  WithLp.measurableSpace 2 ((i : Fin (Module.finrank ℝ EuN)) → ℝ)

theorem exists_local_lp_spatial_time_weak_partial_trees_of_weighted_weak_equation
    (m : ℕ)
    {D : RealTimeInterval} {G : MetricConnectionFamilyOn (I := I_hs) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I_hs) (M := M) D G.metric)
    {a b : ℝ} (hab : a < b) (hreg : Icc a b ⊆ D.regular)
    (α : M) {Ω : Set EuStd}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩs : closure Ω ⊆ toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target)
    (U F : Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (K : Fin (Module.finrank ℝ EuN) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hspatial : ∀ k, ∀ᵐ t ∂volume.restrict (Icc a b), DeGiorgi.HasWeakPartialDeriv k
      (fun x => K k (t, x)) (fun x => U (t, x)) Ω)
    (hweak : ∀ φ : ℝ × EuStd → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ Ω →
      (∫ p, MetricExtension.densityOnEuclid (G.metric p.1) α p.2 * U p *
        fderiv ℝ φ p (1, 0) ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) =
        (∑ j, ∫ p, (∑ i, MetricExtension.weightedInvGramOnEuclid
            (G.metric p.1) α i j p.2 * K i p) *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1)
            ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω)) -
        ∫ p, F p * φ p ∂(volume.restrict (Icc a b)).prod (volume.restrict Ω))
    (FTree : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) →
      Lp ℝ 2 ((volume.restrict (Icc a b)).prod (volume.restrict Ω)))
    (hFroot : FTree 0 (fun i => Fin.elim0 i) = F)
    (hFweak : ∀ j, j < m → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc a b),
      DeGiorgi.HasWeakPartialDeriv i
        (fun x => FTree (j + 1) (Fin.cons i β) (t, x))
        (fun x => FTree j β (t, x)) Ω)
    {c d : ℝ} (hac : a < c) (hdb : d < b)
    {Ω₀ : Set EuStd} (hΩ₀ : IsOpen Ω₀) (hΩ₀Ω : closure Ω₀ ⊆ Ω) :
    let ν := (volume.restrict (Icc c d)).prod (volume.restrict Ω₀)
    let ρ := fun q : ℝ × EuStd => MetricExtension.densityOnEuclid (G.metric q.1) α q.2
    let A := fun i j (q : ℝ × EuStd) =>
      MetricExtension.weightedInvGramOnEuclid (G.metric q.1) α i j q.2
    ∃ V RTree : ∀ j : ℕ, (Fin j → Fin (Module.finrank ℝ EuN)) → Lp ℝ 2 ν,
      (V 0 (fun i => Fin.elim0 i) =ᵐ[ν] U) ∧
      (∀ k, V 1 (Fin.cons k (fun i => Fin.elim0 i)) =ᵐ[ν] K k) ∧
      (∀ j, j < m + 2 → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => V (j + 1) (Fin.cons i β) (t, x)) (fun x => V j β (t, x)) Ω₀) ∧
      (∀ j, j < m → ∀ β i, ∀ᵐ t ∂volume.restrict (Icc c d),
        DeGiorgi.HasWeakPartialDeriv i
          (fun x => RTree (j + 1) (Fin.cons i β) (t, x)) (fun x => RTree j β (t, x)) Ω₀) ∧
      (RTree 0 (fun i => Fin.elim0 i) =ᵐ[ν] fun q => (ρ q)⁻¹ *
        ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i (fun k => Fin.elim0 k))) q +
          fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) * K i q)) +
            F q - fderiv ℝ ρ q (1, 0) * U q)) ∧
      ∀ j, j ≤ m → ∀ β (φ : ℝ × EuStd → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → tsupport φ ⊆ Ioo c d ×ˢ Ω₀ →
        (∫ q, V j β q * fderiv ℝ φ q (1, 0) ∂ν) = -∫ q, RTree j β q * φ q ∂ν := by
  intro ν ρ A
  classical
  let e : Fin 0 → Fin (Module.finrank ℝ EuN) := fun i => Fin.elim0 i
  let μ := volume.restrict (Icc c d)
  have hI : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hsub : Ω₀ ⊆ Ω := subset_closure.trans hΩ₀Ω
  have hμ : μ ≤ volume.restrict (Icc a b) := Measure.restrict_mono hI le_rfl
  have hΩ₀c : IsCompact (closure Ω₀) :=
    hΩc.of_isClosed_subset isClosed_closure (hΩ₀Ω.trans subset_closure)
  have hΩ₀s := hΩ₀Ω.trans (subset_closure.trans hΩs)
  obtain ⟨V, hVzero, hVone, hVweak⟩ :=
    exists_local_lp_spatial_weak_partial_tree_of_weighted_weak_equation
      m hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak FTree hFroot hFweak
      hac hdb hΩ₀ hΩ₀Ω
  obtain ⟨H, R, hH, _, hRformula, htime⟩ :=
    exists_local_lp_time_weak_derivative_of_weighted_weak_equation
      hG hab hreg α hΩ hΩc hΩs U F K hspatial hweak hac hdb hΩ₀ hΩ₀Ω
  have hHmatch (i j) : H i j = V 2 (Fin.cons j (Fin.cons i e)) := by
    apply Sobolev.Euclidean.lp_eq_of_ae_hasWeakPartialDeriv hΩ₀ (by norm_num) j
      (fun t x => K i (t, x)) (H i j) (V 2 (Fin.cons j (Fin.cons i e))) (hH i j)
    filter_upwards [hVweak 1 (by omega) (Fin.cons i e) j,
      Measure.ae_ae_of_ae_prod (hVone i)] with t ht he
    exact ht.congr_ae he Filter.EventuallyEq.rfl
  obtain ⟨F₀, hF₀eq, hF₀weak⟩ :=
    Sobolev.Euclidean.exists_lp_weak_partial_tree_restrict hμ hΩ₀ hsub m FTree hFweak
  have hFroot' : FTree 0 e = F := hFroot
  have hF₀root : F₀ 0 e =ᵐ[ν] F := by
    simpa only [hFroot'] using hF₀eq 0 e
  let O := toEuclidean (E := EuN) '' interior (extChartAt I_hs α).target
  have hO : IsOpen O := (toEuclidean (E := EuN)).toHomeomorph.isOpenMap _ isOpen_interior
  have hOt : O ⊆ MetricExtension.chartTargetEuclid (I := I_hs) α := image_mono interior_subset
  have hAsmooth (i j) : ContDiffOn ℝ (⊤ : ℕ∞) (A i j) (D.regular ×ˢ O) :=
    MetricExtension.weightedInvGramOnEuclid_family_contDiffOn hG Subset.rfl α Subset.rfl i j
  have hρsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ (D.regular ×ˢ O) :=
    (MetricExtension.densityOnEuclid_family_contDiffOn hG Subset.rfl α).mono
      (prod_mono Subset.rfl hOt)
  have hρne (q : ℝ × EuStd) (hq : q ∈ D.regular ×ˢ O) : ρ q ≠ 0 :=
    (MetricExtension.densityOnEuclid_pos (G.metric q.1) α (hOt hq.2)).ne'
  have hRformulaV : R =ᵐ[ν] fun q => (ρ q)⁻¹ *
      ((∑ i, ∑ j, (A i j q * V 2 (Fin.cons j (Fin.cons i e)) q +
        fderiv ℝ (fun x => A i j (q.1, x)) q.2 (EuclideanSpace.single j 1) *
          V 1 (Fin.cons i e) q)) + F₀ 0 e q - fderiv ℝ ρ q (1, 0) * V 0 e q) := by
    filter_upwards [hRformula, hVzero, ae_all_iff.mpr hVone, hF₀root] with q hq hu hk hf
    simpa only [hHmatch, ← hu, ← hk, ← hf] using hq
  obtain ⟨RTree, hRroot, hRweak⟩ :=
    Sobolev.Euclidean.exists_lp_weak_partial_tree_of_weighted_divergence_source
      (by norm_num) D.regular_isOpen isCompact_Icc (hI.trans hreg) hO hΩ₀ hΩ₀c hΩ₀s m
      ρ A hρsmooth hρne hAsmooth V F₀ R hVweak hF₀weak hRformulaV
  have htimeRoot (φ : ℝ × EuStd → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioo c d ×ˢ Ω₀) :
      (∫ q, V 0 (fun i => Fin.elim0 i) q * fderiv ℝ φ q (1, 0) ∂ν) =
        -∫ q, RTree 0 (fun i => Fin.elim0 i) q * φ q ∂ν := by
    rw [hRroot]
    calc
      _ = ∫ q, U q * fderiv ℝ φ q (1, 0) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hVzero] with q hq
        rw [hq]
      _ = _ := htime φ hφ hφc hφs
  refine ⟨V, RTree, hVzero, hVone, hVweak, hRweak, ?_, ?_⟩
  · simpa only [hRroot, hHmatch] using hRformula
  · exact Sobolev.Euclidean.integral_fderiv_prod_left_eq_neg_of_finite_weak_partial_trees
      (Z := ℝ) (μ := μ) (W := Ioo c d) m (1 : ℝ)
      (fun j β q => V j β q) (fun j β q => RTree j β q)
      (fun j _ β => (Lp.memLp (V j β)).locallyIntegrable (by norm_num))
      (fun j _ β => (Lp.memLp (RTree j β)).locallyIntegrable (by norm_num))
      (fun j hj => hVweak j (by omega)) hRweak htimeRoot

end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/WeakDensity/SpatialTimeDerivatives.lean ======
