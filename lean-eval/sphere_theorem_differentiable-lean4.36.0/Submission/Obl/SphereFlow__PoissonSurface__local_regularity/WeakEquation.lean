import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.CoordinateGradient

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- The weak divergence-form equation, with scalar coordinate fluxes. -/
def WeakElliptic (a : Fin 2 → Fin 2 → R2 → ℝ) (G : Fin 2 → R2 → ℝ) (F : R2 → ℝ) : Prop :=
  ∀ ψ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    (∑ i, ∑ j, ∫ x, a i j x * G j x * pderiv i ψ x) = -∫ x, F x * ψ x

theorem integrable_coefficient_test {a g ψ : R2 → ℝ} {i : Fin 2}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hg : LocallyIntegrable g volume)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => a x * g x * pderiv i ψ x) := by
  have hh := integrable_partial_test hg (ha.continuous.mul (pderiv_smooth hψ i).continuous)
    (pderiv_support hψc i).mul_left
  convert hh using 1
  funext x
  dsimp
  ring

theorem integral_coordinate_flux
    {a : Fin 2 → Fin 2 → R2 → ℝ} {G : Fin 2 → R2 → ℝ} {ψ : R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j)) (hG : ∀ j, LocallyIntegrable (G j) volume)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    (∫ x, ∑ i, pderiv i ψ x * ∑ j, a i j x * G j x) =
      ∑ i, ∑ j, ∫ x, a i j x * G j x * pderiv i ψ x := by
  have hI (i j : Fin 2) := integrable_coefficient_test (i := i) (ha i j) (hG j) hψ hψc
  have heq : (fun x => ∑ i, pderiv i ψ x * ∑ j, a i j x * G j x) =
      fun x => ∑ i, ∑ j, a i j x * G j x * pderiv i ψ x := by
    funext x
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [heq, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
  exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hI i j))

theorem weakElliptic_iff_divergence
    {a : Fin 2 → Fin 2 → R2 → ℝ} {G : Fin 2 → R2 → ℝ} {F : R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j)) (hG : ∀ j, LocallyIntegrable (G j) volume) :
    WeakElliptic a G F ↔ HasWeakCoordinateDivergence (fun i x => ∑ j, a i j x * G j x) F := by
  constructor <;> intro h ψ hψ hψc
  · rw [integral_coordinate_flux ha hG hψ hψc]
    exact h ψ hψ hψc
  · rw [← integral_coordinate_flux ha hG hψ hψc]
    exact h ψ hψ hψc

noncomputable def ellipticDerivativeSource
    (a : Fin 2 → Fin 2 → R2 → ℝ) (G : Fin 2 → R2 → ℝ)
    (H : Fin 2 → Fin 2 → R2 → ℝ) (Fk : R2 → ℝ) (k : Fin 2) : R2 → ℝ :=
  fun x => Fk x - ∑ i, ∑ j,
    (pderiv i (pderiv k (a i j)) x * G j x + pderiv k (a i j) x * H i j x)

theorem ellipticDerivativeSource_sobolev
    {a : Fin 2 → Fin 2 → R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    {H : Fin 2 → Fin 2 → R2 → ℝ} {Fk : R2 → ℝ} {n : ℕ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hG : ∀ j, CompactSobolev n (G j)) (hH : ∀ i j, CompactSobolev n (H i j))
    (hFk : CompactSobolev n Fk) (k : Fin 2) :
    CompactSobolev n (ellipticDerivativeSource a G H Fk k) :=
  hFk.sub (CompactSobolev.sum Finset.univ fun i _ => CompactSobolev.sum Finset.univ fun j _ =>
    ((hG j).mul_smooth (pderiv_smooth (pderiv_smooth (ha i j) k) i)).add
      ((hH i j).mul_smooth (pderiv_smooth (ha i j) k)))

/-- Differentiating the weak equation produces only coefficient commutator terms. -/
theorem WeakElliptic.differentiate
    {a : Fin 2 → Fin 2 → R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    {H : Fin 2 → Fin 2 → R2 → ℝ} {F Fk : R2 → ℝ} {k : Fin 2}
    (h : WeakElliptic a G F)
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hG : ∀ j, LocallyIntegrable (G j) volume)
    (hH : ∀ i j, LocallyIntegrable (H i j) volume)
    (hFk : LocallyIntegrable Fk volume)
    (hder : ∀ i j, HasWeakPartial (G j) (H i j) i)
    (hFder : HasWeakPartial F Fk k) :
    WeakElliptic a (H k) (ellipticDerivativeSource a G H Fk k) := by
  intro ψ hψ hψc
  let Q : Fin 2 → Fin 2 → R2 → ℝ := fun i j x =>
    pderiv i (pderiv k (a i j)) x * G j x + pderiv k (a i j) x * H i j x
  have hQ (i j : Fin 2) : LocallyIntegrable (Q i j) volume := by
    have h₁ := (hG j).mul_continuous (pderiv_smooth (pderiv_smooth (ha i j) k) i).continuous
    have h₂ := (hH i j).mul_continuous (pderiv_smooth (ha i j) k).continuous
    convert h₁.add h₂ using 1
    funext x
    dsimp [Q]
    ring
  have hterm (i j : Fin 2) :
      (∫ x, a i j x * G j x * pderiv i (pderiv k ψ) x) =
        (∫ x, Q i j x * ψ x) - ∫ x, a i j x * H k j x * pderiv i ψ x := by
    have h₁ := ((hder k j).mul_smooth (hG j) (hH k j) (ha i j))
      (pderiv i ψ) (pderiv_smooth hψ i) (pderiv_support hψc i)
    have h₂ := ((hder i j).mul_smooth (hG j) (hH i j) (pderiv_smooth (ha i j) k)) ψ hψ hψc
    simp_rw [add_mul] at h₁
    rw [integral_add (integrable_coefficient_test (pderiv_smooth (ha i j) k) (hG j) hψ hψc)
      (integrable_coefficient_test (ha i j) (hH k j) hψ hψc), pderiv_comm hψ k i] at h₁
    change (∫ x, pderiv k (a i j) x * G j x * pderiv i ψ x) = -∫ x, Q i j x * ψ x at h₂
    linarith only [h₁, h₂]
  have hbase := h (pderiv k ψ) (pderiv_smooth hψ k) (pderiv_support hψc k)
  rw [hFder ψ hψ hψc, neg_neg] at hbase
  simp_rw [hterm, Finset.sum_sub_distrib] at hbase
  have hQI (i j : Fin 2) := integrable_partial_test (hQ i j) hψ.continuous hψc
  have hsumI : Integrable (fun x => (∑ i, ∑ j, Q i j x) * ψ x) := by
    simp only [Finset.sum_mul]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQI i j))
  change (∑ i, ∑ j, ∫ x, a i j x * H k j x * pderiv i ψ x) =
    -∫ x, (Fk x - ∑ i, ∑ j, Q i j x) * ψ x
  simp only [sub_mul]
  rw [integral_sub (integrable_partial_test hFk hψ.continuous hψc) hsumI]
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hQI i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hQI _ j)]
  linarith only [hbase]

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
