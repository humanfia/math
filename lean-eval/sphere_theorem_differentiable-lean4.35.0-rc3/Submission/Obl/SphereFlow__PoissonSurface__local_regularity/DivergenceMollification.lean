import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.Commutator
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.SmoothEnergy

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- The coordinate form of distributional divergence on the whole plane. -/
def HasWeakCoordinateDivergence (J : Fin 2 → R2 → ℝ) (F : R2 → ℝ) : Prop :=
  ∀ ψ : R2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∫ y, ∑ i, pderiv i ψ y * J i y = -∫ y, F y * ψ y

/-- Smoothing converts the weak divergence equation into a pointwise one. -/
theorem HasWeakCoordinateDivergence.mollify
    {J : Fin 2 → R2 → ℝ} {F K : R2 → ℝ}
    (hdiv : HasWeakCoordinateDivergence J F) (hJ : ∀ i, LocallyIntegrable (J i))
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K) (x : R2) :
    ∑ i, pderiv i (mollify volume K (J i)) x = mollify volume K F x := by
  let ψ : R2 → ℝ := fun y => K (x - y)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hK.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hKc.comp_homeomorph (Homeomorph.subLeft x)
  have hd (i : Fin 2) (y : R2) : pderiv i ψ y = -(fderiv ℝ K (x - y) (eb i)) := by
    change fderiv ℝ (K ∘ (fun z : R2 => x - z)) y (eb i) = _
    rw [((hK.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id y).const_sub x)).fderiv]
    simp
  have hI (i : Fin 2) : Integrable (fun y => pderiv i ψ y * J i y) := by
    have hh := integrable_mul_test ((hJ i).locallyIntegrableOn univ)
      (pderiv_smooth hψ i).continuous (pderiv_support hψc i) (subset_univ _)
    simpa only [mul_comm] using hh
  have heq := hdiv ψ hψ hψc
  rw [integral_finsetSum _ (fun i _ => hI i)] at heq
  simp only [hd, neg_mul, integral_neg, Finset.sum_neg_distrib] at heq
  have heq' := neg_injective heq
  simp only [pderiv, B1.pd, fderiv_mollify hK hKc (hJ _)]
  change (∑ i, ∫ y, J i y * fderiv ℝ K (x - y) (eb i)) = ∫ y, F y * K (x - y)
  simpa only [ψ, mul_comm] using heq'

theorem pderiv_sum {ι : Type*} (s : Finset ι) {f : ι → R2 → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f j)) (i : Fin 2) :
    pderiv i (fun x => ∑ j ∈ s, f j x) = fun x => ∑ j ∈ s, pderiv i (f j) x := by
  funext x
  dsimp only [pderiv, B1.pd]
  rw [fderiv_fun_sum (fun j hj => (hf j hj).differentiable (by simp) x)]
  simp only [sum_apply]

theorem pderiv_sub {f g : R2 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (i : Fin 2) :
    pderiv i (fun x => f x - g x) = fun x => pderiv i f x - pderiv i g x := by
  funext x
  dsimp only [pderiv, B1.pd]
  rw [fderiv_fun_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)]
  rfl

theorem mollify_sum {ι : Type*} (s : Finset ι) {f : ι → R2 → ℝ} {K : R2 → ℝ}
    (hK : Continuous K) (hKc : HasCompactSupport K)
    (hf : ∀ j ∈ s, LocallyIntegrable (f j)) :
    mollify volume K (fun x => ∑ j ∈ s, f j x) =
      fun x => ∑ j ∈ s, mollify volume K (f j) x := by
  funext x
  simp only [mollify, Finset.sum_mul]
  exact integral_finsetSum s (fun j hj => integrable_mollify_integrand hK hKc (hf j hj) x)

/-- The mollified weak elliptic equation has exactly the differentiated
coefficient commutators as its error terms. -/
theorem mollified_operator_identity
    {a : Fin 2 → Fin 2 → R2 → ℝ} {u F K : R2 → ℝ} {G : R2 → R2 →L[ℝ] ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hu : LocallyIntegrable u) (hG : LocallyIntegrable G)
    (hgrad : HasWeakGradientOn volume univ u G)
    (hdiv : HasWeakCoordinateDivergence (fun i y => ∑ j, a i j y * G y (eb j)) F)
    (hK : ContDiff ℝ (⊤ : ℕ∞) K) (hKc : HasCompactSupport K) (x : R2) :
    divergenceForm a (mollify volume K u) x = mollify volume K F x +
      ∑ i, ∑ j, pderiv i (fun z => a i j z * mollify volume K (fun y => G y (eb j)) z -
        mollify volume K (fun y => a i j y * G y (eb j)) z) x := by
  let g := fun j y => G y (eb j)
  have hgloc (j : Fin 2) : LocallyIntegrable (g j) :=
    locallyIntegrableOn_univ.mp ((ContinuousLinearMap.apply ℝ ℝ (eb j)).locallyIntegrableOn_comp
      (hG.locallyIntegrableOn univ))
  have hag (i j : Fin 2) : LocallyIntegrable (fun y => a i j y * g j y) := by
    simpa only [mul_comm] using (hgloc j).mul_continuous (ha i j).continuous
  have hflux (i : Fin 2) : LocallyIntegrable (fun y => ∑ j, a i j y * g j y) := by
    have hh := locallyIntegrable_finsetSum' Finset.univ (fun j _ => hag i j)
    convert hh using 1
    funext y
    simp
  have hconv (i : Fin 2) :
      mollify volume K (fun y => ∑ j, a i j y * g j y) =
        fun z => ∑ j, mollify volume K (fun y => a i j y * g j y) z :=
    mollify_sum Finset.univ hK.continuous hKc (fun j _ => hag i j)
  have hmgrad (j : Fin 2) : pderiv j (mollify volume K u) = mollify volume K (g j) := by
    funext y
    exact fderiv_mollify_of_weakGradient hK hKc hu hgrad y (eb j)
  have hms (j : Fin 2) := contDiff_mollify hK hKc (hgloc j)
  have hmas (i j : Fin 2) := contDiff_mollify hK hKc (hag i j)
  have heq := hdiv.mollify hflux hK hKc x
  change (∑ i, pderiv i (mollify volume K (fun y => ∑ j, a i j y * g j y)) x) = _ at heq
  simp_rw [hconv, pderiv_sum Finset.univ (fun j _ => hmas _ j)] at heq
  change divergenceForm a (mollify volume K u) x = mollify volume K F x +
    ∑ i, ∑ j, pderiv i (fun z => a i j z * mollify volume K (g j) z -
      mollify volume K (fun y => a i j y * g j y) z) x
  simp_rw [pderiv_sub ((ha _ _).mul (hms _)) (hmas _ _), Finset.sum_sub_distrib]
  rw [heq]
  simp only [divergenceForm, hmgrad]
  ring

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
