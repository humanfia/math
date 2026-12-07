import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Christoffel
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.LinearODE

/-!
# Parallel transport along a curve in coordinates

For a coordinate metric `G` (smooth, symmetric, positive definite on an open `U`) and a `C¹`
curve `y` in `U` on `[a, b]`, a field `e` is parallel when `e' = -Γ(y)(y', e)`. Parallel fields
exist for every initial vector (`exists_parallel`), are smooth along smooth curves
(`parallel_contDiffOn`), and `G (y t) (e₁ t) (e₂ t)` is constant for parallel `e₁, e₂`
(`parallel_inner_const`). Piece (M2) of the Myers backup inside o083.
-/

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Γ` is smooth where `G` is smooth and positive definite. -/
theorem christoffel_contDiffOn {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < G u v v) :
    ContDiffOn ℝ ∞ (christoffel G) U := by
  have hd : ContDiffOn ℝ ∞ (fun u => fderiv ℝ G u) U :=
    hG.fderiv_of_isOpen hU (by simp)
  have hlow : ContDiffOn ℝ ∞ (christoffelLower G) U := by
    have : ContDiffOn ℝ ∞ (fun u => lowerOfL (fderiv ℝ G u)) U :=
      lowerOfL.contDiff.comp_contDiffOn hd
    refine this.congr fun u _ => ?_
    simp only [christoffelLower, lowerOfL_apply]
  have hinv : ContDiffOn ℝ ∞ (fun u => ContinuousLinearMap.inverse (G u)) U := by
    intro u hu
    obtain ⟨e, he⟩ := exists_equiv_of_pos (hpos u hu)
    have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (G u) := by
      rw [← he]
      exact contDiffAt_map_inverse e
    exact (h1.comp u (hG.contDiffAt (hU.mem_nhds hu))).contDiffWithinAt
  have hcomp : ContDiffOn ℝ ∞ (fun u => ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E
      (ContinuousLinearMap.inverse (G u))) U :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.comp_contDiffOn hinv
  exact hcomp.clm_comp hlow

/-- Parallel fields exist along continuous curves with continuous velocity. -/
theorem exists_parallel {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < G u v v)
    {y y' : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hyU : ∀ t ∈ Icc a b, y t ∈ U)
    (hy : ContinuousOn y (Icc a b)) (hy' : ContinuousOn y' (Icc a b)) (e₀ : E) :
    ∃ e : ℝ → E, e a = e₀ ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt e (-christoffel G (y t) (y' t) (e t)) (Icc a b) t := by
  have hΓ : ContinuousOn (fun t => christoffel G (y t)) (Icc a b) :=
    (christoffel_contDiffOn hU hG hpos).continuousOn.comp hy (fun t ht => hyU t ht)
  have hA : ContinuousOn (fun t => -(christoffel G (y t) (y' t))) (Icc a b) :=
    (hΓ.clm_apply hy').neg
  obtain ⟨e, he0, he⟩ := exists_linear_ode_solution hab hA e₀
  refine ⟨e, he0, fun t ht => ?_⟩
  have := he t ht
  simpa using this

/-- Parallel fields along a smooth curve are smooth. -/
theorem parallel_contDiffOn {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < G u v v)
    {y y' e : ℝ → E} {a b : ℝ} (hyU : ∀ t ∈ Icc a b, y t ∈ U)
    (hy : ContDiffOn ℝ ∞ y (Icc a b)) (hy' : ContDiffOn ℝ ∞ y' (Icc a b))
    (he : ∀ t ∈ Icc a b,
      HasDerivWithinAt e (-christoffel G (y t) (y' t) (e t)) (Icc a b) t) :
    ContDiffOn ℝ ∞ e (Icc a b) := by
  have hΓ : ContDiffOn ℝ ∞ (fun t => christoffel G (y t)) (Icc a b) :=
    (christoffel_contDiffOn hU hG hpos).comp hy (fun t ht => hyU t ht)
  have hA : ContDiffOn ℝ ∞ (fun t => -(christoffel G (y t) (y' t))) (Icc a b) :=
    (hΓ.clm_apply hy').neg
  have hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (Function.uncurry (fun t (x : E) => -(christoffel G (y t) (y' t)) x))
      (Icc a b ×ˢ (univ : Set E)) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × E => -(christoffel G (y p.1) (y' p.1)))
        (Icc a b ×ˢ (univ : Set E)) :=
      hA.comp contDiffOn_fst (fun p hp => hp.1)
    exact h1.clm_apply contDiffOn_snd
  have := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (f := fun t (x : E) =>
      -(christoffel G (y t) (y' t)) x) (u := univ) (n := ⊤) hf
    (fun t ht => by simpa using he t ht) (fun _ _ => trivial)
  exact this

/-- Metric compatibility along a curve: `G (y t) (e₁ t) (e₂ t)` is constant for parallel
fields `e₁, e₂`. -/
theorem parallel_inner_const {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hsymm : ∀ x a b, G x a b = G x b a)
    (hpos : ∀ u ∈ U, ∀ v, v ≠ 0 → 0 < G u v v)
    {y y' e₁ e₂ : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hyU : ∀ t ∈ Icc a b, y t ∈ U)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (y' t) (Icc a b) t)
    (he₁ : ∀ t ∈ Icc a b,
      HasDerivWithinAt e₁ (-christoffel G (y t) (y' t) (e₁ t)) (Icc a b) t)
    (he₂ : ∀ t ∈ Icc a b,
      HasDerivWithinAt e₂ (-christoffel G (y t) (y' t) (e₂ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, G (y t) (e₁ t) (e₂ t) = G (y a) (e₁ a) (e₂ a) := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => G (y s) (e₁ s) (e₂ s)) 0
      (Icc a b) t := by
    intro t ht
    have hGd : DifferentiableAt ℝ G (y t) :=
      (hG.contDiffAt (hU.mem_nhds (hyU t ht))).differentiableAt (by simp)
    have h1 : HasDerivWithinAt (fun s => G (y s)) (fderiv ℝ G (y t) (y' t)) (Icc a b) t :=
      hGd.hasFDerivAt.comp_hasDerivWithinAt t (hy t ht)
    have h2 := (h1.clm_apply (he₁ t ht)).clm_apply (he₂ t ht)
    convert h2 using 1
    have hc := christoffel_compat hGd hsymm (hpos _ (hyU t ht)) (y' t) (e₁ t) (e₂ t)
    simp only [ContinuousLinearMap.add_apply, map_neg, ContinuousLinearMap.neg_apply]
    linarith
  have hcont : ContinuousOn (fun s => G (y s) (e₁ s) (e₂ s)) (Icc a b) :=
    fun t ht => (hderiv t ht).continuousWithinAt
  intro t ht
  exact constant_of_has_deriv_right_zero hcont
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)) t ht

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
