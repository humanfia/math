import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.LocalTimeIntegration
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.NormalizedJetBootstrap

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi
open LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

/-- Evaluation at a positive time, preserving spatial smoothness. -/
noncomputable def cylinderSlice {t : ℝ} (ht : 0 < t) (f : smoothAlg (Ioi (0:ℝ) ×ˢ U)) :
    smoothAlg U :=
  ⟨resU U (fun z => extU _ f.1 (t,z)),resU_mem_of_contDiffOn
    ((mem_smoothAlg.mp f.2).comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz => ⟨ht,hz⟩))⟩

lemma cylinderSlice_val {t : ℝ} (ht : 0 < t) (f : smoothAlg (Ioi (0:ℝ) ×ˢ U)) (z : U) :
    (cylinderSlice ht f).1 z = f.1 ⟨(t,z),ht,z.2⟩ := by
  change extU (Ioi (0:ℝ) ×ˢ U) f.1 (t,(z:E)) = _
  exact extU_coe f.1 (⟨(t,z),ht,z.2⟩ : Ioi (0:ℝ) ×ˢ U)

lemma cylinderSlice_deriv (hU : IsOpen U) {t : ℝ} (ht : 0 < t)
    (f : smoothAlg (Ioi (0:ℝ) ×ˢ U)) (v : E) :
    dDer hU v (cylinderSlice ht f) =
      cylinderSlice ht (dDer (isOpen_Ioi.prod hU) ((0:ℝ),v) f) := by
  apply Subtype.ext
  funext z
  change fderiv ℝ (extU U (cylinderSlice ht f).1) z v = _
  have he : extU U (cylinderSlice ht f).1 =ᶠ[𝓝 (z:E)]
      (fun y => extU (Ioi (0:ℝ) ×ˢ U) f.1 (t,y)) :=
    (extU_resU _).eventuallyEq_of_mem (hU.mem_nhds z.2)
  have hd := (smooth_differentiableAt (isOpen_Ioi.prod hU) f.2
    (show (t,(z:E)) ∈ Ioi (0:ℝ) ×ˢ U from ⟨ht,z.2⟩)).hasFDerivAt.comp (z:E)
      ((hasFDerivAt_const t (z:E)).prodMk (hasFDerivAt_id (z:E)))
  rw [he.fderiv_eq]
  change fderiv ℝ (extU (Ioi (0:ℝ) ×ˢ U) f.1 ∘ Prod.mk t) z v = _
  rw [hd.fderiv,cylinderSlice_val]
  rfl

lemma cylinderSlice_iter (hU : IsOpen U) {t : ℝ} (ht : 0 < t)
    {ι : Type*} (e : ι → E) (β : List ι) (f : smoothAlg (Ioi (0:ℝ) ×ˢ U)) :
    cvtIter (fun i => dDer hU (e i)) β (cylinderSlice ht f) =
      cylinderSlice ht (cvtIter (fun i => dDer (isOpen_Ioi.prod hU) ((0:ℝ),e i)) β f) := by
  induction β with
  | nil => rfl
  | cons i β ih => rw [cvtIter_cons,cvtIter_cons,ih,cylinderSlice_deriv]

/-- Bounds for iterated spatial derivations bound the ordinary spatial Fréchet
jets of each time slice, uniformly in time. -/
theorem cylinder_spatial_jets_bound [FiniteDimensional ℝ E] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ E) (hU : IsOpen U) {K : Set E} (hKU : K ⊆ U)
    (f : smoothAlg (Ioi (0:ℝ) ×ˢ U)) (k : ℕ)
    (hf : f ∈ boundedJetAlg (fun i => dDer (isOpen_Ioi.prod hU) ((0:ℝ),b i))
      (cylinderBounded U K) k) :
    ∃ B : ℝ, ∀ t > 0, ∀ z ∈ K,
      ‖iteratedFDeriv ℝ k (fun y => extU (Ioi (0:ℝ) ×ˢ U) f.1 (t,y)) z‖ ≤ B := by
  classical
  let d : Fin n → Derivation ℝ (smoothAlg (Ioi (0:ℝ) ×ˢ U)) (smoothAlg (Ioi (0:ℝ) ×ˢ U)) :=
    fun i => dDer (isOpen_Ioi.prod hU) ((0:ℝ),b i)
  have hw (w : Fin k → Fin n) : ∃ C : ℝ, ∀ p ∈ cylinderSet U K,
      |(cvtIter d (List.ofFn w) f).1 p| ≤ C := by
    have h := boundedJet_iter_mem d (cylinderBounded U K) (List.ofFn w) (k := 0)
      (by simpa only [List.length_ofFn,zero_add] using hf)
    exact h
  choose C hC using hw
  let c := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  refine ⟨(∑ i, ‖c i‖)^k * ∑ w, |C w|,fun t ht z hz => ?_⟩
  have he : (fun y => extU (Ioi (0:ℝ) ×ˢ U) f.1 (t,y)) =ᶠ[𝓝 z]
      extU U (cylinderSlice ht f).1 :=
    ((extU_resU _).eventuallyEq_of_mem (hU.mem_nhds (hKU hz))).symm
  rw [(he.iteratedFDeriv ℝ k).eq_of_nhds]
  apply cvt_norm_le b c (fun v => b.sum_repr v) _ (Finset.sum_nonneg fun w _ => abs_nonneg _)
  intro w
  rw [cvt_iteratedFDeriv_eq hU (fun i => dDer hU (b i)) b (fun _ _ _ _ => rfl)
    (cylinderSlice ht f) k w z (hKU hz),cylinderSlice_iter,cylinderSlice_val]
  exact (hC w ⟨(t,z),ht,hKU hz⟩ hz).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun w _ => abs_nonneg (C w)) (Finset.mem_univ w)))

/-- A smooth spatial function regarded as constant in time. -/
noncomputable def cylinderStatic {φ : E → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) :
    smoothAlg (Ioi (0:ℝ) ×ˢ U) :=
  ⟨resU _ (φ ∘ Prod.snd),resU_mem_of_contDiffOn
    (hφ.comp contDiffOn_snd (fun _ hp => hp.2))⟩

lemma cylinderStatic_dt (hU : IsOpen U) {φ : E → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) :
    dDer (isOpen_Ioi.prod hU) ((1:ℝ),(0:E)) (cylinderStatic hφ) = 0 := by
  apply Subtype.ext
  funext p
  change fderiv ℝ (extU _ (cylinderStatic hφ).1) p (1,0) = 0
  have he : extU _ (cylinderStatic hφ).1 =ᶠ[𝓝 p.1] φ ∘ Prod.snd :=
    (extU_resU _).eventuallyEq_of_mem ((isOpen_Ioi.prod hU).mem_nhds p.2)
  have hd := ((hφ.contDiffAt (hU.mem_nhds p.2.2)).differentiableAt (by simp)).hasFDerivAt.comp
    p.1 hasFDerivAt_snd
  rw [he.fderiv_eq,hd.fderiv]
  simp

lemma cylinderStatic_jets (hU : IsOpen U) {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {ι : Type*} (e : ι → E) {φ : E → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (k : ℕ) :
    cylinderStatic hφ ∈ boundedJetAlg (fun i => dDer (isOpen_Ioi.prod hU) ((0:ℝ),e i))
      (cylinderBounded U K) k := by
  apply boundedJet_of_decaying_time _ (dDer (isOpen_Ioi.prod hU) ((1:ℝ),(0:E)))
    (cylinderBounded U K) (cylinderDecaying U K)
    (fun _ _ => dDer_comm _ _ _ _)
    (cylinder_time_integration hU hK hKU) k
  rw [cylinderStatic_dt hU hφ]
  exact Submodule.zero_mem _

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
