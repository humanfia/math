import Mathlib
import ChallengeDeps
import Submission.Lib.IHarmBasic
import Submission.Lib.IHarmAscoli
import Submission.Obl.iharm_visc_stability

namespace Submission.Obl.iharm_flatness_modulus

open Set Filter Topology
open Submission.Lib.IHarmBasic

lemma infinityHarmonic_mono {n : ℕ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsInfinityHarmonic Ω u) (h : Ω' ⊆ Ω) :
    IsInfinityHarmonic Ω' u :=
  ⟨hu.1.mono h, fun z hz => hu.2 z (h hz)⟩

lemma infinityHarmonic_congr {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω)
    (hu : IsInfinityHarmonic Ω u) (huv : EqOn u v Ω) : IsInfinityHarmonic Ω v := by
  refine ⟨hu.1.congr huv.symm, ?_⟩
  intro z hz φ hφ heq
  have huv' : u =ᶠ[𝓝 z] v := Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) huv
  have h := hu.2 z hz φ hφ (heq.trans (huv hz).symm)
  constructor
  · intro ht
    apply h.1
    filter_upwards [huv', ht] with y hy hty
    simpa only [hy] using hty
  · intro ht
    apply h.2
    filter_upwards [huv', ht] with y hy hty
    simpa only [hy] using hty

/-- Stability for the challenge definition, on an open Euclidean domain. -/
lemma infinityHarmonic_limit {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu : ∀ i, IsInfinityHarmonic Ω (u i))
    (hv : ContinuousOn v Ω) (hlim : TendstoLocallyUniformlyOn u v atTop Ω) :
    IsInfinityHarmonic Ω v := by
  let ξ := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
  have hξ : Continuous ξ := ξ.continuous
  have hξlim : TendstoLocallyUniformly (fun _ : ℕ => ξ) ξ atTop := by
    intro s hs x
    refine ⟨univ, univ_mem, Eventually.of_forall ?_⟩
    intro i y hy
    exact refl_mem_uniformity hs
  have hp := fun i => (infinityHarmonic_iff_dirSubsolution Ω (u i)).mp (hu i)
  have hup := Submission.iharm_visc_stability _ Ω u v (fun _ => ξ) ξ hΩ
    (fun i => (hu i).1) hlim hξ hξlim (Eventually.of_forall fun i => (hp i).2.1)
  have hnlim := uniformContinuous_neg.comp_tendstoLocallyUniformlyOn hlim
  have hlow := Submission.iharm_visc_stability _ Ω (fun i x => -u i x) (fun x => -v x)
    (fun _ => ξ) ξ hΩ (fun i => (hu i).1.neg) hnlim hξ hξlim
      (Eventually.of_forall fun i => (hp i).2.2)
  exact (infinityHarmonic_iff_dirSubsolution Ω v).mpr ⟨hv, hup, hlow⟩

/-- Extend a uniformly Lipschitz, normalized sequence and extract compact convergence. -/
lemma lipschitz_compactness_on_ball {n : ℕ} (K : NNReal) (a : ℝ) (ha : 0 ≤ a)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu0 : ∀ i, u i 0 = 0)
    (hu : ∀ i, LipschitzOnWith K (u i) (Metric.closedBall 0 a)) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Continuous v ∧ v 0 = 0 ∧
      TendstoUniformlyOn (fun i => u (φ i)) v atTop (Metric.closedBall 0 a) := by
  classical
  choose w hw heq using fun i => (hu i).extend_real
  have hw0 (i : ℕ) : w i 0 = 0 := by
    rw [← heq i (by simpa using ha), hu0 i]
  have hequi : Equicontinuous w :=
    Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => (K : ℝ) * r)
      (by simpa using tendsto_const_nhds.mul (tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)))
      w (fun x y i => (hw i).dist_le_mul x y)
  have hbound : ∀ x, ∃ M : ℝ, ∀ i, |w i x| ≤ M := by
    intro x
    refine ⟨(K : ℝ) * ‖x‖, fun i => ?_⟩
    have h := (hw i).dist_le_mul x 0
    simpa [hw0, Real.dist_eq, dist_zero_right] using h
  obtain ⟨v, hv, φ, hφ, hlim⟩ := Submission.Lib.IHarmAscoli.exists_locally_uniform_subsequence
    w (fun i => (hw i).continuous) hequi hbound
  refine ⟨v, φ, hφ, hv, ?_, ?_⟩
  · have h0 := hlim.tendstoLocallyUniformlyOn.tendsto_at
      (mem_univ (0 : EuclideanSpace ℝ (Fin n)))
    have hw0' : (fun i => w (φ i) 0) = fun _ => (0 : ℝ) := funext fun i => hw0 (φ i)
    rw [hw0'] at h0
    exact tendsto_nhds_unique h0 tendsto_const_nhds
  · have h := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) a) (isCompact_closedBall _ _)
    apply h.congr
    exact Eventually.of_forall fun i x hx => (heq (φ i) hx).symm

/-- The common compact set used for the normalized harmonic family. -/
lemma lipschitz_compactness {n : ℕ} (K : NNReal)
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hu0 : ∀ i, u i 0 = 0)
    (hu : ∀ i, LipschitzOnWith K (u i) (Metric.closedBall 0 (7 / 8 : ℝ))) :
    ∃ (v : EuclideanSpace ℝ (Fin n) → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Continuous v ∧ v 0 = 0 ∧
      TendstoUniformlyOn (fun i => u (φ i)) v atTop (Metric.closedBall 0 (7 / 8 : ℝ)) :=
  lipschitz_compactness_on_ball K (7 / 8) (by norm_num) u hu0 hu

end Submission.Obl.iharm_flatness_modulus
