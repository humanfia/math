-- Adapted from this LOT tree, o058/x0145 at c32e000, SpectralConfinement.lean.
-- Adapted from this LOT tree, o028/x0135 at bfdf30f, SpectralConfinement.lean.
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.KernelFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # Dimension-independent high-mode estimates for entire forced trajectories -/

noncomputable section
namespace Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralConfinement

open Submission.Obl.Weinstein__hessianSpectralWindows.DiscreteSpectral
open Real Filter Set
open scoped Topology

/-- The scalar damping inequality on the whole line eliminates the dependence on
the original trajectory bound. -/
private theorem comparison (u du : ℝ → ℝ) {K L C : ℝ} (hK : 0 < K)
    (hd : ∀ t, HasDerivAt u (du t) t) (decrease : ∀ t, du t ≤ -K*u t + L)
    (bound : ∀ t, u t ≤ C) : ∀ t, u t ≤ L/K := by
  let v (t : ℝ) := exp (K*t)*(u t - L/K)
  have hv (t : ℝ) : HasDerivAt v (exp (K*t)*(K*u t - L + du t)) t := by
    have h := (((hasDerivAt_exp (K*t)).comp t ((hasDerivAt_id t).const_mul K))).mul ((hd t).sub_const (L/K))
    convert h using 1
    · rfl
    · simp only [Function.comp_apply,id_eq,mul_one]
      field_simp
  have hanti : Antitone v := antitone_of_hasDerivAt_nonpos hv (fun t =>
    mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith [decrease t]))
  have lim : Tendsto (fun t : ℝ => exp (K*t)*(C - L/K)) atBot (𝓝 0) := by
    have ht : Tendsto (fun t : ℝ => K*t) atBot atBot := tendsto_id.const_mul_atBot hK
    simpa using (tendsto_exp_atBot.comp ht).mul_const (C-L/K)
  intro t
  have hle : v t ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds lim <| by
    filter_upwards [eventually_le_atBot t] with z hz
    exact (hanti hz).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (bound z) _) (exp_pos _).le)
  by_contra! hn
  exact (not_lt_of_ge hle) (mul_pos (exp_pos _) (sub_pos.mpr hn))

/-- Positive frequencies of any finite subsystem are uniformly bounded by its forcing
divided by the lower frequency cut, regardless of the dimension of the system. -/
theorem positive_block {ι : Type*} (F : Finset ι) (ev : ι → ℝ) (u f : ι → ℝ → ℝ)
    {K B C : ℝ} (hK : 0 < K) (spectrum : ∀ i ∈ F, K ≤ ev i)
    (ode : ∀ i ∈ F, ∀ s, HasDerivAt (u i) (-ev i*u i s + f i s) s)
    (forcing : ∀ s, ∑ i ∈ F, (f i s)^2 ≤ B^2) (bounded : ∀ s, ∑ i ∈ F, (u i s)^2 ≤ C) :
    ∀ t, ∑ i ∈ F, (u i t)^2 ≤ B^2/K^2 := by
  let y (t : ℝ) := ∑ i ∈ F, (u i t)^2
  let dy (t : ℝ) := ∑ i ∈ F, 2*(u i t)*(-ev i*u i t + f i t)
  have H (t : ℝ) : HasDerivAt y (dy t) t := by
    apply HasDerivAt.fun_sum (A := fun i t => (u i t)^2)
    intro i hi
    simpa using (ode i hi t).fun_pow 2
  have estimate (t : ℝ) : dy t ≤ -K*y t + B^2/K := by
    calc
      dy t ≤ ∑ i ∈ F, (-K*(u i t)^2 + (f i t)^2/K) := by
        apply Finset.sum_le_sum
        intro i hi
        apply (le_of_mul_le_mul_left _ hK)
        rw [show K * (-K*(u i t)^2+(f i t)^2/K) = -K^2*(u i t)^2 + (f i t)^2 by field_simp]
        nlinarith only [sq_nonneg (K*u i t-f i t),mul_nonneg hK.le
          (mul_nonneg (sub_nonneg.mpr (spectrum i hi)) (sq_nonneg (u i t)))]
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div]
        exact add_le_add_right (div_le_div_of_nonneg_right (forcing t) hK.le) _
  intro t
  have h := comparison y dy hK H estimate bounded t
  simpa only [y,div_div,pow_two] using h

/-- Negative frequencies obey the same estimate by reversal of the entire trajectory. -/
theorem negative_block {ι : Type*} (F : Finset ι) (ev : ι → ℝ) (u f : ι → ℝ → ℝ)
    {K B C : ℝ} (hK : 0 < K) (spectrum : ∀ i ∈ F, ev i ≤ -K)
    (ode : ∀ i ∈ F, ∀ s, HasDerivAt (u i) (-ev i*u i s + f i s) s)
    (forcing : ∀ s, ∑ i ∈ F, (f i s)^2 ≤ B^2) (bounded : ∀ s, ∑ i ∈ F, (u i s)^2 ≤ C) :
    ∀ t, ∑ i ∈ F, (u i t)^2 ≤ B^2/K^2 := by
  have hd (i) (hi : i ∈ F) (t : ℝ) : HasDerivAt (fun s => u i (-s))
      (-(-ev i)*u i (-t) + -(f i (-t))) t := by
    convert (ode i hi (-t)).comp t (hasDerivAt_id t).neg using 1
    · rfl
    · ring
  intro t
  have h := positive_block F (fun i => -ev i) (fun i t => u i (-t)) (fun i t => -(f i (-t)))
    hK (fun i hi => by linarith [spectrum i hi]) hd
    (fun s => by simpa only [neg_sq] using forcing (-s)) (fun s => bounded (-s)) (-t)
  simpa only [neg_neg] using h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : V →ₗ[ℝ] V}

private theorem energy_block_le (R : Resolution A) (v : V) (F : Finset R.Index) :
    ∑ i ∈ F, (inner ℝ (R.vector i) v)^2 ≤ ‖v‖^2 := by
  rw [← (R.parseval v).tsum_eq]
  exact (R.parseval v).summable.sum_le_tsum F (fun i _ => sq_nonneg _)

/-- On an arbitrary symmetric spectral resolution, the pointwise L² energy in every
finite set of frequencies of magnitude ≥ K is at most 2 B²/K². Only a bound B on
the forcing enters. The original trajectory may have a different bound modulo the kernel. -/
theorem high_modes (R : Resolution A) (hA : A.IsSymmetric) (u f : ℝ → V) (F : Finset R.Index)
    {K B : ℝ} (hK : 0 < K) (high : ∀ i ∈ F, K ≤ |R.value i|)
    (ode : ∀ i ∈ F, ∀ t, HasDerivAt (fun s => inner ℝ (R.vector i) (u s))
      (inner ℝ (R.vector i) (-A (u t) + f t)) t)
    (forcing : ∀ t, ‖f t‖ ≤ B)
    (bounded : ∃ C, ∀ t, ∃ z, A z = 0 ∧ ‖u t-z‖ ≤ C) (t : ℝ) :
    ∑ i ∈ F, (inner ℝ (R.vector i) (u t))^2 ≤ 2*B^2/K^2 := by
  classical
  obtain ⟨C,hC⟩ := bounded
  let v (i) (s : ℝ) := inner ℝ (R.vector i) (u s)
  let w (i) (s : ℝ) := inner ℝ (R.vector i) (f s)
  have equation (i) (hi : i ∈ F) (s) : HasDerivAt (v i) (-R.value i*v i s + w i s) s := by
    have H := ode i hi s
    rw [inner_add_right,inner_neg_right,← hA (R.vector i) (u s),R.eigen,real_inner_smul_left] at H
    simpa only [v,w,neg_mul] using H
  have force (S : Finset R.Index) (s) : ∑ i ∈ S, (w i s)^2 ≤ B^2 :=
    (energy_block_le R (f s) S).trans (pow_le_pow_left₀ (norm_nonneg _) (forcing s) 2)
  have bound (S : Finset R.Index) (hS : S ⊆ F) (s) : ∑ i ∈ S, (v i s)^2 ≤ C^2 := by
    obtain ⟨z,hz,hn⟩ := hC s
    have ident (i) (hi : i ∈ S) : v i s = inner ℝ (R.vector i) (u s-z) := by
      have hne := abs_pos.mp (hK.trans_le (high _ (hS hi)))
      have ho := R.orthogonal_eigen hA (e := 0) (v := z) (by simpa using hz) hne
      rw [inner_sub_right,ho,sub_zero]
    calc
      _ = ∑ i ∈ S, (inner ℝ (R.vector i) (u s-z))^2 := Finset.sum_congr rfl fun i hi => by rw [ident i hi]
      _ ≤ _ := (energy_block_le R (u s-z) S).trans (pow_le_pow_left₀ (norm_nonneg _) hn 2)
  let P := F.filter fun i => 0 ≤ R.value i
  let N := F.filter fun i => ¬0 ≤ R.value i
  have hP : ∀ i ∈ P, K ≤ R.value i := by
    intro i hi
    obtain ⟨hin,hp⟩ := Finset.mem_filter.mp hi
    simpa only [abs_of_nonneg hp] using high i hin
  have hN : ∀ i ∈ N, R.value i ≤ -K := by
    intro i hi
    obtain ⟨hin,hn⟩ := Finset.mem_filter.mp hi
    have HH := high i hin
    rw [abs_of_neg (lt_of_not_ge hn)] at HH
    linarith
  have hp := positive_block P R.value v w hK hP (fun i hi => equation i (Finset.mem_of_mem_filter _ hi))
    (force P) (bound P (Finset.filter_subset ..)) t
  have hn := negative_block N R.value v w hK hN (fun i hi => equation i (Finset.mem_of_mem_filter _ hi))
    (force N) (bound N (Finset.filter_subset ..)) t
  have he : (∑ i ∈ P, (v i t)^2) + ∑ i ∈ N, (v i t)^2 = ∑ i ∈ F, (v i t)^2 :=
    Finset.sum_filter_add_sum_filter_not ..
  change ∑ i ∈ F, (v i t)^2 ≤ _
  rw [← he,show 2*B^2/K^2 = B^2/K^2 + B^2/K^2 by ring]
  exact add_le_add hp hn


end Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpectralConfinement
