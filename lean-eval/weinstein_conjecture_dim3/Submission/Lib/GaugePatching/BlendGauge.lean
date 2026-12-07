import Submission.Lib.GaugePatching.ExactGauge
import Submission.Lib.GaugePatching.PatchConstants

namespace Submission.Lib.GaugePatching

open Set Filter Function
open scoped Manifold ContDiff Topology

/-- Differentiate a weighted sum of scalar gauges. The size of the error depends on
the oscillation of their values, together with the errors of their differentials. -/
theorem weighted_gauge_bound {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Finset ι) (w a : ι → ℝ) (d B : ι → V) (P : V) {A D H : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hone : ∑ i ∈ s, w i = 1) (hzero : ∑ i ∈ s, d i = 0)
    (hB : ∀ i ∈ s, ‖P - B i‖ ≤ A) (ha : ∀ i ∈ s, ∀ j ∈ s, |a i - a j| ≤ D)
    (hd : ∀ i ∈ s, ‖d i‖ ≤ H) :
    ‖P - ∑ i ∈ s, (w i • B i + a i • d i)‖ ≤ A + s.card * (D * H) := by
  classical
  have hs : s.Nonempty := by
    by_contra! he
    simp [he] at hone
  obtain ⟨j, hj⟩ := hs
  have h₁ : ‖∑ i ∈ s, w i • (P - B i)‖ ≤ A := calc
    _ ≤ ∑ i ∈ s, ‖w i • (P - B i)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, w i * A := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hB i hi) (hw i hi)
    _ = A := by rw [← Finset.sum_mul, hone, one_mul]
  have h₂ : ‖∑ i ∈ s, (a i - a j) • d i‖ ≤ s.card * (D * H) := calc
    _ ≤ ∑ i ∈ s, ‖(a i - a j) • d i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, D * H := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (ha i hi j hj) (hd i hi) (norm_nonneg _) ((abs_nonneg _).trans (ha i hi j hj))
    _ = _ := by simp
  have h := norm_sub_le (∑ i ∈ s, w i • (P - B i)) (∑ i ∈ s, (a i - a j) • d i)
  have hfin := h.trans (add_le_add h₁ h₂)
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    hzero, hone, one_smul, smul_zero, sub_zero] at hfin
  rw [Finset.sum_add_distrib, ← sub_sub]
  exact hfin

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [Fintype ι]

noncomputable def blendGauge (ρ : SmoothPartitionOfUnity ι I M univ)
    (g : ι → M → ℝ) (b : ι → ℝ) (x : M) : ℝ := ∑ i, ρ i x * (g i x - b i)

theorem blendGauge_smooth (ρ : SmoothPartitionOfUnity ι I M univ)
    (g : ι → M → ℝ) (hg : ∀ i x, x ∈ tsupport (ρ i) → ContMDiffAt I 𝓘(ℝ) ∞ (g i) x)
    (b : ι → ℝ) : ContMDiff I 𝓘(ℝ) ∞ (blendGauge ρ g b) := by
  have h := ρ.contMDiff_finsum_smul (n := ⊤) (g := fun i x ↦ g i x - b i)
    (fun i x hx ↦ (hg i x hx).sub contMDiffAt_const)
  change ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ ∑ i, ρ i x * (g i x - b i))
  simpa only [finsum_eq_sum_of_fintype, smul_eq_mul] using h

private theorem partition_sum (ρ : SmoothPartitionOfUnity ι I M univ) (x : M) :
    ∑ i, ρ i x = 1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)

theorem blendGauge_differential_eq {κ : Type*} (U : κ → Set M) (ho : ∀ k, IsOpen (U k))
    (active : κ → Set ι) (ρ : SmoothPartitionOfUnity ι I M univ)
    (hact : ∀ k x, x ∈ U k → ∀ i, ρ i x ≠ 0 → i ∈ active k)
    (g : ι → M → ℝ) (hg : ∀ i x, x ∈ tsupport (ρ i) → ContMDiffAt I 𝓘(ℝ) ∞ (g i) x)
    (b : κ → ι → ℝ)
    (hb : ∀ k l, (U k ∩ U l).Nonempty → ∀ i ∈ active k ∩ active l,
      ∀ j ∈ active k ∩ active l, b k i - b k j = b l i - b l j)
    (k l : κ) (x : M) (hx : x ∈ U k) (hy : x ∈ U l) :
    mfderiv I 𝓘(ℝ) (blendGauge ρ g (b k)) x = mfderiv I 𝓘(ℝ) (blendGauge ρ g (b l)) x := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, ρ j x ≠ 0 := by
    by_contra! hz
    simpa [hz] using partition_sum ρ x
  let c := b l j - b k j
  have hj' : j ∈ active k ∩ active l := ⟨hact k x hx j hj, hact l x hy j hj⟩
  have he : (fun y ↦ blendGauge ρ g (b k) y - blendGauge ρ g (b l) y) =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [(ho k).mem_nhds hx, (ho l).mem_nhds hy] with y hx' hy'
    calc
      _ = ∑ i, (ρ i y * (g i y - b k i) - ρ i y * (g i y - b l i)) := by rw [Finset.sum_sub_distrib]; rfl
      _ = ∑ i, ρ i y * c := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i y = 0
        · simp [hi]
        · have h := hb k l ⟨x,hx,hy⟩ i ⟨hact k y hx' i hi,hact l y hy' i hi⟩ j hj'
          have : b l i - b k i = c := by dsimp [c]; linarith
          rw [← mul_sub, show (g i y - b k i) - (g i y - b l i) = c by linarith]
      _ = c := by rw [← Finset.sum_mul, partition_sum, one_mul]
  have he' : mvfderiv I (fun y ↦ blendGauge ρ g (b k) y - blendGauge ρ g (b l) y) x =
      mvfderiv I (fun _ ↦ c) x := he.mfderiv_eq
  rw [mvfderiv_fun_sub ((blendGauge_smooth ρ g hg _).mdifferentiable (by simp) x)
    ((blendGauge_smooth ρ g hg _).mdifferentiable (by simp) x), mvfderiv_const] at he'
  exact sub_eq_zero.mp he'

theorem blendGauge_probe_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ρ : SmoothPartitionOfUnity ι I M univ) (g : ι → M → ℝ) (b : ι → ℝ)
    (e : V → M) (z : V) (he : ContMDiffAt 𝓘(ℝ,V) I ∞ e z) (s : Finset ι)
    (hs : ∀ᶠ y in 𝓝 z, ∀ i ∉ s, ρ i (e y) = 0)
    (hg : ∀ i ∈ s, ContMDiffAt I 𝓘(ℝ) ∞ (g i) (e z))
    (P : V →L[ℝ] ℝ) {A D H₀ : ℝ}
    (hB : ∀ i ∈ s, ‖P - fderiv ℝ (g i ∘ e) z‖ ≤ A)
    (ha : ∀ i ∈ s, ∀ j ∈ s, |(g i (e z) - b i) - (g j (e z) - b j)| ≤ D)
    (hd : ∀ i ∈ s, ‖fderiv ℝ (ρ i ∘ e) z‖ ≤ H₀) :
    ‖P - fderiv ℝ (blendGauge ρ g b ∘ e) z‖ ≤ A + s.card * (D * H₀) := by
  classical
  let w (i : ι) := (ρ i : M → ℝ) ∘ e
  let f (i : ι) := g i ∘ e
  have hw (i : ι) : DifferentiableAt ℝ (w i) z := (contMDiffAt_iff_contDiffAt.mp
    (((ρ i).contMDiff (e z)).comp z he)).differentiableAt (by simp)
  have hf (i : ι) (hi : i ∈ s) : DifferentiableAt ℝ (f i) z := (contMDiffAt_iff_contDiffAt.mp
    ((hg i hi).comp z he)).differentiableAt (by simp)
  have hone : (fun y ↦ ∑ i ∈ s, w i y) =ᶠ[𝓝 z] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hs] with y hy
    exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ hy i hi)).trans (partition_sum ρ (e y))
  have hzero := hone.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (fun i _ ↦ hw i)] at hzero
  simp only [fderiv_fun_const] at hzero
  have hblend : (blendGauge ρ g b ∘ e) =ᶠ[𝓝 z] fun y ↦ ∑ i ∈ s, w i y * (f i y - b i) := by
    filter_upwards [hs] with y hy
    exact (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by
      change ρ i (e y) * _ = 0
      rw [hy i hi, zero_mul])).symm
  rw [hblend.fderiv_eq, fderiv_fun_sum (A := fun i y ↦ w i y * (f i y - b i)) (fun i hi ↦ (hw i).mul ((hf i hi).sub_const (b i)))]
  have hprod (i : ι) (hi : i ∈ s) :
      fderiv ℝ (fun y ↦ w i y * (f i y - b i)) z =
      w i z • fderiv ℝ (f i) z + (f i z - b i) • fderiv ℝ (w i) z := by
    rw [fderiv_fun_mul (d := fun y ↦ f i y - b i) (hw i) ((hf i hi).sub_const (b i)), fderiv_sub_const]
  rw [Finset.sum_congr rfl hprod]
  exact weighted_gauge_bound s (fun i ↦ w i z) (fun i ↦ f i z - b i)
    (fun i ↦ fderiv ℝ (w i) z) (fun i ↦ fderiv ℝ (f i) z) P
    (fun i _ ↦ ρ.nonneg i _) hone.self_of_nhds hzero hB ha hd

end Submission.Lib.GaugePatching
