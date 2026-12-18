import Submission.Obl.Clifford__collarJetBounds.Collar.Barrier
import Submission.Lib.CliffordJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Local comparison of jet sizes across smooth representations -/

open Submission.Lib
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Filter Set Metric
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar

def Size (m : ℕ) (V : Profile) (p : Point) (M : ℝ) :=
  1 ≤ M ∧ ∀ j ≤ m, ‖iteratedFDeriv ℝ j V p‖ ^ 2 ≤ M

variable {m : ℕ} {p : Point} {M : ℝ} {V : Profile}

theorem Size.mono {D : ℝ} (h : Size m V p M) (hd : M ≤ D) : Size m V p D :=
  ⟨h.1.trans hd, fun j hj => (h.2 j hj).trans hd⟩

theorem diff_open {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point → F}
    (h : ContDiffAt ℝ ∞ f p) (n : ℕ) :
    ∃ u, IsOpen u ∧ p ∈ u ∧ ContDiffOn ℝ n f u := by
  obtain ⟨s,hs,h'⟩ := h.contDiffOn (show (n : ℕ∞ω) ≤ ∞ by simp) (by simp)
  exact ⟨interior s,isOpen_interior,mem_interior_iff_mem_nhds.mpr hs,h'.mono interior_subset⟩

theorem norm_comp {g : Profile} {f : Point → Point} (hg : ContDiffAt ℝ ∞ g (f p))
    (hf : ContDiffAt ℝ ∞ f p) {n : ℕ} {C D : ℝ}
    (hc : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f p)‖ ≤ C)
    (hd : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f p‖ ≤ D ^ i) :
    ‖iteratedFDeriv ℝ n (g ∘ f) p‖ ≤ (n.factorial : ℝ) * C * D ^ n := by
  obtain ⟨t,ht,hpt,hgt⟩ := diff_open hg n
  obtain ⟨u,hu,hpu,hfu⟩ := diff_open hf n
  obtain ⟨s,hs,hps,hsub⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (hu.mem_nhds hpu) (hf.continuousAt (ht.mem_nhds hpt)))
  have hu' := hfu.mono (hs.trans inter_subset_left)
  rw [← iteratedFDerivWithin_of_isOpen n hps hsub]
  refine norm_iteratedFDerivWithin_comp_le hgt hu' le_rfl ht.uniqueDiffOn
    hps.uniqueDiffOn (fun _ h => (hs h).2) hsub ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i ht hpt]
    exact hc _ hi
  · intro i h₁ h₂
    rw [iteratedFDerivWithin_of_isOpen i hps hsub]
    exact hd i h₁ h₂

theorem norm_mul {f g : Profile} (hf : ContDiffAt ℝ ∞ f p)
    (hg : ContDiffAt ℝ ∞ g p) {n : ℕ} {C D : ℝ}
    (hc : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f p‖ ≤ C)
    (hd : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g p‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) p‖ ≤ 2 ^ n * C * D := by
  obtain ⟨s,hs,hps,hfs⟩ := diff_open hf n
  obtain ⟨u,hu,hpu,hgu⟩ := diff_open hg n
  have ho := hs.inter hu
  have hp : p ∈ s ∩ u := ⟨hps,hpu⟩
  rw [← iteratedFDerivWithin_of_isOpen n ho hp]
  refine (norm_iteratedFDerivWithin_mul_le (hfs.mono inter_subset_left)
    (hgu.mono inter_subset_right) ho.uniqueDiffOn hp le_rfl).trans ?_
  have hs' : (2:ℝ)^n = ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) :=
    by exact_mod_cast (Nat.sum_range_choose n).symm
  rw [hs', Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [iteratedFDerivWithin_of_isOpen i ho hp, iteratedFDerivWithin_of_isOpen _ ho hp]
  have h := hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have h' := (norm_nonneg _).trans h
  gcongr
  exact hd _ (Nat.sub_le _ _)

theorem half_unique : UniqueDiffOn ℝ half := by
  rw [show half = (Set.univ : Set X) ×ˢ Ici (0:ℝ) from by ext; simp [half]]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)

theorem half_deriv {W : Profile} (hv : ContDiffAt ℝ ∞ V p)
    (hw : ContDiffAt ℝ ∞ W p) (hp : p ∈ half) (he : V =ᶠ[𝓝[half] p] W) (j : ℕ) :
    iteratedFDeriv ℝ j V p = iteratedFDeriv ℝ j W p := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv half_unique (hv.of_le (by simp)) hp,
    ← iteratedFDerivWithin_eq_iteratedFDeriv half_unique (hw.of_le (by simp)) hp]
  exact he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hp) j

theorem local_norm {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Point → F}
    (hf : ContDiffAt ℝ ∞ f p) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q in 𝓝 p, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f q‖ ≤ C := by
  obtain ⟨B,hb⟩ := ((finite_Iic n).image
    (fun i => ‖iteratedFDeriv ℝ i f p‖ + 1)).bddAbove
  refine ⟨max B 1, le_max_right _ _, (eventually_all_finite (finite_Iic n)).mpr ?_⟩
  intro i hi
  have ht := (hf.continuousAt_iteratedFDeriv (k := i) (by simp)).norm
  have h : ‖iteratedFDeriv ℝ i f p‖ < max B 1 :=
    (lt_add_one _).trans_le ((hb (mem_image_of_mem _ hi)).trans (le_max_left _ _))
  exact (ht.eventually (gt_mem_nhds h)).mono fun _ hq => le_of_lt hq

theorem transfer {a : Profile} {f : Point → Point}
    (ha : ContDiffAt ℝ ∞ a p) (hf : ContDiffAt ℝ ∞ f p) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ q in 𝓝 p, ∀ W : Profile, ContDiffAt ℝ ∞ W (f q) →
      ContDiffAt ℝ ∞ a q → ContDiffAt ℝ ∞ f q →
      ∀ M : ℝ, Size n W (f q) M → Size n (fun u => a u * W (f u)) q (C * M) := by
  obtain ⟨A,hA,h₁⟩ := local_norm ha n
  obtain ⟨D,hD,h₂⟩ := local_norm hf n
  have hA' : 0 ≤ A := zero_le_one.trans hA
  have hD' : 0 ≤ D := zero_le_one.trans hD
  let L := 2^n * A * (n.factorial * D^n)
  refine ⟨max 1 (L^2), le_max_left _ _, ?_⟩
  filter_upwards [h₁,h₂] with q hq hq'
  intro W hw ha' hf' M hm
  have hM : 0 ≤ M := zero_le_one.trans hm.1
  refine ⟨one_le_mul_of_one_le_of_one_le (le_max_left _ _) hm.1,fun j hj => ?_⟩
  have hb (i : ℕ) (hi : i ≤ j) :
      ‖iteratedFDeriv ℝ i (W ∘ f) q‖ ≤ n.factorial * Real.sqrt M * D^n := by
    have hin := hi.trans hj
    apply (norm_comp hw hf' (fun k hk => Real.le_sqrt_of_sq_le (hm.2 k (hk.trans hin)))
      (D := D) (fun k hk hki => (hq' _ (hki.trans hin)).trans
        (by simpa using pow_le_pow_right₀ hD hk))).trans
    gcongr
  have hg := norm_mul ha' (hw.comp q hf') (fun i hi => hq _ (hi.trans hj)) hb
  have h₃ : ‖iteratedFDeriv ℝ j (fun u => a u * W (f u)) q‖ ≤ L * Real.sqrt M := by
    apply hg.trans
    dsimp [L]
    rw [show (2:ℝ)^n * A * (n.factorial * D^n) * Real.sqrt M =
      2^n * A * (n.factorial * Real.sqrt M * D^n) by ring]
    gcongr
    norm_num
  apply ((sq_le_sq₀ (norm_nonneg _) (by dsimp [L]; positivity)).mpr h₃).trans
  rw [mul_pow,Real.sq_sqrt hM]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hM

end Submission.Obl.Clifford__collarJetBounds.Collar
