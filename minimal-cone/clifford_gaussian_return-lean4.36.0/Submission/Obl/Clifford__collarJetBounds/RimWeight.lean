import Submission.Obl.Clifford__collarJetBounds.RimWeight.Uniform

/-! # A single operator estimate on all the differentiated rows -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordCollarForm Submission.Lib.CliffordSamples
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimWeight
open Submission.Lib

variable {L : Law} {p o : Point} {V W u : Profile} {n : ℕ}
  {l t B r d K R : ℝ} {w : Word}

open Metric

theorem size_state {M e : ℝ} (hv : ContDiffAt ℝ ∞ V p) (hs : Size 3 V p M) :
    ‖(((e • V) p, fderiv ℝ (e • V) p), dd (e • V) p)‖ ≤ |e| * Real.sqrt M := by
  have h (j : ℕ) (hj : j ≤ 3) :
      ‖iteratedFDeriv ℝ j (e • V) p‖ ≤ |e| * Real.sqrt M := by
    rw [iteratedFDeriv_const_smul_apply (hv.of_le (by simp)),norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (hs.2 j hj)) (abs_nonneg _)
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  rw [norm_iteratedFDeriv_zero] at h₀
  rw [norm_iteratedFDeriv_one] at h₁
  rw [← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one] at h₂
  rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff]
  exact ⟨⟨h₀,h₁⟩,h₂⟩

theorem near_state (h : CliffordRim.Regular L o) (M : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ z in 𝓝 (o,(0:ℝ)), ∀ t ∈ Icc (0:ℝ) 1, ∀ V : Profile,
      ContDiffAt ℝ ∞ V z.1 → Size 3 V z.1 M →
      Uniform L (atJet (z.2^2) t (z.2 • V) z.1) (dd (z.2 • V) z.1) B := by
  obtain ⟨B,hB,hb⟩ := uniform_near h
  obtain ⟨r,hr,hc⟩ := (nhds_basis_closedBall (x := ((o,0,0,0) : State))).eventually_iff.mp hb
  have he : Continuous (fun z : Point × ℝ => (z.1,z.2^2,|z.2| * Real.sqrt M)) := by fun_prop
  have ht := he.tendsto (o,0)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,abs_zero,zero_mul] at ht
  refine ⟨B,hB,?_⟩
  filter_upwards [ht.eventually (closedBall_mem_nhds _ hr)] with z hz t ht V hv hs
  let u := z.2 • V
  let x : State := (z.1,z.2^2,(u z.1,fderiv ℝ u z.1),dd u z.1)
  suffices hx : x ∈ closedBall ((o,0,0,0) : State) r from hc hx t ht
  change dist (z.1,z.2^2,|z.2| * Real.sqrt M) (o,0,0) ≤ r at hz
  rw [Prod.dist_eq,max_le_iff] at hz
  have hz' : dist (z.2^2,|z.2| * Real.sqrt M) (0,0) ≤ r := hz.2
  simp only [Prod.dist_eq,max_le_iff,dist_zero_right] at hz'
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  refine ⟨hz.1,?_⟩
  change dist (z.2^2,((u z.1,fderiv ℝ u z.1),dd u z.1)) ((0:ℝ),(0 : Jet × Hess)) ≤ r
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨by simpa only [dist_zero_right] using hz'.1,?_⟩
  have h := (size_state hv hs (e := z.2)).trans ((Real.le_norm_self _).trans hz'.2)
  exact (dist_zero_right (((u z.1,fderiv ℝ u z.1),dd u z.1) : Jet × Hess)).trans_le h

theorem weighted (o : Point) (_ho : o.2 = 0) (L : Law) (h : CliffordRim.Regular L o)
    (M : ℝ) : ∃ U ∈ 𝓝 (o,(0:ℝ)), ∀ n : ℕ, 4 ≤ n → ∀ K : ℝ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ p : Point, ∀ e : ℝ, (p,e) ∈ U → 0 ≤ p.2 → 0 < e → ∀ t ∈ Icc (0:ℝ) 1,
      ∀ V : Profile, (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ V y) → Size 3 V p M →
      ∀ W : Profile, (∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ W y) →
      Remainder L (e^2) t (e • V) W p n K → Estimate n C W p := by
  obtain ⟨B,hB,hb⟩ := near_state h M
  obtain ⟨U,hU,hu⟩ := eventually_iff_exists_mem.mp hb
  refine ⟨U,hU,fun n _ K => ⟨constant n B K,hB.trans (le_add_of_nonneg_right (by positivity)),?_⟩⟩
  intro p e he hp _ t ht V hv hs W hw hr
  have hV := hv.self_of_nhds
  have h₁ : Uniform L (atJet (e^2) t (e • V) p) (dd (e • V) p) B := hu (p,e) he t ht V hV hs
  exact estimate (h₁.bounds (hV.const_smul e) (sq_nonneg _) hp) hw hr

end Submission.Obl.Clifford__collarJetBounds.RimWeight
