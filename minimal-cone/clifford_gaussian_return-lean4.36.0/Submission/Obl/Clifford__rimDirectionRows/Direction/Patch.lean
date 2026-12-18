import Submission.Obl.Clifford__rimDirectionRows.Direction.Linear

/-! # A compact neighborhood for the coefficients of the linear equation -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordSamples
open Submission.Lib.CliffordJacobi (dir dir_dir dir_smooth commute)
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Lib
variable {L : Law} {V W f g : Profile} {o p : Point} {l t e B M K : ℝ}
  {n : ℕ} {w : Word}

open Metric

abbrev State := Point × ℝ × Jet × Hess

def pack (z : State × ℝ) : Data2 :=
  ((z.1.1,z.1.2.1,z.2,z.1.2.2.1),z.1.2.2.2)

theorem pack_cont : Continuous pack := by unfold pack; fun_prop

def Patch (L : Law) (x : Data2) := ∀ᶠ y in 𝓝 x.1, RegularAt L y

theorem patch_near (h : CliffordRim.Regular L o) :
    ∀ᶠ x in 𝓝 ((o,0,0,0) : State), ∀ t ∈ Icc (0:ℝ) 1, Patch L (pack (x,t)) := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have h₀ : ∀ᶠ a in 𝓝 ((o,0,t,0) : Args), RegularAt L a := by
    filter_upwards [h.coeff t ht] with a ha
    obtain ⟨hs,hm,hn,hl⟩ := ha
    refine ⟨?_,hl⟩
    have hf : ContDiffAt ℝ ∞ factor a := by delta factor; fun_prop
    intro i j
    cases i <;> cases j
    · exact hf.mul hn
    · exact hf.mul (hm _)
    · exact hf.mul (hm _)
    · exact (hs _ _).1
  exact (pack_cont.fst.tendsto _).eventually (eventually_eventually_nhds.mpr h₀)

theorem size_state {M e : ℝ} (hv : ContDiffAt ℝ ∞ V p) (hs : Size 3 V p M) :
    ‖(((e • V) p, fderiv ℝ (e • V) p), fderiv ℝ (fderiv ℝ (e • V)) p)‖ ≤ |e| * Real.sqrt M := by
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

theorem compact_near (h : CliffordRim.Regular L o) (M : ℝ) :
    ∃ S : Set Data2, IsCompact S ∧ (∀ x ∈ S, Patch L x) ∧
      ∀ᶠ z in 𝓝 (o,(0:ℝ)), |z.2| ≤ 1 ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ V : Profile,
      ContDiffAt ℝ ∞ V z.1 → Size 3 V z.1 M →
      jet (z.2^2) t (z.2 • V) z.1 ∈ S := by
  obtain ⟨r,hr,hc⟩ := (nhds_basis_closedBall (x := ((o,0,0,0) : State))).eventually_iff.mp (patch_near h)
  let := FiniteDimensional.proper ℝ State
  let A := closedBall ((o,0,0,0) : State) r
  refine ⟨pack '' (A ×ˢ Icc (0:ℝ) 1),
    ((isCompact_closedBall ..).prod isCompact_Icc).image pack_cont,?_,?_⟩
  · rintro _ ⟨⟨x,t⟩,hx,rfl⟩
    exact hc hx.1 _ hx.2
  have hsmall : ∀ᶠ z in 𝓝 (o,(0:ℝ)), |z.2| ≤ 1 :=
    (continuous_snd.abs.tendsto _).eventually (ge_mem_nhds (by simp))
  have he : Continuous (fun z : Point × ℝ => (z.1,z.2^2,|z.2| * Real.sqrt M)) := by fun_prop
  have ht := he.tendsto (o,0)
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,abs_zero,zero_mul] at ht
  filter_upwards [hsmall, ht.eventually (closedBall_mem_nhds _ hr)] with z h₀ hz
  refine ⟨h₀,?_⟩
  intro t ht V hv hs
  let u := z.2 • V
  let x : State := (z.1,z.2^2,(u z.1,fderiv ℝ u z.1),fderiv ℝ (fderiv ℝ u) z.1)
  suffices hx : x ∈ closedBall ((o,0,0,0) : State) r from ⟨(x,t),⟨hx,ht⟩,rfl⟩
  change dist (z.1,z.2^2,|z.2| * Real.sqrt M) (o,0,0) ≤ r at hz
  rw [Prod.dist_eq,max_le_iff] at hz
  have hz' : dist (z.2^2,|z.2| * Real.sqrt M) (0,0) ≤ r := hz.2
  simp only [Prod.dist_eq,max_le_iff,dist_zero_right] at hz'
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  refine ⟨hz.1,?_⟩
  change dist (z.2^2,((u z.1,fderiv ℝ u z.1),fderiv ℝ (fderiv ℝ u) z.1)) ((0:ℝ),(0 : Jet × Hess)) ≤ r
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨by simpa only [dist_zero_right] using hz'.1,?_⟩
  have h := (size_state hv hs (e := z.2)).trans ((Real.le_norm_self _).trans hz'.2)
  exact (dist_zero_right (((u z.1,fderiv ℝ u z.1),fderiv ℝ (fderiv ℝ u) z.1) : Jet × Hess)).trans_le h



end Submission.Obl.Clifford__rimDirectionRows.Direction
