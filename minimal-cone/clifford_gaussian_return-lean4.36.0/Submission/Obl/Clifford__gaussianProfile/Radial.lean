import Submission.Lib.CliffordTrialSlope
import Submission.Obl.Clifford__trialGrowth.Repair.Properties

/-! # Smooth realization of the polynomial on the trial chart -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordFixed (U)
open Submission.Lib.CliffordTrialChart (K X Model K_pos range_band)
open Submission.Lib.CliffordTrialSlope.Lift
open Submission.Lib.CliffordEllipse.Ellipse (Plane)
open Submission.Obl.Clifford__trialGrowth.Repair (fixed_smooth)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Radial

def S := Function.invFunOn R wide

theorem increasing : StrictMonoOn R wide := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (fun _ h => (R_smooth h).continuousAt.continuousWithinAt)
  intro s hs
  have h := interior_subset hs
  rw [(R_deriv h).deriv]
  exact div_pos (J_pos h) (sq_pos_of_pos (K_wide h))

theorem left : LeftInvOn S R wide := increasing.injOn.leftInvOn_invFunOn

theorem local_chart {s : ℝ} (hs : s ∈ wide) :
    R '' wide ∈ 𝓝 (R s) ∧ ContDiffAt ℝ ∞ S (R s) := by
  have hd := (R_deriv hs).hasFDerivAt_equiv
    (div_pos (J_pos hs) (sq_pos_of_pos (K_wide hs))).ne'
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hf := R_smooth hs
  let g := hf.localInverse hd hn
  have hg : ContDiffAt ℝ ∞ g (R s) := hf.to_localInverse hd hn
  have ha : g (R s) = s := hf.localInverse_apply_image hd hn
  have hu : ∀ᶠ y in 𝓝 (R s), g y ∈ wide :=
    hg.continuousAt.eventually (isOpen_Ioo.eventually_mem (show g (R s) ∈ wide by rwa [ha]))
  have hi : ∀ᶠ y in 𝓝 (R s), R (g y) = y :=
    (hf.hasStrictFDerivAt hd hn).eventually_right_inverse
  constructor
  · filter_upwards [hu,hi] with y hy he using ⟨g y,hy,he⟩
  apply hg.congr_of_eventuallyEq
  filter_upwards [hu,hi] with y hy he
  exact (congrArg S he.symm).trans (left hy)

theorem model : ∃ a, Model U a := by
  have hc : IsClosed (R '' core) := (isCompact_Icc.image_of_continuousOn
    (show ContinuousOn R core from fun _ h =>
      (R_smooth (narrow h)).continuousAt.continuousWithinAt)).isClosed
  have ho : IsOpen (R '' wide) := isOpen_iff_mem_nhds.mpr (by
    rintro _ ⟨s,hs,rfl⟩
    exact (local_chart hs).1)
  obtain ⟨u,hu,hsub,hcl⟩ := normal_exists_closure_subset hc ho (image_mono narrow)
  obtain ⟨χ,hχ,_,he,h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hu hc hsub
  let a : Plane → ℝ := fun p => χ p.1 *
    (√(K (S p.1)) * U (S p.1,(p.2 * K (S p.1))^2))
  refine ⟨a,⟨contDiff_iff_contDiffAt.mpr ?_,?_⟩,?_⟩
  · intro p
    by_cases hp : p.1 ∈ closure u
    · obtain ⟨s,hs,hs'⟩ := hcl hp
      have hi : ContDiffAt ℝ ∞ S p.1 := hs' ▸ (local_chart hs).2
      have ht : S p.1 ∈ wide := by rwa [← hs',left hs]
      have hS := hi.comp (f := fun p : Plane => p.1) p contDiffAt_fst
      have hK := (K_smooth ht).comp p hS
      exact (hχ.contDiffAt.comp p contDiffAt_fst).mul
        ((hK.sqrt (K_wide ht).ne').mul (fixed_smooth.1.contDiffAt.comp p
          (hS.prodMk ((contDiffAt_snd.mul hK).pow 2))))
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_closure.isOpen_compl.preimage
      (continuous_fst (X := ℝ) (Y := ℝ))).mem_nhds hp] with q hq
    have hz : χ q.1 = 0 := Function.notMem_support.mp (by
      rw [he]
      exact fun h => hq (subset_closure h))
    exact mul_eq_zero_of_left hz _
  · intro r q
    simp only [a,neg_mul,neg_sq]
  intro p hp
  have hi := range_band hp
  change χ (R p.1) * (√(K (S (R p.1))) *
    U (S (R p.1),(p.2 / K p.1 * K (S (R p.1)))^2)) = _
  rw [left (narrow hi),(h1 (R p.1)).mp ⟨p.1,hi,rfl⟩,one_mul,
    div_mul_cancel₀ _ (K_pos hp).ne']

end Submission.Obl.Clifford__gaussianProfile.Radial
