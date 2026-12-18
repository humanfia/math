import Submission.Obl.Clifford__prescribedLocalStep.Ambient
import Submission.Obl.Clifford__prescribedLocalStep.Differences
import Submission.Obl.Clifford__prescribedLocalStep.Extract
import Submission.Obl.Clifford__angularPerturbation

/-! # Descent of bounded normalized ambient solutions -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph Submission.Lib.CliffordJets
open Submission.Lib.CliffordImplicit (Block Triple)
open Submission.Lib.CliffordAngularProfile
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordStrip (Signed)
open Submission.Obl.Clifford__angularPerturbation
open Submission.Lib Filter Set Metric
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep

variable {g f : Scalar} {U : ℕ → Scalar} {t : ℝ}

theorem step_of_bounded (hg : Shape g) (ht : 0 < t) (he : Prescribed f t g)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) (hp : ∀ᶠ i in atTop, 0 < s i)
    (hu : ∀ i, SmoothOdd (U i))
    (hB : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closedBall (0:Base) 2,
      ‖iteratedFDeriv ℝ j (U i) z‖ ≤ C)
    (hsol : ∀ᶠ i in atTop, Prescribed f (t - s i) (g + (-s i) • U i)) :
    Differences.Step f t g := by
  obtain ⟨φ,k,hφ,hk,hL⟩ := extract_odd hu hB
  apply Differences.of_converges (U := U ∘ φ) hg ht he (hs.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hp) (Eventually.of_forall fun i => hu _) hk _
    (hφ.tendsto_atTop.eventually hsol)
  intro ψ hψ z hz p h
  refine JetTendsto.of_uniform (s := ball 0 (3/2))
    (Eventually.of_forall fun i => (hu _).1.contDiffAt) hk.1.contDiffAt ?_ ?_
  · intro j _
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hψ.eventually (Metric.tendstoUniformlyOn_iff.mp (hL j) ε hε)
  · have hmem : z ∈ ball (0:Base) (3/2) := by rw [mem_ball,dist_zero_right]; linarith
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds hmem)]

def increment (B : Block) (A : Scalar) (z : Base) :=
  -B ((total z).1,z.2,A (total z))

theorem increment_signed {B : Block} {A : Scalar} (ha : Signed A) (hb : ContDiff ℝ ∞ B)
    (ho : ∀ r y q, B (r,-y,-q) = -B (r,y,q)) : SmoothOdd (increment B A) := by
  refine ⟨(hb.comp (smooth_total.fst.prodMk (contDiff_snd.prodMk
    (ha.smooth.comp smooth_total)))).neg,?_⟩
  intro z
  simp only [increment,total,turn,neg_sq,ha.odd,ho]

theorem increment_bounds {G : Scalar} {A : ℕ → Scalar} {B : ℕ → Block}
    (hg : ContDiff ℝ ∞ G) (ha : ∀ i, Signed (A i))
    (hc : ∀ S, IsCompact S → ∀ j, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ j (A i))
      (iteratedFDeriv ℝ j G) atTop S)
    (hs : ∀ i, ContDiff ℝ ∞ (B i))
    (hb : ∀ j, ∃ C : ℝ, ∀ i p, ‖iteratedFDeriv ℝ j (B i) p‖ ≤ C)
    {K : Set Base} (hK : IsCompact K) (n : ℕ) :
    ∃ C : ℝ, ∀ i, ∀ z ∈ K, ‖iteratedFDeriv ℝ n (increment (B i) (A i)) z‖ ≤ C := by
  have hc' := hK.image smooth_total.continuous
  have hA : UJ (total '' K) n A := by
    refine ⟨fun i _ _ => (ha i).smooth.contDiffAt,fun j _ => ?_⟩
    obtain ⟨C,hC⟩ := CliffordImplicit.compact_bound hc'
      (fun i => (ha i).smooth.continuous_iteratedFDeriv (by simp))
      (hg.continuous_iteratedFDeriv (by simp)) (hc _ hc' j)
    exact ⟨max C 0,le_max_right _ _,fun i x hx => by
      simpa only [Pi.one_apply,mul_one] using (hC i x hx).trans (le_max_left C 0)⟩
  have hB : UJ Set.univ n B := by
    refine ⟨fun i _ _ => (hs i).contDiffAt,fun j _ => ?_⟩
    obtain ⟨C,hC⟩ := hb j
    exact ⟨max C 0,le_max_right _ _,fun i x _ => by
      simpa only [Pi.one_apply,mul_one] using (hC i x).trans (le_max_left C 0)⟩
  have hpair := (UJ.fixed ℕ n hc' (p := Prod.fst) (fun _ _ => contDiffAt_fst)).pair
    ((UJ.fixed ℕ n hc' (p := Prod.snd) (fun _ _ => contDiffAt_snd)).pair hA)
  have htr := (UJ.fixed ℕ n hK (p := total) (fun _ _ => smooth_total.contDiffAt)).comp hpair
    (fun _ _ hx => mem_image_of_mem total hx)
  obtain ⟨C,_,hC⟩ := UJ.bound (htr.comp hB (fun _ _ _ => trivial)) n le_rfl
  refine ⟨C,fun i x hx => ?_⟩
  change ‖iteratedFDeriv ℝ n (-(B i ∘ fun z => ((total z).1,z.2,A i (total z)))) x‖ ≤ C
  rw [iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
  exact hC i x hx

theorem descent (hg : Shape g) (ht : 0 < t) (he : Prescribed f t g)
    (V : ℕ → Profile) (hv : ∀ n, Variation (V n))
    (hb : CliffordGauge.JetBounds (range V) 0)
    (hp : ∀ᶠ n in atTop, Forced f (t - Real.sqrt (scale n))
      (profile g + Real.sqrt (scale n) • V n)) :
    Differences.Step f t g := by
  obtain ⟨B,hs,ho,hC,hval⟩ := Representation.family hv hb
  have hG : Signed (angular g) := by
    refine ⟨angular_smooth hg.smooth,fun r y => ?_⟩
    have h := hg.odd (r-y^2,y)
    simp only [angular,neg_sq,turn] at h ⊢
    rw [h]
  have h₀ : change (angular g) = g := by
    funext z
    simp [change,angular,total]
  obtain ⟨A,ha,hc,hfix⟩ := CliffordImplicit.implicit_graph hG hs ho hC
  apply step_of_bounded (s := fun n => Real.sqrt (scale n))
    (U := fun n => increment (B n) (A n)) hg ht he
  · simpa using! CliffordMean.scale_limit.sqrt
  · filter_upwards [eventually_ge_atTop 2] with n hn using Real.sqrt_pos.mpr (scale_pos hn)
  · exact fun n => increment_signed (ha n) (hs n) (ho n)
  · intro j
    obtain ⟨C,h'⟩ := increment_bounds hG.smooth ha hc hs hC (isCompact_closedBall 0 2) j
    exact ⟨C,Eventually.of_forall h'⟩
  filter_upwards [hp,hfix,small_derivative hC] with n hn hi hsmall
  have hf (r y) := (hi r y _).mp rfl
  have h₁ : g + (-Real.sqrt (scale n)) • increment (B n) (A n) = change (A n) := by
    funext z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,increment,change,total]
    conv => rhs; rw [hf]
    simp only [angular,add_sub_cancel_right]
    ring
  rw [h₁]
  exact transfer hG.smooth (ha n).smooth (hv n) (hs n) (hval n) hsmall hf (by rw [h₀]; exact hn)

end Submission.Obl.Clifford__prescribedLocalStep
