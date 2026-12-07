import Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.RibbonTransport
import Submission.Obl.Piccirillo__sliceOfTraceEmbedding.Straighten

namespace Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion

open Function Set Filter Metric LeanEval.KnotTheory
open Lib.RibbonSurface Lib.RibbonImmersion
open Piccirillo__sliceOfTraceEmbedding (compact_dilation dilate inverse_chart)
open Piccirillo__transportRibbonImmersionOnSlab (transport_ribbon)
open scoped ContDiff Topology Manifold

/-- Make room for the new cap while keeping all spatial marking outside the
birth ball fixed. Compress the inner ball around a point missed by the old
sheet, and apply the inverse compression to the whole sheet. -/
theorem clear_inner_ball {A : Set Plane} (compact : IsCompact A)
    {g : Plane → R3} (ribbon : IsRibbon A g) (b : R3) {R : ℝ} (pos : 0 < R) :
    ∃ g' : Plane → R3, IsRibbon A g' ∧ EqOn g' g {x | g x ∉ ball b R} ∧
      ∀ x ∈ A, g' x ∉ closedBall b (R/2) := by
  let K := closedBall b (R/2)
  have ck : IsCompact K := isCompact_closedBall ..
  have dim : Module.finrank ℝ Plane < Module.finrank ℝ R3 := by
    rw [finrank_euclideanSpace_fin]
    norm_num [Plane, Module.finrank_prod]
  have dense := (ribbon.1.differentiable (by decide)).dense_compl_range_of_finrank_lt_finrank dim
  obtain ⟨v,miss,hv⟩ := dense.exists_mem_open isOpen_ball (nonempty_ball.mpr (half_pos pos) : (ball b (R/2)).Nonempty)
  have nv : (g '' A)ᶜ ∈ 𝓝 v := (compact.image ribbon.1.continuous).isClosed.isOpen_compl.mem_nhds
    (fun hit => miss (image_subset_range g A hit))
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, dilate v t x ∉ g '' A := by
    apply ck.eventually_forall_of_forall_eventually
    intro x _
    have ct : Continuous (fun z : ℝ × R3 => dilate v z.1 z.2) := by unfold dilate; fun_prop
    apply ct.continuousAt (x := (0,x)) |>.preimage_mem_nhds (t := (g '' A)ᶜ)
    simpa [dilate] using nv
  obtain ⟨η,hη,small⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨t,f,S,ht,tη,bj,reg,eq,_,sub,fix⟩ :=
    compact_dilation isOpen_ball ck (convex_closedBall ..) (closedBall_subset_ball (half_lt_self pos))
      (ball_subset_closedBall hv) hη
  have inside (x : R3) (hx : x ∈ K) : f x ∉ g '' A :=
    eq hx ▸ small (show t ∈ ball (0:ℝ) η by simpa [Real.dist_eq,abs_of_pos ht] using tη) x hx
  let j := invFunOn f univ
  have ran : f '' univ = univ := by simp [bj.2.range_eq]
  have left (x : R3) : j (f x) = x := bj.1.injOn.leftInvOn_invFunOn (mem_univ x)
  have right (x : R3) : f (j x) = x := invFunOn_eq (show x ∈ f '' univ by rw [ran]; trivial)
  have sf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.mpr fun x => (reg x).smooth
  have sj : ContDiff ℝ ∞ j := contDiff_iff_contDiffAt.mpr fun x =>
    ((inverse_chart isOpen_univ bj.1.injOn (fun y _ => reg y)).2 x (by rw [ran]; trivial)).smooth
  let H : R3 ≃ₘ[ℝ] R3 := ⟨⟨f,j,left,right⟩,sf.contMDiff,sj.contMDiff⟩
  refine ⟨j ∘ g,?_,?_,?_⟩
  · have moved := transport_ribbon ribbon (Diffeomorph.refl ..) H.symm
    change IsRibbon (id '' A) (j ∘ g) at moved
    simpa only [image_id] using moved
  · intro x hx
    have fx : f (g x) = g x := fix (fun hs => hx (sub hs))
    simpa only [fx,comp_apply] using left (g x)
  · intro x hx hit
    apply inside _ hit
    rw [show f ((j ∘ g) x) = g x from right (g x)]
    exact mem_image_of_mem g hx

end Submission.Obl.Piccirillo__crossBirthWithRibbonImmersion
