import Submission.P2M.Context_a56f6a8d69064527b1589eb4175dd20b
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Tactic
                                         
                                                   
                                                          
                                                  
                                 
                     

open Metric Set Filter Topology

theorem _root_.P2M_Sol_c7fa657a838a4c95b1349569c717a2fa.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ProperSpace E] (f : ℕ → ℂ → E) (R r M : ℝ)
    (_hr : 0 < r) (hrR : r < R)
    (hf : ∀ n, DifferentiableOn ℂ (f n) (ball 0 R))
    (hM : ∀ n, ∀ z ∈ ball (0 : ℂ) R, ‖f n z‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (g : ℂ → E), StrictMono σ ∧
      AnalyticOnNhd ℂ g (ball 0 r) ∧
      TendstoUniformlyOn (fun n => f (σ n)) g atTop (closedBall 0 r) := by
  classical
  let δ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
      ‖deriv (f n) z‖ ≤ M / δ := by
    have hzsub : closedBall z δ ⊆ ball (0 : ℂ) R := by
      intro x hx
      have hdist := dist_triangle x z 0
      have hxz := mem_closedBall.mp hx
      have hz0 := mem_closedBall.mp hz
      apply mem_ball.mpr
      dsimp [δ] at hxz
      linarith
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      ((hf n).diffContOnCl_ball hzsub)
      (fun x hx => hM n x (hzsub (sphere_subset_closedBall hx)))
  have hLip (n : ℕ) (z w : ℂ) (hz : z ∈ closedBall (0 : ℂ) r)
      (hw : w ∈ closedBall (0 : ℂ) r) :
      dist (f n z) (f n w) ≤ M / δ * dist z w := by
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (hf n x (hsub hx)).differentiableAt (isOpen_ball.mem_nhds (hsub hx)))
      (hd n) hw hz
  let F : ℕ → BoundedContinuousFunction (closedBall (0 : ℂ) r) E := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z => f n z, ((hf n).continuousOn.mono hsub).domRestrict⟩
  have hF (n : ℕ) (z : closedBall (0 : ℂ) r) : F n z = f n z := rfl
  have hequi : Equicontinuous ((↑) : Set.range F → closedBall (0 : ℂ) r → E) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun t => M / δ * t) ?_ _ ?_
    · have hc : Continuous (fun t : ℝ => M / δ * t) := by fun_prop
      simpa only [mul_zero] using hc.tendsto 0
    · intro x y a
      obtain ⟨n, hn⟩ := a.property
      simpa only [← hn, hF, Subtype.dist_eq] using hLip n x y x.property y.property
  have hcompact : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) M)
      (isCompact_closedBall 0 M) (Set.range F)
      (by
        intro v z hv
        obtain ⟨n, rfl⟩ := hv
        simpa only [hF, mem_closedBall, dist_zero_right] using hM n z (hsub z.property))
      hequi
  obtain ⟨G, _, σ, hσ, hlim⟩ :=
    hcompact.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  let g : ℂ → E := fun z => if hz : z ∈ closedBall (0 : ℂ) r then G ⟨z, hz⟩ else 0
  have hG (z : closedBall (0 : ℂ) r) : g z = G z := by
    simp only [g, dif_pos z.property]
  have hu : TendstoUniformlyOn (fun n => f (σ n)) g atTop (closedBall 0 r) := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have heq : g ∘ Subtype.val = (fun z : closedBall (0 : ℂ) r => G z) := funext hG
    rw [heq]
    change TendstoUniformly (fun n z => F (σ n) z) (fun z => G z) atTop
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  refine ⟨σ, g, hσ, ?_, hu⟩
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  exact (hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall (fun n => (hf (σ n)).mono (ball_subset_ball hrR.le))) isOpen_ball

