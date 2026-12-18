import Submission.Lib.CliffordStationary.Trials

/-! # Spectral criterion for the signed Gaussian profile

`solves_of_nondegenerate` recovers the equation by introducing a test
variation with an adjustable multiple of the profile. The resulting
`searchable_iff` eliminates the equation residual from the finite problems
and moves all variation vectors to input data. Each finite problem asks
only for a rational vector passing finitely many strict inequalities with
real coefficients. The choice of common bounds, test windows and nonflat
point for all the finite problems remains an existence question.
-/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordSamples Set Filter
open scoped ContDiff Topology Classical
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStationary

variable {W : Challenge → Window} {B : Budget} {A : Data} {x : X}

theorem exact_of_trials
    (h : ∀ S : Finset (Demand W), ∀ ε : ℝ, 0 < ε → trial x B W S ε) :
    ∃ A ∈ box B, A (x,1) [] = 0 ∧ ∀ k : Demand W, loss B A k ≤ 0 := by
  obtain ⟨A,ha,hl⟩ := compact_constraints (compact_box B)
    (fun (k : Demand W) r A => |A (x,1) []| ≤ r ∧ loss B A k ≤ r)
    (fun k _ _ => (isClosed_le (entry _ _).abs continuous_const).inter
      (isClosed_le (loss_cont B k) continuous_const))
    (fun _ _ _ _ hs hq => ⟨hq.1.trans hs,hq.2.trans hs⟩)
    (fun S r hr => by
      obtain ⟨v,hx,he⟩ := h S r hr
      let a := clip B (required x S) fun i => (v i : ℝ)
      exact ⟨extend a,extend_box a,fun k hk => ⟨hx.le,(he k hk).le⟩⟩)
  refine ⟨A,ha,abs_nonpos_iff.mp ?_,fun k => ?_⟩
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact (hl (.inl (.inl (.odd (0,1) zero_le_one))) ε hε).1
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    exact (hl k ε hε).2

theorem profile_of_exact (hx : x 4 ≠ 0) (hz : A (x,1) [] = 0)
    (h : ∀ k : Demand W, loss B A k ≤ 0) :
    Admissible (read A []) ∧ Transverse (read A []) ∧ Solves 0 (read A []) ∧
      Nondegenerate (read A []) := by
  have ht (t : Sample) : error B A t ≤ 0 := h (.inl (.inl t))
  have hv := signed_of_tests ht
  have hn : Nondegenerate (read A []) := by
    apply kernel_of_windows ht
    intro d
    refine ⟨W d,finite_exclusion_iff.mp (fun v hlarge => ?_)⟩
    let u : Comparison W := ⟨d,v,hlarge⟩
    exact (loss_comparison B A u).mp (h (.inr u))
  have ha (q : Region) (hq : read A [] q.1 = 0) :
      angular q.1.1 (gx (read A []) q.1) ≠ 0 := by
    intro he
    have hm : margin q.1 (A q.1) = 0 := by
      have hg : angular q.1.1 (gradient (A q.1)) = 0 := by
        rwa [← record_of_tests ht q.2.2,record_gradient]
      change A q.1 [] = 0 at hq
      simp [margin,hg,hq,dot_def]
    have hl := h (.inl (.inr q))
    rw [loss,hm,mul_zero,sub_zero] at hl
    exact one_pos.not_ge hl
  refine ⟨⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,⟨x,hz,hx⟩,?_⟩,?_,solves_of_nondegenerate hv hn,hn⟩
  · intro p hs hp he
    apply (dot_nonneg _).lt_of_ne
    intro hh
    apply angle_dot (ha ⟨p,hs,hp⟩ he)
    rw [(dot_eq_zero _).mp hh.symm]
    simp [dot_def]
  · intro y s hs hy he
    have hp : (y,s) ≠ (0 : Point) := fun e => hy (congrArg Prod.fst e)
    exact ⟨_,angle_tangent _ _,by rw [fderiv_dot]; exact angle_dot (ha ⟨(y,s),hs,hp⟩ he)⟩

def Searchable : Prop := ∃ (x : X) (B : Budget) (W : Challenge → Window), x 4 ≠ 0 ∧
  ∀ S : Finset (Demand W), ∀ ε : ℝ, 0 < ε → trial x B W S ε

theorem of_searchable (h : Searchable) :
    ∃ H : Profile, Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H := by
  obtain ⟨x,B,W,hx,h⟩ := h
  obtain ⟨A,_,hz,hl⟩ := exact_of_trials h
  exact ⟨read A [],profile_of_exact hx hz hl⟩

theorem searchable_of_kernel {H : Profile} (hh : Admissible H) (ht : Transverse H)
    (hn : Nondegenerate H) : Searchable := by
  have hv : Variation H := ⟨hh.smooth,hh.homog,hh.blocks,hh.odd⟩
  obtain ⟨x,hz,hx⟩ := hh.nonflat
  obtain ⟨B,hb,h₁,h₂⟩ := budget_exists hv (fun p => 1 / margin p (record H p))
  choose W hw using window_exists hh.smooth hn
  refine ⟨x,B,W,hx,trial_of_exact x hb hz ?_⟩
  rintro ((t | q) | u)
  · exact h₁ t
  · exact sub_nonpos.mpr ((div_le_iff₀ (margin_pos hh ht q)).mp (h₂ q.1))
  · exact (loss_comparison _ _ u).mpr (finite_exclusion_iff.mpr (hw u.d) u.v u.large)

theorem searchable_iff :
    Searchable ↔ ∃ H : Profile, Admissible H ∧ Transverse H ∧ Solves 0 H ∧ Nondegenerate H :=
  ⟨of_searchable,fun ⟨_,hh,ht,_,hn⟩ => searchable_of_kernel hh ht hn⟩

end Submission.Lib.CliffordStationary
