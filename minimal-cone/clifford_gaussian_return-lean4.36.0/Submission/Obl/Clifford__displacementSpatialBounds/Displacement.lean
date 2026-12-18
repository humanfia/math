import Submission.Obl.Clifford__displacementSpatialBounds.Metric

/-! # A family of displacement graphs translated to a common cylinder -/
open Set Filter Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordGraph
open Submission.Lib.CliffordDisplacement (cylinder shift)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__displacementSpatialBounds.Flow

structure Row (f : Scalar) (R M : ℝ) where
  o : Point
  i : Idx
  U : Profile
  ok : Submission.Lib.CliffordDisplacement.Control o R M i U
  c : ℝ
  small : |c| ≤ 1
  solve : Submission.Lib.CliffordDisplacement.Flow f o R c i U

variable {f : Scalar} {R M b : ℝ} {K : Set X} {n : ℕ}

def recenter (d : Row f R M) : Profile := fun p => d.U (p+d.o)
abbrev Section (f : Scalar) (R M b : ℝ) := Row f R M × Icc (0:ℝ) b

theorem mem_cylinder (o : Point) {x : X} {s : ℝ} (hx : x ∈ closedBall 0 R) (hs : s ∈ Icc 0 R) :
    (x,s)+o ∈ cylinder o R := by
  simp only [mem_closedBall,dist_zero_right] at hx
  exact ⟨by simpa using hx,le_add_of_nonneg_left hs.1,by simpa [add_comm] using hs.2⟩

theorem Row.center_bound (d : Row f R M) (hR : 0 < R) : ‖d.o‖ ≤ 4 := by
  have hh := (d.ok.annulus d.o (by simp [cylinder,hR.le])).2
  rw [show shift d.i d.U d.o = d.o by simp [shift,d.ok.center],rad_eq d.ok.time] at hh
  have hm : dot d.o.1 d.o.1 + d.o.2 ≤ 4 := by
    have hm := (Real.sqrt_le_iff.mp hh).2
    unfold Submission.Lib.CliffordStationary.mass at hm
    linarith
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_nonneg d.ok.time]
  exact ⟨by nlinarith [norm_sq_le d.o.1,d.ok.time],by linarith [dot_nonneg d.o.1]⟩

theorem recenter_sm (d : Row f R M) : ContDiff ℝ ∞ (recenter d) :=
  d.ok.smooth.comp (f := fun p => p+d.o) (contDiff_id.add contDiff_const)

theorem low (hk : IsCompact K) (hs : K ⊆ closedBall 0 R) (hb : b ≤ R) :
    UJ K 3 (sections 0 b (recenter (f := f) (R := R) (M := M))) := by
  apply section_bounds hk
  refine ⟨fun i _ _ => (recenter_sm i).contDiffAt,fun j hj =>
    ⟨max M 0,le_max_right _ _,fun i p hp => ?_⟩⟩
  unfold recenter
  rw [iteratedFDeriv_comp_add_right]
  simp only [Pi.one_apply,mul_one]
  exact (i.ok.low _ (mem_cylinder _ (hs hp.1) ⟨hp.2.1,hp.2.2.trans hb⟩) j hj).trans
    (le_max_left _ _)

abbrev Fixed := Point × X × ℝ × ℝ
abbrev Data := Fixed × X × OneJet X

def fixed (d : Section f R M b) : Fixed := (d.1.o,axis d.1.i,d.1.c,d.2)
def inputs (d : Section f R M b) (x : X) : Data :=
  (fixed d,x,oneJet (sections 0 b recenter d) x)

def shifted (p : Data) : Point :=
  (p.2.1 + p.1.1.1 + p.2.2.1 • p.1.2.1, p.1.2.2.2 + p.1.1.2)

def vector (p : Data) : X := fun j => p.2.2.2 (axis j) + p.1.2.1 j
def matrix (p : Data) : Symb X := metric (vector p)

def force (f : Scalar) (p : Data) :=
  p.1.2.2.1 * f (coord (shifted p)) * Real.sqrt (1 + dot (vector p) (vector p)) /
    rad (shifted p) / 2

theorem vector_sm : ContDiff ℝ ∞ vector := by
  unfold vector
  apply contDiff_pi.mpr
  intro j
  fun_prop

theorem shifted_sm : ContDiff ℝ ∞ shifted := by unfold shifted; fun_prop

theorem force_sm (hf : SmoothOdd f) {p : Data} (hp : shifted p ≠ 0) :
    ContDiffAt ℝ ∞ (force f) p := by
  have he : ContDiff ℝ ∞ (fun v : X => 1 + dot v v) := by unfold dot; fun_prop
  have hv := (he.comp vector_sm).contDiffAt (x := p)
  have hu := hf.1.contDiffAt.comp p ((coord_smooth hp).comp p shifted_sm.contDiffAt)
  have hd := (rad_smooth hp).comp p shifted_sm.contDiffAt
  have h₁ : ContDiffAt ℝ ∞ (fun p : Data => p.1.2.2.1) p := by fun_prop
  exact (((h₁.mul hu).mul (hv.sqrt (denom_pos _).ne')).div hd (rad_pos hp).ne').div_const _

def parameterSet (b : ℝ) : Set Fixed :=
  closedBall 0 4 ×ˢ range (fun i : Idx => (axis i : X)) ×ˢ Icc (-1) 1 ×ˢ Icc 0 b

theorem compact_parameters (b : ℝ) : IsCompact (parameterSet b) :=
  (isCompact_closedBall ..).prod ((finite_range _).isCompact.prod
    (isCompact_Icc.prod isCompact_Icc))

theorem fixed_mem (hR : 0 < R) (d : Section f R M b) : fixed d ∈ parameterSet b :=
  ⟨by rw [mem_closedBall,dist_zero_right]; exact d.1.center_bound hR,
    mem_range_self (f := fun i : Idx => (axis i : X)) d.1.i,abs_le.mp d.1.small,d.2.property⟩

theorem compact_inputs (hR : 0 < R) (hk : IsCompact K) (hs : K ⊆ closedBall 0 R) (hb : b ≤ R) :
    ∃ D : Set Data, IsCompact D ∧ (∀ d : Section f R M b, MapsTo (inputs d) K D) ∧
      ∀ p ∈ D, shifted p ≠ 0 := by
  have hl := low (f := f) (M := M) hk hs hb
  have hj : UJ K 0 (fun d : Section f R M b => oneJet (sections 0 b recenter d)) :=
    (hl.mono (by decide : 0 ≤ 3)).pair (hl.diff (by decide : 0+1 ≤ 3))
  obtain ⟨C,_,hh⟩ := UJ.bound hj 0 le_rfl
  have hrad : Continuous rad := by
    have hm : Continuous Submission.Lib.CliffordStationary.mass :=
      continuous_iff_continuousAt.mpr fun _ =>
        (Submission.Lib.CliffordStationary.mass_smooth _).continuousAt
    exact ((hm.pow 2).add ((expNegInvGlue.contDiff (n := ⊤)).continuous.comp continuous_snd.neg)).sqrt.sqrt
  let D : Set Data := (parameterSet b ×ˢ K ×ˢ closedBall 0 C) ∩
    {p | 1/2 ≤ rad (shifted p)}
  refine ⟨D,((compact_parameters b).prod (hk.prod (isCompact_closedBall ..))).inter_right
    (isClosed_le continuous_const (hrad.comp shifted_sm.continuous)),?_,?_⟩
  · intro d x hx
    refine ⟨⟨fixed_mem hR d,hx,?_⟩,?_⟩
    · rw [mem_closedBall,dist_zero_right]
      simpa only [norm_iteratedFDeriv_zero] using! hh d x hx
    · exact (d.1.ok.annulus _ (mem_cylinder d.1.o (hs hx)
        ⟨d.2.property.1,d.2.property.2.trans hb⟩)).1
  intro p hp he
  have hh' : 1/2 ≤ rad (shifted p) := hp.2
  rw [he,rad_eq le_rfl] at hh'
  norm_num [Submission.Lib.CliffordStationary.mass,dot] at hh'

theorem input_bounds (hR : 0 < R) (hk : IsCompact K) (hn : 4 ≤ n)
    (h : UJ K (n-1) (sections 0 b (recenter (f := f) (R := R) (M := M)))) :
    J K n (weight (sections 0 b recenter) n) (fun d : Section f R M b => inputs d) := by
  have ht := UJ.param K n (compact_parameters b) (fixed_mem (f := f) (M := M) hR)
  have hx := UJ.fixed (Section f R M b) n hk (p := id) (fun _ _ => contDiffAt_id)
  let u : Section f R M b → X → ℝ := sections 0 b recenter
  exact (Eqn.J_wt ht u).pair ((Eqn.J_wt hx u).pair (Eqn.J_jet hn h))

theorem vector_eq (d : Section f R M b) (x : X) : vector (inputs d x) =
    Submission.Lib.CliffordDisplacement.slope d.1.i d.1.U ((x,d.2.val)+d.1.o) := by
  funext j
  have ht := cut_dir ((recenter_sm d.1).contDiffAt (x := (x,d.2.val))) (axis j)
  unfold dir recenter at ht
  rw [fderiv_comp_add_right] at ht
  exact congrArg (· + (axis d.1.i : X) j) ht

theorem dd_recenter (d : Section f R M b) (x : X) :
    dd (sections 0 b recenter d) x = dd (cut d.1.U (d.2.val+d.1.o.2)) (x+d.1.o.1) := by
  let H := cut d.1.U (d.2.val+d.1.o.2)
  change dd (fun y => H (y+d.1.o.1)) x = dd H (x+d.1.o.1)
  have he : fderiv ℝ (fun y => H (y+d.1.o.1)) =
      fun y => fderiv ℝ H (y+d.1.o.1) := funext fun _ => fderiv_comp_add_right _
  rw [dd,he,fderiv_comp_add_right]

def principal (d : Section f R M b) : X → Symb X := matrix ∘ inputs d

theorem solve (d : Section f R M b) {x : X} (hx : x ∈ closedBall 0 R) (hb : b ≤ R) :
    heat (principal d) (sections 0 b recenter d)
      (sections 0 b (fun i => dt (recenter i)) d) x = force f (inputs d x) := by
  have hp := mem_cylinder d.1.o hx (s := d.2.val)
    ⟨d.2.property.1,d.2.property.2.trans hb⟩
  have he := d.1.solve _ hp
  rw [operator_heat d.1.ok.smooth] at he
  have ht : sections 0 b (fun i => dt (recenter i)) d x =
      dt d.1.U ((x,d.2.val)+d.1.o) := by
    dsimp only [sections,cut,recenter,dt,dir]
    unfold recenter
    rw [fderiv_comp_add_right]
  rw [heat,Pi.add_apply,op,ht,principal,Function.comp_apply,matrix,vector_eq,dd_recenter,force,vector_eq]
  exact (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr ((mul_comm ..).trans he)

theorem estimates (hf : SmoothOdd f) (hR : 0 < R)
    (hk : IsCompact K) (hs : K ⊆ ball 0 R) (hb : b ≤ R) (hn : 4 ≤ n)
    (h : UJ K (n-1) (sections 0 b (recenter (f := f) (R := R) (M := M)))) :
    (∃ c : ℝ, Uniform (principal (f := f) (R := R) (M := M) (b := b)) K c) ∧
    J K n (weight (sections 0 b recenter) n) (principal (f := f) (R := R) (M := M) (b := b)) ∧
    J K n (weight (sections 0 b recenter) n)
      (fun d : Section f R M b => heat (principal d) (sections 0 b recenter d)
        (sections 0 b (fun i => dt (recenter i)) d)) := by
  obtain ⟨D,hd,hm,he⟩ := compact_inputs (f := f) (M := M) hR hk (hs.trans ball_subset_closedBall) hb
  have hj := input_bounds hR hk hn h
  have hA : ContDiff ℝ ∞ matrix := metric_smooth.comp vector_sm
  refine ⟨uniform_of_compact (hd.image hA.continuous) ?_ ?_,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact metric_ell _
  · exact fun i x hx => mem_image_of_mem _ (hm i hx)
  · exact Eqn.wt_comp hn hj (UJ.fixed _ n hd (fun _ _ => hA.contDiffAt)) hm
  apply (Eqn.wt_comp hn hj (UJ.fixed _ n hd (fun p hp => force_sm hf (he p hp))) hm).congr
  intro d x hx
  filter_upwards [isOpen_ball.mem_nhds (hs hx)] with y hy using
    solve d (ball_subset_closedBall hy) hb

theorem interior (hf : SmoothOdd f) (hR : 0 < R) (M : ℝ) (j : ℕ)
    (hk : IsCompact K) (hs : K ⊆ ball 0 R) (hb : b < R) :
    UJ K j (sections 0 b (recenter (f := f) (R := R) (M := M))) := by
  induction j generalizing K b with
  | zero => exact (low hk (hs.trans ball_subset_closedBall) hb.le).mono (by decide)
  | succ j ih =>
    by_cases hj : j+1 ≤ 3
    · exact (low hk (hs.trans ball_subset_closedBall) hb.le).mono hj
    obtain ⟨L,hl,hlk,hls⟩ := exists_compact_between hk isOpen_ball hs
    obtain ⟨a,ha,ha'⟩ := exists_between hb
    have h := ih hl hls ha'
    obtain ⟨⟨c,hA⟩,hm,he⟩ := estimates hf hR hl hls ha'.le
      (show 4 ≤ j+1 by omega) h
    have hu : Regular (recenter (f := f) (R := R) (M := M)) L 0 a :=
      fun i _ _ _ _ => Eventually.of_forall fun _ => (recenter_sm i).contDiffAt
    exact gain (by omega) hl hk hlk ha hu h hA hm he

theorem spatial_bounds (f : Scalar) (R M : ℝ) (hf : SmoothOdd f) (hR : 0 < R) (j : ℕ) :
    ∃ A : ℝ, ∀ (o : Point) (i : Fin 5) (U : Profile),
      Submission.Lib.CliffordDisplacement.Control o R M i U →
      ∀ c : ℝ, |c| ≤ 1 → Submission.Lib.CliffordDisplacement.Flow f o R c i U →
        ∀ p ∈ cylinder o (R/2), ‖iteratedFDeriv ℝ j (fun x => U (x,p.2)) p.1‖ ≤ A := by
  have hr : R/2 < R := half_lt_self hR
  have hh := interior hf hR M j (isCompact_closedBall 0 (R/2))
    (closedBall_subset_ball hr) hr
  obtain ⟨A,_,hA⟩ := UJ.bound hh j le_rfl
  refine ⟨A,fun o i U hU c hc he p hp => ?_⟩
  let d : Row f R M := ⟨o,i,U,hU,c,hc,he⟩
  let t : Icc (0:ℝ) (R/2) :=
    ⟨p.2-o.2,sub_nonneg.mpr hp.2.1,by linarith [hp.2.2]⟩
  have hx : p.1 - o.1 ∈ closedBall 0 (R/2) := by
    rw [mem_closedBall,dist_zero_right]
    exact hp.1
  have ha := hA (d,t) _ hx
  change ‖iteratedFDeriv ℝ j (fun y => U (y+o.1,p.2-o.2+o.2)) (p.1-o.1)‖ ≤ A at ha
  rw [sub_add_cancel,iteratedFDeriv_comp_add_right (f := fun x => U (x,p.2)),sub_add_cancel] at ha
  exact ha

end Submission.Obl.Clifford__displacementSpatialBounds.Flow
