import Submission.Obl.Clifford__gaussianProfile.Select

/-! # Estimates at the center including the time direction -/
open Filter Set Metric
open scoped ContDiff Topology
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
open Submission.Obl.Clifford__displacementMixedBounds.Parabolic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

variable {E T I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {q : Model E T} {t : I → T} {v : I → Field E} {R d B : ℝ} {n : ℕ}

def Model.Smooth (q : Model E T) :=
  ∀ x ∈ q.K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ q.a y ∧ ContDiffAt ℝ ∞ q.g y

abbrev Times (I : Type) (R : ℝ) := I × Ioo (0:ℝ) (R/2)

def move (R : ℝ) (v : I → Field E) (i : Times I R) (p : E × ℝ) :=
  v i.1 (p + (0,i.2.val))

def datum (R : ℝ) (t : I → T) (v : I → Field E) (i : Times I R) (p : E × ℝ) :=
  state (t i.1) (v i.1) (p + (0,i.2.val))

theorem move_smooth (hs : ∀ i, Solves q R (t i) (v i)) (i : Times I R) :
    ContDiff ℝ ∞ (move R v i) :=
  (hs i.1).sm.comp (f := fun p => p + ((0:E),i.2.val)) (contDiff_id.add contDiff_const)

theorem move_dx (hs : ∀ i, Solves q R (t i) (v i)) (i : Times I R) (p : E × ℝ) :
    dx (move R v) i p = fderiv ℝ (cut (v i.1) (p.2+i.2.val)) p.1 := by
  rw [dx_cut _ _ (move_smooth hs i).contDiffAt]
  simp [move]
  rfl

theorem datum_mixed [FiniteDimensional ℝ E] [FiniteDimensional ℝ T] (hs : ∀ i, Solves q R (t i) (v i)) (hR : 0 < R)
    (h : Mixed n (move R v)) : Mixed n (datum R t v) := by
  have hk := q.compact.image (f := fun x => x.1) (by fun_prop)
  have hp := parameter (E := E) hk (fun i : Times I R => (t i.1,i.2.val))
    (fun i => ⟨_,(hs i.1).mem (show ((0:E),i.2.val) ∈ box E R from
      ⟨mem_closedBall_self hR.le,i.2.property.1.le,i.2.property.2.le.trans
        (half_le_self hR.le)⟩),rfl⟩) n
  let F : ((T × ℝ) × (E × ℝ)) × OneJet E → Input E T :=
    fun x => ((x.1.1.1,x.1.2.2+x.1.1.2),x.1.2.1,x.2)
  apply (((hp.pair (identity _ _ n)).pair (h.pair h.dx)).post
    (show ContDiff ℝ ∞ F by unfold F; fun_prop)).congr
  intro i
  refine Eventually.of_forall fun p => ?_
  simp only [datum,state,Function.comp_apply,F,move_dx hs,Prod.fst_add,Prod.snd_add,add_zero]
  simp [move,cut,oneJet]
  exact congrArg (v i.1) (Prod.ext (add_zero _).symm rfl)

theorem time_move (hs : ∀ i, Solves q R (t i) (v i)) (hR : 0 < R) (i : Times I R) :
    ∀ᶠ p in 𝓝 (0:E × ℝ), time (move R v) i p =
      q.g (datum R t v i p) - q.a (datum R t v i p) (dx (dx (move R v)) i p) := by
  have hi : ((0:E),i.2.val) ∈ interior (box E R) := by
    rw [box,interior_prod_eq,interior_Icc]
    exact ⟨mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hR),i.2.property.1,
      i.2.property.2.trans (half_lt_self hR)⟩
  have ht : Tendsto (fun p : E × ℝ => p + ((0:E),i.2.val)) (𝓝 0) (𝓝 ((0:E),i.2.val)) :=
    by simpa using! (continuous_id.add (continuous_const (y := ((0:E),i.2.val)))).tendsto 0
  filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hi)] with p hp
  have hd : ContDiffAt ℝ ∞ (dx (move R v) i) p :=
    (((move_smooth hs i).fderiv_right (by simp)).contDiffAt (x := p)).clm_comp contDiffAt_const
  rw [eq_sub_iff_add_eq',dx_cut _ _ hd,time]
  simp only [move_dx hs]
  unfold move
  rw [fderiv_comp_add_right]
  have he := (hs i.1).pde _ hp
  unfold datum
  simp only [Prod.fst_add,Prod.snd_add,add_zero] at he
  exact he

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]

theorem regular (h : q.Smooth) (hs : ∀ i, Solves q R (t i) (v i))
    (hh : ∀ i, ∀ p ∈ box E R, size (v i) p ≤ d) (hR : 0 < R) (n : ℕ) :
    Mixed n (move R v) := by
  have hsp : Spatial (move R v) := by
    refine ⟨fun i => Eventually.of_forall fun p => (move_smooth hs i).contDiffAt,fun j => ?_⟩
    have hu := all_spatial hs hh hR j isCompact_singleton
      (singleton_subset_iff.mpr (mem_ball_self hR)) (half_lt_self hR)
    let k : Times I R → I × Icc (0:ℝ) (R/2) := fun i => (i.1,⟨i.2.val,Ioo_subset_Icc_self i.2.property⟩)
    have ha : space (move R v) = fun i => sections 0 (R/2) v (k i) := by
      funext i x
      simp [space,move,sections,cut,k]
    rw [ha]
    refine ⟨fun i => hu.sm (k i),fun l hl => ?_⟩
    obtain ⟨A,hA,hb⟩ := hu.bd l hl
    exact ⟨A,hA,fun i => hb (k i)⟩
  induction n with
  | zero => exact hsp.start
  | succ n ih =>
    apply Mixed.step hsp
    have hm (i : Times I R) : datum R t v i 0 ∈ q.K := by
      rw [datum,zero_add]
      exact (hs i.1).mem ⟨mem_closedBall_self hR.le,i.2.property.1.le,
        i.2.property.2.le.trans (half_le_self hR.le)⟩
    have hv := datum_mixed hs hR ih
    have hg := hv.comp q.compact (B := q.g) (fun x hx => (h x hx).mono fun _ hy => hy.2) hm
    have ha := hv.comp q.compact (B := q.a) (fun x hx => (h x hx).mono fun _ hy => hy.1) hm
    have hF : ContDiff ℝ ∞ (fun x : ℝ × Symb E × Hess E => x.1 - x.2.1 x.2.2) :=
      contDiff_fst.sub (contDiff_snd.fst.clm_apply contDiff_snd.snd)
    exact ((hg.pair (ha.pair ih.dx.dx)).post hF).congr (time_move hs hR)

theorem high (h : q.Smooth) (hs : ∀ i, Solves q R (t i) (v i))
    (hh : ∀ i, ∀ p ∈ box E R, size (v i) p ≤ d) (hR : 0 < R) (n : ℕ) :
    ∃ C : ℝ, ∀ i, ‖iteratedFDeriv ℝ n (v i) 0‖ ≤ C := by
  obtain ⟨C,_,hc⟩ := UJ.bound (regular h hs hh hR n).full n le_rfl
  refine ⟨C,fun i => ?_⟩
  have ht : Tendsto (fun s : ℝ => ((0:E),s)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  apply le_of_tendsto ((((hs i).sm.continuous_iteratedFDeriv (m := n)
    (by simp)).tendsto _).comp ht).norm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (half_pos hR))] with s hs ht
  have ha := hc (i,⟨s,hs,ht⟩) 0 rfl
  unfold move at ha
  rw [iteratedFDeriv_comp_add_right,zero_add] at ha
  exact ha

theorem flat_estimate (q : Model E T) (h : q.Smooth) (hB : 0 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, 0 < R → ∀ n : ℕ, ∃ C : ℝ, ∀ (t : T) (u : Field E),
      Solves q R t u → (∀ x ∈ box E R, ‖fderiv ℝ u x‖ ≤ B) → Flat R ε u →
        ‖iteratedFDeriv ℝ n u 0‖ ≤ C := by
  obtain ⟨ε,hε,hb⟩ := size_estimate q hB
  refine ⟨ε,hε,fun R hR n => ?_⟩
  let S := {w : T × Field E | Solves q R w.1 w.2 ∧
    (∀ x ∈ box E R, ‖fderiv ℝ w.2 x‖ ≤ B) ∧ Flat R ε w.2}
  obtain ⟨C,hc⟩ := high h (t := fun i : S => i.val.1) (v := fun i => i.val.2)
    (fun i => i.property.1.mono (half_le_self hR.le))
    (fun i => hb R hR _ _ i.property.1 i.property.2.1 i.property.2.2) (half_pos hR) n
  exact ⟨C,fun t u hs hu hf => hc ⟨(t,u),hs,hu,hf⟩⟩

end Submission.Obl.Clifford__gaussianProfile.Regularity
