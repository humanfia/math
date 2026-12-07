-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, CriticalContraction.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.PatchLift
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.MorseRadial

/-! The physical radial contraction near a regular fixed point or free
orbit yields the clipped neighborhoods for the finite stopped filtration. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber

open Set Topology Metric Filter StoppedFlow MarkedLevels
open Submission.Lib.FiniteMorseApproximation Submission.Lib.FiniteBorelFiltration
open scoped ContDiff Classical

variable {b c N : ℕ} {Y : Type*} [TopologicalSpace Y] {B : Presentation b c N Y}

private def rotationIsometry (g : ℂ) (hg : ‖g‖ = 1) : State b c ≃ₗᵢ[ℝ] State b c where
  toLinearEquiv := {
    toLinearMap := (SelectorSlope.rotation g).toLinearMap
    invFun := rotate g⁻¹
    left_inv := fun y => by
      change rotate g⁻¹ (rotate g y) = y
      have hn : g ≠ 0 := by intro he; simp [he] at hg
      rw [rotate_mul,inv_mul_cancel₀ hn,rotate_one]
    right_inv := fun y => by
      change rotate g (rotate g⁻¹ y) = y
      have hn : g ≠ 0 := by intro he; simp [he] at hg
      rw [rotate_mul,mul_inv_cancel₀ hn,rotate_one] }
  norm_map' y := by change max ‖y.1‖ ‖g • y.2‖ = max ‖y.1‖ ‖y.2‖; rw [norm_smul,hg,one_mul]

private theorem fixed_patch (F : Fiber B) (x : State b c) (hx : critical F.f x)
    (reg : regularOrbit F.f x) (fixed : x.2 = 0) : Nonempty (PhysicalPatch F.f x) := by
  have hp : phase x = 0 := by apply Prod.ext <;> simp [phase,fixed]
  have hI := SliceHessian.invertible_of_ker (fderiv ℝ (fderiv ℝ F.f) x) (fun v hv => by
    simpa [hp] using (reg v).mp hv)
  obtain ⟨m⟩ := MorseRadial.exists_motion F.f F.smooth x hx hI
  have eqn (g : ℂ) : rotate g x = x := by apply Prod.ext <;> simp [rotate,fixed]
  refine ⟨⟨ball x m.radius,isOpen_ball,mem_ball_self m.pos,?_,m.move,m.start,?_,m.cap,m.fixes,?_⟩⟩
  · intro g hg y hy
    have hd := (rotationIsometry g hg (b := b) (c := c)).dist_map y x
    change dist (rotate g y) (rotate g x) = dist y x at hd
    rw [eqn] at hd
    exact hd.trans_lt hy
  · intro y
    exact (congrArg F.f (m.finish y)).le
  · intro g hg t y y' he
    exact m.natural (rotationIsometry g hg) (eqn g) (F.action_invariant g hg) t y y' he

namespace PhaseSlice

variable (s : PhaseSlice b c)

theorem scalar_rotate (g : ℂ) (hg : ‖g‖ = 1) (y : State b c) :
    s.scalar (rotate g y) = s.scalar y / g := by
  change (‖s.coord (g • y.2)‖:ℂ) / s.coord (g • y.2) = _
  rw [map_smul,smul_eq_mul,norm_mul,hg,one_mul]
  simp [scalar,div_eq_mul_inv,mul_comm,mul_assoc]

theorem normal_rotate (g : ℂ) (hg : ‖g‖ = 1) (y : State b c) : s.normal (rotate g y) = s.normal y := by
  have hn : g ≠ 0 := by intro e; simp [e] at hg
  apply Subtype.ext
  change rotate (s.scalar (rotate g y)) (rotate g y) = rotate (s.scalar y) y
  rw [s.scalar_rotate g hg,rotate_mul,div_mul_cancel₀ _ hn]

theorem recover {y : State b c} (hy : s.coord y.2 ≠ 0) : rotate (s.scalar y)⁻¹ (s.normal y).val = y := by
  have hn : s.scalar y ≠ 0 := fun he => by simpa [he] using s.scalar_unit hy
  change rotate (s.scalar y)⁻¹ (rotate (s.scalar y) y) = y
  rw [rotate_mul,inv_mul_cancel₀ hn,rotate_one]

end PhaseSlice

private theorem free_patch (F : Fiber B) (x : State b c) (hc : critical F.f x)
    (reg : regularOrbit F.f x) (free : x.2 ≠ 0) : Nonempty (PhysicalPatch F.f x) := by
  obtain ⟨j,hj⟩ : ∃ j, x.2 j ≠ 0 := Classical.byContradiction fun hn =>
    free (funext fun j => not_not.mp (not_exists.mp hn j))
  let s : PhaseSlice b c := ⟨(x.2 j)⁻¹ • ContinuousLinearMap.proj j⟩
  have hs : s.coord x.2 = 1 := inv_mul_cancel₀ hj
  let z := s.normal x
  have he : z.val = x := s.normal_self hs
  let f (w : s.form.ker) := F.f w.val
  have subcrit {w : s.form.ker} (hc : critical F.f w.val) : fderiv ℝ f w = 0 := by
    have h : HasFDerivAt F.f (0 : State b c →L[ℝ] ℝ) w.val := hc ▸ (F.smooth.differentiable (by simp) w.val).hasFDerivAt
    exact (h.comp w s.form.ker.subtypeL.hasFDerivAt).fderiv.trans (ContinuousLinearMap.zero_comp _)
  have hi := SliceHessian.hessian_slice F.f F.smooth (phase x) s.form (s.transverse hs) z (he.symm ▸ reg)
  obtain ⟨m⟩ := MorseRadial.exists_motion f (F.smooth.comp s.form.ker.subtypeL.contDiff) z (subcrit (he.symm ▸ hc)) hi
  let D := {y : State b c | s.coord y.2 ≠ 0 ∧ s.normal y ∈ ball z m.radius}
  have hD : IsOpen D := isOpen_iff_mem_nhds.mpr (fun y hy =>
    inter_mem ((isOpen_ne_fun (s.coord.continuous.comp continuous_snd) continuous_const).mem_nhds hy.1)
      ((s.normal_cont hy.1).preimage_mem_nhds (isOpen_ball.mem_nhds hy.2)))
  let n : C(D,ball z m.radius) := ⟨fun y => ⟨s.normal y.val,y.property.2⟩,by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr (fun y => (s.normal_cont y.property.1).comp continuous_subtype_val.continuousAt)⟩
  let g : C(D,ℂ) := ⟨fun y => (s.scalar y.val)⁻¹,by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hn := s.scalar_unit y.property.1
    exact (((s.scalar_cont y.property.1).inv₀ (fun he => by simp [he] at hn))).comp continuous_subtype_val.continuousAt⟩
  have hg (y : D) : ‖g y‖ = 1 := by change ‖(s.scalar y.val)⁻¹‖ = 1; simp [s.scalar_unit y.property.1]
  let G : C(unitInterval × D,State b c) := {
    toFun p := rotate (g p.2) (m.move (p.1,n p.2)).val
    continuous_toFun := by
      have hm := continuous_subtype_val.comp (m.move.continuous.comp (continuous_fst.prodMk (n.continuous.comp continuous_snd)))
      exact hm.fst.prodMk ((g.continuous.comp continuous_snd).smul hm.snd) }
  have obs (y : D) : F.f (n y).val.val = F.f y.val := F.action_invariant _ (s.scalar_unit y.property.1) _
  have valG (t) (y : D) : F.f (G (t,y)) = f (m.move (t,n y)) := F.action_invariant _ (hg y) _
  have hval : f z = F.f x := congrArg F.f he
  refine ⟨⟨D,hD,⟨hs ▸ one_ne_zero,mem_ball_self m.pos⟩,?_,G,?_,?_,?_,?_,?_⟩⟩
  · intro k hk y hy
    have hne : k ≠ 0 := by intro e; simp [e] at hk
    refine ⟨?_,?_⟩
    · change s.coord (k • y.2) ≠ 0
      rw [map_smul,smul_eq_mul]
      exact mul_ne_zero hne hy.1
    · rw [s.normal_rotate k hk]; exact hy.2
  · intro y
    change rotate _ (m.move (0,n y)).val = _
    rw [m.start]
    exact s.recover y.property.1
  · intro y
    rw [valG,m.finish,hval]
  · intro t a ha y hy
    rw [valG]
    exact m.cap t a (hval.trans_le ha) _ ((obs y).trans_le hy)
  · intro t y hcrit
    have hc' := critical_rotated F.f F.smooth F.action_invariant hcrit (s.scalar_unit y.property.1)
    change rotate _ (m.move (t,n y)).val = _
    rw [m.fixes t (n y) (subcrit hc')]
    exact s.recover y.property.1
  · intro k hk t y y' hy
    have hn : n y' = n y := Subtype.ext (by change s.normal y'.val = s.normal y.val; rw [hy,s.normal_rotate k hk])
    have hrot : g y' = k*g y := by
      change (s.scalar y'.val)⁻¹ = k*(s.scalar y.val)⁻¹
      rw [hy,s.scalar_rotate k hk,inv_div,div_eq_mul_inv]
    change rotate (g y') (m.move (t,n y')).val = rotate k (rotate (g y) (m.move (t,n y)).val)
    rw [hn,hrot,rotate_mul]

theorem filtration (F : Fiber B) {v : ℝ} {lo : Option ℝ}
    (hl : ∀ l, lo = some l → l ≤ v) (reg : ∀ x ∈ F.K, critical F.f x → F.f x ≤ v → regularOrbit F.f x) :
    Nonempty (Filtration B F.f F.K F.ψ F.T F.a lo v) := by
  obtain ⟨R⟩ := representatives F.smooth F.action_invariant F.compact reg
  apply filtration_of_clips F R hl
  intro u hu
  let I := R.all.filter (fun i => F.f i = u)
  have eqn := center_union F R u hu
  apply Nonempty.map (fun h : Clip (system F) parameter u (cores I (core F)) => eqn.symm ▸ h)
  apply Clip.finite_union
  · intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    exact he ▸ core_subset F (R.valid i hi).1 (R.valid i hi).2.1
  · intro i hi
    obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
    obtain ⟨hk,hc,hv⟩ := R.valid i hi
    have hreg := reg i hk hc hv
    have P : Nonempty (PhysicalPatch F.f i) := by
      by_cases h : i.2 = 0
      · exact fixed_patch F i hc hreg h
      · exact free_patch F i hc hreg h
    exact he ▸ clip_orbit F P.some hk hc

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.AutonomousFiber
