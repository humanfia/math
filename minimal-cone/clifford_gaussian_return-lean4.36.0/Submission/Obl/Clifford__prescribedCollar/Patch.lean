import Submission.Lib.CliffordPrescribedPath
import Submission.Obl.Clifford__collarJetBounds.RimWeight
import Submission.Obl.Clifford__rimDirectionRows
import Submission.Obl.Clifford__rimSolutionRows.Chain
/-!
# A common neighborhood for the prescribed equation

Vary the additional coefficient in the lower term while retaining the
principal matrix. Its contribution to the drift tends to zero jointly
with the displacement and the scale.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordSamples (Word partials basis)
open Submission.Obl.Clifford__rimDirectionRows.Direction
open Submission.Obl.Clifford__rimSolutionRows
open Submission.Obl.Clifford__collarJetBounds

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedCollar

variable {P : Law} {G : Args → ℝ} {o : Point} {a : Args} {u l b : ℝ}

def shift (P : Law) (G : Args → ℝ) (u : ℝ) : Law :=
  { P with lower := fun z => P.lower z + u * G z }

theorem shift_eval (P : Law) (G : Args → ℝ) (l u b : ℝ) (V : Profile) (p : Point) :
    (shift P G u).eval l b V p = CliffordPrescribedPath.eval P G l u b V p := by
  unfold Law.eval CliffordPrescribedPath.eval
  simp only [Law.eval, add_assoc, shift]
  rfl

def Joint (P : Law) (G : Args → ℝ) (a : Args) : Prop :=
  RegularAt P a ∧ ContDiffAt ℝ ∞ G a

theorem Joint.reg (h : Joint P G a) (u : ℝ) : RegularAt (shift P G u) a :=
  ⟨h.1.1, h.1.2.add (contDiffAt_const.mul h.2)⟩

theorem Joint.diff (h : Joint P G a) (u : ℝ) (d : Args) :
    fderiv ℝ (shift P G u).lower a d =
      fderiv ℝ P.lower a d + u * fderiv ℝ G a d := by
  have hd := (h.1.2.differentiableAt (by simp)).hasFDerivAt
  have hg := (h.2.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (hd.fun_add (hg.const_mul u)).fderiv d

def SmoothG (G : Args → ℝ) (o : Point) : Prop :=
  ∀ b ∈ Icc (0:ℝ) 1, ∀ᶠ a in 𝓝 ((o,0,b,0) : Args), ContDiffAt ℝ ∞ G a

theorem joint_near (hP : Regular P o) (hG : SmoothG G o) (hb : b ∈ Icc (0:ℝ) 1) :
    ∀ᶠ a in 𝓝 ((o,0,b,0) : Args), Joint P G a := by
  filter_upwards [RimWeight.smooth_near hP hb,hG b hb] with a h₁ h₂
  exact ⟨⟨h₁.entry,h₁.lower⟩,h₂⟩

open RimWeight (Uniform beta slopeDir)

theorem uniform_shift {α : Type} {f : Filter α} {x : α → Data2} {v C : α → ℝ}
    (hP : Regular P o) (hG : SmoothG G o) (hb : b ∈ Icc (0:ℝ) 1)
    (hx : Tendsto x f (𝓝 ((o,0,b,0),0))) (hv : Tendsto v f (𝓝 0))
    (hC : Tendsto C f atTop) :
    ∀ᶠ y in f, Uniform (shift P G (v y)) (x y).1 (x y).2 (C y) := by
  have h := (RimWeight.smooth_near hP hb).self_of_nhds
  have hj := hx.fst_nhds.eventually (joint_near hP hG hb)
  have hd (i : Index) :
      Tendsto (fun y => beta (shift P G (v y)) (x y).1 (x y).2 i) f
        (𝓝 (beta P (o,0,b,0) 0 i)) := by
    have ha := ((hG b hb).self_of_nhds.continuousAt_fderiv (by simp)).clm_apply (continuousAt_const (y := slopeDir i))
    have ht := ((RimWeight.beta_cont h i).tendsto.comp hx).add
      (hv.mul (ha.tendsto.comp hx.fst_nhds))
    rw [zero_mul,add_zero] at ht
    apply ht.congr'
    filter_upwards [hj] with y hy
    simp only [Function.comp_apply, beta, hy.diff, add_assoc]
    rfl
  have hs := eventually_all.mpr fun i : Fin 5 => RimWeight.bounded (hd (some i)) hC
  filter_upwards [RimWeight.uniform_limit hP hb hx.fst_nhds hx.snd_nhds hC, hj,hs,
    RimWeight.lower (hd none) (RimWeight.beta_base hP hb) hC] with y hy h' hs' hl
  have hr := h'.reg (v y)
  exact ⟨⟨hr.1,hy.smooth.normal,hr.2,hy.smooth.symm⟩,hy.big,hy.normal_pos,
    hl,hs',hy.lead_bdd,hy.diag,hy.elliptic,hy.diff,hy.time⟩

/-- The two-jet range for both row estimates. -/
structure Zone (P : Law) (G : Args → ℝ) where
  S : Set Data2
  compact : IsCompact S
  joint : ∀ x ∈ S, ∀ᶠ a in 𝓝 x.1, Joint P G a

theorem common_near (hP : Regular P o) (hG : SmoothG G o) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ y in 𝓝 (((o,0,0,0) : State),(0:ℝ)), ∀ b ∈ Icc (0:ℝ) 1,
      (∀ᶠ a in 𝓝 (pack (y.1,b)).1, Joint P G a) ∧
      Uniform (shift P G y.2) (pack (y.1,b)).1 (pack (y.1,b)).2 B := by
  let Y : State × ℝ := ((o,0,0,0),0)
  have hs : ∀ᶠ z in (atTop : Filter ℝ) ×ˢ 𝓝 Y, ∀ b ∈ Icc (0:ℝ) 1,
      (∀ᶠ a in 𝓝 (pack (z.2.1,b)).1, Joint P G a) ∧
      Uniform (shift P G z.2.2) (pack (z.2.1,b)).1 (pack (z.2.1,b)).2 z.1 := by
    apply RimWeight.all_compact isCompact_Icc
    intro b hb
    have ht : Tendsto (fun z : (ℝ × (State × ℝ)) × ℝ => z.1.2)
        ((atTop ×ˢ 𝓝 Y) ×ˢ 𝓝 b) (𝓝 Y) := tendsto_snd.comp tendsto_fst
    have hx := (pack_cont.tendsto _).comp (ht.fst_nhds.prodMk_nhds tendsto_snd)
    exact (hx.fst_nhds.eventually (joint_near hP hG hb).eventually_nhds).and
      (uniform_shift hP hG hb hx ht.snd_nhds (tendsto_fst.comp tendsto_fst))
  exact ((eventually_ge_atTop 1).and hs.curry).exists

open Metric

def Fits (Z : Zone P G) (B : ℝ) (p : Point) (e l u b : ℝ) (V : Profile) : Prop :=
  e ≤ 1 ∧ jet l b (e • V) p ∈ Z.S ∧ ((p,0,b,0),0) ∈ Z.S ∧
    Uniform (shift P G u) (jet l b (e • V) p).1 (jet l b (e • V) p).2 B

theorem fit_near (hP : Regular P o) (hG : SmoothG G o) (M : ℝ) :
    ∃ (Z : Zone P G) (B : ℝ), 1 ≤ B ∧ ∀ᶠ y in 𝓝 (o,(0:ℝ)), 0 < y.2 →
      ∀ l ∈ Icc 0 (y.2^2), ∀ u ∈ Icc 0 y.2, ∀ b ∈ Icc (0:ℝ) 1,
      ∀ V : Profile, ContDiffAt ℝ ∞ V y.1 → Size 3 V y.1 M →
        Fits Z B y.1 y.2 l u b V := by
  obtain ⟨B,hB,h⟩ := common_near hP hG
  let z : State := (o,0,0,0)
  obtain ⟨r,hr,hc⟩ := (nhds_basis_closedBall (x := (z,(0:ℝ)))).eventually_iff.mp h
  have hj (x : State) (hx : x ∈ closedBall z r) {v : ℝ} (hv : |v| ≤ r) :=
    hc (x := (x,v)) (by
      rw [mem_closedBall, Prod.dist_eq,max_le_iff]
      exact ⟨hx,by simpa [Real.norm_eq_abs] using hv⟩)
  let := FiniteDimensional.proper ℝ State
  let Z : Zone P G := {
    S := pack '' (closedBall z r ×ˢ Icc (0:ℝ) 1)
    compact := ((isCompact_closedBall ..).prod isCompact_Icc).image pack_cont
    joint := by
      rintro _ ⟨⟨x,b⟩,hx,rfl⟩
      exact (hj x hx.1 (v := 0) (by simpa using hr.le) b hx.2).1 }
  refine ⟨Z,B,hB,?_⟩
  have small : ∀ᶠ y in 𝓝 (o,(0:ℝ)), y.2 ≤ 1 ∧ y.2 ≤ r ∧ dist y.1 o ≤ r ∧
      |y.2| * Real.sqrt M ≤ r := by
    have hv : Continuous (fun y : Point × ℝ => |y.2| * Real.sqrt M) := by fun_prop
    have hs := continuous_snd.tendsto (o,(0:ℝ))
    have hv' := hv.tendsto (o,0)
    simp only [abs_zero, zero_mul] at hv'
    filter_upwards [hs.eventually (ge_mem_nhds zero_lt_one),hs.eventually (ge_mem_nhds hr),
      (continuous_fst.tendsto (o,(0:ℝ))).eventually (closedBall_mem_nhds o hr),
      hv'.eventually (ge_mem_nhds hr)] with y h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  filter_upwards [small] with y hy he l hl u hu b hb V hv hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hy
  let x : State := (y.1,l,(jet l b (y.2 • V) y.1).1.2.2.2,(jet l b (y.2 • V) y.1).2)
  have hx : x ∈ closedBall z r := by
    have hl' : ‖l‖ ≤ r := by
      rw [Real.norm_eq_abs, abs_of_nonneg hl.1]
      exact hl.2.trans (by nlinarith)
    have hm := (size_state (e := y.2) hv hs).trans h₄
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    refine ⟨h₃,?_⟩
    change dist (l,(_,_)) ((0:ℝ), (0 : Jet × Hess)) ≤ r
    rw [Prod.dist_eq, max_le_iff]
    exact ⟨by simpa using hl',(dist_zero_right (_ : Jet × Hess)).trans_le hm⟩
  have hx' : (y.1,0,0,0) ∈ closedBall z r := by
    rw [mem_closedBall,Prod.dist_eq,max_le_iff]
    exact ⟨h₃,by simpa [z] using hr.le⟩
  have hu' : |u| ≤ r := (abs_of_nonneg hu.1).trans_le (hu.2.trans h₂)
  exact ⟨h₁, ⟨(x,b),⟨hx,hb⟩,rfl⟩, ⟨((y.1,0,0,0),b),⟨hx',hb⟩,rfl⟩,
    (hj x hx hu' b hb).2⟩

end Submission.Obl.Clifford__prescribedCollar
