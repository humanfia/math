import Submission.Obl.Clifford__gaussianFirstBarrier.Collar
import Submission.Obl.Clifford__gaussianFirstBarrier.Shift

/-! ## Locating the radial derivative test on the closed rectangle -/
open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle.Cylinder (radial jet_congr jet_prod jet_fst jet_snd)
open Submission.Lib.CliffordStripPrincipal (P form rr)
open Submission.Lib.CliffordStripCommute (dr_at swap)
open Submission.Lib.CliffordStripVariation (line jet_line jet_const)
open Submission.Lib.CliffordSquare (along_r along_x)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
open Angle (Zone Peak peak action lifted)

def start : ℝ := 0.9999996
def offset (r : ℝ) := r - min r start
def push (r : ℝ) := 10^6 * offset r

def base (σ : ℝ) (W : Function2) : Function2 :=
  (((fun _ => 0) + σ • dr W) + (10^26:ℝ) • (fun p => W p * W p)) + (1e-12:ℝ) • Prod.snd

def diff (c : ℝ) : Function2 := (fun _ => -c) + (1:ℝ) • Prod.fst
def probe (σ c : ℝ) (W : Function2) : Function2 :=
  base σ W + (-5*10^5:ℝ) • (fun p => diff c p * diff c p)

def price (σ y : ℝ) := -σ*μ*y

def test (σ r z : ℝ) (p q : Jet) : Jet :=
  let k := price σ p.y
  ⟨σ*q.y+10^26*p.y^2+1e-12*z-5*10^5*(offset r)^2,
    σ*(q.a-k*p.a)-push r,σ*(q.b-k*p.b)+1e-12,
    σ*(q.c-k*p.c)+μ*p.a^2-10^6,σ*(q.d-k*p.d)+2*μ*p.a*p.b,σ*(q.e-k*p.e)+μ*p.b^2⟩

variable {W : Function2} {σ r z : ℝ} {y : ℝ × ℝ}

theorem diff_regular (c : ℝ) : ContDiff ℝ ∞ (diff c) :=
  contDiff_const.add (contDiff_const.smul contDiff_fst)

theorem base_regular (h : ContDiffAt ℝ ∞ W y) (σ : ℝ) : ContDiffAt ℝ ∞ (base σ W) y :=
  ((contDiffAt_const.add (contDiffAt_const.smul (dr_at h))).add
    (contDiffAt_const.smul (h.mul h))).add (contDiffAt_const.smul contDiffAt_snd)

theorem probe_regular (h : ContDiffAt ℝ ∞ W y) (σ c : ℝ) : ContDiffAt ℝ ∞ (probe σ c W) y :=
  (base_regular h _).add (contDiffAt_const.smul
    ((diff_regular c).contDiffAt.mul (diff_regular c).contDiffAt))

theorem probe_jet (h : ContDiffAt ℝ ∞ W (r,z)) (hs : σ^2 = 1) :
    jet (probe σ (min r start) W) (r,z) =
      test σ r z (jet W (r,z)) (jet (dr W) (r,z)) := by
  have h₀ : ContDiffAt ℝ ∞ (fun _ : ℝ × ℝ => (0:ℝ)) (r,z) := contDiffAt_const
  have h₁ : ContDiffAt ℝ ∞ ((fun _ => 0) + σ • dr W) (r,z) :=
    h₀.add (contDiffAt_const.smul (dr_at h))
  have h₂ : ContDiffAt ℝ ∞ (((fun _ => 0) + σ • dr W) + (10^26:ℝ) • (fun p => W p * W p)) (r,z) :=
    h₁.add (contDiffAt_const.smul (h.mul h))
  have hd := (diff_regular (min r start)).contDiffAt (x := (r,z))
  rw [probe,jet_line (base_regular h _) (hd.mul hd),jet_prod hd hd,
    base,jet_line h₂ contDiffAt_snd,jet_line h₁ (h.mul h),jet_line h₀ (dr_at h),jet_const,
    jet_prod h h,jet_snd,diff,jet_line contDiffAt_const contDiffAt_fst,jet_const,jet_fst]
  simp only [test,line,Submission.Lib.CliffordTriangle.Cylinder.prod,price,Jet.mk.injEq,push,offset]
  refine ⟨by ring,?_,?_,?_,?_,?_⟩
  all_goals unfold μ; ring_nf; rw [hs]; ring

theorem peak_action {p q t : Jet} (hm : Peak r z (test σ r z p q)) (hp : 0 ≤ P z t) :
    σ*action r z t (lifted p q (price σ p.y)) ≤
      -μ*form (radial 0 r) z t p.a p.b + 10^6*rr (radial 0 r) z t := by
  have hh := hm.test t hp
  unfold action test at hh
  simp only [action,lifted,form]
  linarith only [hh]

theorem bounds (hr : r ∈ Icc (0.93:ℝ) 1) :
    offset r ∈ Icc (0:ℝ) 4e-7 ∧ push r ∈ Icc (0:ℝ) 0.4 ∧ (1-r ≤ 2e-7 → 0.2 ≤ push r) := by
  simp only [push,offset,start,mem_Icc]
  rcases le_total r 0.9999996 with h|h
  · rw [min_eq_left h]
    norm_num
    linarith
  rw [min_eq_right h]
  refine ⟨⟨by linarith,by linarith [hr.2]⟩,⟨by linarith,by linarith [hr.2]⟩,fun e => by linarith⟩

def penalized (σ : ℝ) (W : Function2) : Function2 :=
  fun y => base σ W y - 5*10^5 * (offset y.1)^2

theorem narrow (hw : |W y| ≤ 5e-18) (hy : y ∈ Zone) (σ : ℝ) :
    -8e-8 ≤ penalized σ W y - σ*dr W y ∧ penalized σ W y - σ*dr W y ≤ 3e-9 := by
  have h₁ := sq_le_sq.mpr (hw.trans (le_abs_self _))
  have h₂ := (bounds hy.1).1
  have h₃ := pow_le_pow_left₀ h₂.1 h₂.2 2
  simp only [penalized,base,Pi.add_apply,Pi.smul_apply,smul_eq_mul,zero_add]
  constructor <;> linarith only [h₁,h₃,sq_nonneg (W y),sq_nonneg (offset y.1),hy.2.1,hy.2.2]

theorem support (hm : IsMaxOn (penalized σ W) Zone (r,z)) :
    IsMaxOn (probe σ (min r start) W) Zone (r,z) := by
  intro x hx
  have he : (offset x.1)^2 ≤ (x.1-min r start)^2 := by
    rcases le_total x.1 start with h|h
    · simp only [offset,min_eq_left h,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
      exact sq_nonneg _
    rw [offset,min_eq_right h]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left (min_le_right _ _) _) 2
  have hh : penalized σ W x ≤ penalized σ W (r,z) := hm hx
  simp only [mem_ofPred,probe,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diff,one_mul]
  simp only [penalized,offset] at hh
  unfold offset at he
  linarith only [he,hh]

theorem positive (hm : IsMaxOn (probe σ (min r start) W) Zone (r,0))
    (hr : r ∈ Icc (0.93:ℝ) 1) (hw : ContDiffAt ℝ ∞ W (r,0))
    (hz : dt W (r,0) = 0) (hz' : dt (dr W) (r,0) = 0) (hs : σ^2 = 1) :
    False := by
  have h : dt (probe σ (min r start) W) (r,0) ≤ 0 := by
    apply le_of_tendsto (along_x (probe_regular hw σ (min r start))).tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))]
      with x hx hx'
    simp only [zero_add,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hx).le
      (sub_nonpos.mpr (hm (show (r,x) ∈ Zone from ⟨hr,le_of_lt hx,le_of_lt hx'⟩)))
  change (jet _ _).b ≤ 0 at h
  rw [probe_jet hw hs] at h
  norm_num [test,jet,hz,hz'] at h

theorem choose_peak (hW : ∀ y ∈ Zone, ContDiffAt ℝ ∞ W y)
    (hw : ∀ y ∈ Zone, |W y| ≤ 5e-18)
    (ha : ∀ r ∈ Icc (0.93:ℝ) 1, dt W (r,0) = 0 ∧ dt (dr W) (r,0) = 0)
    (hb : ∀ z ∈ Icc (0:ℝ) 1, |dr W (0.93,z)| ≤ 3e-8)
    (hy : y ∈ Zone) (hh : 3e-7 ≤ |dr W y|) :
    ∃ r z σ : ℝ, |σ| = 1 ∧ (r,z) ∈ Zone ∧ 2e-7 ≤ σ*dr W (r,z) ∧
      Peak r z (test σ r z (jet W (r,z)) (jet (dr W) (r,z))) := by
  obtain ⟨σ,hs,he⟩ : ∃ σ : ℝ, |σ| = 1 ∧ |dr W y| = σ*dr W y := by
    rcases le_total 0 (dr W y) with hl|hl
    · exact ⟨1,by norm_num,by rw [one_mul,abs_of_nonneg hl]⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos hl]⟩
  have hs' : σ^2 = 1 := by rw [← sq_abs,hs,one_pow]
  have hc : IsCompact Zone := isCompact_Icc.prod isCompact_Icc
  have hd : ContinuousOn (penalized σ W) Zone := by
    apply ContinuousOn.sub (fun p hp => (base_regular (hW _ hp) σ).continuousAt.continuousWithinAt)
    unfold offset
    fun_prop
  obtain ⟨⟨r,z⟩,hp,hm⟩ := hc.exists_isMaxOn ⟨y,hy⟩ hd
  have h : 2e-7 ≤ σ*dr W (r,z) := by
    linarith only [(narrow (hw _ hp) hp σ).2, (narrow (hw _ hy) hy σ).1,
      hh, he,show penalized σ W y ≤ penalized σ W (r,z) from hm hy]
  have hr : 0.93 < r := by
    rcases (show 0.93 ≤ r from hp.1.1).eq_or_lt with hh|hh
    · subst r
      have ht := h.trans (le_abs_self _)
      rw [abs_mul,hs,one_mul] at ht
      linarith only [ht,hb z hp.2]
    · exact hh
  have hz : 0 < z := by
    rcases (show 0 ≤ z from hp.2.1).eq_or_lt with e|e
    · subst z
      exact (positive (support hm) hp.1 (hW _ hp) (ha r hp.1).1 (ha r hp.1).2 hs').elim
    exact e
  refine ⟨r,z,σ,hs,hp,h,?_⟩
  rw [← probe_jet (hW _ hp) hs']
  exact peak ⟨hr,hp.1.2⟩ ⟨hz,hp.2.2⟩ (probe_regular (hW _ hp) _ _) (support hm)

end Submission.Obl.Clifford__gaussianFirstBarrier.Spoke
