import Submission.Obl.Clifford__stripUniformJets.Strip
import Submission.Obl.Clifford__gaussianGeometryLimit.Lift

/-! # The homogeneous lift on an annulus

The equation scales with weight −1, including at height zero. This transfers
the angular equation from the unit section to the whole positive-mass region.
Only the low jets on zeros in a compact annulus enter the graph estimates.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets
open CliffordAngular.Angular CliffordTriangle.Triangle
open CliffordStripTrials (Low)
open CliffordStationary (mass)
open CliffordPolynomial (lift)
open CliffordPolynomial (embed)
variable {c M l : ℝ} {ι : Type}
open CliffordAngular.BlockGraph CliffordAngular
open CliffordJacobi (rescale rescale_snd)
open Submission.Obl.Clifford__gaussianGeometryLimit (lift_rescale)
open CliffordJets (radius normalize radius_smooth normalize_smooth lift_embed)

namespace Scaling
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn
open CliffordElliptic (dd)
variable {H : Profile} {a : ℝ} {p : Point}

theorem scale_eq (ha : 0 < a) (h : ContDiffAt ℝ ∞ H p)
    (h' : ContDiffAt ℝ ∞ H (rescale a p)) (he : H ∘ rescale a = a • H) (l : ℝ) :
    a * equation l H (rescale a p) = equation l H p := by
  let q := rescale a p
  let D := fderiv ℝ H p
  let D' := fderiv ℝ H q
  let B := dd H p
  let B' := dd H q
  have hd (v) : D' (rescale a v) = a * D v := by
    have hf := congrArg (fun H : Profile => fderiv ℝ H p) he
    rw [fderiv_comp p (h'.differentiableAt (by simp)) (rescale a).differentiableAt,
      (rescale a).fderiv, ((h.differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv] at hf
    exact DFunLike.congr_fun hf v
  have hb (v) : B' (rescale a v) (rescale a v) = a * B v v := by
    have hh := dd_comp (rescale a).contDiff.contDiffAt h' v v
    have hv : fderiv ℝ (rescale a) = fun _ => rescale a :=
      funext fun _ => (rescale a).fderiv
    have hf : fderiv ℝ (a • H) =ᶠ[𝓝 p] fun y => a • fderiv ℝ H y := by
      filter_upwards [near_diff h] with y hy using (hy.hasFDerivAt.const_smul a).fderiv
    have he' : dd (a • H) p = a • B := by
      rw [dd,hf.fderiv_eq]
      exact (((deriv_smooth h).differentiableAt (by simp)).hasFDerivAt.const_smul a).fderiv
    rw [hv,he,he'] at hh
    simp [smul_apply,smul_eq_mul] at hh
    exact hh.symm
  have hs (i) : rescale a (space i) = a • space i :=
    Prod.ext rfl (by simp [rescale_snd,space])
  have ht : rescale a timeDir = a^2 • timeDir := Prod.ext (by
    change a • (0 : X) = a^2 • (0 : X)
    simp) rfl
  have hd₁ (i) : D' (space i) = D (space i) := by
    have hw := hd (space i)
    rw [hs,map_smul,smul_eq_mul] at hw
    exact mul_left_cancel₀ ha.ne' hw
  have hd₂ : D' timeDir = D timeDir / a := by
    have hw := hd timeDir
    rw [ht,map_smul,smul_eq_mul] at hw
    field_simp
    nlinarith [mul_left_cancel₀ ha.ne' (show a * (a * D' timeDir) = a * D timeDir by
      linear_combination hw)]
  have hn : nSq l q D' = nSq l p D := by
    simp only [nSq,Fintype.sum_option,e,μ,hd₁,hd₂,q,rescale_snd]
    field_simp
  have hv : a • vel l q D' = rescale a (vel l p D) := by
    simp only [vel,Fintype.sum_option,e,μ,hd₁,hd₂,q,rescale_snd,map_add,map_sum,map_smul,hs,ht,
      smul_add,Finset.smul_sum,smul_smul]
    congr 1
    · congr 1; field_simp
    · exact Finset.sum_congr rfl fun i _ => by rw [mul_comm a]
  have hv' : a * B' (vel l q D') (vel l q D') = B (vel l p D) (vel l p D) := by
    have hw := hb (vel l p D)
    rw [← hv,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hw
    exact mul_left_cancel₀ ha.ne' hw
  have hb₁ (i) : a * B' (space i) (space i) = B (space i) (space i) := by
    have hw := hb (space i)
    rw [hs,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hw
    exact mul_left_cancel₀ ha.ne' hw
  have hb₂ : a^3 * B' timeDir timeDir = B timeDir timeDir := by
    have hw := hb timeDir
    rw [ht,map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul] at hw
    apply mul_left_cancel₀ ha.ne'
    linear_combination hw
  have htr : a * trB l q B' = trB l p B := by
    simp only [trB,Fintype.sum_option,e,μ,q,rescale_snd,mul_add,one_mul,Finset.mul_sum,hb₁]
    linear_combination 4*l*p.2 * hb₂
  have hr : a * rest l q D' = rest l p D := by
    rw [rest,rest,hn,hd₂,show q.2 = a^2*p.2 from rfl]
    field_simp
  rw [equation_parts h',equation_parts h,paired_eq,paired_eq,hn,mul_add,hr,
    mul_sub,hv',mul_left_comm,htr]

end Scaling
namespace Sol
variable (s : Sol c M) {p : Point}

def H : Profile := lift (surface s.G)

theorem H_sm (hp : 0 < mass p) : ContDiffAt ℝ ∞ s.H p :=
  (radius_smooth hp).mul ((smooth s.sg).contDiffAt.comp p (normalize_smooth hp))

theorem H_hom (hp : 0 < mass p) : fderiv ℝ s.H p (Bernstein.dilation p) = s.H p := by
  have hd : HasDerivAt (fun a : ℝ => rescale a p) (Bernstein.dilation p) 1 := by
    have hw := ((hasDerivAt_id' (1 : ℝ)).smul_const p.1).prodMk
      (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const p.2)
    convert hw using 1
    · rfl
    · norm_num [Bernstein.dilation]
  have h1 : rescale 1 p = p := by simp [rescale]
  have hs : DifferentiableAt ℝ s.H (rescale 1 p) := h1.symm ▸ (s.H_sm hp).differentiableAt (by simp)
  have he : (fun a : ℝ => a * s.H p) =ᶠ[𝓝 1] (fun a => s.H (rescale a p)) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with a ha
    exact (congrFun (lift_rescale (surface s.G) ha) p).symm
  have ht := ((hs.hasFDerivAt.comp_hasDerivAt 1 hd).congr_of_eventuallyEq he).unique
    ((hasDerivAt_id' (1:ℝ)).mul_const (s.H p))
  rw [one_mul,h1] at ht
  exact ht

theorem rad_pos (hp : 0 < mass p) : 0 < radius p := Real.sqrt_pos.mpr hp

theorem restore (hp : 0 < mass p) : rescale (radius p) (embed (normalize p)) = p := by
  have hr := rad_pos hp
  have hs : (radius p)^2 = mass p := Real.sq_sqrt hp.le
  apply Prod.ext
  · exact smul_inv_smul₀ hr.ne' _
  · change radius p ^ 2 * (1 - dot ((radius p)⁻¹ • p.1) ((radius p)⁻¹ • p.1)) = p.2
    rw [dot_left,dot_right,mul_sub,mul_one]
    have he : radius p^2 * ((radius p)⁻¹ * ((radius p)⁻¹ * dot p.1 p.1)) = dot p.1 p.1 := by
      field_simp
    rw [he,hs,mass,add_sub_cancel_left]

theorem on_disk (hp : 0 < mass p) (hs : 0 ≤ p.2) : Mode.radius (normalize p) ≤ 1 := by
  have ht : 0 ≤ (rescale (radius p) (embed (normalize p))).2 := by rwa [restore hp]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (show 0 ≤ radius p^2 * (1 - Mode.radius (normalize p)) from ht) (pow_pos (rad_pos hp) _))

theorem surf_zero (hp : 0 < mass p) (hz : s.H p = 0) : surface s.G (normalize p) = 0 :=
  (mul_eq_zero.mp (show radius p * surface s.G (normalize p) = 0 from hz)).resolve_left
    (rad_pos hp).ne'

theorem H_eqn (hp : 0 < mass p) (hs : 0 ≤ p.2) (hz : s.H p = 0) :
    equation s.l s.H p = 0 := by
  have hf := (equation_iff s.sg s.l).mpr
    ((solution_iff s.data s.he s.sg s.l).mp s.sol) _ (on_disk hp hs) (s.surf_zero hp hz)
  have hw : ContDiffAt ℝ ∞ s.H (rescale (radius p) (embed (normalize p))) := by
    rw [restore hp]; exact s.H_sm hp
  have he := Scaling.scale_eq (rad_pos hp) (s.H_sm (CliffordJets.pos_embed _)) hw
    (lift_rescale _ (rad_pos hp)) s.l
  rw [restore hp] at he
  exact (mul_eq_zero.mp (he.trans hf)).resolve_left (rad_pos hp).ne'

def annulus : Set Point := {p | mass p ∈ Icc (1/2:ℝ) 2 ∧ 0 ≤ p.2}

theorem compact : IsCompact annulus := by
  refine (isCompact_closedBall (0 : Point) 2).of_isClosed_subset
    ((isClosed_Icc.preimage Graph.mass_sm.continuous).inter
    (isClosed_le continuous_const continuous_snd)) ?_
  intro p hp
  have hu := hp.1.2
  unfold mass at hu
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,
    abs_of_nonneg hp.2]
  constructor
  · nlinarith [CliffordJacobi.norm_sq_le p.1,hp.2,sq_nonneg (‖p.1‖-1)]
  · linarith [dot_nonneg p.1]

theorem positive (hp : p ∈ annulus) : 0 < mass p := lt_of_lt_of_le (by norm_num) hp.1.1

theorem phys_H (hp : p ∈ annulus) (hz : s.H p = 0) :
    Phys s.G (coordinates (normalize p)) := by
  have he : s.G (coordinates (normalize p)) = bX (normalize p) :=
    sub_eq_zero.mp (s.surf_zero (positive hp) hz)
  exact ⟨on_disk (positive hp) hp.2,he.symm ▸ abs_difference _⟩

theorem good (M : ℝ) (hc : 0 < c) : ∃ B : ℝ, ∀ a : Sol c M, Graph.Good a.l B a.H := by
  let ι := {x : Sol c M × Point // x.2 ∈ annulus ∧ x.1.H x.2 = 0}
  let q := fun i : ι => i.val.2
  let a := fun i : ι => i.val.1
  have hp : ∀ i, q i ∈ annulus := fun i => i.property.1
  have hr := JB.fixed (u := radius) 3 compact hp fun _ h => radius_smooth (positive h)
  have hn := JB.fixed (u := normalize) 3 compact hp fun _ h => normalize_smooth (positive h)
  have hg := G_low (a := a) hc fun i => (a i).phys_H (hp i) i.property.2
  have hG := (hn.post coord_smooth).thenJ hg
  have hb := hn.post Mode.bX_smooth
  have hH : JB 3 q (fun i => (a i).H) :=
    (hr.pair (hG.pair hb)).post (u := fun z : ℝ × ℝ × ℝ => z.1 * (z.2.1-z.2.2)) (by fun_prop)
  obtain ⟨B,hB⟩ := hH.size
  refine ⟨B,fun a => ⟨fun _ hp => a.H_sm hp,fun _ hp hz => (a.H_hom hp).trans hz,
    fun _ hp hs hz => a.H_eqn hp hs hz,fun p hp hs hz => ?_⟩⟩
  exact hB ⟨(a,p),⟨hp,hs⟩,hz⟩

end Sol
end Submission.Obl.Clifford__stripUniformJets
