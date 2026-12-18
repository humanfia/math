import Submission.Obl.Clifford__prescribedRoundOperator.RoundLoad

/-! # Symmetry and regularity of the prescribed operator -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGauge (InBall unitSection Point tube)
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordStationary (Symm flip flip_apply)
open Submission.Lib.CliffordGraph (Scalar SmoothOdd coord rad rad_pos rad_smooth coord_smooth)
open Submission.Lib.CliffordJacobi (regular_near)
open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected Allowed)
open Submission.Obl.Clifford__roundOperator
open Submission.Obl.Clifford__interiorJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedRoundOperator.Round

variable {H V B : Profile} {δ e t a b r s : ℝ} {J : Y → X} {k N : ℕ}

variable {f : Scalar} {p p' : Pt k} {x : W k} {u : Fn k} {y : Y} {θ : ℝ}

open Submission.Lib.CliffordGraph (q A turn)
open Submission.Lib.CliffordStationary (mass)
variable {S : Symm} {T : Mirror (Fin k)}

theorem spin_coeff (hf : SmoothOdd f) (hS : Compatible S) (p : Point) (v : X) :
    charge f (spinPoint S p) (S.sign • S.L v) = S.sign * charge f p v := by
  have hr : rad (spinPoint S p) = rad p := by
    simp only [rad,mass,spinPoint,S.iso]
  have h : f (coord (spinPoint S p)) = S.sign * f (coord p) := by
    rcases hS with ⟨h1,h2⟩ | rfl
    · obtain ⟨hA,hB,h4⟩ := h2 p.1
      have he : q (S.L p.1) = q p.1 := (congrArg₂ (· + ·) hA hB).symm
      rw [h1,one_mul,coord,coord,hr]
      simp only [spinPoint,he,← h4]
    · rw [show flip.sign = -1 from rfl,neg_one_mul,← hf.2]
      congr 1
      have hu : flip.L p.1 = swap p.1 := flip_apply _
      have he : q (swap p.1) = q p.1 := add_comm _ _
      rw [coord,hr,turn,coord]
      simp only [spinPoint,hu,he]
      exact Prod.ext rfl (neg_div _ _)
  have hs : dot (S.sign • S.L v) (S.sign • S.L v) = dot v v := by
    rw [dot_left,dot_right,← mul_assoc,S.sq,one_mul,S.iso]
  rw [charge,charge,h,hr,hs]
  ring

theorem source_spin {F : W k → ℝ} (hf : SmoothOdd f) (hS : Compatible S)
    (h₁ : ContDiffAt ℝ ∞ F x) (h₂ : ContDiffAt ℝ ∞ F (act S T x))
    (he : ∀ᶠ y in 𝓝 x, F (act S T y) = S.sign * F y) :
    source f F (act S T x) = S.sign * source f F x := by
  have hgrad : grad F (act S T x) = S.sign • act S T (grad F x) := by
    have h := (joint S T).grad_move (c := S.sign) zero_lt_one (h₁.differentiableAt (by simp))
      (by rw [one_smul]; exact h₂.differentiableAt (by simp))
      (by simp only [one_smul,one_mul]; exact he)
    rw [one_smul] at h
    exact h
  rw [source,source,hgrad,orbit_act]
  exact spin_coeff hf hS (orbit (scale k) x) (partX (grad F x))

theorem source_signed (C : Geo H δ J k e) (hf : SmoothOdd f) (hv : InBall H δ V)
    (hu : Smooth u) (hs : Signed u) (hc : ∀ p ∈ shell k, |u p| < 1) (b : ℝ) :
    Signed (fun p => source f ((C.model V b).field u) (C.gamma V (p,u p))) := by
  apply C.signed_of_matches
  intro S hS p hp p' hp' hm
  obtain ⟨T,hT⟩ := Mirror.between (hm.axial hp hp')
  have hn (z) (hz : z ∈ shell k) : ∀ᶠ x in 𝓝 (C.gamma V (z,u z)), C.Valid x :=
    C.near_lift hz (C.bound (foot_disk hz) hv (hc z hz))
  have ht := hn p' hp'
  have hγ := C.gamma_spin hv hs (hc p hp) hp hp' hS hm hT
  rw [hγ] at ht ⊢
  apply source_spin hf hS (C.field_sm hv hu b (hn p hp).self_of_nhds)
    (C.field_sm hv hu b ht.self_of_nhds)
  filter_upwards [hn p hp,(act S T).continuous.continuousAt.eventually ht] with y hy hy'
  exact C.field_spin hv b hs hS hy hy'

theorem signed_difference {v : Fn k} (hu : Signed u) (hv : Signed v) (c : ℝ) :
    Signed (fun p => u p - c * v p) := by
  constructor
  · intro x hx y hy hb hd
    dsimp only
    rw [hu.1 x hx y hy hb hd,hv.1 x hx y hy hb hd]
  · intro p hp
    dsimp only
    rw [hu.2 p hp,hv.2 p hp]
    ring


variable (C : Geo H δ J k e)

theorem signed_apply (hf : SmoothOdd f) (hv : InBall H δ V)
    (hu : Smooth u) (hs : Signed u) (hc : ∀ p ∈ shell k, |u p| < 1) (r t s θ : ℝ) :
    Signed (applyOp (forcedOp (C.model V (1-θ)) f t s θ) r u) := by
  have h := signed_difference (C.signed_op hv hu hs hc (-r) (1-θ))
    (source_signed C hf hv hu hs hc (1-θ)) (t-(θ+r)*s)
  apply C.signed_of_matches
  intro S hS p hp p' hp' hm
  rw [evaluate (C.chart hv _) hp hu (hc _ hp),evaluate (C.chart hv _) hp' hu (hc _ hp')]
  exact C.signed_move h hp hp' hS hm

theorem op_zero (hv : InBall H δ V)
    (ho : OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V)) (hp : p ∈ shell k) :
    applyOp (forcedOp (C.model V (1-θ)) f t s θ) 0 0 p = 0 := by
  let h := heightV J e V (foot p) 0
  have hy := foot_disk hp
  have hsmall : |h| < 2*e := C.bound hy hv (by simp)
  have hz : (H+e • V) (C.atHeight (foot p) h) = 0 := by
    rw [Pi.add_apply,C.val hy hsmall,Pi.smul_apply,C.trace hy hsmall hv]
    simp [h,heightV]
  have hm := transfer C (f := f) (t := t) (θ := θ) (s := s) (u := 0) hv hp
    (fun _ _ => contDiffAt_const) (by simp) (var_add (varH C.hh) hv.1 e)
    (by intros; simp) 0
  rw [add_zero] at hm
  exact hm.trans (ho _ (C.on_base hy).1.1 (C.ne hy hsmall) hz)

theorem regular (hf : SmoothOdd f) (hv : InBall H δ V)
    (ho : OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V)) :
    Regular (forcedOp (C.model V (1-θ)) f t s θ) := by
  let M := C.model V (1-θ)
  have h : M.Chart e := C.chart hv _
  refine ⟨fun _ hp => (h.coeffs hp).mono (fun _ hz => hz.1),?_,fun _ hp => h.positive hp,
    fun _ hp => op_zero C hv ho hp,?_⟩
  · intro p hp
    let σ (z : Args k) : Args k := (-z.1,z.2)
    have hσ : ContDiff ℝ ∞ σ := contDiff_fst.neg.prodMk contDiff_snd
    let z₀ : Args k := (0,p,0,0)
    have ht : Tendsto σ (𝓝 z₀) (𝓝 z₀) := by
      simpa [show σ z₀ = z₀ by simp [σ,z₀]] using hσ.continuous.tendsto z₀
    filter_upwards [ht.eventually (h.coeffs hp),smooth_extra C hf hv hp (1-θ)] with z hz hw
    have hc : ContDiffAt ℝ ∞ (fun z : Args k => t - (θ+z.1)*s) z := by fun_prop
    exact (hz.2.comp z hσ.contDiffAt).sub (hc.mul hw)
  · have hn : ∀ᶠ a in 𝓝[>] (0:ℝ), |a| < 1 :=
      (continuousAt_id.abs.eventually
        (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn] with a ha b _ u hu
    exact signed_apply C hf hv (Submission.Lib.CliffordRotations.smooth_scale a hu.1)
      (Geo.sign_smul hu.2.1 a) (fun _ hp => Geo.small_smul hu ha hp) _ _ _ _

end Submission.Obl.Clifford__prescribedRoundOperator.Round
