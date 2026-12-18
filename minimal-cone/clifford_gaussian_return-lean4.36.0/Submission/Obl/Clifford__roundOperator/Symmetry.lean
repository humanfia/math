import Submission.Obl.Clifford__roundOperator.Covariance
import Submission.Obl.Clifford__roundTube.Symmetry
import Submission.Obl.Clifford__roundCompactness.Extract

/-! Compatibility of the tube projection with orthogonal block actions. -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator

open Submission.Lib.CliffordStationary (Symm move move_apply pair_reflect mirror reflect_apply flip_apply)
open Submission.Lib.CliffordGraph (eq_closed gx_closed)
open Submission.Obl.Clifford__roundTube (twist twist_iso twist_pair)
open Submission.Obl.Clifford__roundCompactness (exchange_shell)
open Submission.Obl.Clifford__interiorJetBounds
open Submission.Lib.CliffordJacobi (regular_near)
variable {H V U B : Profile} {δ e t a r s : ℝ} {J : Y → X} {k : ℕ}
  {q : Point} {y : Y} {p : Pt k} {x : W k}

variable {z : Y} {p' : Pt k} {u : Fn k} {S : Symm} {T : Mirror (Fin k)}

def spinPoint (S : Symm) (q : Point) : Point := (S.L q.1,q.2)

theorem abs_sign (S : Symm) (r : ℝ) : |S.sign * r| = |r| := by
  rw [abs_mul, show |S.sign| = 1 from (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs,sq,S.sq,one_pow]),one_mul]

theorem spin_field (hv : Variation V) (hq : 0 ≤ q.2) (S : Symm) :
    V (spinPoint S q) = S.sign * V q := S.action V hv _ _ hq

theorem tube_spin (hh : Admissible H) (hq : q ∈ unitSection) (S : Symm) (r : ℝ) :
    tube H (spinPoint S q) (S.sign * r) = spinPoint S (tube H q r) := by
  have hg : gx H (spinPoint S q) = twist S (gx H q) := by
    simpa only [spinPoint,twist,smul_apply,move_apply,one_smul,one_pow,one_mul] using
      gx_closed (varH hh) S zero_lt_one hq.1 (Frame.section_ne hq)
  have hd : Frame.den (spinPoint S q) = Frame.den q := by
    unfold Frame.den spinPoint
    rw [S.iso]
    rfl
  have hn : Frame.normal H (spinPoint S q) = twist S (Frame.normal H q) := by
    rw [Frame.normal,Frame.coeff,hd,hg,show (spinPoint S q).1 = S.L q.1 from rfl,twist_pair,
      Frame.normal,Frame.coeff,map_sub,map_smul]
    change _ - _ = S.sign • S.L (gx H q) - _ • S.sign • S.L q.1
    rw [smul_smul, mul_left_comm,mul_comm S.sign]
    simp only [mul_comm]
    rfl
  have he : (S.sign * r) • twist S (Frame.normal H q) = r • S.L (Frame.normal H q) := by
    rw [twist,smul_apply,smul_smul,mul_comm S.sign,mul_assoc,S.sq,mul_one]
  change ((Real.sqrt (1 + (Frame.den (spinPoint S q))⁻¹ * (S.sign*r)^2 *
      dot (Frame.normal H (spinPoint S q)) (Frame.normal H (spinPoint S q))))⁻¹ •
      (S.L q.1 + (S.sign*r) • Frame.normal H (spinPoint S q)), q.2) =
    (S.L ((Real.sqrt (1 + (Frame.den q)⁻¹ * r^2 * dot (Frame.normal H q) (Frame.normal H q)))⁻¹ •
      (q.1 + r • Frame.normal H q)), q.2)
  rw [hn,hd,twist_iso,mul_pow,sq S.sign,S.sq,one_mul,he,map_smul,map_add,map_smul]

def Compatible (S : Symm) :=
  (S.sign = 1 ∧ ∀ x, sameBlocks x (S.L x)) ∨ S = Submission.Lib.CliffordStationary.flip

theorem mirrors {x y : X} (h : sameBlocks x y) :
    ∃ S : Symm, Compatible S ∧ S.sign = 1 ∧ S.L x = y := by
  obtain ⟨a,b,ha,e₁,e₂⟩ := pair_reflect _ _ _ _ h.1
  obtain ⟨c,d,hc,e₃,e₄⟩ := pair_reflect _ _ _ _ h.2.1
  let S := mirror a b c d ha hc
  have hS (w : X) : S.L w =
      ![a*w 0+b*w 1,b*w 0-a*w 1,c*w 2+d*w 3,d*w 2-c*w 3,w 4] := reflect_apply _ _ _ _ w
  refine ⟨S,.inl ⟨rfl,fun w => ?_⟩,rfl,?_⟩
  · simp [hS,sameBlocks]
    constructor
    · linear_combination -(w 0^2+w 1^2)*ha
    · linear_combination -(w 2^2+w 3^2)*hc
  · rw [hS,e₁,e₂,e₃,e₄,h.2.2]
    funext i
    fin_cases i <;> rfl

def Matches (J : Y → X) (S : Symm) (p p' : Pt k) :=
  base J (foot p') = spinPoint S (base J (foot p))

theorem Matches.axial (h : Matches J S p p') (hp : p ∈ shell k) (hp' : p' ∈ shell k) :
    dot (axial p) (axial p) = dot (axial p') (axial p') := by
  rw [foot_height hp,foot_height hp']
  exact (congrArg Prod.snd h).symm

namespace Geo
variable (C : Geo H δ J k e)
include C

theorem swap_match (hp : p ∈ shell k) : Matches J Submission.Lib.CliffordStationary.flip p
    (Sum.elim (exchange (foot p)) (axial p)) := by
  refine Prod.ext ?_ ?_
  · change J (exchange (foot p)) = Submission.Lib.CliffordStationary.flipMap (J (foot p))
    rw [C.tubeChart.swap_eq _ (foot_disk hp),flip_apply]
  · exact (foot_height (exchange_shell p hp)).symm.trans (foot_height hp)

theorem signed_move (hu : Signed u) (hp : p ∈ shell k) (hp' : p' ∈ shell k)
    (hS : Compatible S) (hm : Matches J S p p') :
    u p' = S.sign * u p := by
  rcases hS with ⟨h₁,h₂⟩ | rfl
  · have he : J (foot p') = S.L (J (foot p)) := congrArg Prod.fst hm
    have hb := (C.tubeChart.blocks _ (foot_disk hp) _ (foot_disk hp')).mp
      (by rw [he]; exact h₂ _)
    rw [h₁,one_mul,hu.1 _ hp _ hp' hb (hm.axial hp hp')]
  · let p₁ := Sum.elim (exchange (foot p)) (axial p)
    have h₁ : p₁ ∈ shell k := exchange_shell _ hp
    have h₂ : foot p' = foot p₁ :=
      C.tubeChart.bij.injOn (foot_disk hp') (foot_disk h₁) (hm.trans (C.swap_match hp).symm)
    have he : u p₁ = u p' :=
      hu.1 _ h₁ _ hp' (by rw [h₂]; exact ⟨rfl,rfl,rfl⟩) (hm.axial hp hp')
    rw [← he,show u p₁ = - u p from hu.2 p hp]
    exact (neg_one_mul _).symm

theorem signed_of_matches (hf : ∀ S, Compatible S → ∀ p ∈ shell k, ∀ p' ∈ shell k,
    Matches J S p p' → u p' = S.sign * u p) : Signed u := by
  constructor
  · intro p hp p' hp' h₁ h₂
    obtain ⟨S,hS,hsgn,hx⟩ := mirrors ((C.tubeChart.blocks _ (foot_disk hp)
      _ (foot_disk hp')).mpr h₁)
    have hm : Matches J S p p' :=
      Prod.ext hx.symm ((foot_height hp').symm.trans (h₂.symm.trans (foot_height hp)))
    rw [hf S hS _ hp _ hp' hm,hsgn,one_mul]
  · intro p hp
    exact (hf _ (.inr rfl) _ hp _ (exchange_shell _ hp) (C.swap_match hp)).trans
      (neg_one_mul _)

theorem height_spin (hy : y ∈ disk) (hz : z ∈ disk) (hm : base J z = spinPoint S (base J y))
    (hs : |s| < 2*e) : C.atHeight z (S.sign * s) = spinPoint S (C.atHeight y s) := by
  let r := C.g (base J y,s)
  have hr : |S.sign * r| < δ := by
    rw [abs_sign]
    exact (C.small hy hs).trans (half_lt_self C.tubeChart.width)
  have ht : tube H (base J z) (S.sign * r) = spinPoint S (C.atHeight y s) := by
    rw [hm,tube_spin C.hh (C.on_base hy).1]
    rfl
  have he : H (tube H (base J z) (S.sign * r)) = S.sign * s := by
    rw [ht,spin_field (varH C.hh) (q := C.atHeight y s) (C.on_base hy).1.1,C.val hy hs]
  rw [C.atHeight_eq hz hr (by rwa [abs_sign]) he] at ht
  exact ht


theorem coords_spin (hx : C.Valid x) (S : Symm) (T : Mirror (Fin k)) :
    Matches J S (C.project x) (C.project (act S T x)) ∧
    (C.coords (act S T x)).2.2 = (C.coords x).2.2 := by
  let y := (C.coords x).1
  let r := (C.coords x).2.1
  let a := (C.coords x).2.2
  have hy := C.on_base hx.disk
  have hm : spinPoint S (base J y) ∈ Frame.base H := by
    refine ⟨⟨hy.1.1,?_⟩,?_⟩
    · change dot (S.L _) (S.L _) + (base J y).2 = 1
      rw [S.iso]
      exact hy.1.2
    · rw [spin_field (varH C.hh) hy.1.1,hy.2,mul_zero]
  obtain ⟨z,hz,he⟩ := C.tubeChart.bij.surjOn hm
  have hr : |S.sign*r| < δ := by
    rw [abs_sign]
    exact hx.2.2.1.trans (half_lt_self C.tubeChart.width)
  have hf : frame H J (z,S.sign*r,a) = orbit (scale k) (act S T x) := by
    rw [orbit_act]
    change Frame.dilate a (tube H (base J z) (S.sign*r)) =
      spinPoint S (orbit (scale k) x)
    rw [he,tube_spin C.hh hy.1, ← hx.1]
    change (a • S.L _, a^2 * _) = (S.L (a • _),a^2 * _)
    rw [map_smul]
    rfl
  have h : C.coords (act S T x) = (z,S.sign*r,a) := by
    unfold coords
    rw [← hf]
    exact C.left z hz _ hr _ hx.2.2.2.1
  change base J (C.coords (act S T x)).1 = spinPoint S (base J y) ∧
    (C.coords (act S T x)).2.2 = a
  rw [h]
  exact ⟨he,rfl⟩

theorem field_spin (hv : InBall H δ V) (t : ℝ) (hu : Signed u)
    (hS : Compatible S) (hx : C.Valid x) (hx' : C.Valid (act S T x)) :
    (C.model V t).field u (act S T x) = S.sign * (C.model V t).field u x := by
  obtain ⟨hm,ha⟩ := C.coords_spin hx S T
  have h := C.signed_move hu hx.shell hx'.shell hS hm
  have h₁ : coneFn k (H + e • V) (act S T x) = S.sign * coneFn k (H + e • V) x := by
    unfold coneFn
    rw [Function.comp_apply,orbit_act]
    exact S.action _ (var_add (varH C.hh) hv.1 e) _ _ (orbit_nn C.hk x)
  simp only [Model.field,model,h₁,h,ha]
  ring

theorem gamma_spin (hv : InBall H δ V) (hu : Signed u) (hc : |u p| < 1)
    (hp : p ∈ shell k) (hp' : p' ∈ shell k) (hS : Compatible S)
    (hm : Matches J S p p') (hT : T.L (axial p) = axial p') :
    C.gamma V (p',u p') = act S T (C.gamma V (p,u p)) := by
  have hh : heightV J e V (foot p') (u p') = S.sign * heightV J e V (foot p) (u p) := by
    unfold heightV
    rw [show base J (foot p') = _ from hm,
      spin_field hv.1 (C.on_base (foot_disk hp)).1.1, C.signed_move hu hp hp' hS hm]
    ring
  have hs : |heightV J e V (foot p) (u p)| < 2*e := C.bound (foot_disk hp) hv hc
  have hx := C.height_spin (foot_disk hp) (foot_disk hp') hm hs
  funext i
  cases i with
  | inl i =>
    change (C.atHeight (foot p') (heightV J e V (foot p') (u p'))).1 i = _
    rw [hh,hx]
    rfl
  | inr i =>
    change (e⁻¹ • axial p' : E (Fin k)) i = T.L (e⁻¹ • axial p) i
    rw [map_smul,hT]

theorem defect_spin (hx : C.Valid x) (V : Profile) (t : ℝ) (S : Symm) (T : Mirror (Fin k)) :
    (C.model V t).D (act S T x) = S.sign * (C.model V t).D x := by
  have h₁ := eq_move S C.hk zero_lt_one (varH C.hh) hx.2.2.2.2
  have h₂ := eq_closed (varH C.hh) S zero_lt_one (orbit_nn C.hk x) hx.2.2.2.2
  simp only [move_apply,one_smul,one_pow,one_mul,div_one] at h₁ h₂
  simp only [model,orbit_act,mul_sub]
  exact congrArg₂ (· - ·) h₁ h₂

theorem field_sm (hv : InBall H δ V) (hu : Smooth u) (t : ℝ) (hx : C.Valid x) :
    ContDiffAt ℝ ∞ ((C.model V t).field u) x :=
  (hx.reg hv t).1.add ((hx.reg hv t).2.1.mul ((hu _ hx.shell).comp x (hx.reg hv t).2.2.1))

theorem signed_op (hv : InBall H δ V) (hu : Smooth u) (hs : Signed u)
    (hc : ∀ p ∈ shell k, |u p| < 1) (r t : ℝ) : Signed (applyOp (C.model V t).op r u) := by
  apply C.signed_of_matches
  intro S hS p hp p' hp' hm
  obtain ⟨T,hT⟩ := Mirror.between (hm.axial hp hp')
  let f := (C.model V t).field u
  let x := C.gamma V (p,u p)
  have hγ := C.gamma_spin hv hs (hc p hp) hp hp' hS hm hT
  have hn : ∀ᶠ z in 𝓝 x, C.Valid z :=
    C.near_lift hp (C.bound (foot_disk hp) hv (hc p hp))
  have hn' : ∀ᶠ z in 𝓝 (C.gamma V (p',u p')), C.Valid z :=
    C.near_lift hp' (C.bound (foot_disk hp') hv (hc p' hp'))
  rw [hγ] at hn'
  have he : ∀ᶠ z in 𝓝 x, f ((1:ℝ) • (joint S T).L z) = 1*S.sign * f z := by
    filter_upwards [hn, (act S T).continuous.continuousAt.eventually hn'] with z hz hz'
    rw [one_smul,one_mul]
    exact C.field_spin hv t hs hS hz hz'
  have hd₁ := C.field_sm hv hu t hn.self_of_nhds
  have hd₂ : ContDiffAt ℝ ∞ f ((1:ℝ) • (joint S T).L x) := by
    rw [one_smul]
    exact C.field_sm hv hu t hn'.self_of_nhds
  have hcurv := (joint S T).curv_move zero_lt_one S.sq hd₁ hd₂ he
  rw [one_smul,div_one] at hcurv
  rw [(C.chart hv t).eval hp hu (hc _ hp),(C.chart hv t).eval hp' hu (hc _ hp')]
  change curvature f (C.gamma V (p',u p')) - (t+r) * (C.model V t).D (C.gamma V (p',u p')) =
    S.sign * (curvature f x - (t+r) * (C.model V t).D x)
  change curvature f (act S T x) = S.sign * curvature f x at hcurv
  rw [hγ,hcurv,C.defect_spin hn.self_of_nhds]
  ring


omit C in
theorem small_smul (hu : UnitBall u) (ha : |a| < 1) (hp : p ∈ shell k) :
    |(a • u) p| < 1 := by
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (show |u p| ≤ 1 from
    hu.2.2 [] (Nat.zero_le _) _ hp)).trans_lt ha

omit C in
theorem sign_smul (hu : Signed u) (a : ℝ) : Signed (a • u) := by
  constructor
  · intro p hp p' hp' h₁ h₂
    simp only [Pi.smul_apply,hu.1 _ hp _ hp' h₁ h₂]
  · intro p hp
    simp only [Pi.smul_apply,hu.2 _ hp,smul_neg]

theorem regular (hv : InBall H δ V) (ho : OnPath H (e^2) t (H + e • V)) :
    Regular (C.model V t).op := by
  have h := C.chart hv t
  refine ⟨fun p hp => (h.coeffs hp).mono fun _ hz => hz.1,
    fun p hp => (h.coeffs hp).mono fun _ hz => hz.2,fun p hp => h.positive hp,
    fun p hp => C.zero hv ho hp,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuousAt_id.abs.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 by simp)))] with a ha
  intro b _ u hu
  exact C.signed_op hv (Submission.Lib.CliffordRotations.smooth_scale a hu.1)
    (sign_smul hu.2.1 a) (fun _ hp => small_smul hu ha hp) _ _

theorem path (hv : InBall H δ V) (hU : InBall H δ U)
    (hu : UnitBall u) (ha : |a| < 1)
    (hop : ∀ p ∈ shell k, applyOp (C.model V t).op r (a • u) p = 0)
    (htr : ∀ p ∈ shell k, U (base J (foot p)) = V (base J (foot p)) + a * u p) :
    OnPath H (e^2) (t+r) (H + e • U) := by
  intro q hq hn hz
  obtain ⟨y,hy,d,hd,he,hs⟩ := C.represent hU hU (s := 0) (by simpa using C.he)
    hq hn (by simpa using hz)
  obtain ⟨p,hp,rfl⟩ := shell_of_disk C.hk hy
  have hU' := var_add (varH C.hh) hU.1 e
  have h := hop _ hp
  have ht (x : W k) (hx : C.Valid x) :
      (H + e • U) (orbit (scale k) x) = (H + e • V) (orbit (scale k) x) +
        e * (C.coords x).2.2 * (a • u) (C.project x) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx.trace hU,hx.trace hv,htr _ hx.shell]
    ring
  rw [C.transfer hv hp (Submission.Lib.CliffordRotations.smooth_scale a hu.1)
    (small_smul hu ha hp) hU' ht] at h
  rw [he,C.residual_dilate hU' hy hs hd]
  simp only [zero_mul,add_zero,htr _ hp]
  exact mul_eq_zero_of_right _ h

