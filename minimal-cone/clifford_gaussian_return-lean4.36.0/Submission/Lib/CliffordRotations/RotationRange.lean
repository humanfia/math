import Submission.Lib.CliffordRotations.RotationComp

/-! # A compact range of ellipticity and smoothness

The required size of the perturbation is fixed before choosing an
order of differentiation.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev.Angular
open Submission.Lib.CliffordRound (Spin Fn Pt shell Energy PolynomialTrace Orthogonal Smooth UnitBall)

variable {k : ℕ} {α : Type*}
open Submission.Lib.CliffordRound (Args Operator Regular applyOp linear Projected Test Edge avg)
open Submission.Lib.CliffordProfile (dot_def dot_nonneg dot_eq_zero)
variable {Q : Operator k}

def center (p : Pt k) : Args k := (0,p,0,0)

def quad (Q : Operator k) (z : Args k) (v : E (Spin k)) : ℝ :=
  ∑ i, ∑ j, Q.A z i j * v i * v j

def Safe (Q : Operator k) (c : ℝ) (z : Args k) : Prop :=
  ContDiffAt ℝ ∞ Q.A z ∧ ContDiffAt ℝ ∞ Q.B z ∧
  ∀ v : E (Spin k), dot v v = 1 → c < quad Q z v

theorem Safe.lower {c : ℝ} {z : Args k} (h : Safe Q c z) (v : E (Spin k)) :
    c * ∑ i, (v i)^2 ≤ quad Q z v := by
  by_cases hv : v = 0
  · subst v
    simp [quad]
  have hpos : 0 < dot v v := (dot_nonneg v).lt_of_ne (Ne.symm (mt (dot_eq_zero v).mp hv))
  have hh := h.2.2 (proj v) (proj_mem hpos)
  have ht : quad Q z (proj v) = quad Q z v / dot v v := by
    delta quad proj
    simp only [Finset.sum_div,Pi.smul_apply,smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    conv_rhs => rw [← Real.sq_sqrt hpos.le]
    ring
  rw [ht,lt_div_iff₀ hpos] at hh
  simpa only [dot_def,sq] using hh.le

theorem near_safe (hQ : Regular Q) (p : Pt k) (hp : p ∈ shell k) :
    ∀ᶠ y : ℝ × Args k in 𝓝 (0,center p), Safe Q y.1 y.2 := by
  have hs : IsCompact {v : E (Spin k) | dot v v = 1} := by
    refine band_compact.of_isClosed_subset (isClosed_eq dotCont.continuous continuous_const) ?_
    intro v hv
    change dot v v = 1 at hv
    exact ⟨hv.ge,by rw [hv]; norm_num⟩
  have ha : ContinuousAt Q.A (center p) := (hQ.smoothA p hp).self_of_nhds.continuousAt
  have hpos : ∀ᶠ y : ℝ × Args k in 𝓝 (0,center p), ∀ v : E (Spin k),
      dot v v = 1 → y.1 < quad Q y.2 v := by
    apply IsCompact.eventually_forall_of_forall_eventually (x₀ := ((0:ℝ),center p)) hs
      (P := fun (y : ℝ × Args k) (v : E (Spin k)) => y.1 < quad Q y.2 v)
    intro v hv
    have hne : v ≠ 0 := by
      intro hv0
      exact zero_ne_one ((dot_eq_zero v).mpr hv0 |>.symm.trans hv)
    have H : ContinuousAt (fun y : (ℝ × Args k) × E (Spin k) => Q.A y.1.2)
        ((0,center p),v) := ha.comp_of_eq (continuous_fst.snd.continuousAt) rfl
    have hc : ContinuousAt (fun y : (ℝ × Args k) × E (Spin k) => quad Q y.1.2 y.2)
        ((0,center p),v) := by
      have hd : Continuous (fun t : (Spin k → Spin k → ℝ) × E (Spin k) =>
          ∑ i, ∑ j, t.1 i j * t.2 i * t.2 j) := by fun_prop
      have hg := hd.continuousAt.comp (H.prodMk continuous_snd.continuousAt)
      exact hg
    exact continuous_fst.fst.continuousAt.eventually_lt hc (hQ.positive p hp v hne)
  have hy : Tendsto Prod.snd (𝓝 ((0 : ℝ),center p)) (𝓝 (center p)) :=
    continuous_snd.continuousAt
  filter_upwards [hy.eventually (hQ.smoothA p hp), hy.eventually (hQ.smoothB p hp),hpos]
    with y ha hb he
  exact ⟨ha,hb,he⟩


structure Patch (Q : Operator k) where
  radius : ℝ
  pos : 0 < radius
  small : radius ≤ 1
  K : Set (Args k)
  compact : IsCompact K
  mem : ∀ p ∈ shell k, ∀ h : Args k, ‖h‖ ≤ radius → center p + h ∈ K
  safe : ∀ y ∈ K, Safe Q radius y

theorem patch_exists (hQ : Regular Q) : Nonempty (Patch Q) := by
  have h : ∀ᶠ z : ℝ × Args k in 𝓝 0, ∀ p ∈ shell k,
      Safe Q z.1 (center p + z.2) := by
    apply IsCompact.eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ × Args k)) (shell_compact k)
      (P := fun z p => Safe Q z.1 (center p + z.2))
    intro p hp
    let g := fun y : (ℝ × Args k) × Pt k => (y.1.1, center y.2 + y.1.2)
    have hg : Continuous g := by unfold g center; fun_prop
    have h0 : g (0,p) = (0,center p) := by simp [g]
    have ht : Tendsto g (𝓝 (0,p)) (𝓝 (0,center p)) := h0 ▸ hg.continuousAt
    exact ht.eventually (near_safe hQ p hp)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp h
  let r := min (δ/2) 1
  have hr : 0 < r := lt_min (by linarith) zero_lt_one
  let K := (fun x : Pt k × Args k => center x.1 + x.2) ''
    (shell k ×ˢ Metric.closedBall 0 r)
  have hk : IsCompact K :=
    ((shell_compact k).prod (isCompact_closedBall _ _)).image (by unfold center; fun_prop)
  refine ⟨⟨r,hr,min_le_right _ _,K,hk,fun p hp w hw => ?_,?_⟩⟩
  · exact ⟨(p,w),⟨hp,by simpa using hw⟩,rfl⟩
  · rintro _ ⟨⟨p,w⟩,⟨hp,hw⟩,rfl⟩
    have hh : ‖w‖ ≤ r := by simpa using hw
    have hd : r < δ := (min_le_left _ _).trans_lt (by linarith)
    have hm : (r,w) ∈ Metric.ball (0 : ℝ × Args k) δ := by
      rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hr]
      exact max_lt hd (hh.trans_lt hd)
    exact hb hm p hp


def variation (b : ℝ) (u : Fn k) (p : Pt k) : Args k :=
  (b,0,u p,fun i => rot i u p)

def input (a b : ℝ) (u : Fn k) (p : Pt k) : Args k := center p + a • variation b u p

def matrix (Q : Operator k) (a b : ℝ) (u : Fn k) : Coeff k :=
  fun i j p => Q.A (input a b u p) i j

theorem variation_bound {b : ℝ} {u : Fn k} {p : Pt k} (hb : |b| ≤ 1)
    (hu : UnitBall u) (hp : p ∈ shell k) : ‖variation b u p‖ ≤ 1 := by
  have h0 : |u p| ≤ 1 := hu.2.2 [] (Nat.zero_le _) p hp
  have h1 : ‖fun i => rot i u p‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact hu.2.2 [i] (by simp) p hp
  simp only [variation,Prod.norm_def,Real.norm_eq_abs,norm_zero,max_le_iff]
  exact ⟨hb,zero_le_one,h0,h1⟩

structure Data (P : Patch Q) (a b : α → ℝ) (u : α → Fn k) : Prop where
  pos : ∀ x, 0 < a x
  small : ∀ x, a x ≤ P.radius
  forcing : ∀ x, |b x| ≤ a x
  unit : ∀ x, UnitBall (u x)

variable {P : Patch Q} {a b : α → ℝ} {u : α → Fn k}

theorem Data.amp (h : Data P a b u) (x : α) : |a x| ≤ 1 := by
  rw [abs_of_pos (h.pos x)]
  exact (h.small x).trans P.small

theorem Data.param (h : Data P a b u) (x : α) : |b x| ≤ 1 :=
  (h.forcing x).trans ((h.small x).trans P.small)

theorem Data.increment (h : Data P a b u) :
    Increment P.K a (fun x => input (a x) (b x) (u x))
      (fun _ => center) (fun x => variation (b x) (u x)) := by
  refine ⟨P.compact,h.pos,fun _ _ => rfl,
    ⟨1,fun x _ hp => variation_bound (h.param x) (h.unit x) hp⟩,?_⟩
  intro x p hp z hz
  rw [segment_eq_image'] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  rw [input,add_sub_cancel_left]
  apply P.mem p hp
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,Real.norm_eq_abs,
    abs_of_pos (h.pos x)]
  exact (mul_le_of_le_one_left (mul_nonneg (h.pos x).le (norm_nonneg _)) ht.2).trans
    ((mul_le_of_le_one_right (h.pos x).le
      (variation_bound (h.param x) (h.unit x) hp)).trans (h.small x))

theorem Data.elliptic (h : Data P a b u) (x : α) :
    Elliptic P.radius (matrix Q (a x) (b x) (u x)) :=
  fun p hp z => (P.safe _ (h.increment.end_mem x p hp)).lower z

theorem components_center (S : Scale k α) : Components S 1 (fun _ => center) := by
  refine ⟨fun _ _ _ => by delta center; fun_prop,fun L => ?_⟩
  exact Tame.fixed (fun _ _ => by delta center; fun_prop)

theorem components_variation {S : Scale k α} (hb : ∀ x, |b x| ≤ 1) (hu : Tame S 0 u) :
    Components S 1 (fun x => variation (b x) (u x)) := by
  have hz : Components S 1 (fun _ _ => (0 : Pt k)) :=
    ⟨fun _ _ _ => contDiffAt_const,fun _ => Tame.fixed (fun _ _ => contDiffAt_const)⟩
  have hr : Components S 1 (fun x p i => rot i (u x) p) :=
    Components.pi (f := fun i => spin i u) (fun i => hu.diff i)
  exact (Components.scalar (Tame.param hb)).prod
    (hz.prod ((Components.scalar (hu.raise (d := 1) (by decide))).prod hr))

theorem Data.components {S : Scale k α} (h : Data P a b u) (hu : Tame S 0 u) :
    Components S 1 (fun x => input (a x) (b x) (u x)) := by
  have h0 := components_center S
  have h1 := components_variation h.param hu
  refine ⟨fun x p hp => (h0.sm x p hp).add ((contDiffAt_const (c := a x)).fun_smul (h1.sm x p hp)),fun L => ?_⟩
  have hh := (h0.lin L).add ((Tame.param h.amp).mul (h1.lin L)
    (a := 0) (Nat.zero_le _) le_rfl (by decide))
  have he : (fun x => L ∘ input (a x) (b x) (u x)) =
      (fun _ => L ∘ center) + (fun x _ => a x) * (fun x => L ∘ variation (b x) (u x)) := by
    funext x p
    rw [Function.comp_apply,input,map_add,map_smul]
    rfl
  rwa [he]

theorem A_entry (P : Patch Q) (i j : Spin k) :
    ∀ z ∈ P.K, ContDiffAt ℝ ∞ (fun y => Q.A y i j) z :=
  fun z hz => contDiffAt_pi.mp (contDiffAt_pi.mp (P.safe z hz).1 i) j

theorem Data.matrix {S : Scale k α} (h : Data P a b u) (hu : Tame S 0 u) (i j : Spin k) :
    Tame S 1 (fun x => matrix Q (a x) (b x) (u x) i j) :=
  (h.components hu).comp P.compact (A_entry P i j) h.increment.end_mem

end Submission.Lib.CliffordRotations
