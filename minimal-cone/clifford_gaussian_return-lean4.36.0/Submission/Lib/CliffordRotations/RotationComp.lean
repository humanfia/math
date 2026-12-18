import Submission.Lib.CliffordRotations.RotationComm

/-! # Composition of rotational estimates with smooth maps

For any finite-dimensional target, estimate all scalar components.
Decompose the chain rule in a fixed basis and apply the derivative
counting rule for products at each step.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev.Angular hiding word
open Submission.Lib.CliffordRound (word Spin Fn Pt shell Energy PolynomialTrace Orthogonal Smooth UnitBall)

variable {k : ℕ} {α : Type*}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {S : Scale k α} {d : ℕ} {u : α → Pt k → V} {v : α → Pt k → W}

structure Components (S : Scale k α) (d : ℕ) (u : α → Pt k → V) : Prop where
  sm : ∀ x p, p ∈ shell k → ContDiffAt ℝ ∞ (u x) p
  lin : ∀ L : V →L[ℝ] ℝ, Tame S d (fun x => L ∘ u x)

theorem shell_compact (k : ℕ) : IsCompact (shell k) := by
  refine band_compact.of_isClosed_subset
    (isClosed_eq dotCont.continuous continuous_const) ?_
  intro x hx
  change dot x x = 1 at hx
  exact ⟨hx.ge,by rw [hx]; norm_num⟩

theorem Tame.fixed {f : Fn k} (hf : smooth f) : Tame S d (fun _ => f) := by
  intro n I _
  have hs := smooth_word hf I
  have ht : ContinuousOn (Submission.Lib.CliffordRound.word I f) (shell k) := fun p hp =>
    (hs p hp).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (shell_compact k).exists_bound_of_continuousOn ht
  exact Bound.of_sup (fun _ => hs) ⟨C,fun _ p hp => by simpa [Real.norm_eq_abs] using hC p hp⟩

theorem Tame.param {c : α → ℝ} {C : ℝ} (h : ∀ x, |c x| ≤ C) :
    Tame S d (fun x _ => c x) := by
  intro n
  have hb : Bound S d (fun x _ => c x) :=
    Bound.of_sup (fun _ _ _ => contDiffAt_const) ⟨C,fun x _ _ => h x⟩
  cases n with
  | zero => exact Jets.zero_order hb
  | succ n =>
    refine Jets.step hb (fun i => ?_)
    have he : spin i (fun x _ => c x) = 0 := by
      funext x p
      delta spin rot
      simp
    rw [he]
    exact Jets.const S n _ 0

theorem Components.id (S : Scale k α) (d : ℕ) :
    Components S d (fun _ => _root_.id : α → Pt k → Pt k) :=
  ⟨fun _ _ _ => contDiffAt_id,fun L => Tame.fixed (fun _ _ => L.contDiff.contDiffAt)⟩

theorem Components.scalar {f : α → Fn k} (hf : Tame S d f) : Components S d f := by
  refine ⟨hf.base.sm,fun L => ?_⟩
  have he : (fun x => L ∘ f x) = L 1 • f := by
    funext x p
    change L (f x p) = L 1 * f x p
    conv_lhs => rw [← mul_one (f x p),← smul_eq_mul,map_smul,smul_eq_mul]
    exact mul_comm _ _
  rw [he]
  exact hf.smul _

theorem Components.prod (hu : Components S d u) (hv : Components S d v) :
    Components S d (fun x p => (u x p, v x p)) := by
  refine ⟨fun x p hp => (hu.sm x p hp).prodMk (hv.sm x p hp),fun L => ?_⟩
  have h := (hu.lin (L.comp (ContinuousLinearMap.inl ℝ V W))).add
    (hv.lin (L.comp (ContinuousLinearMap.inr ℝ V W)))
  refine h.congr (fun x p hp => L.contDiff.contDiffAt.comp p
    ((hu.sm x p hp).prodMk (hv.sm x p hp))) ?_
  intro x p _
  change L (u x p,0) + L (0,v x p) = L (u x p,v x p)
  rw [← map_add]
  simp

theorem Components.pi {ι : Type} [Fintype ι] {f : ι → α → Fn k}
    (hf : ∀ i, Tame S d (f i)) :
    Components S d (fun x p i => f i x p) := by
  classical
  have hs x p (hp : p ∈ shell k) : ContDiffAt ℝ ∞ (fun p i => f i x p) p :=
    contDiffAt_pi.mpr (fun i => (hf i).base.sm x p hp)
  refine ⟨hs,fun L => ?_⟩
  let e := ContinuousLinearMap.single ℝ (fun _ : ι => ℝ)
  have h := Tame.sum (fun i => (Components.scalar (hf i)).lin (L.comp (e i)))
  refine h.congr (fun x p hp => L.contDiff.contDiffAt.comp p (hs x p hp)) ?_
  intro x p _
  simp only [Finset.sum_apply,Function.comp_apply,ContinuousLinearMap.comp_apply]
  rw [← map_sum]
  exact congrArg L (Finset.univ_sum_single (fun i => f i x p))


open Module
variable [FiniteDimensional ℝ V] {K : Set V} {B : V → ℝ}

def coord (i : Fin (finrank ℝ V)) : V →L[ℝ] ℝ :=
  ((finBasis ℝ V).coord i).toContinuousLinearMap

def partialB (i : Fin (finrank ℝ V)) (B : V → ℝ) (z : V) :=
  fderiv ℝ B z (finBasis ℝ V i)

theorem partialB_smooth (h : ∀ z ∈ K, ContDiffAt ℝ ∞ B z)
    (i : Fin (finrank ℝ V)) : ∀ z ∈ K, ContDiffAt ℝ ∞ (partialB i B) z :=
  fun z hz => ((h z hz).fderiv_right (by simp)).clm_apply contDiffAt_const

theorem rot_chain {w : Pt k → V} {p : Pt k} (hw : ContDiffAt ℝ ∞ w p)
    (h : ContDiffAt ℝ ∞ B (w p)) (l : Spin k) :
    rot l (B ∘ w) p =
      ∑ i, partialB i B (w p) * rot l ((coord i) ∘ w) p := by
  have hd := hw.differentiableAt (by simp)
  delta rot
  rw [fderiv_comp p (h.differentiableAt (by simp)) hd,ContinuousLinearMap.comp_apply]
  let z := fderiv ℝ w p (turn l p)
  calc
    _ = fderiv ℝ B (w p) (∑ i, (finBasis ℝ V).repr z i • finBasis ℝ V i) := by
      rw [Basis.sum_repr]
    _ = _ := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul,smul_eq_mul,mul_comm,fderiv_comp p (coord i).differentiableAt hd,
        (coord i).fderiv]
      rfl

omit [FiniteDimensional ℝ V] in
theorem compose_bound (hu : Components S 1 u) (hk : IsCompact K)
    (h : ∀ z ∈ K, ContDiffAt ℝ ∞ B z)
    (hm : ∀ x p, p ∈ shell k → u x p ∈ K) :
    Bound S 1 (fun x => B ∘ u x) := by
  have hh : ContinuousOn B K := fun z hz => (h z hz).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hh
  refine Bound.of_sup (fun x p hp => (h _ (hm x p hp)).comp p (hu.sm x p hp)) ⟨C,?_⟩
  intro x p hp
  simpa [Real.norm_eq_abs] using hC _ (hm x p hp)

theorem Components.comp (hu : Components S 1 u) (hk : IsCompact K)
    (h : ∀ z ∈ K, ContDiffAt ℝ ∞ B z)
    (hm : ∀ x p, p ∈ shell k → u x p ∈ K) :
    Tame S 1 (fun x => B ∘ u x) := by
  intro n
  induction n generalizing B with
  | zero => exact Jets.zero_order (compose_bound hu hk h hm)
  | succ n ih =>
    have hb := compose_bound hu hk h hm
    refine Jets.step hb fun l => ?_
    have hj (i : Fin (finrank ℝ V)) := (ih (partialB_smooth h i)).mul
      (((hu.lin (coord i)) (n+1)).spin l) (d := 2) (by decide) le_rfl (by decide)
    refine (Jets.sum Finset.univ hj).congr (fun x => (hb.sm x).rot l) ?_
    intro x p hp
    simp only [Finset.sum_apply,Pi.mul_apply,Function.comp_apply,spin]
    exact (rot_chain (hu.sm x p hp) (h _ (hm x p hp)) l).symm


variable {z w : α → Pt k → V} {r : α → ℝ}

theorem rot_scale (c : ℝ) (f : Fn k) (i : Spin k) (p : Pt k) :
    rot i (c • f) p = c * rot i f p := by
  delta rot
  rw [fderiv_const_smul_field]
  rfl

def quotient (B : V → ℝ) (r : α → ℝ) (u z : α → Pt k → V) (x : α) : Fn k :=
  (r x)⁻¹ • (B ∘ u x - B ∘ z x)

/-- The increment stays bounded after dividing by the small parameter.
The compact set only needs to contain the relevant line segments. -/
structure Increment (K : Set V) (r : α → ℝ) (u z w : α → Pt k → V) : Prop where
  compact : IsCompact K
  pos : ∀ x, 0 < r x
  shift : ∀ x p, u x p = z x p + r x • w x p
  size : ∃ D : ℝ, ∀ x p, p ∈ shell k → ‖w x p‖ ≤ D
  seg : ∀ x p, p ∈ shell k → segment ℝ (z x p) (u x p) ⊆ K

omit [FiniteDimensional ℝ V] in
theorem Increment.end_mem (H : Increment K r u z w) (x : α) (p : Pt k) (hp : p ∈ shell k) :
    u x p ∈ K := H.seg x p hp (right_mem_segment _ _ _)

omit [FiniteDimensional ℝ V] in
theorem Increment.start_mem (H : Increment K r u z w) (x : α) (p : Pt k) (hp : p ∈ shell k) :
    z x p ∈ K := H.seg x p hp (left_mem_segment _ _ _)

omit [FiniteDimensional ℝ V] in
theorem Increment.bound (H : Increment K r u z w) (hu : Components S 1 u) (hz : Components S 1 z)
    (h : ∀ y ∈ K, ContDiffAt ℝ ∞ B y) : Bound S 1 (quotient B r u z) := by
  have hc : ContinuousOn (fderiv ℝ B) K :=
    fun y hy => ((h y hy).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := H.compact.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := H.size
  have ha := compose_bound hu H.compact h H.end_mem
  have hb := compose_bound hz H.compact h H.start_mem
  refine Bound.of_sup (fun x p hp => contDiffAt_const.smul
    ((ha.sm x p hp).sub (hb.sm x p hp))) ⟨|C| * D,fun x p hp => ?_⟩
  have hr := H.pos x
  have he := (convex_segment (𝕜 := ℝ) (z x p) (u x p)).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (h y (H.seg x p hp hy)).differentiableAt (by simp))
    (fun y hy => (hC y (H.seg x p hp hy)).trans (le_abs_self C))
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rw [show u x p - z x p = r x • w x p by rw [H.shift,add_sub_cancel_left],norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hr] at he
  simp only [quotient,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Function.comp_apply,
    abs_mul,abs_inv,abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr,mul_left_comm]
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hD x p hp) hr.le) (abs_nonneg _))


omit [FiniteDimensional ℝ V] in
theorem Increment.rot_lin (H : Increment K r u z w) (hz : Components S 1 z)
    (hw : Components S 1 w) (L : V →L[ℝ] ℝ) (l : Spin k) (x : α)
    {p : Pt k} (hp : p ∈ shell k) :
    rot l (L ∘ u x) p = rot l (L ∘ z x) p + r x * rot l (L ∘ w x) p := by
  have he : L ∘ u x = L ∘ z x + r x • (L ∘ w x) := by
    funext y
    rw [Function.comp_apply,H.shift,map_add,map_smul]
    rfl
  have hr : smooth (r x • (L ∘ w x)) :=
    fun y hy => contDiffAt_const.smul ((hw.lin L).base.sm x y hy)
  rw [he,rot_add ((hz.lin L).base.sm x) hr l hp,rot_scale]

theorem Increment.rot_quotient (H : Increment K r u z w) (hu : Components S 1 u)
    (hz : Components S 1 z) (hw : Components S 1 w)
    (h : ∀ y ∈ K, ContDiffAt ℝ ∞ B y) (l : Spin k) (x : α)
    {p : Pt k} (hp : p ∈ shell k) :
    rot l (quotient B r u z x) p = ∑ i,
      (quotient (partialB i B) r u z x p * rot l (coord i ∘ u x) p +
        partialB i B (z x p) * rot l (coord i ∘ w x) p) := by
  have hr := (H.pos x).ne'
  have ha := (compose_bound hu H.compact h H.end_mem).sm x
  have hb := (compose_bound hz H.compact h H.start_mem).sm x
  rw [quotient,rot_scale,rot_sub ha hb l hp,rot_chain (hu.sm x p hp) (h _ (H.end_mem x p hp)),
    rot_chain (hz.sm x p hp) (h _ (H.start_mem x p hp)),← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [H.rot_lin hz hw (coord i) l x hp]
  simp only [quotient,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Function.comp_apply]
  field_simp
  ring

theorem Increment.tame (H : Increment K r u z w) (hu : Components S 1 u)
    (hz : Components S 1 z) (hw : Components S 1 w)
    (h : ∀ y ∈ K, ContDiffAt ℝ ∞ B y) : Tame S 1 (quotient B r u z) := by
  intro n
  induction n generalizing B with
  | zero => exact Jets.zero_order (H.bound hu hz h)
  | succ n ih =>
    have hb := H.bound hu hz h
    refine Jets.step hb fun l => ?_
    have ht (i : Fin (finrank ℝ V)) :=
      ((ih (partialB_smooth h i)).mul (((hu.lin (coord i)) (n+1)).spin l)
        (d := 2) (by decide) le_rfl (by decide)).add
        ((hz.comp H.compact (partialB_smooth h i) H.start_mem n).mul
          (((hw.lin (coord i)) (n+1)).spin l) (by decide) le_rfl (by decide))
    refine (Jets.sum Finset.univ ht).congr (fun x => (hb.sm x).rot l) ?_
    intro x p hp
    simp only [Finset.sum_apply,Pi.mul_apply,Pi.add_apply,Function.comp_apply,spin]
    exact (H.rot_quotient hu hz hw h l x hp).symm

end Submission.Lib.CliffordRotations
