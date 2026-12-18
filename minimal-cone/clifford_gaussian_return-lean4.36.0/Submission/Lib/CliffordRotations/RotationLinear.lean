import Submission.Lib.CliffordRotations.RotationProjected

/-! # The linearized equation and projected tests

After bounding the base solution at every order, its second
derivatives act as smooth coefficients in the linearization.
-/

open CliffordGaussianReturn MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal
set_option autoImplicit false
noncomputable section

namespace Submission.Lib.CliffordRotations
open Submission.Lib.CliffordSobolev.Angular hiding word
open Submission.Lib.CliffordRound (word Spin Fn Pt shell Energy PolynomialTrace Orthogonal Smooth UnitBall)

variable {k : ℕ} {α : Type*}
open Submission.Lib.CliffordRound (Args Operator Regular applyOp linear Projected Test Edge avg)
open Submission.Lib.CliffordProfile (dot_def dot_nonneg dot_eq_zero)
variable {Q : Operator k}

variable {u v : Fn k} {p : Pt k}

theorem smooth_scale (a : ℝ) (hu : smooth u) : smooth (a • u) :=
  fun x hx => (contDiffAt_const (c := a)).smul (hu x hx)

theorem rot_affine (hu : smooth u) (hv : smooth v) (a t : ℝ)
    (i : Spin k) (hp : p ∈ shell k) :
    rot i (a • u + t • v) p = a * rot i u p + t * rot i v p := by
  rw [rot_add (smooth_scale a hu) (smooth_scale t hv) i hp,rot_scale,rot_scale]

theorem rot_affine_two (hu : smooth u) (hv : smooth v) (a t : ℝ)
    (i j : Spin k) (hp : p ∈ shell k) :
    rot i (rot j (a • u + t • v)) p = a * rot i (rot j u) p + t * rot i (rot j v) p := by
  rw [← rot_affine (hu.rot j) (hv.rot j) a t i hp]
  have hs : smooth (a • u + t • v) :=
    fun x hx => (smooth_scale a hu x hx).add (smooth_scale t hv x hx)
  have ht : smooth (a • rot j u + t • rot j v) :=
    fun x hx => (smooth_scale a (hu.rot j) x hx).add (smooth_scale t (hv.rot j) x hx)
  exact rot_congr (hs.rot j) ht (fun _ hy => rot_affine hu hv a t j hy) i hp

theorem affine_input (hu : smooth u) (hv : smooth v) (a b t : ℝ) (hp : p ∈ shell k) :
    (a*b,p,(a • u + t • v) p,fun i => rot i (a • u + t • v) p) =
      input a b u p + t • variation 0 v p := by
  rw [input_eq]
  simp only [variation,Prod.smul_mk,Prod.mk_add_mk,smul_zero,mul_zero,add_zero,Pi.smul_apply,
    smul_eq_mul,Pi.add_apply,rot_affine hu hv a t _ hp,rot_scale]
  rfl

def along (G : Args k → ℝ) (a b : ℝ) (u v : Fn k) (p : Pt k) : ℝ :=
  fderiv ℝ G (input a b u p) (variation 0 v p)

def entry (Q : Operator k) (i j : Spin k) (z : Args k) : ℝ := Q.A z i j

def drift (Q : Operator k) (a b : ℝ) (u v : Fn k) : Fn k :=
  (∑ i, ∑ j, along (entry Q i j) a b u v * (a • rot i (rot j u))) + along Q.B a b u v

theorem line_deriv {G : Args k → ℝ} {y : Args k} (h : ContDiffAt ℝ ∞ G y) (z : Args k) :
    HasDerivAt (fun t : ℝ => G (y + t • z)) (fderiv ℝ G y z) 0 := by
  have ht : HasDerivAt (fun t : ℝ => y + t • z) z 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const z).const_add y)
  have hd : HasFDerivAt G (fderiv ℝ G y) (y + (0:ℝ) • z) := by
    rw [zero_smul,add_zero]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  exact hd.comp_hasDerivAt (f := fun t : ℝ => y + t • z) 0 ht

theorem linear_eq (hu : smooth u) (hv : smooth v) (a b : ℝ) (hp : p ∈ shell k)
    {P : Patch Q} (h : input a b u p ∈ P.K) :
    linear Q (a*b) (a • u) v p =
      (principal (matrix Q a b u) v + drift Q a b u v) p := by
  let y := input a b u p
  let z := variation 0 v p
  have hr (i j : Spin k) : HasDerivAt
      (fun t : ℝ => a * rot i (rot j u) p + t * rot i (rot j v) p)
      (rot i (rot j v) p) 0 := by
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const
      (rot i (rot j v) p)).const_add (a * rot i (rot j u) p))
  have hA (i j : Spin k) := line_deriv (G := entry Q i j) (A_entry P i j y h) z
  have hB := line_deriv (P.safe y h).2.1 z
  have ht := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hA i j).fun_mul (hr i j))).fun_add hB
  have he : (fun t : ℝ => applyOp Q (a*b) (a • u + t • v) p) =ᶠ[𝓝 0]
      fun t => (∑ i, ∑ j, entry Q i j (y + t • z) *
        (a * rot i (rot j u) p + t * rot i (rot j v) p)) + Q.B (y + t • z) := by
    refine Eventually.of_forall fun t => ?_
    delta applyOp
    dsimp only
    rw [affine_input hu hv a b t hp]
    simp only [rot_affine_two hu hv a t _ _ hp]
    rfl
  delta linear
  rw [(ht.congr_of_eventuallyEq he).deriv]
  simp only [zero_smul,add_zero,zero_mul,principal,matrix,drift,along,entry,y,z,Pi.add_apply,
    Finset.sum_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  ring


section Families

variable {P : Patch Q} {a b : α → ℝ} {U V : α → Fn k} {S : Scale k α}
  {M : ℕ → ℝ}

theorem within_energy (he : ∀ x, Energy M (U x)) (m : ℕ) : Within m 1 U := by
  obtain ⟨C,hC⟩ := ((Set.finite_Iic m).image M).bddAbove
  refine ⟨C,fun x I hi => ?_⟩
  rw [Pi.one_apply,one_pow,mul_one]
  exact (he x I).trans (hC (Set.mem_image_of_mem M hi))

theorem energy_tame (hs : ∀ x, smooth (U x)) (he : ∀ x, Energy M (U x))
    (J : List (Spin k)) : Tame S 0 (fun x => word J (U x)) := by
  intro n I _
  have h := within_low hs (within_energy he ((I++J).length + (k+4))) (I++J) le_rfl
  simp only [word_append] at h
  exact Bound.of_sup (fun x => smooth_word (smooth_word (hs x) J) I) h

theorem Data.along {G : Args k → ℝ} (h : Data P a b U)
    (hu : Tame S 0 U) (hv : Tame S 0 V) (hb : ∀ x, UnitBall (V x))
    (hg : ∀ y ∈ P.K, ContDiffAt ℝ ∞ G y) :
    Tame S 1 (fun x => along G (a x) (b x) (U x) (V x)) := by
  have hc := (h.components hu).prod
    (components_variation (b := fun _ => 0) (fun _ => by norm_num) hv)
  let L := Metric.closedBall (0 : Args k) 1
  let D := fun y : Args k × Args k => fderiv ℝ G y.1 y.2
  have hd : ∀ z ∈ P.K ×ˢ L, ContDiffAt ℝ ∞ D z := by
    intro z hz
    have hh : ContDiffAt ℝ ∞ (fderiv ℝ G) z.1 :=
      (hg z.1 hz.1).fderiv_right (by simp)
    exact (hh.comp z contDiffAt_fst).clm_apply contDiffAt_snd
  refine hc.comp (P.compact.prod (isCompact_closedBall _ _)) hd ?_
  intro x p hp
  refine ⟨h.increment.end_mem x p hp,?_⟩
  change variation 0 (V x) p ∈ L
  rw [Metric.mem_closedBall,dist_zero_right]
  exact variation_bound (by norm_num) (hb x) hp

theorem Data.drift (h : Data P a b U) (he : ∀ x, Energy M (U x))
    (hv : Tame S 0 V) (hb : ∀ x, UnitBall (V x)) :
    Tame S 1 (fun x => drift Q (a x) (b x) (U x) (V x)) := by
  have hs (x : α) : smooth (U x) := (h.unit x).1
  have hu : Tame S 0 U := energy_tame hs he []
  have ha : Tame S 0 (fun x _ => a x) := Tame.param h.amp
  have ht (i j : Spin k) := (h.along hu hv hb (A_entry P i j)).mul
    (ha.mul (energy_tame hs he [i,j]) (d := 0) le_rfl le_rfl (by decide))
    (d := 1) le_rfl (by decide) (by decide)
  have hsum := Tame.sum (fun i => Tame.sum (ht i))
  have hz := h.along hu hv hb (G := Q.B) (fun y hy => (P.safe y hy).2.1)
  have hh := hsum.add hz
  have eq : (fun x => CliffordRotations.drift Q (a x) (b x) (U x) (V x)) =
      (∑ i, ∑ j, (fun x => CliffordRotations.along (entry Q i j) (a x) (b x) (U x) (V x)) *
        ((fun x _ => a x) * (fun x => word [i,j] (U x)))) +
        (fun x => CliffordRotations.along Q.B (a x) (b x) (U x) (V x)) := by
    funext x
    rw [Pi.add_apply,Finset.sum_apply]
    simp only [Finset.sum_apply,Pi.mul_apply,CliffordRotations.drift]
    rfl
  rw [eq]
  exact hh

theorem Data.linear_energy (h : Data P a b U) (he : ∀ x, Energy M (U x))
    (hv : ∀ x, UnitBall (V x)) (ht : ∀ x, ∃ n, PolynomialTrace n (V x) ∧
      Orthogonal n (linear Q (a x * b x) (a x • U x) (V x))) :
    ∃ B : ℕ → ℝ, ∀ x, Energy B (V x) := by
  refine energy_quasi (G := fun x => CliffordRotations.drift Q (a x) (b x) (U x) (V x))
    P.pos h.elliptic hv (fun x => ?_) ?_
  · obtain ⟨n,hn,ho⟩ := ht x
    refine ⟨n,hn,orthogonal_scale (c := 1) ho ?_⟩
    intro p hp
    rw [one_mul,linear_eq (h.unit x).1 (hv x).1 _ _ hp (h.increment.end_mem x p hp)]
  · intro D hd
    have hu : Tame D 0 U := energy_tame (fun x => (h.unit x).1) he []
    exact ⟨h.matrix hu,h.drift he hd hv⟩

end Families
end Submission.Lib.CliffordRotations
