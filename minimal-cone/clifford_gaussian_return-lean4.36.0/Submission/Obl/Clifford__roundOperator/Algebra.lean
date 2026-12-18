import Mathlib
import Submission.Lib.CliffordRound

/-! Pairing with the tangential trace and completing its matrix on a redundant frame. -/
open CliffordGaussianReturn Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator


variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

abbrev Cov (ι : Type) [Fintype ι] := E ι →L[ℝ] ℝ
abbrev Endo (ι : Type) [Fintype ι] := E ι →L[ℝ] E ι

def vec : Cov ι →ₗ[ℝ] E ι where
  toFun D i := D (axis i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem expand (v : E ι) : (∑ i, v i • axis i) = v := by
  ext i
  simp [Finset.sum_apply, axis, Pi.single_apply]

theorem vec_eval (D : Cov ι) (v : E ι) : dot v (vec D) = D v := by
  conv => rhs; rw [← expand v,map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul D (v i) (axis i)).symm

omit [DecidableEq ι] in
theorem comm (x y : E ι) : dot x y = dot y x := by simp [dot_def, mul_comm]

def tr (A : Endo ι) : ℝ := ∑ i, A (axis i) i

theorem tr_comm (A B : Endo ι) : tr (A.comp B) = tr (B.comp A) := by
  have h (C : Endo ι) (v : E ι) (i : ι) : C v i = ∑ j, v j * C (axis j) i := by
    conv => lhs; rw [← expand v, map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [tr,ContinuousLinearMap.comp_apply]
  rw [Finset.sum_congr rfl fun i _ => h A (B (axis i)) i,
    Finset.sum_congr rfl fun i _ => h B (A (axis i)) i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

def pair (g : E ι) : Endo ι →ₗ[ℝ] ℝ where
  toFun A := dot g g * tr A - dot g (A g)
  map_add' A B := by
    simp only [tr,add_apply,Pi.add_apply, Finset.sum_add_distrib,dot_add_right]
    ring
  map_smul' a A := by
    simp only [tr,smul_apply,Pi.smul_apply,smul_eq_mul,dot_right,RingHom.id_apply,← Finset.mul_sum]
    ring

def rank (v : E ι) : Cov ι →ₗ[ℝ] Endo ι where
  toFun D := D.smulRight v
  map_add' A B := by ext x i; simp [add_mul]
  map_smul' a A := by ext x i; simp [mul_assoc]

theorem pair_rank (g : E ι) (D : Cov ι) (v : E ι) :
    pair g (rank v D) = dot g g * dot v (vec D) - D g * dot g v := by
  have h : tr (rank v D) = dot v (vec D) := by
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  change dot g g * tr (rank v D) - dot g (D g • v) = _
  rw [h,dot_right]

def symb (g : E ι) (r : ℝ) (L : σ → Cov ι) (i j : σ) :=
  pair g (rank (r • vec (L j)) (L i))

def rel (L : σ → Cov ι) (K : σ → E ι) (m i : σ) := axis m i - L i (K m)

def completion (L : σ → Cov ι) (K : σ → E ι) (i j : σ) :=
  ∑ m, rel L K m i * rel L K m j

omit [DecidableEq ι] in
theorem completion_null (L : σ → Cov ι) (K : σ → E ι) (M : σ → σ → ℝ)
    (h : ∀ m j, (∑ i, M i j * L i (K m)) = M m j) :
    (∑ i, ∑ j, completion L K i j * M i j) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  simp only [completion,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m _
  have he : (∑ i, rel L K m i * M i j) = 0 := by
    simp only [rel,sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (fun i _ => mul_comm (L i (K m)) (M i j)),h]
    simp [axis,Pi.single_apply]
  rw [Finset.sum_congr rfl fun i _ =>
    show rel L K m i * rel L K m j * M i j = rel L K m j * (rel L K m i * M i j) by ring,
    ← Finset.mul_sum,he,mul_zero]

omit [DecidableEq ι] in
theorem completion_sum (L : σ → Cov ι) (K : σ → E ι) (z : E σ) :
    (∑ i, ∑ j, completion L K i j * z i * z j) =
      ∑ m, (z m - (∑ i, z i • L i) (K m)) ^ 2 := by
  have he (m : σ) : z m - (∑ i, z i • L i) (K m) = ∑ i, rel L K m i * z i := by
    simp only [rel,sub_mul,Finset.sum_sub_distrib,sum_apply,
      smul_apply, smul_eq_mul]
    simp [axis,Pi.single_apply,mul_comm]
  simp only [he, sq, completion, Finset.sum_mul, Finset.mul_sum]
  conv => lhs; enter [2,i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq σ] in
theorem symb_sum (g : E ι) (r : ℝ) (L : σ → Cov ι) (z : E σ) :
    (∑ i, ∑ j, symb g r L i j * z i * z j) =
      let D := ∑ i, z i • L i
      r * (dot g g * dot (vec D) (vec D) - D g * D g) := by
  let D := ∑ i, z i • L i
  have h (j : σ) : (∑ i, symb g r L i j * z i * z j) =
      z j * pair g (rank (r • vec (L j)) D) := by
    simp only [D,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,symb]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_comm,Finset.sum_congr rfl fun j _ => h j]
  have he : (∑ j, z j • rank (r • vec (L j)) D) = rank (r • vec D) D := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [sum_apply,smul_apply]
    change ∑ j, z j • (D v • r • vec (L j)) = D v • r • vec D
    conv => rhs; rw [show vec D = ∑ j, z j • vec (L j) by simp [D], Finset.smul_sum,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [smul_smul]; ring_nf
  change _ = r * (dot g g * dot (vec D) (vec D) - D g * D g)
  have e := congrArg (pair g) he
  simp only [map_sum,map_smul,smul_eq_mul] at e
  rw [e,pair_rank,dot_left,dot_right,vec_eval D g]
  ring

theorem positive_matrix (g : E ι) (r : ℝ) (L : σ → Cov ι) (K : σ → E ι)
    (hg : g ≠ 0) (hr : 0 < r) (hk : ∀ i, dot (K i) g = 0)
    (z : E σ) (hz : z ≠ 0) :
    0 < ∑ i, ∑ j, (symb g r L i j + completion L K i j) * z i * z j := by
  simp only [add_mul,Finset.sum_add_distrib]
  rw [symb_sum,completion_sum]
  let D := ∑ i, z i • L i
  let u := dot g g • vec D - D g • g
  have gg := (dot_nonneg g).lt_of_ne (Ne.symm (mt (dot_eq_zero _).mp hg))
  have ds (x y w : E ι) : dot x (y-w) = dot x y - dot x w := by
    simp [dot_def,mul_sub,Finset.sum_sub_distrib]
  have hu : dot u u = dot g g * (dot g g * dot (vec D) (vec D) - D g * D g) := by
    unfold u
    rw [ds,dot_right,dot_right,comm _ (vec D),comm (_ - _) g,ds,ds,
      dot_right,dot_right,dot_right,dot_right,comm (vec D) g,vec_eval D g]
    ring
  have h₁ := nonneg_of_mul_nonneg_right (hu ▸ dot_nonneg u :
    0 ≤ dot g g * (dot g g * dot (vec D) (vec D) - D g * D g)) gg
  have h₂ : 0 ≤ ∑ m, (z m - D (K m)) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_contra! h
  change r * (dot g g * dot (vec D) (vec D) - D g * D g) + (∑ m, (z m - D (K m)) ^ 2) ≤ 0 at h
  have hh := mul_nonneg hr.le h₁
  have h₀ := (mul_eq_zero.mp (le_antisymm (le_of_add_le_of_nonneg_left h h₂) hh)).resolve_left hr.ne'
  have uz := (dot_eq_zero u).mp (by rw [hu,h₀,mul_zero])
  have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => sq_nonneg (z m - D (K m)))).mp
    (le_antisymm (le_of_add_le_of_nonneg_right h hh) h₂)
  apply hz
  funext i
  have he : dot (K i) u = 0 := by rw [uz]; simp [dot_def]
  unfold u at he
  rw [ds,dot_right,dot_right,vec_eval,hk,mul_zero,sub_zero] at he
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (hs i (Finset.mem_univ i)))).trans
    ((mul_eq_zero.mp he).resolve_left gg.ne')

