import Submission.Lib.CliffordRotations.RotationRange

/-! # Uniform bounds for the projected fields

Subtract the value of the lower-order coefficient at the zero jet,
which vanishes on the sphere. The quotient by the amplitude is a
normalized difference with controlled derivatives.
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

theorem energy_quasi {M : α → Coeff k} {u G : α → Fn k} {c : ℝ}
    (hc : 0 < c) (ha : ∀ x, Elliptic c (M x)) (hb : ∀ x, UnitBall (u x))
    (ht : ∀ x, ∃ n, PolynomialTrace n (u x) ∧ Orthogonal n (principal (M x) (u x) + G x))
    (he : ∀ S : Scale k α, Tame S 0 u →
      (∀ i j, Tame S 1 (fun x => M x i j)) ∧ Tame S 1 G) :
    ∃ B : ℕ → ℝ, ∀ x, Energy B (u x) := by
  obtain ⟨R,hR,hR',_⟩ := scale_words u (2*k+20+1)
  let S : Scale k α := ⟨2*k+20,R,le_rfl,hR⟩
  have h0 : Tame S 0 u := fun _ => Jets.of_within (fun x => (hb x).1) (within_unit hb) hR'
  have hs x i j := ((he S h0).1 i j).base.sm x
  have hf (x : α) : smooth (principal (M x) (u x) + G x) := fun p hp =>
    (principal_sm (hs x) (hb x).1 p hp).add ((he S h0).2.base.sm x p hp)
  refine energy_of_tame hc ha hb hf ht (fun D hd => ⟨(he D hd).1,?_⟩)
  simp only [add_sub_cancel_left]
  exact (he D hd).2

theorem orthogonal_scale {f g : Fn k} {n : ℕ} {c : ℝ}
    (h : Orthogonal n f) (he : ∀ p ∈ shell k, g p = c * f p) : Orthogonal n g := by
  intro w hw
  have hz : mean (w * f) = 0 := h _ hw
  have h' : mean (w * g) = mean (c • (w * f)) := by
    apply mean_congr
    intro p hp
    rw [Pi.mul_apply,he p hp,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,mul_left_comm]
  rw [mean_scale,hz,mul_zero] at h'
  exact h'

theorem rot_scale_fun (a : ℝ) (f : Fn k) (i : Spin k) :
    rot i (a • f) = a • rot i f :=
  funext (rot_scale a f i)

theorem zero_B (hQ : Regular Q) {p : Pt k} (hp : p ∈ shell k) : Q.B (center p) = 0 := by
  have h := hQ.zero p hp
  have hz (i : Spin k) : rot i (0 : Fn k) = 0 := by
    funext x
    delta rot
    simp
  change (∑ i, ∑ j, Q.A (0,p,0,fun l => rot l (0 : Fn k) p) i j *
    rot i (rot j (0 : Fn k)) p) + Q.B (0,p,0,fun l => rot l (0 : Fn k) p) = 0 at h
  simpa only [hz,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,center] using! h

def lower (Q : Operator k) (a b : ℝ) (u : Fn k) : Fn k :=
  a⁻¹ • (Q.B ∘ input a b u - Q.B ∘ center)

theorem input_eq (a b : ℝ) (u : Fn k) (p : Pt k) :
    input a b u p = (a*b, p, (a • u) p, fun i => rot i (a • u) p) := by
  simp only [input,center,variation,Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,add_zero,
    Pi.smul_apply,rot_scale_fun,smul_eq_mul]
  rfl

theorem normalized (hQ : Regular Q) {a : ℝ} (ha : 0 < a) (b : ℝ) (u : Fn k)
    (p : Pt k) (hp : p ∈ shell k) :
    (principal (matrix Q a b u) u + lower Q a b u) p =
      a⁻¹ * applyOp Q (a*b) (a • u) p := by
  delta applyOp
  dsimp only
  rw [← input_eq]
  simp only [Pi.add_apply,principal,matrix,lower,Finset.sum_apply,Pi.mul_apply,Pi.smul_apply,
    smul_eq_mul,Pi.sub_apply,Function.comp_apply,zero_B hQ hp,sub_zero,rot_scale_fun,
    mul_add,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by field_simp

variable {P : Patch Q} {a b : α → ℝ} {u : α → Fn k}

theorem Data.projected_energy (h : Data P a b u) (hQ : Regular Q)
    (hp : ∀ x, ∃ n, Projected Q (a x) (b x) n (u x)) :
    ∃ B : ℕ → ℝ, ∀ x, Energy B (u x) := by
  refine energy_quasi (G := fun x => lower Q (a x) (b x) (u x))
    P.pos h.elliptic h.unit (fun x => ?_) ?_
  · obtain ⟨n,hn⟩ := hp x
    exact ⟨n,hn.2.1,orthogonal_scale hn.2.2 (normalized hQ (h.pos x) (b x) (u x))⟩
  · intro S hs
    exact ⟨h.matrix hs,h.increment.tame (h.components hs) (components_center S)
      (components_variation h.param hs) (fun y hy => (P.safe y hy).2.1)⟩

end Submission.Lib.CliffordRotations
