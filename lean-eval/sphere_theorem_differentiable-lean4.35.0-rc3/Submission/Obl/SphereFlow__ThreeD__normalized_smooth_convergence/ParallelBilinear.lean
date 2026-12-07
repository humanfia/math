import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IteratedCovariant

/-! Parallel bilinear tensor operations and their derivative lifts. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ μ ν : Type u} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

def arrayBilinear (C : ν → κ → μ → R) (u : κ → R) (v : μ → R) (c : ν) : R :=
  ∑ a, ∑ b, C c a b * u a * v b

theorem arrayBilinear_add_left (C : ν → κ → μ → R) (u w : κ → R) (v : μ → R) :
    arrayBilinear C (u+w) v = arrayBilinear C u v + arrayBilinear C w v := by
  funext c
  simp only [arrayBilinear, Pi.add_apply, mul_add, add_mul, sum_add_distrib]

theorem arrayBilinear_sub_left (C : ν → κ → μ → R) (u w : κ → R) (v : μ → R) :
    arrayBilinear C (u-w) v = arrayBilinear C u v - arrayBilinear C w v := by
  funext c
  simp only [arrayBilinear, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem arrayBilinear_smul_left (C : ν → κ → μ → R) (f : R) (u : κ → R) (v : μ → R) :
    arrayBilinear C (f • u) v = f • arrayBilinear C u v := by
  funext c
  simp only [arrayBilinear, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem arrayBilinear_sum_left {η : Type*} [Fintype η]
    (C : ν → κ → μ → R) (u : η → κ → R) (v : μ → R) :
    arrayBilinear C (∑ i, u i) v = ∑ i, arrayBilinear C (u i) v := by
  funext c
  simp only [arrayBilinear, Finset.sum_apply, mul_sum, sum_mul]
  calc
    _ = ∑ a, ∑ i, ∑ b, C c a b * u i a * v b :=
      sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm

theorem arrayBilinear_flip (C : ν → κ → μ → R) (u : κ → R) (v : μ → R) :
    arrayBilinear (fun c b a => C c a b) v u = arrayBilinear C u v := by
  funext c
  unfold arrayBilinear
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- A bilinear operation is parallel when it satisfies the covariant product rule. -/
def IsParallelBilinear (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (B : ι → μ → μ → R) (D : ι → ν → ν → R)
    (C : ν → κ → μ → R) : Prop :=
  ∀ i u v, bundleD d D i (arrayBilinear C u v) =
    arrayBilinear C (bundleD d A i u) v + arrayBilinear C u (bundleD d B i v)

theorem IsParallelBilinear.flip
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {C : ν → κ → μ → R}
    (hC : IsParallelBilinear d A B D C) :
    IsParallelBilinear d B A D (fun c b a => C c a b) := by
  intro i v u
  simp only [arrayBilinear_flip]
  rw [hC i u v, add_comm]

open Classical in
noncomputable def bilinearLiftLeft (C : ν → κ → μ → R) (p : ι × ν) (q : ι × κ) (b : μ) : R :=
  if p.1 = q.1 then C p.2 q.2 b else 0

theorem bilinearLiftLeft_apply (C : ν → κ → μ → R) (u : (ι × κ) → R) (v : μ → R)
    (i : ι) (c : ν) :
    arrayBilinear (bilinearLiftLeft C) u v (i,c) = arrayBilinear C (fun a => u (i,a)) v c := by
  classical
  simp only [arrayBilinear, bilinearLiftLeft, Fintype.sum_prod_type, ite_mul,
    zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]

theorem IsParallelBilinear.liftLeft
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {C : ν → κ → μ → R}
    (hC : IsParallelBilinear d A B D C) (Γ : ι → ι → ι → R) :
    IsParallelBilinear d (prolongedConnection A Γ) B (prolongedConnection D Γ)
      (bilinearLiftLeft C) := by
  intro i u v
  have hl : arrayBilinear (bilinearLiftLeft C) u v =
      Function.uncurry (fun m => arrayBilinear C (fun a => u (m,a)) v) := by
    funext ⟨m,c⟩
    exact bilinearLiftLeft_apply C u v m c
  funext ⟨m,c⟩
  rw [hl, bundleD_prolonged]
  have hd : (fun a => bundleD d (prolongedConnection A Γ) i u (m,a)) =
      bundleD d A i (fun a => u (m,a)) - ∑ n, Γ n i m • (fun a => u (n,a)) := by
    funext a
    exact bundleD_prolonged d A Γ i (fun n a => u (n,a)) m a
  simp only [Pi.add_apply, bilinearLiftLeft_apply, hd, arrayBilinear_sub_left,
    arrayBilinear_sum_left, arrayBilinear_smul_left]
  change (bundleD d D i (arrayBilinear C (fun a => u (m,a)) v) -
      ∑ n, Γ n i m • arrayBilinear C (fun a => u (n,a)) v) c = _
  rw [hC i (fun a => u (m,a)) v]
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  module

noncomputable def bilinearLiftRight (C : ν → κ → μ → R) (p : ι × ν) (a : κ) (q : ι × μ) : R :=
  bilinearLiftLeft (fun c b a => C c a b) p q a

theorem bilinearLiftRight_apply (C : ν → κ → μ → R) (u : κ → R) (v : (ι × μ) → R)
    (i : ι) (c : ν) :
    arrayBilinear (bilinearLiftRight C) u v (i,c) = arrayBilinear C u (fun b => v (i,b)) c := by
  rw [show bilinearLiftRight C = (fun p a q => bilinearLiftLeft (fun c b a => C c a b) p q a)
    from rfl, arrayBilinear_flip, bilinearLiftLeft_apply, arrayBilinear_flip]

theorem IsParallelBilinear.liftRight
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {C : ν → κ → μ → R}
    (hC : IsParallelBilinear d A B D C) (Γ : ι → ι → ι → R) :
    IsParallelBilinear d A (prolongedConnection B Γ) (prolongedConnection D Γ)
      (bilinearLiftRight C) :=
  (hC.flip.liftLeft Γ).flip

theorem parallelBilinear_derivative
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {C : ν → κ → μ → R}
    (hC : IsParallelBilinear d A B D C) (u : κ → R) (v : μ → R) :
    (fun p : ι × ν => bundleD d D p.1 (arrayBilinear C u v) p.2) =
      arrayBilinear (bilinearLiftLeft C) (fun p => bundleD d A p.1 u p.2) v +
        arrayBilinear (bilinearLiftRight C) u (fun p => bundleD d B p.1 v p.2) := by
  funext ⟨i,c⟩
  simp only [Pi.add_apply, bilinearLiftLeft_apply, bilinearLiftRight_apply]
  exact congrFun (hC i u v) c

theorem abs_arrayBilinear_le (φ : R →ₐ[ℝ] ℝ)
    (C : ν → κ → μ → R) (u : κ → R) (v : μ → R) {K U V : ℝ}
    (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hC : ∀ c a b, |φ (C c a b)| ≤ K)
    (hu : ∀ a, |φ (u a)| ≤ U) (hv : ∀ b, |φ (v b)| ≤ V) (c : ν) :
    |φ (arrayBilinear C u v c)| ≤ (Fintype.card κ : ℝ)*(Fintype.card μ : ℝ)*K*U*V := by
  simp only [arrayBilinear, map_sum, map_mul]
  have hh := abs_sum_le_card_bound
    (fun p : κ × μ => φ (C c p.1 p.2) * φ (u p.1) * φ (v p.2)) (K*U*V) (fun p => by
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (hC c p.1 p.2) (hu p.1) (abs_nonneg _) hK)
        (hv p.2) (abs_nonneg _) (mul_nonneg hK hU))
  simpa only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, mul_assoc] using hh

/-- A parallel operation with a uniform coefficient bound on the evaluation
homomorphisms under consideration. -/
structure BoundedParallelBilinear (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (B : ι → μ → μ → R) (D : ι → ν → ν → R)
    (good : (R →ₐ[ℝ] ℝ) → Prop) where
  coeff : ν → κ → μ → R
  parallel : IsParallelBilinear d A B D coeff
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  coeff_bound : ∀ φ, good φ → ∀ c a b, |φ (coeff c a b)| ≤ bound

noncomputable def BoundedParallelBilinear.flip
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (C : BoundedParallelBilinear d A B D good) : BoundedParallelBilinear d B A D good where
  coeff c b a := C.coeff c a b
  parallel := C.parallel.flip
  bound := C.bound
  bound_nonneg := C.bound_nonneg
  coeff_bound φ hφ c b a := C.coeff_bound φ hφ c a b

noncomputable def BoundedParallelBilinear.liftLeft
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (C : BoundedParallelBilinear d A B D good) (Γ : ι → ι → ι → R) :
    BoundedParallelBilinear d (prolongedConnection A Γ) B (prolongedConnection D Γ) good where
  coeff := bilinearLiftLeft C.coeff
  parallel := C.parallel.liftLeft Γ
  bound := C.bound
  bound_nonneg := C.bound_nonneg
  coeff_bound φ hφ p q b := by
    classical
    simp only [bilinearLiftLeft]
    split_ifs
    · exact C.coeff_bound φ hφ p.2 q.2 b
    · simpa only [map_zero, abs_zero] using C.bound_nonneg

noncomputable def BoundedParallelBilinear.liftRight
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (C : BoundedParallelBilinear d A B D good) (Γ : ι → ι → ι → R) :
    BoundedParallelBilinear d A (prolongedConnection B Γ) (prolongedConnection D Γ) good :=
  (C.flip.liftLeft Γ).flip

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
