import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ParallelBilinear

/-! Parallel linear contractions, their derivative lifts, and composition. -/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

universe u

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ μ ν ξ : Type u} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype ξ]

def arrayLinear (L : μ → κ → R) (u : κ → R) (b : μ) : R := ∑ a, L b a * u a

theorem arrayLinear_add (L : μ → κ → R) (u v : κ → R) :
    arrayLinear L (u+v) = arrayLinear L u + arrayLinear L v := by
  funext b
  simp only [arrayLinear, Pi.add_apply, mul_add, sum_add_distrib]

theorem arrayLinear_sub (L : μ → κ → R) (u v : κ → R) :
    arrayLinear L (u-v) = arrayLinear L u - arrayLinear L v := by
  funext b
  simp only [arrayLinear, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem arrayLinear_smul (L : μ → κ → R) (f : R) (u : κ → R) :
    arrayLinear L (f • u) = f • arrayLinear L u := by
  funext b
  simp only [arrayLinear, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem arrayLinear_sum {η : Type*} [Fintype η]
    (L : μ → κ → R) (u : η → κ → R) :
    arrayLinear L (∑ i, u i) = ∑ i, arrayLinear L (u i) := by
  funext b
  simp only [arrayLinear, Finset.sum_apply, mul_sum]
  exact sum_comm

def IsParallelLinear (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (B : ι → μ → μ → R) (L : μ → κ → R) : Prop :=
  ∀ i u, bundleD d B i (arrayLinear L u) = arrayLinear L (bundleD d A i u)

open Classical in
noncomputable def linearLift (L : μ → κ → R) (p : ι × μ) (q : ι × κ) : R :=
  if p.1 = q.1 then L p.2 q.2 else 0

theorem linearLift_apply (L : μ → κ → R) (u : (ι × κ) → R) (i : ι) (b : μ) :
    arrayLinear (linearLift L) u (i,b) = arrayLinear L (fun a => u (i,a)) b := by
  classical
  simp only [arrayLinear, linearLift, Fintype.sum_prod_type, ite_mul, zero_mul,
    sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_univ, ite_true]

theorem IsParallelLinear.lift
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {L : μ → κ → R}
    (hL : IsParallelLinear d A B L) (Γ : ι → ι → ι → R) :
    IsParallelLinear d (prolongedConnection A Γ) (prolongedConnection B Γ) (linearLift L) := by
  intro i u
  have hl : arrayLinear (linearLift L) u =
      Function.uncurry (fun m => arrayLinear L (fun a => u (m,a))) := by
    funext ⟨m,b⟩
    exact linearLift_apply L u m b
  funext ⟨m,b⟩
  rw [hl, bundleD_prolonged, linearLift_apply]
  have hd : (fun a => bundleD d (prolongedConnection A Γ) i u (m,a)) =
      bundleD d A i (fun a => u (m,a)) - ∑ n, Γ n i m • (fun a => u (n,a)) := by
    funext a
    exact bundleD_prolonged d A Γ i (fun n a => u (n,a)) m a
  rw [hd, arrayLinear_sub, arrayLinear_sum]
  simp only [arrayLinear_smul]
  change (bundleD d B i (arrayLinear L (fun a => u (m,a))) -
    ∑ n, Γ n i m • arrayLinear L (fun a => u (n,a))) b = _
  rw [hL]

theorem arrayLinear_comp (L : ν → μ → R) (K : μ → κ → R) (u : κ → R) :
    arrayLinear (fun c a => ∑ b, L c b * K b a) u = arrayLinear L (arrayLinear K u) := by
  funext c
  simp only [arrayLinear, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

theorem IsParallelLinear.comp
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R}
    {L : ν → μ → R} {K : μ → κ → R}
    (hL : IsParallelLinear d B D L) (hK : IsParallelLinear d A B K) :
    IsParallelLinear d A D (fun c a => ∑ b, L c b * K b a) := by
  intro i u
  simp only [arrayLinear_comp]
  rw [hL, hK]

theorem arrayBilinear_postcomp (L : ξ → ν → R) (C : ν → κ → μ → R)
    (u : κ → R) (v : μ → R) :
    arrayBilinear (fun e a b => ∑ c, L e c * C c a b) u v =
      arrayLinear L (arrayBilinear C u v) := by
  funext e
  simp only [arrayBilinear, arrayLinear, sum_mul, mul_sum, mul_assoc]
  calc
    _ = ∑ a, ∑ c, ∑ b, L e c * (C c a b * (u a * v b)) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

theorem IsParallelBilinear.postcomp
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {E : ι → ξ → ξ → R}
    {L : ξ → ν → R} {C : ν → κ → μ → R}
    (hC : IsParallelBilinear d A B D C) (hL : IsParallelLinear d D E L) :
    IsParallelBilinear d A B E (fun e a b => ∑ c, L e c * C c a b) := by
  intro i u v
  simp only [arrayBilinear_postcomp]
  rw [hL, hC, arrayLinear_add]

structure BoundedParallelLinear (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (B : ι → μ → μ → R) (good : (R →ₐ[ℝ] ℝ) → Prop) where
  coeff : μ → κ → R
  parallel : IsParallelLinear d A B coeff
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  coeff_bound : ∀ φ, good φ → ∀ b a, |φ (coeff b a)| ≤ bound

noncomputable def BoundedParallelLinear.lift
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (L : BoundedParallelLinear d A B good) (Γ : ι → ι → ι → R) :
    BoundedParallelLinear d (prolongedConnection A Γ) (prolongedConnection B Γ) good where
  coeff := linearLift L.coeff
  parallel := L.parallel.lift Γ
  bound := L.bound
  bound_nonneg := L.bound_nonneg
  coeff_bound φ hφ p q := by
    classical
    simp only [linearLift]
    split_ifs
    · exact L.coeff_bound φ hφ p.2 q.2
    · simpa only [map_zero, abs_zero] using L.bound_nonneg

noncomputable def BoundedParallelLinear.comp
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (L : BoundedParallelLinear d B D good) (K : BoundedParallelLinear d A B good) :
    BoundedParallelLinear d A D good where
  coeff c a := ∑ b, L.coeff c b * K.coeff b a
  parallel := L.parallel.comp K.parallel
  bound := Fintype.card μ * (L.bound * K.bound)
  bound_nonneg := mul_nonneg (by positivity) (mul_nonneg L.bound_nonneg K.bound_nonneg)
  coeff_bound φ hφ c a := by
    simp only [map_sum, map_mul]
    apply abs_sum_le_card_bound
    intro b
    rw [abs_mul]
    exact mul_le_mul (L.coeff_bound φ hφ c b) (K.coeff_bound φ hφ b a)
      (abs_nonneg _) L.bound_nonneg

noncomputable def BoundedParallelBilinear.postcomp
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {D : ι → ν → ν → R} {E : ι → ξ → ξ → R}
    {good : (R →ₐ[ℝ] ℝ) → Prop}
    (C : BoundedParallelBilinear d A B D good) (L : BoundedParallelLinear d D E good) :
    BoundedParallelBilinear d A B E good where
  coeff e a b := ∑ c, L.coeff e c * C.coeff c a b
  parallel := C.parallel.postcomp L.parallel
  bound := Fintype.card ν * (L.bound * C.bound)
  bound_nonneg := mul_nonneg (by positivity) (mul_nonneg L.bound_nonneg C.bound_nonneg)
  coeff_bound φ hφ e a b := by
    simp only [map_sum, map_mul]
    apply abs_sum_le_card_bound
    intro c
    rw [abs_mul]
    exact mul_le_mul (L.coeff_bound φ hφ e c) (C.coeff_bound φ hφ c a b)
      (abs_nonneg _) L.bound_nonneg

noncomputable def linearJetCoeff (L : μ → κ → R) :
    (k : ℕ) → JetIndex ι μ k → JetIndex ι κ k → R
  | 0 => L
  | k+1 => linearLift (linearJetCoeff L k)

theorem IsParallelLinear.jet
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {L : μ → κ → R}
    (hL : IsParallelLinear d A B L) (Γ : ι → ι → ι → R) :
    ∀ k, IsParallelLinear d (jetConnection A Γ k) (jetConnection B Γ k) (linearJetCoeff L k) := by
  intro k
  induction k with
  | zero => exact hL
  | succ k ih => exact ih.lift Γ

theorem parallelLinear_jetSection
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {L : μ → κ → R}
    (hL : IsParallelLinear d A B L) (Γ : ι → ι → ι → R) (u : κ → R) :
    ∀ k, jetSection d B Γ (arrayLinear L u) k =
      arrayLinear (linearJetCoeff L k) (jetSection d A Γ u k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ⟨m,b⟩
    simp only [jetSection, linearJetCoeff, ih]
    change bundleD d (jetConnection B Γ k) m
      (arrayLinear (linearJetCoeff L k) (jetSection d A Γ u k)) b =
      arrayLinear (linearLift (linearJetCoeff L k))
        (fun p : ι × JetIndex ι κ k => bundleD d (jetConnection A Γ k) p.1
          (jetSection d A Γ u k) p.2) (m,b)
    rw [linearLift_apply]
    exact congrFun (hL.jet Γ k m (jetSection d A Γ u k)) b

theorem linearJetCoeff_bound (L : μ → κ → R) (φ : R →ₐ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) (hL : ∀ b a, |φ (L b a)| ≤ C) :
    ∀ k p q, |φ (linearJetCoeff (ι := ι) L k p q)| ≤ C := by
  intro k
  induction k with
  | zero => exact hL
  | succ k ih =>
    intro p q
    classical
    simp only [linearJetCoeff, linearLift]
    split_ifs
    · exact ih p.2 q.2
    · simpa only [map_zero, abs_zero] using hC

theorem abs_arrayLinear_le (L : μ → κ → R) (u : κ → R) (φ : R →ₐ[ℝ] ℝ)
    {C U : ℝ} (hC : 0 ≤ C) (hL : ∀ b a, |φ (L b a)| ≤ C)
    (hu : ∀ a, |φ (u a)| ≤ U) (b : μ) :
    |φ (arrayLinear L u b)| ≤ Fintype.card κ * (C*U) := by
  simp only [arrayLinear, map_sum, map_mul]
  apply abs_sum_le_card_bound
  intro a
  rw [abs_mul]
  exact mul_le_mul (hL b a) (hu a) (abs_nonneg _) hC

theorem arrayLinear_coeff_add (L K : μ → κ → R) (u : κ → R) :
    arrayLinear (L+K) u = arrayLinear L u + arrayLinear K u := by
  funext b
  simp only [arrayLinear, Pi.add_apply, add_mul, sum_add_distrib]

theorem IsParallelLinear.add
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {L K : μ → κ → R}
    (hL : IsParallelLinear d A B L) (hK : IsParallelLinear d A B K) :
    IsParallelLinear d A B (L+K) := by
  intro i u
  simp only [arrayLinear_coeff_add, bundleD_add]
  rw [hL i u, hK i u]

noncomputable def BoundedParallelLinear.add
    {d : ι → Derivation ℝ R R} {A : ι → κ → κ → R}
    {B : ι → μ → μ → R} {good : (R →ₐ[ℝ] ℝ) → Prop}
    (L K : BoundedParallelLinear d A B good) : BoundedParallelLinear d A B good where
  coeff := L.coeff + K.coeff
  parallel := L.parallel.add K.parallel
  bound := L.bound + K.bound
  bound_nonneg := add_nonneg L.bound_nonneg K.bound_nonneg
  coeff_bound φ hφ b a := by
    simp only [Pi.add_apply, map_add]
    exact (abs_add_le _ _).trans (add_le_add (L.coeff_bound φ hφ b a) (K.coeff_bound φ hφ b a))

theorem linearJetCoeff_add_apply (L K : μ → κ → R) :
    ∀ k (H : JetIndex ι κ k → R) p,
      arrayLinear (linearJetCoeff (L+K) k) H p =
        arrayLinear (linearJetCoeff L k) H p + arrayLinear (linearJetCoeff K k) H p := by
  intro k
  induction k with
  | zero => intro H p; exact congrFun (arrayLinear_coeff_add L K H) p
  | succ k ih =>
    intro H ⟨m,p⟩
    change arrayLinear (linearLift (linearJetCoeff (L+K) k)) H (m,p) =
      arrayLinear (linearLift (linearJetCoeff L k)) H (m,p) +
        arrayLinear (linearLift (linearJetCoeff K k)) H (m,p)
    simp only [linearLift_apply]
    exact ih _ p

theorem linearJetCoeff_comp_apply (L : ν → μ → R) (K : μ → κ → R) :
    ∀ k (H : JetIndex ι κ k → R) p,
      arrayLinear (linearJetCoeff (fun c a => ∑ b, L c b * K b a) k) H p =
        arrayLinear (linearJetCoeff L k) (arrayLinear (linearJetCoeff K k) H) p := by
  intro k
  induction k with
  | zero => intro H p; exact congrFun (arrayLinear_comp L K H) p
  | succ k ih =>
    intro H ⟨m,p⟩
    change arrayLinear (linearLift (linearJetCoeff (fun c a => ∑ b, L c b * K b a) k)) H (m,p) =
      arrayLinear (linearLift (linearJetCoeff L k))
        (arrayLinear (linearLift (linearJetCoeff K k)) H) (m,p)
    simp only [linearLift_apply]
    exact ih _ p

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
