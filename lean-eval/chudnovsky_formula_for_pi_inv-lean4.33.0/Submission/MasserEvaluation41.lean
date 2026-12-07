import Submission.Masser41

namespace Submission.Helpers

open Complex UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm Real

local notation "D" => Derivative.normalizedDerivOfComplex

@[simp] lemma normalizedDeriv_zero : D (0 : ℍ → ℂ) = 0 := by
  change D (fun _ => (0 : ℂ)) = 0
  exact Derivative.normalizedDerivOfComplex_const (0 : ℂ)

lemma normalizedDeriv_finset_sum {ι : Type} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, MDiff (f i)) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty]
      exact Derivative.normalizedDerivOfComplex_const (0 : ℂ)
  | @insert a s ha ih =>
      have hfa : MDiff (f a) := hf a (by simp)
      have hfs : MDiff (∑ i ∈ s, f i) := by
        apply MDifferentiable.sum
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha,
        Derivative.normalizedDerivOfComplex_add _ _ hfa hfs,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

lemma mdifferentiable_phi41DensePartial (a b : ℕ) {x y : ℍ → ℂ}
    (hx : MDiff x) (hy : MDiff y) :
    MDiff (phi41DensePartial a b x y) := by
  unfold phi41DensePartial
  apply MDifferentiable.sum
  intro i hi
  apply MDifferentiable.sum
  intro j hj
  exact ((((mdifferentiable_const.mul mdifferentiable_const).mul
    mdifferentiable_const).mul (hx.pow _)).mul (hy.pow _))

@[simp] lemma phi41DensePartial_apply (a b : ℕ) (x y : ℍ → ℂ) (z : ℍ) :
    phi41DensePartial a b x y z = phi41DensePartial a b (x z) (y z) := by
  simp [phi41DensePartial]

@[simp] lemma phi41EvalDense_apply (x y : ℍ → ℂ) (z : ℍ) :
    phi41EvalDense x y z = phi41EvalDense (x z) (y z) := by
  simp [phi41EvalDense]

lemma phi41EvalDense_fun_eq (x y : ℍ → ℂ) :
    phi41EvalDense x y = fun z => phi41EvalDense (x z) (y z) := by
  funext z
  exact phi41EvalDense_apply x y z

lemma normalizedDeriv_monomial (c : ℂ) (m n : ℕ) {x y : ℍ → ℂ}
    (hx : MDiff x) (hy : MDiff y) :
    D (fun z => c * x z ^ m * y z ^ n) =
      fun z => c * m * x z ^ (m - 1) * D x z * y z ^ n +
        c * n * x z ^ m * y z ^ (n - 1) * D y z := by
  have hxm : MDiff (x ^ m) := hx.pow m
  have hyn : MDiff (y ^ n) := hy.pow n
  have hprod : MDiff (x ^ m * y ^ n) := hxm.mul hyn
  rw [show (fun z => c * x z ^ m * y z ^ n) = c • (x ^ m * y ^ n) by
    funext z
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    ring,
    Derivative.normalizedDerivOfComplex_smul c _ hprod,
    Derivative.normalizedDerivOfComplex_mul _ _ hxm hyn,
    Derivative.normalizedDerivOfComplex_pow x m hx,
    Derivative.normalizedDerivOfComplex_pow y n hy]
  funext z
  simp [smul_eq_mul]
  ring

lemma normalizedDeriv_phi41DensePartial (a b : ℕ) {x y : ℍ → ℂ}
    (hx : MDiff x) (hy : MDiff y) :
    D (phi41DensePartial a b x y) =
      phi41DensePartial (a + 1) b x y * D x +
        phi41DensePartial a (b + 1) x y * D y := by
  unfold phi41DensePartial
  change D (∑ i ∈ Finset.range 43, ∑ j ∈ Finset.range 43,
      fun z => ((phi41Coeff i j : ℂ) * (i.descFactorial a : ℂ) *
        (j.descFactorial b : ℂ)) * x z ^ (i - a) * y z ^ (j - b)) = _
  rw [normalizedDeriv_finset_sum]
  · have hinner (i : ℕ) :
        D (∑ j ∈ Finset.range 43,
          fun z => ((phi41Coeff i j : ℂ) * (i.descFactorial a : ℂ) *
            (j.descFactorial b : ℂ)) * x z ^ (i - a) * y z ^ (j - b)) =
          ∑ j ∈ Finset.range 43,
            D (fun z => ((phi41Coeff i j : ℂ) * (i.descFactorial a : ℂ) *
              (j.descFactorial b : ℂ)) * x z ^ (i - a) * y z ^ (j - b)) := by
          apply normalizedDeriv_finset_sum
          intro j hj
          exact (mdifferentiable_const.mul (hx.pow _)).mul (hy.pow _)
    simp_rw [hinner]
    have hterm (i j : ℕ) :
        D (fun z => ((phi41Coeff i j : ℂ) * (i.descFactorial a : ℂ) *
          (j.descFactorial b : ℂ)) * x z ^ (i - a) * y z ^ (j - b)) =
        fun z =>
          ((phi41Coeff i j : ℂ) * (i.descFactorial a : ℂ) *
              (j.descFactorial b : ℂ)) * ((i - a : ℕ) : ℂ) *
                x z ^ (i - a - 1) * D x z * y z ^ (j - b) +
            ((phi41Coeff i j : ℂ) * (i.descFactorial a : ℂ) *
              (j.descFactorial b : ℂ)) * ((j - b : ℕ) : ℂ) *
                x z ^ (i - a) * y z ^ (j - b - 1) * D y z :=
      normalizedDeriv_monomial _ _ _ hx hy
    simp_rw [hterm]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.sub_sub, Nat.sub_sub]
    funext z
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply,
      Pi.intCast_apply]
    push_cast
    ring
  · intro i hi
    apply MDifferentiable.sum
    intro j hj
    exact (mdifferentiable_const.mul (hx.pow _)).mul (hy.pow _)

lemma normalizedDeriv_two_phi41EvalDense {x y : ℍ → ℂ}
    (hx : MDiff x) (hy : MDiff y) :
    D (D (phi41EvalDense x y)) =
      phi41DensePartial 2 0 x y * (D x) ^ 2 +
        phi41DensePartial 1 1 x y * D x * D y +
        phi41DensePartial 1 1 x y * D x * D y +
        phi41DensePartial 0 2 x y * (D y) ^ 2 +
        phi41DensePartial 1 0 x y * D (D x) +
        phi41DensePartial 0 1 x y * D (D y) := by
  have hDx : MDiff (D x) :=
    Derivative.normalizedDerivOfComplex_mdifferentiable hx
  have hDy : MDiff (D y) :=
    Derivative.normalizedDerivOfComplex_mdifferentiable hy
  have hp10 := mdifferentiable_phi41DensePartial 1 0 hx hy
  have hp01 := mdifferentiable_phi41DensePartial 0 1 hx hy
  rw [← phi41DensePartial_zero_zero,
    normalizedDeriv_phi41DensePartial 0 0 hx hy]
  rw [Derivative.normalizedDerivOfComplex_add _ _ (hp10.mul hDx) (hp01.mul hDy),
    Derivative.normalizedDerivOfComplex_mul _ _ hp10 hDx,
    Derivative.normalizedDerivOfComplex_mul _ _ hp01 hDy,
    normalizedDeriv_phi41DensePartial 1 0 hx hy,
    normalizedDeriv_phi41DensePartial 0 1 hx hy]
  ring

lemma normalizedDeriv_three_phi41EvalDense {x y : ℍ → ℂ}
    (hx : MDiff x) (hy : MDiff y) :
    D (D (D (phi41EvalDense x y))) =
      phi41DensePartial 3 0 x y * (D x) ^ 3 +
        3 * phi41DensePartial 2 1 x y * (D x) ^ 2 * D y +
        3 * phi41DensePartial 1 2 x y * D x * (D y) ^ 2 +
        phi41DensePartial 0 3 x y * (D y) ^ 3 +
        3 * phi41DensePartial 2 0 x y * D x * D (D x) +
        3 * phi41DensePartial 1 1 x y *
          (D (D x) * D y + D x * D (D y)) +
        3 * phi41DensePartial 0 2 x y * D y * D (D y) +
        phi41DensePartial 1 0 x y * D (D (D x)) +
        phi41DensePartial 0 1 x y * D (D (D y)) := by
  let dx := D x
  let dy := D y
  let d2x := D dx
  let d2y := D dy
  let p20 := phi41DensePartial 2 0 x y
  let p11 := phi41DensePartial 1 1 x y
  let p02 := phi41DensePartial 0 2 x y
  let p10 := phi41DensePartial 1 0 x y
  let p01 := phi41DensePartial 0 1 x y
  let t1 := p20 * dx ^ 2
  let t2 := p11 * dx * dy
  let t3 := p02 * dy ^ 2
  let t4 := p10 * d2x
  let t5 := p01 * d2y
  have hdx : MDiff dx :=
    Derivative.normalizedDerivOfComplex_mdifferentiable hx
  have hdy : MDiff dy :=
    Derivative.normalizedDerivOfComplex_mdifferentiable hy
  have hd2x : MDiff d2x :=
    Derivative.normalizedDerivOfComplex_mdifferentiable hdx
  have hd2y : MDiff d2y :=
    Derivative.normalizedDerivOfComplex_mdifferentiable hdy
  have hp20 : MDiff p20 := mdifferentiable_phi41DensePartial 2 0 hx hy
  have hp11 : MDiff p11 := mdifferentiable_phi41DensePartial 1 1 hx hy
  have hp02 : MDiff p02 := mdifferentiable_phi41DensePartial 0 2 hx hy
  have hp10 : MDiff p10 := mdifferentiable_phi41DensePartial 1 0 hx hy
  have hp01 : MDiff p01 := mdifferentiable_phi41DensePartial 0 1 hx hy
  have ht1 : MDiff t1 := hp20.mul (hdx.pow 2)
  have ht2 : MDiff t2 := (hp11.mul hdx).mul hdy
  have ht3 : MDiff t3 := hp02.mul (hdy.pow 2)
  have ht4 : MDiff t4 := hp10.mul hd2x
  have ht5 : MDiff t5 := hp01.mul hd2y
  rw [normalizedDeriv_two_phi41EvalDense hx hy]
  change D (t1 + t2 + t2 + t3 + t4 + t5) = _
  rw [Derivative.normalizedDerivOfComplex_add _ t5
      ((((ht1.add ht2).add ht2).add ht3).add ht4) ht5,
    Derivative.normalizedDerivOfComplex_add _ t4
      (((ht1.add ht2).add ht2).add ht3) ht4,
    Derivative.normalizedDerivOfComplex_add _ t3
      ((ht1.add ht2).add ht2) ht3,
    Derivative.normalizedDerivOfComplex_add _ t2
      (ht1.add ht2) ht2,
    Derivative.normalizedDerivOfComplex_add t1 t2 ht1 ht2]
  rw [Derivative.normalizedDerivOfComplex_mul p20 (dx ^ 2) hp20 (hdx.pow 2),
    Derivative.normalizedDerivOfComplex_pow dx 2 hdx,
    Derivative.normalizedDerivOfComplex_mul (p11 * dx) dy (hp11.mul hdx) hdy,
    Derivative.normalizedDerivOfComplex_mul p11 dx hp11 hdx,
    Derivative.normalizedDerivOfComplex_mul p02 (dy ^ 2) hp02 (hdy.pow 2),
    Derivative.normalizedDerivOfComplex_pow dy 2 hdy,
    Derivative.normalizedDerivOfComplex_mul p10 d2x hp10 hd2x,
    Derivative.normalizedDerivOfComplex_mul p01 d2y hp01 hd2y]
  dsimp only [p20, p11, p02, p10, p01]
  rw [normalizedDeriv_phi41DensePartial 2 0 hx hy,
    normalizedDeriv_phi41DensePartial 1 1 hx hy,
    normalizedDeriv_phi41DensePartial 0 2 hx hy,
    normalizedDeriv_phi41DensePartial 1 0 hx hy,
    normalizedDeriv_phi41DensePartial 0 1 hx hy]
  dsimp only [dx, dy, d2x, d2y, t1, t2, t3, t4, t5]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma phi41_hessian_relation_of_functions {x y : ℍ → ℂ} (z : ℍ)
    (hx : MDiff x) (hy : MDiff y)
    (hxz : x z = (phi41J0 : ℂ)) (hyz : y z = (phi41J0 : ℂ))
    (hzero : phi41EvalDense x y = 0) :
    (phi41AtJ0XX : ℂ) * D x z ^ 2 +
      2 * (phi41AtJ0XY : ℂ) * D x z * D y z +
      (phi41AtJ0XX : ℂ) * D y z ^ 2 = 0 := by
  have hD2 : D (D (phi41EvalDense x y)) = 0 := by
    rw [hzero]
    simp only [normalizedDeriv_zero]
  rw [normalizedDeriv_two_phi41EvalDense hx hy] at hD2
  have h := congrFun hD2 z
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at h
  simp only [phi41DensePartial_apply] at h
  rw [hxz, hyz] at h
  have hjet := phi41DensePartial_jet_complex
  have h02 := phi41DensePartial_comm (R := ℂ) 0 2
    (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h01 := phi41DensePartial_comm (R := ℂ) 0 1
    (phi41J0 : ℂ) (phi41J0 : ℂ)
  rw [hjet.2.2.1, hjet.2.2.2.1, h02, hjet.2.2.1,
    hjet.2.1, h01, hjet.2.1] at h
  ring_nf at h ⊢
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma phi41_third_relation_of_functions {x y : ℍ → ℂ} (z : ℍ)
    (hx : MDiff x) (hy : MDiff y)
    (hxz : x z = (phi41J0 : ℂ)) (hyz : y z = (phi41J0 : ℂ))
    (hzero : phi41EvalDense x y = 0) :
    (phi41AtJ0XXX : ℂ) * D x z ^ 3 +
      3 * (phi41AtJ0XXY : ℂ) * D x z ^ 2 * D y z +
      3 * (phi41AtJ0XXY : ℂ) * D x z * D y z ^ 2 +
      (phi41AtJ0XXX : ℂ) * D y z ^ 3 +
      3 * (phi41AtJ0XX : ℂ) * D x z * D (D x) z +
      3 * (phi41AtJ0XY : ℂ) *
        (D (D x) z * D y z + D x z * D (D y) z) +
      3 * (phi41AtJ0XX : ℂ) * D y z * D (D y) z = 0 := by
  have hD3 : D (D (D (phi41EvalDense x y))) = 0 := by
    rw [hzero]
    simp only [normalizedDeriv_zero]
  rw [normalizedDeriv_three_phi41EvalDense hx hy] at hD3
  have h := congrFun hD3 z
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply] at h
  simp only [phi41DensePartial_apply] at h
  rw [hxz, hyz] at h
  have hjet := phi41DensePartial_jet_complex
  have h12 := phi41DensePartial_comm (R := ℂ) 1 2
    (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h03 := phi41DensePartial_comm (R := ℂ) 0 3
    (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h02 := phi41DensePartial_comm (R := ℂ) 0 2
    (phi41J0 : ℂ) (phi41J0 : ℂ)
  have h01 := phi41DensePartial_comm (R := ℂ) 0 1
    (phi41J0 : ℂ) (phi41J0 : ℂ)
  rw [hjet.2.2.2.2.1, hjet.2.2.2.2.2, h12, hjet.2.2.2.2.2,
    h03, hjet.2.2.2.2.1, hjet.2.2.1, hjet.2.2.2.1,
    h02, hjet.2.2.1, hjet.2.1, h01, hjet.2.1] at h
  ring_nf at h ⊢
  exact h


lemma mdifferentiable_chudnovskyJLevelOne : MDiff chudnovskyJLevelOne := by
  change MDiff fun z => ModularForm.E₄ z ^ 3 / CuspForm.discriminant z
  exact (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

lemma normalizedDeriv_chudnovskyJLevelOne_mul_E4 :
    D chudnovskyJLevelOne * ModularForm.E₄ =
      -(chudnovskyJLevelOne * ModularForm.E₆) := by
  let J : ℍ → ℂ := chudnovskyJLevelOne
  let E4 : ℍ → ℂ := ModularForm.E₄
  let E6 : ℍ → ℂ := ModularForm.E₆
  let Δ : ℍ → ℂ := CuspForm.discriminant
  have hJ : MDiff J := mdifferentiable_chudnovskyJLevelOne
  have hE4 : MDiff E4 := ModularForm.E₄.holo'
  have hE6 : MDiff E6 := ModularForm.E₆.holo'
  have hΔ : MDiff Δ := CuspForm.discriminant.holo'
  have hmul : J * Δ = E4 ^ 3 := by
    funext z
    dsimp [J, E4, Δ]
    exact div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero z)
  have hD := congrArg D hmul
  rw [Derivative.normalizedDerivOfComplex_mul J Δ hJ hΔ,
    Derivative.normalizedDerivOfComplex_pow E4 3 hE4] at hD
  ext z
  have hz := congrFun hD z
  have hΔz := ModularForm.discriminant_ne_zero z
  have hdisc := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z
  have hE4D := ramanujan_E4 z
  have hE6D := ramanujan_E6 z
  have hΔD : D Δ z = EisensteinSeries.E2 z * Δ z := by
    have hdiscFun : Δ = (1 / 1728 : ℂ) • (E4 ^ 3 - E6 ^ 2) := by
      funext w
      dsimp [Δ, E4, E6]
      rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
      ring
    have hdiscD := congrArg D hdiscFun
    rw [Derivative.normalizedDerivOfComplex_smul _ _
        ((hE4.pow 3).sub (hE6.pow 2)),
      Derivative.normalizedDerivOfComplex_sub _ _ (hE4.pow 3) (hE6.pow 2),
      Derivative.normalizedDerivOfComplex_pow E4 3 hE4,
      Derivative.normalizedDerivOfComplex_pow E6 2 hE6] at hdiscD
    have hw := congrFun hdiscD z
    dsimp [Δ, E4, E6] at hw hdisc ⊢
    rw [hE4D, hE6D] at hw
    rw [hdisc]
    linear_combination hw
  dsimp [J, E4, E6, Δ] at hz hΔD ⊢
  rw [hΔD, ramanujan_E4] at hz
  field_simp [hΔz] at hz ⊢
  linear_combination ModularForm.E₄ z * hz

lemma normalizedDeriv_two_chudnovskyJLevelOne (z : ℍ)
    (hE4 : ModularForm.E₄ z ≠ 0) :
    D (D chudnovskyJLevelOne) z =
      chudnovskyJLevelOne z *
        ((2 / 3 : ℂ) * (ModularForm.E₆ z / ModularForm.E₄ z) ^ 2 -
          (ModularForm.E₆ z / ModularForm.E₄ z) * EisensteinSeries.E2 z / 6 +
          ModularForm.E₄ z / 2) := by
  let J : ℍ → ℂ := chudnovskyJLevelOne
  let E4 : ℍ → ℂ := ModularForm.E₄
  let E6 : ℍ → ℂ := ModularForm.E₆
  have hJ : MDiff J := mdifferentiable_chudnovskyJLevelOne
  have hDJ : MDiff (D J) :=
    Derivative.normalizedDerivOfComplex_mdifferentiable hJ
  have hE4' : MDiff E4 := ModularForm.E₄.holo'
  have hE6' : MDiff E6 := ModularForm.E₆.holo'
  have hfirst : D J * E4 = -(J * E6) :=
    normalizedDeriv_chudnovskyJLevelOne_mul_E4
  have hD := congrArg D hfirst
  rw [Derivative.normalizedDerivOfComplex_mul (D J) E4 hDJ hE4',
    Derivative.normalizedDerivOfComplex_neg (J * E6) (hJ.mul hE6'),
    Derivative.normalizedDerivOfComplex_mul J E6 hJ hE6'] at hD
  have hz := congrFun hD z
  have hfirstz := congrFun hfirst z
  change D (D J) z =
    J z * ((2 / 3 : ℂ) * (E6 z / E4 z) ^ 2 -
      (E6 z / E4 z) * EisensteinSeries.E2 z / 6 + E4 z / 2)
  dsimp only [E4, E6] at hz hfirstz ⊢
  simp only [Pi.mul_apply, Pi.add_apply, Pi.neg_apply] at hz hfirstz
  rw [ramanujan_E4, ramanujan_E6] at hz
  field_simp [hE4] at ⊢
  linear_combination 36 * ModularForm.E₄ z * hz -
    6 * (2 * EisensteinSeries.E2 z * ModularForm.E₄ z +
      4 * ModularForm.E₆ z) * hfirstz

lemma normalizedDeriv_comp_smul {F : ℍ → ℂ} (hF : MDiff F)
    {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) (z : ℍ) :
    D (fun w => F (g • w)) z =
      (g.val.det : ℂ) / UpperHalfPlane.denom g z ^ 2 * D F (g • z) := by
  let m : ℂ → ℂ := fun w => ((g • ofComplex w : ℍ) : ℂ)
  have hmz : m (z : ℂ) = ((g • z : ℍ) : ℂ) := by
    simp [m]
  have hcoord :
      (fun w : ℍ => F (g • w)) ∘ ofComplex = (F ∘ ofComplex) ∘ m := by
    funext w
    change F (g • ofComplex w) = F (ofComplex (m w))
    congr 1
    apply UpperHalfPlane.ext
    simp [m]
  have houter : DifferentiableAt ℂ (F ∘ ofComplex) (m (z : ℂ)) := by
    rw [hmz]
    exact mdifferentiableAt_iff.mp (hF (g • z))
  have hinner : DifferentiableAt ℂ m (z : ℂ) :=
    (UpperHalfPlane.hasStrictDerivAt_smul hg z).hasDerivAt.differentiableAt
  rw [Derivative.normalizedDerivOfComplex, hcoord,
    deriv_comp (x := (z : ℂ)) houter hinner, hmz,
    UpperHalfPlane.deriv_smul hg z,
    Derivative.normalizedDerivOfComplex]
  ring

lemma chudnovskyScale41_val_det : chudnovskyScale41.val.det = 41 := by
  norm_num [chudnovskyScale41, Matrix.det_fin_two]

lemma normalizedDeriv_chudnovskyJ41 (z : ℍ) :
    D chudnovskyJ41 z =
      41 * D chudnovskyJLevelOne (chudnovskyScale41 • z) := by
  have hfun : (chudnovskyJ41 : ℍ → ℂ) =
      fun w => chudnovskyJLevelOne (chudnovskyScale41 • w) := by
    funext w
    exact chudnovskyJ41_eq_levelOne w
  rw [hfun, normalizedDeriv_comp_smul mdifferentiable_chudnovskyJLevelOne
    (by rw [chudnovskyScale41_val_det]; norm_num),
    chudnovskyScale41_val_det, chudnovskyScale41_denom]
  norm_num

lemma normalizedDeriv_two_chudnovskyJ41 (z : ℍ) :
    D (D chudnovskyJ41) z =
      41 ^ 2 * D (D chudnovskyJLevelOne) (chudnovskyScale41 • z) := by
  let G : ℍ → ℂ := fun w =>
    D chudnovskyJLevelOne (chudnovskyScale41 • w)
  have hG : MDiff G :=
    (Derivative.normalizedDerivOfComplex_mdifferentiable
      mdifferentiable_chudnovskyJLevelOne).comp
        (UpperHalfPlane.mdifferentiable_smul (by
          rw [chudnovskyScale41_det]
          norm_num))
  have hfirst : D chudnovskyJ41 = (41 : ℂ) • G := by
    funext w
    simp [G, normalizedDeriv_chudnovskyJ41]
  have hD := congrArg D hfirst
  rw [Derivative.normalizedDerivOfComplex_smul _ _ hG] at hD
  have hGderiv (w : ℍ) :
      D G w = 41 * D (D chudnovskyJLevelOne) (chudnovskyScale41 • w) := by
    dsimp [G]
    rw [normalizedDeriv_comp_smul
      (Derivative.normalizedDerivOfComplex_mdifferentiable
        mdifferentiable_chudnovskyJLevelOne)
      (by rw [chudnovskyScale41_val_det]; norm_num),
      chudnovskyScale41_val_det, chudnovskyScale41_denom]
    norm_num
  have hz := congrFun hD z
  simp only [Pi.smul_apply, smul_eq_mul] at hz
  rw [hGderiv] at hz
  convert hz using 1
  norm_num [pow_two]
  ring

lemma chudnovskyCMDenom :
    UpperHalfPlane.denom
        (Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma)
        chudnovskyTau = 1 - (chudnovskyTau : ℂ) := by
  have hg10 : Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma 1 0 = -1 := by
    change (Int.castRingHom ℝ) (chudnovskyCMGamma 1 0) = -1
    norm_num [chudnovskyCMGamma]
  have hg11 : Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma 1 1 = 1 := by
    change (Int.castRingHom ℝ) (chudnovskyCMGamma 1 1) = 1
    norm_num [chudnovskyCMGamma]
  simp only [UpperHalfPlane.denom]
  rw [hg10, hg11]
  norm_num
  ring

lemma chudnovskyE4_CMPoint :
    ModularForm.E₄ chudnovskyCMPoint =
      (1 - (chudnovskyTau : ℂ)) ^ 4 * ModularForm.E₄ chudnovskyTau := by
  rw [chudnovskyCMPoint, ← chudnovskyCMGamma_smul_tau]
  have h := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄
    (show Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma ∈ 𝒮ℒ by
      exact ⟨chudnovskyCMGamma, rfl⟩) chudnovskyTau
  change ModularForm.E₄
      (Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma • chudnovskyTau) = _
  rw [chudnovskyCMDenom] at h
  convert h using 1
  rfl

lemma chudnovskyE6_CMPoint :
    ModularForm.E₆ chudnovskyCMPoint =
      (1 - (chudnovskyTau : ℂ)) ^ 6 * ModularForm.E₆ chudnovskyTau := by
  rw [chudnovskyCMPoint, ← chudnovskyCMGamma_smul_tau]
  have h := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆
    (show Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma ∈ 𝒮ℒ by
      exact ⟨chudnovskyCMGamma, rfl⟩) chudnovskyTau
  change ModularForm.E₆
      (Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma • chudnovskyTau) = _
  rw [chudnovskyCMDenom] at h
  convert h using 1
  rfl

lemma chudnovskyE2_CMPoint :
    EisensteinSeries.E2 chudnovskyCMPoint =
      (1 - (chudnovskyTau : ℂ)) ^ 2 * EisensteinSeries.E2 chudnovskyTau +
        6 * Complex.I * (1 - (chudnovskyTau : ℂ)) / Real.pi := by
  have h := E2_transform chudnovskyCMGamma chudnovskyTau
  rw [chudnovskyCMPoint, ← chudnovskyCMGamma_smul_tau]
  have hgInt10 : chudnovskyCMGamma 1 0 = (-1 : ℤ) := by
    norm_num [chudnovskyCMGamma]
  have hden :
      UpperHalfPlane.denom
          (Matrix.SpecialLinearGroup.toGL
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) chudnovskyCMGamma))
          chudnovskyTau = 1 - (chudnovskyTau : ℂ) := by
    change UpperHalfPlane.denom
      (Matrix.SpecialLinearGroup.mapGL ℝ chudnovskyCMGamma)
      chudnovskyTau = 1 - (chudnovskyTau : ℂ)
    exact chudnovskyCMDenom
  rw [hden, hgInt10] at h
  norm_num at h
  have hact :
      Matrix.SpecialLinearGroup.toGL
          (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) chudnovskyCMGamma) •
          chudnovskyTau = chudnovskyCMGamma • chudnovskyTau := by
    rfl
  rw [hact] at h
  have hd : 1 - (chudnovskyTau : ℂ) ≠ 0 := by
    intro hd
    have him : 0 < (chudnovskyTau : ℂ).im := chudnovskyTau.im_pos
    have htau : (chudnovskyTau : ℂ) = 1 := (sub_eq_zero.mp hd).symm
    rw [htau] at him
    norm_num at him
  field_simp [hd, Real.pi_ne_zero] at h ⊢
  linear_combination h

lemma chudnovskyTau_coe :
    (chudnovskyTau : ℂ) = (1 + Complex.I * Real.sqrt 163) / 2 := by
  simp [chudnovskyTau, chudnovskyTauComplex]

lemma chudnovskyTau_mul_CMDenom :
    (chudnovskyTau : ℂ) * (1 - (chudnovskyTau : ℂ)) = 41 := by
  linear_combination -chudnovskyTau_sq_sub

lemma chudnovskyCMDenom_add_Isqrt :
    1 - (chudnovskyTau : ℂ) + Complex.I * Real.sqrt 163 =
      (chudnovskyTau : ℂ) := by
  rw [chudnovskyTau_coe]
  ring

lemma chudnovskyE4_re_pos : 0 < (ModularForm.E₄ chudnovskyTau).re := by
  have hbounds := chudnovskyE4_re_bounds
  have hq := chudnovskyQRadius_lt
  nlinarith

lemma chudnovskyE6_re_pos : 0 < (ModularForm.E₆ chudnovskyTau).re := by
  have hbounds := chudnovskyE6_re_bounds
  nlinarith [chudnovskyQRadius_pos]

lemma chudnovskyE4_ne_zero : ModularForm.E₄ chudnovskyTau ≠ 0 := by
  intro hzero
  have hre : (ModularForm.E₄ chudnovskyTau).re = 0 := by
    simpa using congrArg Complex.re hzero
  linarith [chudnovskyE4_re_pos]

lemma chudnovskyE6_ne_zero : ModularForm.E₆ chudnovskyTau ≠ 0 := by
  intro hzero
  have hre : (ModularForm.E₆ chudnovskyTau).re = 0 := by
    simpa using congrArg Complex.re hzero
  linarith [chudnovskyE6_re_pos]

lemma chudnovskyCMDenom_ne_zero : 1 - (chudnovskyTau : ℂ) ≠ 0 := by
  intro hzero
  have h := chudnovskyTau_mul_CMDenom
  rw [hzero, mul_zero] at h
  norm_num at h

lemma chudnovskyJ_ne_zero : (phi41J0 : ℂ) ≠ 0 := by
  norm_num [phi41J0]

noncomputable def chudnovskyA : ℂ :=
  ModularForm.E₆ chudnovskyTau / ModularForm.E₄ chudnovskyTau

noncomputable def chudnovskyE2Star : ℂ :=
  EisensteinSeries.E2 chudnovskyTau -
    6 / (Real.pi * Real.sqrt 163)

noncomputable def chudnovskyH : ℂ :=
  (2 / 3 : ℂ) * chudnovskyA ^ 2 +
    ModularForm.E₄ chudnovskyTau / 2 -
    chudnovskyA * chudnovskyE2Star / 6

noncomputable def chudnovskyRawH : ℂ :=
  (2 / 3 : ℂ) * chudnovskyA ^ 2 +
    ModularForm.E₄ chudnovskyTau / 2 -
    chudnovskyA * EisensteinSeries.E2 chudnovskyTau / 6

lemma chudnovskyJLevelOne_CMPoint :
    chudnovskyJLevelOne chudnovskyCMPoint = (phi41J0 : ℂ) := by
  change chudnovskyJ1 chudnovskyCMPoint = (phi41J0 : ℂ)
  rw [chudnovskyJ1_CMPoint, chudnovskyJLevelOne_tau]
  norm_num [phi41J0]

lemma chudnovskyJ1_CMPoint_value :
    chudnovskyJ1 chudnovskyCMPoint = (phi41J0 : ℂ) := by
  rw [chudnovskyJ1_CMPoint, chudnovskyJLevelOne_tau]
  norm_num [phi41J0]

lemma chudnovskyJ41_CMPoint_value :
    chudnovskyJ41 chudnovskyCMPoint = (phi41J0 : ℂ) := by
  rw [chudnovskyJ41_CMPoint, chudnovskyJLevelOne_tau]
  norm_num [phi41J0]

lemma normalizedDeriv_chudnovskyJLevelOne_eq (z : ℍ)
    (hE4 : ModularForm.E₄ z ≠ 0) :
    D chudnovskyJLevelOne z =
      -(ModularForm.E₆ z / ModularForm.E₄ z * chudnovskyJLevelOne z) := by
  have h := congrFun normalizedDeriv_chudnovskyJLevelOne_mul_E4 z
  simp only [Pi.mul_apply, Pi.neg_apply] at h
  field_simp [hE4] at h ⊢
  linear_combination h

lemma normalizedDeriv_chudnovskyJLevelOne_tau :
    D chudnovskyJLevelOne chudnovskyTau =
      -(chudnovskyA * (phi41J0 : ℂ)) := by
  rw [normalizedDeriv_chudnovskyJLevelOne_eq _ chudnovskyE4_ne_zero,
    chudnovskyJLevelOne_tau]
  norm_num [chudnovskyA, phi41J0]

lemma normalizedDeriv_chudnovskyJ1_CMPoint :
    D chudnovskyJ1 chudnovskyCMPoint =
      -((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA * (phi41J0 : ℂ)) := by
  have hfun : (chudnovskyJ1 : ℍ → ℂ) = chudnovskyJLevelOne := by
    funext z
    exact chudnovskyJ1_eq_levelOne z
  rw [hfun, normalizedDeriv_chudnovskyJLevelOne_eq]
  · rw [chudnovskyE4_CMPoint, chudnovskyE6_CMPoint,
      chudnovskyJLevelOne_CMPoint]
    rw [chudnovskyA]
    field_simp [chudnovskyCMDenom_ne_zero,
      chudnovskyE4_ne_zero]
  · rw [chudnovskyE4_CMPoint]
    exact mul_ne_zero (pow_ne_zero _ chudnovskyCMDenom_ne_zero)
      chudnovskyE4_ne_zero

lemma normalizedDeriv_chudnovskyJ41_CMPoint :
    D chudnovskyJ41 chudnovskyCMPoint =
      -(41 * chudnovskyA * (phi41J0 : ℂ)) := by
  rw [normalizedDeriv_chudnovskyJ41, chudnovskyCMPoint,
    chudnovskyScale41_smul_scale41Inv,
    normalizedDeriv_chudnovskyJLevelOne_tau]
  ring

lemma chudnovskySqrt163_ne_zero : (Real.sqrt 163 : ℂ) ≠ 0 := by
  norm_cast
  positivity

lemma chudnovskyCMDenom_anomaly :
    (1 - (chudnovskyTau : ℂ)) ^ 4 /
          (Real.pi * Real.sqrt 163) +
        Complex.I * (1 - (chudnovskyTau : ℂ)) ^ 3 / Real.pi =
      41 * (1 - (chudnovskyTau : ℂ)) ^ 2 /
        (Real.pi * Real.sqrt 163) := by
  field_simp [Real.pi_ne_zero, chudnovskySqrt163_ne_zero]
  have hadd :
      1 - (chudnovskyTau : ℂ) + Real.sqrt 163 * Complex.I =
        (chudnovskyTau : ℂ) := by
    linear_combination chudnovskyCMDenom_add_Isqrt
  calc
    (1 - (chudnovskyTau : ℂ)) ^ 3 *
        (1 - (chudnovskyTau : ℂ) + Real.sqrt 163 * Complex.I) =
      (1 - (chudnovskyTau : ℂ)) ^ 3 * (chudnovskyTau : ℂ) := by
        rw [hadd]
    _ = (1 - (chudnovskyTau : ℂ)) ^ 2 *
        ((chudnovskyTau : ℂ) * (1 - (chudnovskyTau : ℂ))) := by ring
    _ = (1 - (chudnovskyTau : ℂ)) ^ 2 * 41 := by
      rw [chudnovskyTau_mul_CMDenom]

lemma chudnovskyRawH_eq :
    chudnovskyRawH = chudnovskyH -
      chudnovskyA / (Real.pi * Real.sqrt 163) := by
  rw [chudnovskyRawH, chudnovskyH, chudnovskyE2Star]
  field_simp [Real.pi_ne_zero, chudnovskySqrt163_ne_zero]
  ring

lemma normalizedDeriv_two_chudnovskyJLevelOne_tau :
    D (D chudnovskyJLevelOne) chudnovskyTau =
      (phi41J0 : ℂ) * chudnovskyRawH := by
  rw [normalizedDeriv_two_chudnovskyJLevelOne _ chudnovskyE4_ne_zero,
    chudnovskyJLevelOne_tau]
  rw [show (phi41J0 : ℂ) = -(640320 : ℂ) ^ 3 by norm_num [phi41J0]]
  apply congrArg (fun w : ℂ => -(640320 : ℂ) ^ 3 * w)
  rw [chudnovskyRawH, chudnovskyA]
  field_simp [chudnovskyE4_ne_zero]
  ring

lemma normalizedDeriv_two_chudnovskyJ1_CMPoint :
    D (D chudnovskyJ1) chudnovskyCMPoint =
      (phi41J0 : ℂ) *
        ((1 - (chudnovskyTau : ℂ)) ^ 4 * chudnovskyH -
          41 * (1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA /
            (Real.pi * Real.sqrt 163)) := by
  have hfun : (chudnovskyJ1 : ℍ → ℂ) = chudnovskyJLevelOne := by
    funext z
    exact chudnovskyJ1_eq_levelOne z
  rw [hfun, normalizedDeriv_two_chudnovskyJLevelOne]
  · rw [chudnovskyE4_CMPoint, chudnovskyE6_CMPoint,
      chudnovskyE2_CMPoint, chudnovskyJLevelOne_CMPoint]
    rw [show
      (2 / 3 : ℂ) *
            (((1 - (chudnovskyTau : ℂ)) ^ 6 *
                ModularForm.E₆ chudnovskyTau) /
              ((1 - (chudnovskyTau : ℂ)) ^ 4 *
                ModularForm.E₄ chudnovskyTau)) ^ 2 -
          (((1 - (chudnovskyTau : ℂ)) ^ 6 *
                ModularForm.E₆ chudnovskyTau) /
              ((1 - (chudnovskyTau : ℂ)) ^ 4 *
                ModularForm.E₄ chudnovskyTau)) *
            ((1 - (chudnovskyTau : ℂ)) ^ 2 *
                EisensteinSeries.E2 chudnovskyTau +
              6 * Complex.I * (1 - (chudnovskyTau : ℂ)) / Real.pi) /
              6 +
          (1 - (chudnovskyTau : ℂ)) ^ 4 *
              ModularForm.E₄ chudnovskyTau /
            2 =
        (1 - (chudnovskyTau : ℂ)) ^ 4 * chudnovskyRawH -
          Complex.I * (1 - (chudnovskyTau : ℂ)) ^ 3 *
            chudnovskyA / Real.pi by
      rw [chudnovskyRawH, chudnovskyA]
      field_simp [chudnovskyCMDenom_ne_zero, chudnovskyE4_ne_zero,
        Real.pi_ne_zero]
      ring]
    rw [chudnovskyRawH_eq]
    rw [show
      (1 - (chudnovskyTau : ℂ)) ^ 4 *
            (chudnovskyH - chudnovskyA /
              (Real.pi * Real.sqrt 163)) -
          Complex.I * (1 - (chudnovskyTau : ℂ)) ^ 3 *
            chudnovskyA / Real.pi =
        (1 - (chudnovskyTau : ℂ)) ^ 4 * chudnovskyH -
          chudnovskyA *
            ((1 - (chudnovskyTau : ℂ)) ^ 4 /
                (Real.pi * Real.sqrt 163) +
              Complex.I * (1 - (chudnovskyTau : ℂ)) ^ 3 /
                Real.pi) by ring]
    rw [chudnovskyCMDenom_anomaly]
    ring
  · rw [chudnovskyE4_CMPoint]
    exact mul_ne_zero (pow_ne_zero _ chudnovskyCMDenom_ne_zero)
      chudnovskyE4_ne_zero

lemma normalizedDeriv_two_chudnovskyJ41_CMPoint :
    D (D chudnovskyJ41) chudnovskyCMPoint =
      41 ^ 2 * (phi41J0 : ℂ) * chudnovskyRawH := by
  rw [normalizedDeriv_two_chudnovskyJ41, chudnovskyCMPoint,
    chudnovskyScale41_smul_scale41Inv,
    normalizedDeriv_two_chudnovskyJLevelOne_tau]
  ring

lemma chudnovskyA_ne_zero : chudnovskyA ≠ 0 := by
  exact div_ne_zero chudnovskyE6_ne_zero chudnovskyE4_ne_zero

lemma masser_core_algebra (P Q C S A J H d c : ℂ)
    (hA : A ≠ 0) (hJ : J ≠ 0) (hc : c ≠ 0)
    (hhess :
      P * (-(d ^ 2 * A * J)) ^ 2 +
        2 * Q * (-(d ^ 2 * A * J)) * (-(41 * A * J)) +
        P * (-(41 * A * J)) ^ 2 = 0)
    (hthird :
      C * (-(d ^ 2 * A * J)) ^ 3 +
        3 * S * (-(d ^ 2 * A * J)) ^ 2 * (-(41 * A * J)) +
        3 * S * (-(d ^ 2 * A * J)) * (-(41 * A * J)) ^ 2 +
        C * (-(41 * A * J)) ^ 3 +
        3 * P * (-(d ^ 2 * A * J)) *
          (J * (d ^ 4 * H - 41 * d ^ 2 * A / c)) +
        3 * Q *
          ((J * (d ^ 4 * H - 41 * d ^ 2 * A / c)) *
              (-(41 * A * J)) +
            (-(d ^ 2 * A * J)) *
              (41 ^ 2 * J * (H - A / c))) +
        3 * P * (-(41 * A * J)) *
          (41 ^ 2 * J * (H - A / c)) = 0) :
    A ^ 2 * J *
        (C * (d ^ 6 + 41 ^ 3) +
          3 * S * (41 * d ^ 4 + 41 ^ 2 * d ^ 2)) +
      3 * H *
        (P * (d ^ 6 + 41 ^ 3) +
          Q * (41 * d ^ 4 + 41 ^ 2 * d ^ 2)) = 0 := by
  have hfactor :
      -(c * A * J ^ 2) *
        (A ^ 2 * J *
            (C * (d ^ 6 + 41 ^ 3) +
              3 * S * (41 * d ^ 4 + 41 ^ 2 * d ^ 2)) +
          3 * H *
            (P * (d ^ 6 + 41 ^ 3) +
              Q * (41 * d ^ 4 + 41 ^ 2 * d ^ 2))) = 0 := by
    field_simp [hc] at hthird
    linear_combination hthird - 123 * hhess
  have hne : -(c * A * J ^ 2) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc hA) (pow_ne_zero _ hJ))
  exact (mul_eq_zero.mp hfactor).resolve_left hne

lemma masser_core_from_derivatives
    (P Q C S A J H d c ux uy x2 y2 : ℂ)
    (hA : A ≠ 0) (hJ : J ≠ 0) (hc : c ≠ 0)
    (hhess : P * ux ^ 2 + 2 * Q * ux * uy + P * uy ^ 2 = 0)
    (hthird :
      C * ux ^ 3 + 3 * S * ux ^ 2 * uy + 3 * S * ux * uy ^ 2 +
        C * uy ^ 3 + 3 * P * ux * x2 +
        3 * Q * (x2 * uy + ux * y2) + 3 * P * uy * y2 = 0)
    (hux : ux = -(d ^ 2 * A * J))
    (huy : uy = -(41 * A * J))
    (hx2 : x2 = J * (d ^ 4 * H - 41 * d ^ 2 * A / c))
    (hy2 : y2 = 41 ^ 2 * J * (H - A / c)) :
    A ^ 2 * J *
        (C * (d ^ 6 + 41 ^ 3) +
          3 * S * (41 * d ^ 4 + 41 ^ 2 * d ^ 2)) +
      3 * H *
        (P * (d ^ 6 + 41 ^ 3) +
          Q * (41 * d ^ 4 + 41 ^ 2 * d ^ 2)) = 0 := by
  rw [hux, huy] at hhess hthird
  rw [hx2, hy2] at hthird
  exact masser_core_algebra P Q C S A J H d c hA hJ hc hhess hthird

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma chudnovskyPhiIdentity :
    phi41EvalDense (chudnovskyJ1 : ℍ → ℂ) (chudnovskyJ41 : ℍ → ℂ) = 0 := by
  rw [phi41EvalDense_fun_eq]
  change (chudnovskyPhi41Dense : ℍ → ℂ) = 0
  exact chudnovskyPhi41Dense_eq_zero

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chudnovskyMasserHessian :
    (phi41AtJ0XX : ℂ) *
          (-((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA *
            (phi41J0 : ℂ))) ^ 2 +
        2 * (phi41AtJ0XY : ℂ) *
          (-((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA *
            (phi41J0 : ℂ))) *
          (-(41 * chudnovskyA * (phi41J0 : ℂ))) +
        (phi41AtJ0XX : ℂ) *
          (-(41 * chudnovskyA * (phi41J0 : ℂ))) ^ 2 = 0 := by
  have h := phi41_hessian_relation_of_functions chudnovskyCMPoint
    mdifferentiable_chudnovskyJ1 mdifferentiable_chudnovskyJ41
    chudnovskyJ1_CMPoint_value chudnovskyJ41_CMPoint_value
    chudnovskyPhiIdentity
  rw [normalizedDeriv_chudnovskyJ1_CMPoint,
    normalizedDeriv_chudnovskyJ41_CMPoint] at h
  exact h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem chudnovskyMasserThird :
    (phi41AtJ0XXX : ℂ) *
          (-((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA *
            (phi41J0 : ℂ))) ^ 3 +
        3 * (phi41AtJ0XXY : ℂ) *
          (-((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA *
            (phi41J0 : ℂ))) ^ 2 *
          (-(41 * chudnovskyA * (phi41J0 : ℂ))) +
        3 * (phi41AtJ0XXY : ℂ) *
          (-((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA *
            (phi41J0 : ℂ))) *
          (-(41 * chudnovskyA * (phi41J0 : ℂ))) ^ 2 +
        (phi41AtJ0XXX : ℂ) *
          (-(41 * chudnovskyA * (phi41J0 : ℂ))) ^ 3 +
        3 * (phi41AtJ0XX : ℂ) *
          (-((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA *
            (phi41J0 : ℂ))) *
          ((phi41J0 : ℂ) *
            ((1 - (chudnovskyTau : ℂ)) ^ 4 * chudnovskyH -
              41 * (1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA /
                (Real.pi * Real.sqrt 163))) +
        3 * (phi41AtJ0XY : ℂ) *
          (((phi41J0 : ℂ) *
                ((1 - (chudnovskyTau : ℂ)) ^ 4 * chudnovskyH -
                  41 * (1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA /
                    (Real.pi * Real.sqrt 163))) *
              (-(41 * chudnovskyA * (phi41J0 : ℂ))) +
            (-((1 - (chudnovskyTau : ℂ)) ^ 2 * chudnovskyA *
              (phi41J0 : ℂ))) *
              (41 ^ 2 * (phi41J0 : ℂ) *
                (chudnovskyH -
                  chudnovskyA / (Real.pi * Real.sqrt 163)))) +
        3 * (phi41AtJ0XX : ℂ) *
          (-(41 * chudnovskyA * (phi41J0 : ℂ))) *
          (41 ^ 2 * (phi41J0 : ℂ) *
            (chudnovskyH -
              chudnovskyA / (Real.pi * Real.sqrt 163))) = 0 := by
  have h := phi41_third_relation_of_functions chudnovskyCMPoint
    mdifferentiable_chudnovskyJ1 mdifferentiable_chudnovskyJ41
    chudnovskyJ1_CMPoint_value chudnovskyJ41_CMPoint_value
    chudnovskyPhiIdentity
  rw [normalizedDeriv_chudnovskyJ1_CMPoint,
    normalizedDeriv_chudnovskyJ41_CMPoint,
    normalizedDeriv_two_chudnovskyJ1_CMPoint,
    normalizedDeriv_two_chudnovskyJ41_CMPoint,
    chudnovskyRawH_eq] at h
  exact h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 100000 in
theorem chudnovskyMasserCore :
    chudnovskyA ^ 2 * (phi41J0 : ℂ) *
        ((phi41AtJ0XXX : ℂ) *
            ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
          3 * (phi41AtJ0XXY : ℂ) *
            (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
              41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2)) +
      3 * chudnovskyH *
        ((phi41AtJ0XX : ℂ) *
            ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
          (phi41AtJ0XY : ℂ) *
            (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
              41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2)) = 0 := by
  exact masser_core_algebra
    (phi41AtJ0XX : ℂ) (phi41AtJ0XY : ℂ)
    (phi41AtJ0XXX : ℂ) (phi41AtJ0XXY : ℂ)
    chudnovskyA (phi41J0 : ℂ) chudnovskyH
    (1 - (chudnovskyTau : ℂ)) (Real.pi * Real.sqrt 163)
    chudnovskyA_ne_zero chudnovskyJ_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      chudnovskySqrt163_ne_zero)
    chudnovskyMasserHessian chudnovskyMasserThird

def chudnovskyMasserRatioRat : ℚ :=
  724 * 640320 / 545140134

def chudnovskyHExpectedRat : ℚ :=
  2 / 3 + (phi41J0 : ℚ) / (2 * ((phi41J0 : ℚ) - 1728)) -
    chudnovskyMasserRatioRat / 6

noncomputable def chudnovskyHExpected : ℂ :=
  (chudnovskyHExpectedRat : ℂ)

set_option maxHeartbeats 0 in
theorem phi41MasserCertificateRat :
    let P : ℚ := phi41AtJ0XX
    let Q : ℚ := phi41AtJ0XY
    let C : ℚ := phi41AtJ0XXX
    let S : ℚ := phi41AtJ0XXY
    let J : ℚ := phi41J0
    let h : ℚ := chudnovskyHExpectedRat
    J * (C * 4880 - 3 * S * 1640) +
          3 * h * (P * 4880 - Q * 1640) = 0 ∧
      J * (C * 5002 - 3 * S * 1681) +
          3 * h * (P * 5002 - Q * 1681) = 0 ∧
      P * 4880 - Q * 1640 = 3260 * P ∧
      2 * (P * 5002 - Q * 1681) = 6683 * P := by
  norm_num [chudnovskyHExpectedRat, chudnovskyMasserRatioRat, phi41J0,
    phi41AtJ0XX, phi41AtJ0XY, phi41AtJ0XXX, phi41AtJ0XXY]

theorem phi41MasserCertificateComplex :
    let P : ℂ := phi41AtJ0XX
    let Q : ℂ := phi41AtJ0XY
    let C : ℂ := phi41AtJ0XXX
    let S : ℂ := phi41AtJ0XXY
    let J : ℂ := phi41J0
    let h : ℂ := chudnovskyHExpectedRat
    J * (C * 4880 - 3 * S * 1640) +
          3 * h * (P * 4880 - Q * 1640) = 0 ∧
      J * (C * 5002 - 3 * S * 1681) +
          3 * h * (P * 5002 - Q * 1681) = 0 ∧
      P * 4880 - Q * 1640 = 3260 * P ∧
      2 * (P * 5002 - Q * 1681) = 6683 * P := by
  dsimp only
  have h := phi41MasserCertificateRat
  dsimp only at h
  constructor
  · exact_mod_cast h.1
  constructor
  · exact_mod_cast h.2.1
  constructor
  · exact_mod_cast h.2.2.1
  · exact_mod_cast h.2.2.2

lemma chudnovskyTau_sq :
    (chudnovskyTau : ℂ) ^ 2 = (chudnovskyTau : ℂ) - 41 := by
  linear_combination chudnovskyTau_sq_sub

lemma chudnovskyCMDenom_sq :
    (1 - (chudnovskyTau : ℂ)) ^ 2 =
      1 - (chudnovskyTau : ℂ) - 41 := by
  linear_combination chudnovskyTau_sq_sub

lemma chudnovskyCMDenom_four :
    (1 - (chudnovskyTau : ℂ)) ^ 4 =
      1640 - 81 * (1 - (chudnovskyTau : ℂ)) := by
  rw [show (1 - (chudnovskyTau : ℂ)) ^ 4 =
    ((1 - (chudnovskyTau : ℂ)) ^ 2) ^ 2 by ring,
    chudnovskyCMDenom_sq]
  ring_nf
  rw [chudnovskyTau_sq]
  ring

lemma chudnovskyCMDenom_six :
    (1 - (chudnovskyTau : ℂ)) ^ 6 =
      4880 * (1 - (chudnovskyTau : ℂ)) - 63919 := by
  rw [show (1 - (chudnovskyTau : ℂ)) ^ 6 =
    (1 - (chudnovskyTau : ℂ)) ^ 4 *
      (1 - (chudnovskyTau : ℂ)) ^ 2 by ring,
    chudnovskyCMDenom_four, chudnovskyCMDenom_sq]
  ring_nf
  rw [chudnovskyTau_sq]
  ring

lemma chudnovskyMasserU :
    (1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3 =
      4880 * (1 - (chudnovskyTau : ℂ)) + 5002 := by
  rw [chudnovskyCMDenom_six]
  ring

lemma chudnovskyMasserV :
    41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
        41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2 =
      -(1640 * (1 - (chudnovskyTau : ℂ)) + 1681) := by
  rw [chudnovskyCMDenom_four, chudnovskyCMDenom_sq]
  ring

lemma chudnovskyMasserCertificate :
    (phi41J0 : ℂ) *
        ((phi41AtJ0XXX : ℂ) *
            ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
          3 * (phi41AtJ0XXY : ℂ) *
            (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
              41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2)) +
      3 * chudnovskyHExpected *
        ((phi41AtJ0XX : ℂ) *
            ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
          (phi41AtJ0XY : ℂ) *
            (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
              41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2)) = 0 := by
  rw [chudnovskyMasserU, chudnovskyMasserV]
  have h := phi41MasserCertificateComplex
  dsimp only at h
  rw [chudnovskyHExpected]
  linear_combination (1 - (chudnovskyTau : ℂ)) * h.1 + h.2.1

lemma chudnovskyMasserDenominator_eq :
    (phi41AtJ0XX : ℂ) *
          ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
        (phi41AtJ0XY : ℂ) *
          (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
            41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2) =
      (phi41AtJ0XX : ℂ) / 2 *
        (6520 * (1 - (chudnovskyTau : ℂ)) + 6683) := by
  rw [chudnovskyMasserU, chudnovskyMasserV]
  have h := phi41MasserCertificateComplex
  dsimp only at h
  linear_combination
    (1 - (chudnovskyTau : ℂ)) * h.2.2.1 + (1 / 2 : ℂ) * h.2.2.2

lemma phi41AtJ0XX_complex_ne_zero : (phi41AtJ0XX : ℂ) ≠ 0 := by
  have h : phi41AtJ0XX ≠ 0 := by decide
  exact_mod_cast h

lemma chudnovskyMasserLinearFactor_ne_zero :
    6520 * (1 - (chudnovskyTau : ℂ)) + 6683 ≠ 0 := by
  intro hzero
  have him := congrArg Complex.im hzero
  simp at him
  change (chudnovskyTau : ℂ).im = 0 at him
  rw [chudnovskyTau_im] at him
  have hsqrt : 0 < Real.sqrt 163 := Real.sqrt_pos.2 (by norm_num)
  nlinarith

lemma chudnovskyMasserDenominator_ne_zero :
    (phi41AtJ0XX : ℂ) *
          ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
        (phi41AtJ0XY : ℂ) *
          (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
            41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2) ≠ 0 := by
  rw [chudnovskyMasserDenominator_eq]
  exact mul_ne_zero
    (div_ne_zero phi41AtJ0XX_complex_ne_zero (by norm_num))
    chudnovskyMasserLinearFactor_ne_zero

lemma chudnovskyH_eq_expected_mul_A_sq :
    chudnovskyH = chudnovskyHExpected * chudnovskyA ^ 2 := by
  let N : ℂ :=
    (phi41AtJ0XXX : ℂ) *
        ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
      3 * (phi41AtJ0XXY : ℂ) *
        (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
          41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2)
  let B : ℂ :=
    (phi41AtJ0XX : ℂ) *
        ((1 - (chudnovskyTau : ℂ)) ^ 6 + 41 ^ 3) +
      (phi41AtJ0XY : ℂ) *
        (41 * (1 - (chudnovskyTau : ℂ)) ^ 4 +
          41 ^ 2 * (1 - (chudnovskyTau : ℂ)) ^ 2)
  have hcore :
      chudnovskyA ^ 2 * (phi41J0 : ℂ) * N +
        3 * chudnovskyH * B = 0 := by
    simpa [N, B] using chudnovskyMasserCore
  have hcertificate :
      (phi41J0 : ℂ) * N + 3 * chudnovskyHExpected * B = 0 := by
    simpa [N, B] using chudnovskyMasserCertificate
  have hB : B ≠ 0 := by
    simpa [B] using chudnovskyMasserDenominator_ne_zero
  have hdiff :
      3 * B * (chudnovskyH - chudnovskyHExpected * chudnovskyA ^ 2) = 0 := by
    linear_combination hcore - chudnovskyA ^ 2 * hcertificate
  have hfactor : (3 : ℂ) * B ≠ 0 := mul_ne_zero (by norm_num) hB
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hfactor)

lemma chudnovskyJ_sub_1728_ne_zero : (phi41J0 : ℂ) - 1728 ≠ 0 := by
  norm_num [phi41J0]

lemma chudnovskyJ_discriminant_relation :
    (phi41J0 : ℂ) *
        (ModularForm.E₄ chudnovskyTau ^ 3 -
          ModularForm.E₆ chudnovskyTau ^ 2) =
      1728 * ModularForm.E₄ chudnovskyTau ^ 3 := by
  have h := chudnovskyJLevelOne_tau
  rw [chudnovskyJLevelOne_apply] at h
  change ModularForm.E₄ chudnovskyTau ^ 3 /
      ModularForm.discriminant chudnovskyTau = -(640320 : ℂ) ^ 3 at h
  rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at h
  rw [show -(640320 : ℂ) ^ 3 = (phi41J0 : ℂ) by
    norm_num [phi41J0]] at h
  have hden :
      (ModularForm.E₄ chudnovskyTau ^ 3 -
          ModularForm.E₆ chudnovskyTau ^ 2) / 1728 ≠ 0 := by
    rw [← ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    exact ModularForm.discriminant_ne_zero chudnovskyTau
  have hdiff :
      ModularForm.E₄ chudnovskyTau ^ 3 -
          ModularForm.E₆ chudnovskyTau ^ 2 ≠ 0 := by
    intro hzero
    apply hden
    rw [hzero]
    norm_num
  field_simp [hdiff] at h
  calc
    (phi41J0 : ℂ) *
          (ModularForm.E₄ chudnovskyTau ^ 3 -
            ModularForm.E₆ chudnovskyTau ^ 2) =
        (ModularForm.E₄ chudnovskyTau ^ 3 -
            ModularForm.E₆ chudnovskyTau ^ 2) * (phi41J0 : ℂ) := by ring
    _ = ModularForm.E₄ chudnovskyTau ^ 3 * 1728 := h.symm
    _ = 1728 * ModularForm.E₄ chudnovskyTau ^ 3 := by ring

lemma chudnovskyE4_eq_A_sq_mul_J_ratio :
    ModularForm.E₄ chudnovskyTau =
      chudnovskyA ^ 2 * (phi41J0 : ℂ) /
        ((phi41J0 : ℂ) - 1728) := by
  rw [chudnovskyA]
  field_simp [chudnovskyE4_ne_zero, chudnovskyJ_sub_1728_ne_zero]
  linear_combination chudnovskyJ_discriminant_relation

lemma chudnovskyHExpected_eq :
    chudnovskyHExpected =
      (2 / 3 : ℂ) +
        (phi41J0 : ℂ) / (2 * ((phi41J0 : ℂ) - 1728)) -
        (chudnovskyMasserRatioRat : ℂ) / 6 := by
  norm_num [chudnovskyHExpected, chudnovskyHExpectedRat]

lemma chudnovskyE2Star_eq_ratio_mul_A :
    chudnovskyE2Star =
      (chudnovskyMasserRatioRat : ℂ) * chudnovskyA := by
  have hH := chudnovskyH_eq_expected_mul_A_sq
  rw [chudnovskyH, chudnovskyE4_eq_A_sq_mul_J_ratio,
    chudnovskyHExpected_eq] at hH
  have hmul :
      chudnovskyA * chudnovskyE2Star =
        chudnovskyA *
          ((chudnovskyMasserRatioRat : ℂ) * chudnovskyA) := by
    field_simp [chudnovskyJ_sub_1728_ne_zero] at hH
    have hscaled :
        ((6 : ℂ) * ((phi41J0 : ℂ) - 1728)) *
            (chudnovskyA * chudnovskyE2Star -
              chudnovskyA *
                ((chudnovskyMasserRatioRat : ℂ) * chudnovskyA)) = 0 := by
      linear_combination -hH
    have hscale : (6 : ℂ) * ((phi41J0 : ℂ) - 1728) ≠ 0 :=
      mul_ne_zero (by norm_num) chudnovskyJ_sub_1728_ne_zero
    exact sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_left hscale)
  exact mul_left_cancel₀ chudnovskyA_ne_zero hmul

lemma chudnovskyE2Star_real_identity :
    (EisensteinSeries.E2 chudnovskyTau).re -
        6 / (Real.pi * Real.sqrt 163) =
      (724 * 640320 / 545140134 : ℝ) *
        (ModularForm.E₆ chudnovskyTau).re /
          (ModularForm.E₄ chudnovskyTau).re := by
  have h := congrArg Complex.re chudnovskyE2Star_eq_ratio_mul_A
  rw [chudnovskyE2Star, chudnovskyA,
    chudnovskyE4_eq_real, chudnovskyE6_eq_real] at h
  have hcorrection :
      (6 : ℂ) / (Real.pi * Real.sqrt 163) =
        ((6 / (Real.pi * Real.sqrt 163) : ℝ) : ℂ) := by
    norm_cast
  have hcorrection_re :
      ((6 : ℂ) / (Real.pi * Real.sqrt 163)).re =
        6 / (Real.pi * Real.sqrt 163) := by
    exact (congrArg Complex.re hcorrection).trans (Complex.ofReal_re _)
  change
    (EisensteinSeries.E2 chudnovskyTau).re -
        ((6 : ℂ) / (Real.pi * Real.sqrt 163)).re =
      ((chudnovskyMasserRatioRat : ℂ) *
          (((ModularForm.E₆ chudnovskyTau).re : ℂ) /
            ((ModularForm.E₄ chudnovskyTau).re : ℂ))).re at h
  rw [hcorrection_re] at h
  norm_num [chudnovskyMasserRatioRat] at h ⊢
  simpa [div_eq_mul_inv, mul_assoc] using h

end Submission.Helpers
