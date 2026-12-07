import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.PIC2.pic2_invariance_tangency`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/SphereFlow__PIC2__pic2_invariance_tangency/`
belong to this obligation.

## Proof

`Q` is a polynomial, hence `C¹`, so Picard–Lindelöf
(`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`) gives a solution
of `R' = Q R` on `(-ε, ε)` starting at `R₀`. Invariance on `[0, ε/2]` keeps every test functional
`φ` nonnegative along it; if `φ R₀ = 0`, then `t ↦ φ (R t)` has a minimum at `0` on `[0, ε/2]`, so
its one-sided derivative `φ (Q R₀)` there is nonnegative (`IsLocalMinOn.hasFDerivWithinAt_nonneg`).
-/

namespace Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency

open Set

/-- Tangency from forward invariance: if every solution of `x' = Q x` on a closed interval
`[0, T]` that starts in `F` stays in `F`, then `0 ≤ φ (Q x₀)` for every continuous linear
functional `φ` that is nonnegative on `F` and vanishes at `x₀ ∈ F`. -/
theorem tangency_of_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (Q : E → E) (F : Set E) {x₀ : E} (hQ : ContDiffAt ℝ 1 Q x₀)
    (hinv : ∀ (R : ℝ → E) (T : ℝ), R 0 ∈ F →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt R (Q (R t)) (Icc 0 T) t) → ∀ t ∈ Icc 0 T, R t ∈ F)
    (hx₀ : x₀ ∈ F) (φ : E →L[ℝ] ℝ) (hφF : ∀ x ∈ F, 0 ≤ φ x) (hφ0 : φ x₀ = 0) :
    0 ≤ φ (Q x₀) := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    hQ.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have hT : 0 < ε / 2 := by positivity
  have hsol : ∀ t ∈ Icc 0 (ε / 2), HasDerivWithinAt α (Q (α t)) (Icc 0 (ε / 2)) t := by
    intro t ht
    exact (hα t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivWithinAt
  have hmem := hinv α (ε / 2) (by rw [hα0]; exact hx₀) hsol
  have hg : HasDerivWithinAt (fun t => φ (α t)) (φ (Q x₀)) (Icc 0 (ε / 2)) 0 := by
    have := φ.hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) (hsol 0 ⟨le_rfl, hT.le⟩)
    rw [hα0] at this
    exact this
  have hmin : IsLocalMinOn (fun t => φ (α t)) (Icc 0 (ε / 2)) 0 := by
    apply IsMinOn.isLocalMinOn
    intro t ht
    simp only [hα0, hφ0]
    exact hφF _ (hmem t ht)
  have hcone : ε / 2 - 0 ∈ posTangentConeAt (Icc 0 (ε / 2)) (0 : ℝ) :=
    sub_mem_posTangentConeAt_of_segment_subset (segment_eq_Icc hT.le ▸ Subset.rfl)
  have key := hmin.hasFDerivWithinAt_nonneg hg hcone
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, sub_zero] at key
  exact nonneg_of_mul_nonneg_right key hT

/-- Hamilton's quadratic `Q` of the frozen statement. -/
def hamiltonQ (n : ℕ) (R : Fin n → Fin n → Fin n → Fin n → ℝ) :
    Fin n → Fin n → Fin n → Fin n → ℝ :=
  fun i j k l => ∑ p, ∑ q, (R i j p q * R k l p q + 2 * R i p k q * R j p l q
    - 2 * R i p l q * R j p k q)

theorem contDiff_hamiltonQ (n : ℕ) : ContDiff ℝ 1 (hamiltonQ n) := by
  unfold hamiltonQ
  fun_prop

/-- The PIC2 test expression of the frozen statement, as a linear functional of the tensor. -/
noncomputable def picTest (n : ℕ) (e : Fin 4 → Fin n → ℝ) (a b : ℝ) :
    (Fin n → Fin n → Fin n → Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun R => (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 2 j * e 0 k * e 2 l)
        + a ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 3 j * e 0 k * e 3 l)
        + b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 2 j * e 1 k * e 2 l)
        + a ^ 2 * b ^ 2 * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 1 i * e 3 j * e 1 k * e 3 l)
        - 2 * a * b * (∑ i, ∑ j, ∑ k, ∑ l, R i j k l * e 0 i * e 1 j * e 2 k * e 3 l)
      map_add' := by
        intro R S
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := by
        intro c R
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        ring }

end Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency

open Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency in
theorem Submission.SphereFlow.PIC2.pic2_invariance_tangency : ∀ n:ℕ, 4≤n→ (fun (alg:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ Prop)=>(fun (Q:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ))=>(fun (frame:(Fin 4→ Fin n→ ℝ)→ Prop)=>(fun (test:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ (Fin 4→ Fin n→ ℝ)→ ℝ→ ℝ→ ℝ)=>(fun (pic:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ Prop)=>(fun (inv:Set (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)→ Prop)=>(fun (tangency:Prop)=>inv {R | pic R}→ tangency) (∀ R:(Fin n→ Fin n→ Fin n→ Fin n→ ℝ), pic R→ ∀ e:(Fin 4→ Fin n→ ℝ), frame e→ ∀ x y:ℝ, x ∈ Set.Icc (-1:ℝ) 1→ y ∈ Set.Icc (-1:ℝ) 1→ test R e x y=0→ 0≤test (Q R) e x y)) (fun F=>∀ (R:ℝ→ (Fin n→ Fin n→ Fin n→ Fin n→ ℝ)) (T:ℝ), R 0 ∈ F→ (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt R (Q (R t)) (Set.Icc 0 T) t)→ ∀ t ∈ Set.Icc 0 T, R t ∈ F)) (fun R=>alg R∧∀ e:(Fin 4→ Fin n→ ℝ), frame e→ ∀ a b:ℝ, a ∈ Set.Icc (-1:ℝ) 1→ b ∈ Set.Icc (-1:ℝ) 1→ 0≤test R e a b)) (fun R e a b=>(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 0 i*e 2 j*e 0 k*e 2 l)+a ^ 2*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 0 i*e 3 j*e 0 k*e 3 l)+b ^ 2*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 1 i*e 2 j*e 1 k*e 2 l)+a ^ 2*b ^ 2*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 1 i*e 3 j*e 1 k*e 3 l) - 2*a*b*(∑ i, ∑ j, ∑ k, ∑ l, R i j k l*e 0 i*e 1 j*e 2 k*e 3 l))) (fun e=>∀ a b, ∑ i, e a i*e b i=if a=b then 1 else 0)) (fun R i j k l=>∑ p, ∑ q, (R i j p q*R k l p q+2*R i p k q*R j p l q - 2*R i p l q*R j p k q))) (fun R=>(∀ i j k l, R i j k l=-R j i k l)∧(∀ i j k l, R i j k l=R k l i j)∧∀ i j k l, R i j k l+R j k i l+R k i j l=0) := by
  intro n hn hinv R₀ hR₀ e he x y hx hy h0
  exact tangency_of_invariant (hamiltonQ n) _ (contDiff_hamiltonQ n).contDiffAt hinv hR₀
    (picTest n e x y) (fun R hR => hR.2 e he x y hx hy) h0
