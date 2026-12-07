import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF.Quasi

/-!
# The Ricci–DeTurck system on encoded jets: algebra

In a chart, the unknown of the quasilinear system is a tuple `U : Fin N → ℝ` (in the application,
the values `h(X_p, X_q)` of a metric on pairs of a finite spanning frame), and the metric
coefficients are linear in it: `H_ij = Σ_α U_α T_αij`, where the coefficients `T` depend on the
point only (with chart derivatives `dT`, `ddT`). The 2-jet of `H` is then given by the product
rule (`jH0`, `jH1`, `jH2`) in terms of the 2-jet `(U, P, Q)` of the unknown
(`P α a = ∂_a U_α`, `Q α a a' = ∂_a ∂_a' U_α`).

`jLow` is the lower-order part of the system. Given a "dual" coefficient `R` (hypothesis `hRT`:
`Σ_α R_αjl (vᵀ T_α v) = v_j v_l`), the quadratic form against `T` of the system
`Σ_ce (H⁻¹)_ce Q_αce + jLow_α` (whose principal part is diagonal) is the quadratic form of the
Ricci–DeTurck operator `rdfJ` on the 2-jet of `H` (`quad_identity`); this is where the
quasilinear structure `rdfJ_affine` is used.

Also: smoothness of `jLow` along smooth data where `det H ≠ 0` and `det B0 ≠ 0`
(`jLow_contDiffOn`), and positivity of convex combinations `χ H⁻¹ + (1 - χ) I`
(`cutoff_quad_pos`).
-/

open scoped BigOperators ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF

variable {d N : ℕ}

/-! ### Definitions -/

section Defs

variable (T : Fin N → Fin d → Fin d → ℝ) (dT : Fin N → Fin d → Fin d → Fin d → ℝ)
  (ddT : Fin N → Fin d → Fin d → Fin d → Fin d → ℝ) (R : Fin N → Fin d → Fin d → ℝ)
  (B0 : Fin d → Fin d → ℝ) (B1 : Fin d → Fin d → Fin d → ℝ)
  (B2 : Fin d → Fin d → Fin d → Fin d → ℝ)

/-- The metric coefficients `H_ij = Σ_α U_α T_αij`. -/
def jH0 (U : Fin N → ℝ) : Fin d → Fin d → ℝ := fun i j => ∑ α, U α * T α i j

/-- Their first derivatives `∂_a H_ij` (product rule). -/
def jH1 (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) : Fin d → Fin d → Fin d → ℝ :=
  fun a i j => ∑ α, (P α a * T α i j + U α * dT α a i j)

/-- Their second derivatives `∂_a ∂_a' H_ij` (product rule). -/
def jH2 (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) (Q : Fin N → Fin d → Fin d → ℝ) :
    Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun a a' i j => ∑ α, (Q α a a' * T α i j + P α a' * dT α a i j + P α a * dT α a' i j +
    U α * ddT α a a' i j)

/-- The lower-order part of the Ricci–DeTurck operator on the encoded jet, as a matrix. -/
noncomputable def jLowM (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun j l => rdfJ (jH0 T U) (jH1 T dT U P) 0 B0 B1 B2 j l +
    ∑ r, ∑ s, inv (jH0 T U) r s * jH2 T dT ddT U P 0 r s j l

/-- The lower-order part of the system. -/
noncomputable def jLow (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) (α : Fin N) : ℝ :=
  ∑ j, ∑ l, R α j l * jLowM T dT ddT B0 B1 B2 U P j l

end Defs

/-! ### Finite sums -/

lemma sum_swap3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℝ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

lemma sum_swap22 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ e, f a b c e = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := by
  calc ∑ a, ∑ b, ∑ c, ∑ e, f a b c e
      = ∑ a, ∑ c, ∑ b, ∑ e, f a b c e := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ e, f a b c e := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ e, ∑ b, f a b c e :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ e, ∑ a, ∑ b, f a b c e := Finset.sum_congr rfl fun c _ => Finset.sum_comm

/-! ### Symmetries and the quadratic identity -/

section Identity

variable {T : Fin N → Fin d → Fin d → ℝ} {dT : Fin N → Fin d → Fin d → Fin d → ℝ}
  {ddT : Fin N → Fin d → Fin d → Fin d → Fin d → ℝ}

lemma jH0_symm (hT : ∀ α i j, T α i j = T α j i) (U : Fin N → ℝ) (i j : Fin d) :
    jH0 T U i j = jH0 T U j i := by
  unfold jH0
  exact Finset.sum_congr rfl fun α _ => by rw [hT α i j]

lemma jH1_symm (hT : ∀ α i j, T α i j = T α j i) (hdT : ∀ α a i j, dT α a i j = dT α a j i)
    (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) (a i j : Fin d) :
    jH1 T dT U P a i j = jH1 T dT U P a j i := by
  unfold jH1
  exact Finset.sum_congr rfl fun α _ => by rw [hT α i j, hdT α a i j]

lemma jH2_symm (hT : ∀ α i j, T α i j = T α j i) (hdT : ∀ α a i j, dT α a i j = dT α a j i)
    (hddT : ∀ α a a' i j, ddT α a a' i j = ddT α a a' j i)
    (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) (Q : Fin N → Fin d → Fin d → ℝ) (a a' i j : Fin d) :
    jH2 T dT ddT U P Q a a' i j = jH2 T dT ddT U P Q a a' j i := by
  unfold jH2
  exact Finset.sum_congr rfl fun α _ => by
    rw [hT α i j, hdT α a i j, hdT α a' i j, hddT α a a' i j]

lemma jH2_comm (hddT' : ∀ α a a' i j, ddT α a a' i j = ddT α a' a i j)
    (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) {Q : Fin N → Fin d → Fin d → ℝ}
    (hQ : ∀ α a a', Q α a a' = Q α a' a) (a a' i j : Fin d) :
    jH2 T dT ddT U P Q a a' i j = jH2 T dT ddT U P Q a' a i j := by
  unfold jH2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hQ α a a', hddT' α a a' i j]
  ring

lemma jH2_split (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) (Q : Fin N → Fin d → Fin d → ℝ)
    (a a' i j : Fin d) :
    jH2 T dT ddT U P Q a a' i j = jH2 T dT ddT U P 0 a a' i j + ∑ α, Q α a a' * T α i j := by
  unfold jH2
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Pi.zero_apply, zero_mul, zero_add]
  ring

/-- **The quadratic identity**: the quadratic form, against the coefficients `T`, of the system
`Σ_ce (H⁻¹)_ce Q_αce + jLow_α` is the quadratic form of the Ricci–DeTurck operator on the 2-jet
`(jH0, jH1, jH2)`, for a symmetric 2-jet `Q` of the unknown. -/
theorem quad_identity (hT : ∀ α i j, T α i j = T α j i)
    (hdT : ∀ α a i j, dT α a i j = dT α a j i)
    (hddT : ∀ α a a' i j, ddT α a a' i j = ddT α a a' j i)
    (hddT' : ∀ α a a' i j, ddT α a a' i j = ddT α a' a i j)
    (R : Fin N → Fin d → Fin d → ℝ) (v : Fin d → ℝ)
    (hRT : ∀ j l, ∑ α, R α j l * (∑ i, ∑ i', v i * v i' * T α i i') = v j * v l)
    (B0 : Fin d → Fin d → ℝ) (B1 : Fin d → Fin d → Fin d → ℝ)
    (B2 : Fin d → Fin d → Fin d → Fin d → ℝ)
    (U : Fin N → ℝ) (P : Fin N → Fin d → ℝ) (Q : Fin N → Fin d → Fin d → ℝ)
    (hQ : ∀ α a a', Q α a a' = Q α a' a) :
    ∑ α, (∑ c, ∑ e, inv (jH0 T U) c e * Q α c e + jLow T dT ddT R B0 B1 B2 U P α) *
        (∑ i, ∑ i', v i * v i' * T α i i') =
      ∑ i, ∑ i', v i * v i' *
        rdfJ (jH0 T U) (jH1 T dT U P) (jH2 T dT ddT U P Q) B0 B1 B2 i i' := by
  set G := inv (jH0 T U) with hG
  set X := jLowM T dT ddT B0 B1 B2 U P with hX
  have hR : ∀ i i', rdfJ (jH0 T U) (jH1 T dT U P) (jH2 T dT ddT U P Q) B0 B1 B2 i i' =
      X i i' + ∑ r, ∑ s, G r s * ∑ α, Q α r s * T α i i' := by
    intro i i'
    rw [rdfJ_affine _ (jH0_symm hT U) _ _ (jH2_comm hddT' U P hQ) (jH2_symm hT hdT hddT U P Q)]
    simp only [hX, jLowM, jH2_split (Q := Q), mul_add, Finset.sum_add_distrib, ← hG]
    ring
  simp only [hR, mul_add, add_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · -- the lower-order part
    calc ∑ α, jLow T dT ddT R B0 B1 B2 U P α * ∑ i, ∑ i', v i * v i' * T α i i'
        = ∑ α, ∑ j, ∑ l, R α j l * X j l * ∑ i, ∑ i', v i * v i' * T α i i' := by
          simp only [jLow, ← hX, Finset.sum_mul]
      _ = ∑ j, ∑ l, ∑ α, R α j l * X j l * ∑ i, ∑ i', v i * v i' * T α i i' := sum_swap3 _
      _ = ∑ j, ∑ l, X j l * ∑ α, R α j l * ∑ i, ∑ i', v i * v i' * T α i i' := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun α _ => by ring
      _ = ∑ j, ∑ l, v j * v l * X j l := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hRT j l]
          ring
  · -- the principal part
    calc ∑ α, (∑ c, ∑ e, G c e * Q α c e) * ∑ i, ∑ i', v i * v i' * T α i i'
        = ∑ α, ∑ c, ∑ e, ∑ i, ∑ i', G c e * Q α c e * (v i * v i' * T α i i') := by
          simp only [Finset.sum_mul]
          simp only [Finset.mul_sum]
      _ = ∑ c, ∑ e, ∑ α, ∑ i, ∑ i', G c e * Q α c e * (v i * v i' * T α i i') := sum_swap3 _
      _ = ∑ c, ∑ e, ∑ i, ∑ i', ∑ α, G c e * Q α c e * (v i * v i' * T α i i') := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
          exact sum_swap3 (fun α i i' => G c e * Q α c e * (v i * v i' * T α i i'))
      _ = ∑ i, ∑ i', ∑ c, ∑ e, ∑ α, G c e * Q α c e * (v i * v i' * T α i i') := sum_swap22 _
      _ = ∑ i, ∑ i', v i * v i' * ∑ r, ∑ s, G r s * ∑ α, Q α r s * T α i i' := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
            Finset.sum_congr rfl fun α _ => ?_
          ring

end Identity

/-! ### Smoothness -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Set X} {n : WithTop ℕ∞}
  {T : X → Fin N → Fin d → Fin d → ℝ} {dT : X → Fin N → Fin d → Fin d → Fin d → ℝ}
  {ddT : X → Fin N → Fin d → Fin d → Fin d → Fin d → ℝ} {R : X → Fin N → Fin d → Fin d → ℝ}
  {B0 : X → Fin d → Fin d → ℝ} {B1 : X → Fin d → Fin d → Fin d → ℝ}
  {B2 : X → Fin d → Fin d → Fin d → Fin d → ℝ} {U : X → Fin N → ℝ}
  {P : X → Fin N → Fin d → ℝ}

lemma jH0_contDiffOn (hT : ∀ α i j, ContDiffOn ℝ n (fun x => T x α i j) Ω)
    (hU : ∀ α, ContDiffOn ℝ n (fun x => U x α) Ω) (i j : Fin d) :
    ContDiffOn ℝ n (fun x => jH0 (T x) (U x) i j) Ω := by
  unfold jH0
  exact ContDiffOn.sum fun α _ => (hU α).mul (hT α i j)

lemma jH1_contDiffOn (hT : ∀ α i j, ContDiffOn ℝ n (fun x => T x α i j) Ω)
    (hdT : ∀ α a i j, ContDiffOn ℝ n (fun x => dT x α a i j) Ω)
    (hU : ∀ α, ContDiffOn ℝ n (fun x => U x α) Ω)
    (hP : ∀ α a, ContDiffOn ℝ n (fun x => P x α a) Ω) (a i j : Fin d) :
    ContDiffOn ℝ n (fun x => jH1 (T x) (dT x) (U x) (P x) a i j) Ω := by
  unfold jH1
  exact ContDiffOn.sum fun α _ => ((hP α a).mul (hT α i j)).add ((hU α).mul (hdT α a i j))

lemma jH2_zero_contDiffOn (hdT : ∀ α a i j, ContDiffOn ℝ n (fun x => dT x α a i j) Ω)
    (hddT : ∀ α a a' i j, ContDiffOn ℝ n (fun x => ddT x α a a' i j) Ω)
    (hU : ∀ α, ContDiffOn ℝ n (fun x => U x α) Ω)
    (hP : ∀ α a, ContDiffOn ℝ n (fun x => P x α a) Ω) (a a' i j : Fin d) :
    ContDiffOn ℝ n (fun x => jH2 (T x) (dT x) (ddT x) (U x) (P x) 0 a a' i j) Ω := by
  unfold jH2
  refine ContDiffOn.sum fun α _ => ?_
  simp only [Pi.zero_apply, zero_mul, zero_add]
  exact (((hP α a').mul (hdT α a i j)).add ((hP α a).mul (hdT α a' i j))).add
    ((hU α).mul (hddT α a a' i j))

/-- **Smoothness of the lower-order part** along smooth data, where `det H ≠ 0` and
`det B0 ≠ 0`. -/
lemma jLow_contDiffOn (hT : ∀ α i j, ContDiffOn ℝ n (fun x => T x α i j) Ω)
    (hdT : ∀ α a i j, ContDiffOn ℝ n (fun x => dT x α a i j) Ω)
    (hddT : ∀ α a a' i j, ContDiffOn ℝ n (fun x => ddT x α a a' i j) Ω)
    (hR : ∀ α j l, ContDiffOn ℝ n (fun x => R x α j l) Ω)
    (hB0 : ∀ a b, ContDiffOn ℝ n (fun x => B0 x a b) Ω)
    (hB1 : ∀ a b c, ContDiffOn ℝ n (fun x => B1 x a b c) Ω)
    (hB2 : ∀ a b c e, ContDiffOn ℝ n (fun x => B2 x a b c e) Ω)
    (hU : ∀ α, ContDiffOn ℝ n (fun x => U x α) Ω)
    (hP : ∀ α a, ContDiffOn ℝ n (fun x => P x α a) Ω)
    (hdetH : ∀ x ∈ Ω, (Matrix.of (jH0 (T x) (U x))).det ≠ 0)
    (hdetB : ∀ x ∈ Ω, (Matrix.of (B0 x)).det ≠ 0) (α : Fin N) :
    ContDiffOn ℝ n
      (fun x => jLow (T x) (dT x) (ddT x) (R x) (B0 x) (B1 x) (B2 x) (U x) (P x) α) Ω := by
  have h0 := jH0_contDiffOn hT hU
  have h1 := jH1_contDiffOn hT hdT hU hP
  have h2 := jH2_zero_contDiffOn (T := T) hdT hddT hU hP
  have hrdf := rdfJ_zero_contDiffOn (H0 := fun x => jH0 (T x) (U x))
    (H1 := fun x => jH1 (T x) (dT x) (U x) (P x)) h0 h1 hB0 hB1 hB2 hdetH hdetB
  have hinv := inv_contDiffOn (H0 := fun x => jH0 (T x) (U x)) h0 hdetH
  unfold jLow jLowM
  exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ => (hR α j l).mul ((hrdf j l).add
    (ContDiffOn.sum fun r _ => ContDiffOn.sum fun s _ => (hinv r s).mul (h2 r s j l)))

end Smooth

/-! ### Positivity -/

lemma quad_eq_dotProduct (Mx : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin d → ℝ) :
    dotProduct (star ξ) (Mx.mulVec ξ) = ∑ c, ∑ e, Mx c e * ξ c * ξ e := by
  simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

/-- A symmetric matrix with positive quadratic form is positive definite. -/
lemma posDef_of_quad {H0 : Fin d → Fin d → ℝ} (hs : ∀ i j, H0 i j = H0 j i)
    (hq : ∀ ξ : Fin d → ℝ, ξ ≠ 0 → 0 < ∑ c, ∑ e, H0 c e * ξ c * ξ e) :
    (Matrix.of H0).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun ξ hξ => ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, hs]
  · rw [quad_eq_dotProduct]
    exact hq ξ hξ

/-- The inverse of a positive definite matrix has positive quadratic form. -/
lemma inv_quad_pos {H0 : Fin d → Fin d → ℝ} (h : (Matrix.of H0).PosDef) (ξ : Fin d → ℝ)
    (hξ : ξ ≠ 0) : 0 < ∑ c, ∑ e, inv H0 c e * ξ c * ξ e := by
  have h' := h.inv.dotProduct_mulVec_pos hξ
  rw [quad_eq_dotProduct] at h'
  simpa [inv] using h'

/-- A convex combination `χ G + (1 - χ) I` is positive definite if `G` is whenever `χ > 0`. -/
lemma cutoff_quad_pos {χ : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) {G : Fin d → Fin d → ℝ}
    (hG : 0 < χ → ∀ ξ : Fin d → ℝ, ξ ≠ 0 → 0 < ∑ c, ∑ e, G c e * ξ c * ξ e)
    (ξ : Fin d → ℝ) (hξ : ξ ≠ 0) :
    0 < ∑ c, ∑ e, (χ * G c e + (1 - χ) * (if c = e then 1 else 0)) * ξ c * ξ e := by
  have hc : ∀ c, ∑ e, (χ * G c e + (1 - χ) * (if c = e then 1 else 0)) * ξ c * ξ e =
      χ * ∑ e, G c e * ξ c * ξ e + (1 - χ) * ξ c ^ 2 := by
    intro c
    have h2 : ∑ e, (χ * G c e + (1 - χ) * (if c = e then 1 else 0)) * ξ c * ξ e =
        ∑ e, (χ * (G c e * ξ c * ξ e) + (if c = e then (1 - χ) * ξ c * ξ e else 0)) :=
      Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
    rw [h2, Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
    simp only [Finset.mem_univ, ite_true]
    ring
  have hsplit : ∑ c, ∑ e, (χ * G c e + (1 - χ) * (if c = e then 1 else 0)) * ξ c * ξ e =
      χ * (∑ c, ∑ e, G c e * ξ c * ξ e) + (1 - χ) * ∑ c, ξ c ^ 2 := by
    rw [Finset.sum_congr rfl fun c _ => hc c, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hpos : 0 < ∑ c, ξ c ^ 2 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.mp hξ
    exact lt_of_lt_of_le (pow_pos (abs_pos.mpr hc) 2 |>.trans_eq (sq_abs _))
      (Finset.single_le_sum (f := fun c => ξ c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c))
  rw [hsplit]
  rcases h0.lt_or_eq with hχ | hχ
  · have := hG hχ ξ hξ
    have : 0 ≤ (1 - χ) * ∑ c, ξ c ^ 2 := mul_nonneg (by linarith) hpos.le
    nlinarith
  · rw [← hχ]
    simpa using hpos

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.RDF
