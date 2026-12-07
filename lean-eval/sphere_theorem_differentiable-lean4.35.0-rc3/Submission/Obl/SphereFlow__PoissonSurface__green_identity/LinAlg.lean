import Mathlib

/-!
# Linear algebra of a positive definite form on a plane

`G : E →L[ℝ] E →L[ℝ] ℝ` is a symmetric bilinear form on a two dimensional space `E`.

* `IsON G v w`: `v, w` are `G`-orthonormal;
* `exists_isON`: orthonormal pairs exist when `G` is positive definite;
* `IsON.expand`: the expansion `x = G x v • v + G x w • w`;
* `IsON.sum_eq`: `ℓ v * m v + ℓ w * m w` does not depend on the orthonormal pair;
* `IsON.trace_eq`: the trace in a basis is `G (A v) v + G (A w) w`;
* `IsON.mixed_det`, `IsON.det_sq`: determinant identities used for the Riemannian density;
* `IsON.div_core`: the algebraic core of `div (ρ Q Dw) = ρ Δw`.
-/

open Module

namespace Submission.Obl.SphereFlow__PoissonSurface__green_identity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `v, w` are orthonormal for the bilinear form `G`. -/
def IsON (G : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) : Prop :=
  G v v = 1 ∧ G w w = 1 ∧ G v w = 0

variable {G : E →L[ℝ] E →L[ℝ] ℝ}

theorem IsON.linearIndependent (hsymm : ∀ a b, G a b = G b a) {v w : E} (h : IsON G v w) :
    LinearIndependent ℝ ![v, w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (fun z => G z v) hst
  have h2 := congrArg (fun z => G z w) hst
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, map_zero, ContinuousLinearMap.zero_apply] at h1 h2
  rw [h.1, hsymm w v, h.2.2] at h1
  rw [h.2.1, h.2.2] at h2
  constructor <;> linarith

theorem IsON.expand (hE : finrank ℝ E = 2) (hsymm : ∀ a b, G a b = G b a) {v w : E}
    (h : IsON G v w) (x : E) : x = G x v • v + G x w • w := by
  have hli := h.linearIndependent hsymm
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hE])
  have hx : x ∈ Submodule.span ℝ (Set.range ![v, w]) := hspan ▸ Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.union_singleton, Set.pair_comm] at hx
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h.1, h.2.1, h.2.2, hsymm w v]
  simp

/-- Orthonormal pairs exist for a positive definite symmetric form on a plane. -/
theorem exists_isON [FiniteDimensional ℝ E] (hE : finrank ℝ E = 2)
    (hsymm : ∀ a b, G a b = G b a) (hpos : ∀ v, v ≠ 0 → 0 < G v v) :
    ∃ v w : E, IsON G v w := by
  let b := Module.finBasisOfFinrankEq ℝ E hE
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  have hli : LinearIndependent ℝ ![b 0, b 1] := by
    have := b.linearIndependent
    convert this using 1
    ext i
    fin_cases i <;> rfl
  have hg0 : 0 < G (b 0) (b 0) := hpos _ hb0
  set v : E := (Real.sqrt (G (b 0) (b 0)))⁻¹ • b 0 with hv
  have hsq0 : Real.sqrt (G (b 0) (b 0)) ^ 2 = G (b 0) (b 0) := Real.sq_sqrt hg0.le
  have hs0 : 0 < Real.sqrt (G (b 0) (b 0)) := Real.sqrt_pos.mpr hg0
  have hvv : G v v = 1 := by
    simp only [hv, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [hsq0]
  set w' : E := b 1 - G (b 1) v • v with hw'
  have hw'0 : w' ≠ 0 := by
    intro hz
    rw [LinearIndependent.pair_iff] at hli
    have : (-(G (b 1) v * (Real.sqrt (G (b 0) (b 0)))⁻¹)) • b 0 + (1 : ℝ) • b 1 = 0 := by
      rw [← hz, hw', hv, smul_smul]
      simp only [one_smul, neg_smul]
      abel
    exact one_ne_zero (hli _ _ this).2
  have hw'v : G w' v = 0 := by
    simp only [hw', map_sub, map_smul, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hvv, mul_one, sub_self]
  have hg1 : 0 < G w' w' := hpos _ hw'0
  have hs1 : 0 < Real.sqrt (G w' w') := Real.sqrt_pos.mpr hg1
  have hsq1 : Real.sqrt (G w' w') ^ 2 = G w' w' := Real.sq_sqrt hg1.le
  refine ⟨v, (Real.sqrt (G w' w'))⁻¹ • w', hvv, ?_, ?_⟩
  · simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp
    rw [hsq1]
  · simp only [map_smul, smul_eq_mul, hsymm v w', hw'v, mul_zero]

theorem IsON.symm' (hsymm : ∀ a b, G a b = G b a) {v w : E} (h : IsON G v w) : G w v = 0 := by
  rw [hsymm]; exact h.2.2

/-- The quantity `ℓ v * m v + ℓ w * m w` does not depend on the orthonormal pair. -/
theorem IsON.sum_eq (hE : finrank ℝ E = 2) (hsymm : ∀ a b, G a b = G b a) {v w v' w' : E}
    (h : IsON G v w) (h' : IsON G v' w') (ℓ m : E →L[ℝ] ℝ) :
    ℓ v' * m v' + ℓ w' * m w' = ℓ v * m v + ℓ w * m w := by
  have f1 := h.expand hE hsymm v'
  have f2 := h.expand hE hsymm w'
  have e1 := congrArg (fun z => G z v) (h'.expand hE hsymm v)
  have e2 := congrArg (fun z => G z w) (h'.expand hE hsymm w)
  have e3 := congrArg (fun z => G z w) (h'.expand hE hsymm v)
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul] at e1 e2 e3
  rw [h.1] at e1
  rw [h.2.1] at e2
  rw [h.2.2] at e3
  rw [hsymm v v', hsymm v w'] at e1 e3
  rw [hsymm w v', hsymm w w'] at e2
  have hl1 : ℓ v' = G v' v * ℓ v + G v' w * ℓ w := by
    conv_lhs => rw [f1]
    simp
  have hl2 : ℓ w' = G w' v * ℓ v + G w' w * ℓ w := by
    conv_lhs => rw [f2]
    simp
  have hm1 : m v' = G v' v * m v + G v' w * m w := by
    conv_lhs => rw [f1]
    simp
  have hm2 : m w' = G w' v * m v + G w' w * m w := by
    conv_lhs => rw [f2]
    simp
  rw [hl1, hl2, hm1, hm2]
  linear_combination (-(ℓ v * m v)) * e1 + (-(ℓ w * m w)) * e2 + (-(ℓ v * m w + ℓ w * m v)) * e3

/-- The trace of an endomorphism, computed in a basis, is `G (A v) v + G (A w) w` for any
orthonormal pair. -/
theorem IsON.trace_eq (hE : finrank ℝ E = 2) (hsymm : ∀ a b, G a b = G b a) {v w : E}
    (h : IsON G v w) {ι : Type*} [Fintype ι] (e : Basis ι ℝ E) (A : E →L[ℝ] E) :
    ∑ k, e.coord k (A (e k)) = G (A v) v + G (A w) w := by
  have hk : ∀ k, e.coord k (A (e k)) =
      G (e k) v * e.coord k (A v) + G (e k) w * e.coord k (A w) := by
    intro k
    conv_lhs => rw [h.expand hE hsymm (e k)]
    simp
  have hs : ∀ x : E, ∑ k, G (e k) x * e.coord k (A x) = G (A x) x := by
    intro x
    conv_rhs => rw [← e.sum_repr (A x)]
    simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, Basis.coord_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [hk, Finset.sum_add_distrib, hs]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem mixed_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G B : E →L[ℝ] E →L[ℝ] ℝ} {v w : E} (h : IsON G v w) (hwv : G w v = 0)
    (x y : E) (a b c d : ℝ) (hx : x = a • v + c • w) (hy : y = b • v + d • w) :
    B x x * G y y + G x x * B y y - B x y * G y x - G x y * B y x =
      (G x x * G y y - G x y * G y x) * (B v v + B w w) := by
  subst hx hy
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h.1, h.2.1, h.2.2, hwv]
  ring

/-- The polarized determinant: `d/dt det_e (G + t B) = det_e G * tr_G B`. -/
theorem IsON.mixed_det (hE : finrank ℝ E = 2) (hsymm : ∀ a b, G a b = G b a) {v w : E}
    (h : IsON G v w) (e : Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) :
    B (e 0) (e 0) * G (e 1) (e 1) + G (e 0) (e 0) * B (e 1) (e 1) - B (e 0) (e 1) * G (e 1) (e 0)
      - G (e 0) (e 1) * B (e 1) (e 0) =
      (G (e 0) (e 0) * G (e 1) (e 1) - G (e 0) (e 1) * G (e 1) (e 0)) * (B v v + B w w) :=
  mixed_aux h (h.symm' hsymm) _ _ _ _ _ _ (h.expand hE hsymm (e 0)) (h.expand hE hsymm (e 1))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem det_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E →L[ℝ] E →L[ℝ] ℝ} (x y v w : E) (p q r s : ℝ)
    (hv : v = p • x + q • y) (hw : w = r • x + s • y) :
    (p * s - r * q) ^ 2 * (G x x * G y y - G x y * G y x) = G v v * G w w - G v w * G w v := by
  subst hv hw
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- For an orthonormal pair, `(det_e (v, w))² * det_e G = 1`. -/
theorem IsON.det_sq (hsymm : ∀ a b, G a b = G b a) {v w : E} (h : IsON G v w)
    (e : Basis (Fin 2) ℝ E) :
    (e.det ![v, w]) ^ 2 * (G (e 0) (e 0) * G (e 1) (e 1) - G (e 0) (e 1) * G (e 1) (e 0)) = 1 := by
  have hv : v = e.repr v 0 • e 0 + e.repr v 1 • e 1 := by
    have := e.sum_repr v
    rw [Fin.sum_univ_two] at this
    exact this.symm
  have hw : w = e.repr w 0 • e 0 + e.repr w 1 • e 1 := by
    have := e.sum_repr w
    rw [Fin.sum_univ_two] at this
    exact this.symm
  have hd : e.det ![v, w] = e.repr v 0 * e.repr w 1 - e.repr w 0 * e.repr v 1 := by
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [Basis.toMatrix_apply]
  rw [hd, det_aux (G := G) _ _ _ _ _ _ _ _ hv hw, h.1, h.2.1, h.2.2, h.symm' hsymm]
  ring

/-- The algebraic core of the identity `div (ρ Q Dw) = ρ Δw` at a point: `G` is the metric,
`Γ` the (symmetric) Christoffel form, `DG` the derivative of the metric (compatible with `Γ`),
`ℓ = Dw`, `q = Q ℓ`, `R h = (DQ h) ℓ`, `Qi = Q`, `Dρ` the derivative of the density and
`B = D²w`. -/
theorem IsON.div_core (hE : finrank ℝ E = 2) (hsymm : ∀ a b, G a b = G b a) {v w : E}
    (h : IsON G v w) (Γ : E →L[ℝ] E →L[ℝ] E) (hΓ : ∀ a b, Γ a b = Γ b a)
    (DG : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
    (hDG : ∀ k a b, DG k a b = G (Γ k a) b + G a (Γ k b))
    (ℓ : E →L[ℝ] ℝ) (q : E) (hq : ∀ x, G q x = ℓ x)
    (R : E →L[ℝ] E) (hR : ∀ k x, G (R k) x = - DG k q x)
    (Qi : (E →L[ℝ] ℝ) → E) (hQi : ∀ m x, G (Qi m) x = m x)
    (ρ : ℝ) (Dρ : E →L[ℝ] ℝ) (hDρ : ∀ k, Dρ k = ρ / 2 * (DG k v v + DG k w w))
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    G (Dρ v • q + ρ • R v + ρ • Qi (B v)) v + G (Dρ w • q + ρ • R w + ρ • Qi (B w)) w =
      ρ * ((B v v - ℓ (Γ v v)) + (B w w - ℓ (Γ w w))) := by
  have hqe : q = ℓ v • v + ℓ w • w := by
    rw [← hq v, ← hq w]; exact h.expand hE hsymm q
  have hDρq : Dρ q = ℓ v * Dρ v + ℓ w * Dρ w := by
    conv_lhs => rw [hqe]
    simp
  have hρq := hDρ q
  rw [hDρq, hDG, hDG, ← hΓ v q, ← hΓ w q, hsymm v (Γ v q), hsymm w (Γ w q)] at hρq
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, hR, hQi, hDG, hq, h.1, h.2.1]
  linear_combination hρq

end Submission.Obl.SphereFlow__PoissonSurface__green_identity
