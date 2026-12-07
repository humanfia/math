import Mathlib

/-!
# Planar linear algebra and calculus for `energy_dissipation`

Everything here lives on a real normed space `E` with a basis `b : Module.Basis (Fin 2) ℝ E`; no
manifolds.

* `gr`, `gdet`: Gram entries and Gram determinant of a bilinear form in the basis `b`.
* `fr0`, `fr1`: the Gram–Schmidt orthonormal pair of a positive definite symmetric form.
* `sharp`: the vector dual to a covector (`B (sharp α) w = α w`).
* `lapC`: the coordinate Laplacian, the trace over `fr0, fr1` of
  `D²A(e,e) - DG(e)(e,Y) + ½ DG(Y)(e,e)` with `Y = sharp (DA)`.
* `divC`: the divergence of a vector field.
* `dens_mul_lapC`: the divergence form `√(gdet) · lapC = div (√(gdet) • Y)`.
* `integral_mul_divC`: integration by parts against a compactly supported function.
-/

open Set Filter Topology MeasureTheory

namespace Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Gram entry `B (b i) (b j)`. -/
noncomputable def gr (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (i j : Fin 2) : ℝ := B (b i) (b j)

/-- Gram determinant of `B` in the basis `b`. -/
noncomputable def gdet (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  gr b B 0 0 * gr b B 1 1 - gr b B 0 1 * gr b B 1 0

/-- First vector of the Gram–Schmidt orthonormal pair. -/
noncomputable def fr0 (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) : E :=
  (√(gr b B 0 0))⁻¹ • b 0

/-- Second vector of the Gram–Schmidt orthonormal pair. -/
noncomputable def fr1 (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) : E :=
  (√(gr b B 0 0 * gdet b B))⁻¹ • (gr b B 0 0 • b 1 - gr b B 0 1 • b 0)

/-- The vector dual to the covector `α` for the form `B`. -/
noncomputable def sharp (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ) (α : E →L[ℝ] ℝ) : E :=
  ((gr b B 1 1 * α (b 0) - gr b B 0 1 * α (b 1)) / gdet b B) • b 0 +
  ((gr b B 0 0 * α (b 1) - gr b B 1 0 * α (b 0)) / gdet b B) • b 1

/-- One term of the coordinate Laplacian: `D²A(e,e) - DG(e)(e,Y) + ½ DG(Y)(e,e)`. -/
noncomputable def hterm (G : E → E →L[ℝ] E →L[ℝ] ℝ) (A : E → ℝ) (z Y e : E) : ℝ :=
  fderiv ℝ (fderiv ℝ A) z e e - fderiv ℝ G z e e Y + (1 / 2) * fderiv ℝ G z Y e e

/-- The coordinate Laplacian of `A` for the metric coefficients `G`, at `z`. -/
noncomputable def lapC (b : Module.Basis (Fin 2) ℝ E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (A : E → ℝ)
    (z : E) : ℝ :=
  hterm G A z (sharp b (G z) (fderiv ℝ A z)) (fr0 b (G z)) +
    hterm G A z (sharp b (G z) (fderiv ℝ A z)) (fr1 b (G z))

/-- The Riemannian density `√(Gram determinant)`. -/
noncomputable def dens (b : Module.Basis (Fin 2) ℝ E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (z : E) : ℝ :=
  √(gdet b (G z))

/-- The divergence of a vector field, in the basis `b`. -/
noncomputable def divC (b : Module.Basis (Fin 2) ℝ E) (V : E → E) (z : E) : ℝ :=
  ∑ a : Fin 2, b.coord a (fderiv ℝ V z (b a))

/-! ### Linear algebra -/

section LinAlg

variable (b : Module.Basis (Fin 2) ℝ E) (B : E →L[ℝ] E →L[ℝ] ℝ)

/-- Hypotheses on a form: symmetric and positive definite. -/
def PosSymm (B : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  (∀ u v : E, B u v = B v u) ∧ ∀ v : E, v ≠ 0 → 0 < B v v

theorem gr00_pos (hB : PosSymm B) : 0 < gr b B 0 0 := by
  exact hB.2 _ (b.ne_zero 0)

/-- The unnormalized second Gram–Schmidt vector is nonzero. -/
private lemma vec1_ne_zero (hB : PosSymm B) : gr b B 0 0 • b 1 - gr b B 0 1 • b 0 ≠ 0 := by
  intro h
  have := congrArg (b.coord 1) h
  simp at this
  exact (gr00_pos b B hB).ne' this

/-- `B v v = g₀₀ · gdet` for the unnormalized second Gram–Schmidt vector `v`. -/
private lemma vec1_self :
    B (gr b B 0 0 • b 1 - gr b B 0 1 • b 0) (gr b B 0 0 • b 1 - gr b B 0 1 • b 0) =
      gr b B 0 0 * gdet b B := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  unfold gdet gr
  ring

theorem gdet_pos (hB : PosSymm B) : 0 < gdet b B := by
  have h1 := hB.2 _ (vec1_ne_zero b B hB)
  rw [vec1_self] at h1
  exact pos_of_mul_pos_right h1 (gr00_pos b B hB).le

private lemma smul_smul_apply (S : E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u : E) :
    S (c • u) (c • u) = (c * c) * S u u := by
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

private lemma inv_sqrt_mul_self {x : ℝ} (hx : 0 ≤ x) : (√x)⁻¹ * (√x)⁻¹ = x⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hx]

theorem fr0_fr0 (hB : PosSymm B) : B (fr0 b B) (fr0 b B) = 1 := by
  have h0 := gr00_pos b B hB
  unfold fr0
  rw [smul_smul_apply, inv_sqrt_mul_self h0.le]
  exact inv_mul_cancel₀ h0.ne'

theorem fr1_fr1 (hB : PosSymm B) : B (fr1 b B) (fr1 b B) = 1 := by
  have h0 := gr00_pos b B hB
  have hd := gdet_pos b B hB
  unfold fr1
  rw [smul_smul_apply, inv_sqrt_mul_self (mul_pos h0 hd).le, vec1_self]
  exact inv_mul_cancel₀ (mul_pos h0 hd).ne'

theorem fr0_fr1 (hB : PosSymm B) : B (fr0 b B) (fr1 b B) = 0 := by
  unfold fr0 fr1
  simp only [map_sub, map_smul, smul_apply, smul_eq_mul]
  have e00 : B (b 0) (b 0) = gr b B 0 0 := rfl
  have e01 : B (b 0) (b 1) = gr b B 0 1 := rfl
  rw [e00, e01]
  ring

theorem sharp_apply (hB : PosSymm B) (α : E →L[ℝ] ℝ) (w : E) : B (sharp b B α) w = α w := by
  have hd := (gdet_pos b B hB).ne'
  have hsym : gr b B 1 0 = gr b B 0 1 := hB.1 _ _
  rw [← b.sum_repr w]
  simp only [sharp, Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have e00 : B (b 0) (b 0) = gr b B 0 0 := rfl
  have e01 : B (b 0) (b 1) = gr b B 0 1 := rfl
  have e10 : B (b 1) (b 0) = gr b B 1 0 := rfl
  have e11 : B (b 1) (b 1) = gr b B 1 1 := rfl
  rw [e00, e01, e10, e11, hsym]
  field_simp
  unfold gdet
  rw [hsym]
  ring

/-- The trace of a bilinear form over the orthonormal pair `fr0, fr1`, in the basis `b`. -/
private lemma frame_trace (hB : PosSymm B) (S : E →L[ℝ] E →L[ℝ] ℝ) :
    S (fr0 b B) (fr0 b B) + S (fr1 b B) (fr1 b B) =
      (gr b B 1 1 * S (b 0) (b 0) - gr b B 0 1 * (S (b 0) (b 1) + S (b 1) (b 0)) +
        gr b B 0 0 * S (b 1) (b 1)) / gdet b B := by
  have h0 := gr00_pos b B hB
  have hd := gdet_pos b B hB
  have hsym : gr b B 1 0 = gr b B 0 1 := hB.1 _ _
  unfold fr0 fr1
  rw [smul_smul_apply, smul_smul_apply, inv_sqrt_mul_self h0.le,
    inv_sqrt_mul_self (mul_pos h0 hd).le]
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
  field_simp
  unfold gdet
  rw [hsym]
  ring

end LinAlg

/-! ### Divergence form -/

/-- The algebraic identity behind `dens_mul_lapC`, with `p, q, r` the Gram entries, `aᵢ`, `aᵢⱼ`
the first and second derivatives of `A`, `dₖᵢⱼ` the derivatives of the Gram entries and
`s = √(pr - q²)`. -/
private lemma key_alg (p q r a0 a1 a00 a01 a10 a11 d000 d001 d010 d011 d100 d101 d110 d111 s : ℝ)
    (hdpos : 0 < p * r - q * q) (hss : s * s = p * r - q * q) (hs0 : 0 < s) :
    s *
      ((r *
          (a00 - ((r * a0 - q * a1) / (p * r - q * q) * d000 +
              (p * a1 - q * a0) / (p * r - q * q) * d001) +
            2⁻¹ * ((r * a0 - q * a1) / (p * r - q * q) * d000 +
              (p * a1 - q * a0) / (p * r - q * q) * d100)) -
        q *
          (a01 - ((r * a0 - q * a1) / (p * r - q * q) * d010 +
              (p * a1 - q * a0) / (p * r - q * q) * d011) +
              2⁻¹ * ((r * a0 - q * a1) / (p * r - q * q) * d001 +
                (p * a1 - q * a0) / (p * r - q * q) * d101) +
            (a10 - ((r * a0 - q * a1) / (p * r - q * q) * d100 +
                (p * a1 - q * a0) / (p * r - q * q) * d101) +
              2⁻¹ * ((r * a0 - q * a1) / (p * r - q * q) * d010 +
                (p * a1 - q * a0) / (p * r - q * q) * d110))) +
        p *
          (a11 - ((r * a0 - q * a1) / (p * r - q * q) * d110 +
              (p * a1 - q * a0) / (p * r - q * q) * d111) +
            2⁻¹ * ((r * a0 - q * a1) / (p * r - q * q) * d011 +
              (p * a1 - q * a0) / (p * r - q * q) * d111))) /
        (p * r - q * q)) =
    -(s * ((r * a0 - q * a1) * (((p * r - q * q) ^ 2)⁻¹ *
          (p * d011 + r * d000 - (q * d010 + q * d001))))) +
        s * ((p * r - q * q)⁻¹ * (r * a00 + a0 * d011 - (q * a01 + a1 * d001))) +
      (r * a0 - q * a1) * (p * r - q * q)⁻¹ *
        (s⁻¹ * 2⁻¹ * (p * d011 + r * d000 - (q * d010 + q * d001))) +
    (-(s * ((p * a1 - q * a0) * (((p * r - q * q) ^ 2)⁻¹ *
          (p * d111 + r * d100 - (q * d110 + q * d101))))) +
        s * ((p * r - q * q)⁻¹ * (p * a11 + a1 * d100 - (q * a10 + a0 * d110))) +
      (p * a1 - q * a0) * (p * r - q * q)⁻¹ *
        (s⁻¹ * 2⁻¹ * (p * d111 + r * d100 - (q * d110 + q * d101)))) := by
  have hsinv : s⁻¹ = s * (p * r - q * q)⁻¹ := by
    rw [← hss]
    field_simp
  rw [hsinv]
  generalize hD : p * r - q * q = d at hdpos ⊢
  have hd := hdpos.ne'
  field_simp
  rw [← hD]
  ring

private lemma hasFDerivAt_bil_apply {G : E → E →L[ℝ] E →L[ℝ] ℝ} {z : E}
    (hG : DifferentiableAt ℝ G z) (u v : E) :
    HasFDerivAt (fun z' => G z' u v) (((fderiv ℝ G z).flip u).flip v) z := by
  have := (hG.hasFDerivAt.clm_apply (hasFDerivAt_const u z)).clm_apply (hasFDerivAt_const v z)
  convert this using 1
  ext w
  simp

private lemma hasFDerivAt_lin_apply {F : E → E →L[ℝ] ℝ} {z : E}
    (hF : DifferentiableAt ℝ F z) (u : E) :
    HasFDerivAt (fun z' => F z' u) ((fderiv ℝ F z).flip u) z := by
  have := hF.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  convert this using 1
  ext w
  simp

/-- The polarization of `hterm`: `D²A(u,v) - DG(u)(v,Y) + ½ DG(Y)(u,v)`. -/
private noncomputable def hpol (G : E → E →L[ℝ] E →L[ℝ] ℝ) (A : E → ℝ) (z Y u v : E) : ℝ :=
  fderiv ℝ (fderiv ℝ A) z u v - fderiv ℝ G z u v Y + (1 / 2) * fderiv ℝ G z Y u v

/-- `lapC` as a trace in the basis `b`. -/
private lemma lapC_eq (b : Module.Basis (Fin 2) ℝ E) (G : E → E →L[ℝ] E →L[ℝ] ℝ) (A : E → ℝ)
    (z : E) (hB : PosSymm (G z)) :
    lapC b G A z =
      (gr b (G z) 1 1 * hpol G A z (sharp b (G z) (fderiv ℝ A z)) (b 0) (b 0) -
        gr b (G z) 0 1 * (hpol G A z (sharp b (G z) (fderiv ℝ A z)) (b 0) (b 1) +
          hpol G A z (sharp b (G z) (fderiv ℝ A z)) (b 1) (b 0)) +
        gr b (G z) 0 0 * hpol G A z (sharp b (G z) (fderiv ℝ A z)) (b 1) (b 1)) /
        gdet b (G z) := by
  set Y := sharp b (G z) (fderiv ℝ A z)
  let S : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ A) z -
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ (ContinuousLinearMap.apply ℝ ℝ Y)) ∘L
      fderiv ℝ G z + (1 / 2 : ℝ) • fderiv ℝ G z Y
  have hS : ∀ u v, S u v = hpol G A z Y u v := by
    intro u v
    simp [S, hpol]
  have h := frame_trace b (G z) hB S
  simp only [hS] at h
  exact h

set_option maxHeartbeats 20000000 in
/-- The divergence form of the coordinate Laplacian. -/
theorem dens_mul_lapC [FiniteDimensional ℝ E] (b : Module.Basis (Fin 2) ℝ E) {U : Set E} (hU : IsOpen U)
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} (hG : ContDiffOn ℝ 2 G U) (hGs : ∀ z ∈ U, PosSymm (G z))
    {A : E → ℝ} (hA : ContDiffOn ℝ 2 A U) {z : E} (hz : z ∈ U) :
    dens b G z * lapC b G A z =
      divC b (fun z' => dens b G z' • sharp b (G z') (fderiv ℝ A z')) z := by
  have hGs' := hGs z hz
  have hd0 : 0 < gdet b (G z) := gdet_pos b (G z) hGs'
  have hGz : ContDiffAt ℝ 2 G z := hG.contDiffAt (hU.mem_nhds hz)
  have hAz : ContDiffAt ℝ 2 A z := hA.contDiffAt (hU.mem_nhds hz)
  have hGd : DifferentiableAt ℝ G z := hGz.differentiableAt (by norm_num)
  have hDAd : DifferentiableAt ℝ (fderiv ℝ A) z :=
    (hAz.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the derivative of the vector field `√gdet • sharp (DA)`, coefficient by coefficient
  have hg := fun i j => hasFDerivAt_bil_apply hGd (b i) (b j)
  have ha := fun i => hasFDerivAt_lin_apply hDAd (b i)
  have hdet := ((hg 0 0).fun_mul (hg 1 1)).fun_sub ((hg 0 1).fun_mul (hg 1 0))
  have hsq := hdet.sqrt hd0.ne'
  have hinv := (hasDerivAt_inv hd0.ne').comp_hasFDerivAt z hdet
  have hN0 := ((hg 1 1).fun_mul (ha 0)).fun_sub ((hg 0 1).fun_mul (ha 1))
  have hN1 := ((hg 0 0).fun_mul (ha 1)).fun_sub ((hg 1 0).fun_mul (ha 0))
  have hc0 := hsq.fun_mul (hN0.fun_mul hinv)
  have hc1 := hsq.fun_mul (hN1.fun_mul hinv)
  have hVd := (hc0.smul_const (b 0)).fun_add (hc1.smul_const (b 1))
  have hVd' := hVd.congr_of_eventuallyEq
    (f₁ := fun z' => dens b G z' • sharp b (G z') (fderiv ℝ A z'))
    (Filter.Eventually.of_forall fun z' => by
      simp only [dens, sharp, gdet, gr, smul_add, smul_smul, div_eq_mul_inv, Function.comp_apply])
  rw [divC, hVd'.fderiv, lapC_eq b G A z hGs']
  clear hVd' hVd hc0 hc1 hN0 hN1 hinv hsq hdet ha hg hDAd hGd hAz hGz
  -- everything in terms of the scalars `G z (b i) (b j)`, `DA`, `D²A` and `DG` on the basis
  simp only [dens, gdet, gr, Fin.isValue, hpol, sharp, map_add, map_smul, smul_eq_mul, one_div,
    add_apply, smul_apply, neg_smul, smul_neg, Function.comp_apply, smul_add, mul_inv_rev,
    ContinuousLinearMap.smulRight_apply, neg_apply, sub_apply, ContinuousLinearMap.flip_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, mul_one, Fin.sum_univ_two,
    Finsupp.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Finsupp.single_eq_of_ne,
    mul_zero, add_zero, one_ne_zero, zero_add]
  have hsym : G z (b 1) (b 0) = G z (b 0) (b 1) := hGs'.1 _ _
  rw [hsym]
  have hdpos : 0 < G z (b 0) (b 0) * G z (b 1) (b 1) - G z (b 0) (b 1) * G z (b 0) (b 1) := by
    have := hd0
    simp only [gdet, gr] at this
    rwa [hsym] at this
  exact key_alg _ _ _ (fderiv ℝ A z (b 0)) (fderiv ℝ A z (b 1))
    (fderiv ℝ (fderiv ℝ A) z (b 0) (b 0)) (fderiv ℝ (fderiv ℝ A) z (b 0) (b 1))
    (fderiv ℝ (fderiv ℝ A) z (b 1) (b 0)) (fderiv ℝ (fderiv ℝ A) z (b 1) (b 1))
    (fderiv ℝ G z (b 0) (b 0) (b 0)) (fderiv ℝ G z (b 0) (b 0) (b 1))
    (fderiv ℝ G z (b 0) (b 1) (b 0)) (fderiv ℝ G z (b 0) (b 1) (b 1))
    (fderiv ℝ G z (b 1) (b 0) (b 0)) (fderiv ℝ G z (b 1) (b 0) (b 1))
    (fderiv ℝ G z (b 1) (b 1) (b 0)) (fderiv ℝ G z (b 1) (b 1) (b 1)) _ hdpos
    (Real.mul_self_sqrt hdpos.le) (Real.sqrt_pos.mpr hdpos)

/-! ### Integration by parts -/

/-- Integration by parts of a compactly supported `C¹` function against the divergence of a
vector field that is `C¹` on an open set containing its support. -/
theorem integral_mul_divC [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : Module.Basis (Fin 2) ℝ E) {U : Set E} (hU : IsOpen U)
    {P : E → ℝ} (hP : ContDiff ℝ 1 P) (hPc : HasCompactSupport P) (hPU : tsupport P ⊆ U)
    {V : E → E} (hV : ContDiffOn ℝ 1 V U) :
    ∫ z, P z * divC b V z ∂μ = - ∫ z, fderiv ℝ P z (V z) ∂μ := by
  -- the coordinates `f a = b.coord a ∘ V` of `V`
  set L : Fin 2 → (E →L[ℝ] ℝ) := fun a => LinearMap.toContinuousLinearMap (b.coord a) with hL
  set f : Fin 2 → E → ℝ := fun a z => L a (V z) with hf
  have hfC : ∀ a, ContDiffOn ℝ 1 (f a) U := fun a => (L a).contDiff.comp_contDiffOn hV
  have hfd : ∀ a, ∀ z ∈ U, DifferentiableAt ℝ (f a) z := fun a z hz =>
    ((hfC a).differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  have hVd : ∀ z ∈ U, DifferentiableAt ℝ V z := fun z hz =>
    (hV.differentiableOn one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)
  have hfder : ∀ a, ∀ z ∈ U, fderiv ℝ (f a) z (b a) = b.coord a (fderiv ℝ V z (b a)) := by
    intro a z hz
    have h1 : HasFDerivAt (f a) ((L a).comp (fderiv ℝ V z)) z :=
      (L a).hasFDerivAt.comp z (hVd z hz).hasFDerivAt
    rw [h1.fderiv]
    simp [L]
  -- products of a compactly supported continuous function with support in `U` and a function
  -- continuous on `U` are integrable
  have key_int : ∀ (φ ψ : E → ℝ), Continuous φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ContinuousOn ψ U → Integrable (fun x => φ x * ψ x) μ := by
    intro φ ψ hφ hφc hφU hψ
    apply Continuous.integrable_of_hasCompactSupport
    · rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · exact hφ.continuousAt.mul (hψ.continuousAt (hU.mem_nhds hx))
      · have hx' : x ∉ tsupport φ := fun h => hx (hφU h)
        have h0 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] fun x => φ x * ψ x := by
          have := (isClosed_tsupport φ).isOpen_compl.mem_nhds hx'
          filter_upwards [this] with y hy
          rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
        exact continuousAt_const.congr h0
    · exact hφc.mul_right
  have hP0 : ∀ z, z ∉ U → P z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport (fun h => hz (hPU h))
  have hlhs : ∀ z, P z * divC b V z =
      P z * fderiv ℝ (f 0) z (b 0) + P z * fderiv ℝ (f 1) z (b 1) := by
    intro z
    by_cases hz : z ∈ U
    · simp only [divC, Fin.sum_univ_two, hfder 0 z hz, hfder 1 z hz]
      ring
    · simp [hP0 z hz]
  have hrhs : ∀ z, fderiv ℝ P z (V z) =
      fderiv ℝ P z (b 0) * f 0 z + fderiv ℝ P z (b 1) * f 1 z := by
    intro z
    have h := b.sum_repr (V z)
    rw [Fin.sum_univ_two] at h
    conv_lhs => rw [← h]
    simp only [map_add, map_smul, smul_eq_mul, f, L, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply]
    ring
  have int1 : ∀ a, Integrable (fun x => fderiv ℝ P x (b a) * f a x) μ := fun a =>
    key_int _ _ ((hP.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hPc.fderiv_apply ℝ (b a)) ((tsupport_fderiv_apply_subset ℝ (b a)).trans hPU)
      (hfC a).continuousOn
  have int2 : ∀ a, Integrable (fun x => P x * fderiv ℝ (f a) x (b a)) μ := fun a =>
    key_int _ _ hP.continuous hPc hPU
      (((hfC a).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const)
  have int3 : ∀ a, Integrable (fun x => P x * f a x) μ := fun a =>
    key_int _ _ hP.continuous hPc hPU (hfC a).continuousOn
  have ibp : ∀ a, ∫ z, P z * fderiv ℝ (f a) z (b a) ∂μ =
      - ∫ z, fderiv ℝ P z (b a) * f a z ∂μ := by
    intro a
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int1 a) (int2 a) (int3 a)
    · intro x _
      exact (hP.differentiable one_ne_zero) x
    · intro x hx
      exact hfd a x (hPU hx)
  calc ∫ z, P z * divC b V z ∂μ
      = ∫ z, (P z * fderiv ℝ (f 0) z (b 0) + P z * fderiv ℝ (f 1) z (b 1)) ∂μ := by
        congr 1
        funext z
        exact hlhs z
    _ = ∫ z, P z * fderiv ℝ (f 0) z (b 0) ∂μ + ∫ z, P z * fderiv ℝ (f 1) z (b 1) ∂μ :=
        integral_add (int2 0) (int2 1)
    _ = - (∫ z, fderiv ℝ P z (b 0) * f 0 z ∂μ + ∫ z, fderiv ℝ P z (b 1) * f 1 z ∂μ) := by
        rw [ibp 0, ibp 1]
        ring
    _ = - ∫ z, (fderiv ℝ P z (b 0) * f 0 z + fderiv ℝ P z (b 1) * f 1 z) ∂μ := by
        rw [integral_add (int1 0) (int1 1)]
    _ = - ∫ z, fderiv ℝ P z (V z) ∂μ := by
        congr 2
        funext z
        exact (hrhs z).symm

end Submission.Obl.SphereFlow__StationaryLimit__energy_dissipation
