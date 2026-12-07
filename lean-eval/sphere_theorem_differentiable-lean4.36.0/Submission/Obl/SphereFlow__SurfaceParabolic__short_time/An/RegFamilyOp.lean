import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.RegFamilyBase

/-!
# Regularized family: the nonlinearity `F ∘ J ε` on `C(M, ℝ)`

`F (J ε f)` is continuous for continuous `f`, and `f ↦ F (J ε f)` is Lipschitz on sup-norm balls.

Proof: in chart `i`, `P.loc i g x` is a fixed linear expression in the first and second iterated
chart derivatives of `g` at `A.ch i x` (`Op.loc_eq`). Hence `P.op g` is continuous for smooth `g`
(`Op.op_continuous`), `f ↦ P.op (J ε f) x` is linear (`Op.op_J_sub`) and bounded by `C ‖f‖`
(`Op.op_J_bound`, from `J_deriv_le'` and bounds of the coefficients on the compact sets `Katlas`).
The Lipschitz bound then follows from `|exp a - exp b| ≤ exp c * |a - b|` for `a, b ≤ c`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

namespace RF

namespace Op

/-- A second chart derivative, written as an iterated derivative. -/
theorem fderiv_fderiv_apply {h : R2 → ℝ} {z : R2} (hh : ContDiffAt ℝ 2 h z) (u v : R2) :
    fderiv ℝ (fun y => fderiv ℝ h y v) z u = iteratedFDeriv ℝ 2 h z ![u, v] := by
  have hd : DifferentiableAt ℝ (fderiv ℝ h) z :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- A multilinear map evaluated on unit vectors is bounded by its norm. -/
theorem abs_apply_le_norm {n : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin n => R2) ℝ)
    (v : Fin n → R2) (hv : ∀ m, ‖v m‖ = 1) : |F v| ≤ ‖F‖ := by
  have h := F.le_opNorm v
  rw [Finset.prod_eq_one (fun m _ => hv m), mul_one, Real.norm_eq_abs] at h
  exact h

theorem norm_vec_two (j l : Fin 2) : ∀ m, ‖(![eb j, eb l] : Fin 2 → R2) m‖ = 1 := by
  intro m
  fin_cases m <;> simp

theorem norm_vec_one (j : Fin 2) : ∀ m, ‖(![eb j] : Fin 1 → R2) m‖ = 1 := by
  intro m
  fin_cases m
  simp

/-- The elementary bound on the chart expression of the operator. -/
theorem abs_sum_le (a d : Fin 2 → Fin 2 → ℝ) (b e : Fin 2 → ℝ) {Ma Mb D1 D2 : ℝ}
    (ha : ∀ j l, |a j l| ≤ Ma) (hd : ∀ j l, |d j l| ≤ D2) (hb : ∀ j, |b j| ≤ Mb)
    (he : ∀ j, |e j| ≤ D1) :
    |∑ j, ∑ l, a j l * d j l + ∑ j, b j * e j| ≤ 4 * (Ma * D2) + 2 * (Mb * D1) := by
  have h1 : ∀ j l, |a j l * d j l| ≤ Ma * D2 := fun j l => by
    rw [abs_mul]
    exact mul_le_mul (ha j l) (hd j l) (abs_nonneg _) ((abs_nonneg _).trans (ha j l))
  have h2 : ∀ j, |b j * e j| ≤ Mb * D1 := fun j => by
    rw [abs_mul]
    exact mul_le_mul (hb j) (he j) (abs_nonneg _) ((abs_nonneg _).trans (hb j))
  simp only [Fin.sum_univ_two]
  obtain ⟨p1, q1⟩ := abs_le.1 (h1 0 0)
  obtain ⟨p2, q2⟩ := abs_le.1 (h1 0 1)
  obtain ⟨p3, q3⟩ := abs_le.1 (h1 1 0)
  obtain ⟨p4, q4⟩ := abs_le.1 (h1 1 1)
  obtain ⟨p5, q5⟩ := abs_le.1 (h2 0)
  obtain ⟨p6, q6⟩ := abs_le.1 (h2 1)
  rw [abs_le]
  constructor <;> linarith

/-- `|exp a - exp b| ≤ exp c * |a - b|` for `a, b ≤ c`. -/
theorem abs_exp_sub_exp_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) :
    |Real.exp a - Real.exp b| ≤ Real.exp c * |a - b| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := by
    have e : Real.exp b = Real.exp a * Real.exp (b - a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [e, ← mul_one_sub]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b - a)])
      (Real.exp_pos a).le
  have h2 : 0 ≤ Real.exp a - Real.exp b := sub_nonneg.2 (Real.exp_le_exp.2 hab)
  rw [abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.2 hab)]
  calc Real.exp a - Real.exp b ≤ Real.exp a * (a - b) := h1
    _ ≤ Real.exp c * (a - b) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha) (sub_nonneg.2 hab)

section Atlas

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

/-- The chart expression of the operator, in terms of iterated derivatives. -/
theorem loc_eq (P : EllOp A) (i : A.ι) {g : M → ℝ} {x : M}
    (hg : ContDiffAt ℝ 2 (A.hat i g) (A.ch i x)) :
    P.loc i g x = ∑ j, ∑ l, P.a i (A.ch i x) j l *
        iteratedFDeriv ℝ 2 (A.hat i g) (A.ch i x) ![eb j, eb l] +
      ∑ j, P.b i (A.ch i x) j * iteratedFDeriv ℝ 1 (A.hat i g) (A.ch i x) ![eb j] := by
  have e2 : ∀ j l, fderiv ℝ (fun y => fderiv ℝ (g ∘ (A.ch i).symm) y (eb l)) (A.ch i x) (eb j) =
      iteratedFDeriv ℝ 2 (A.hat i g) (A.ch i x) ![eb j, eb l] :=
    fun j l => fderiv_fderiv_apply hg (eb j) (eb l)
  have e1 : ∀ j, fderiv ℝ (g ∘ (A.ch i).symm) (A.ch i x) (eb j) =
      iteratedFDeriv ℝ 1 (A.hat i g) (A.ch i x) ![eb j] := fun j => by
    simp [Atlas.hat]
  simp only [EllOp.loc, e1, e2]

/-- The chart expression of the operator is continuous on the chart source. -/
theorem loc_continuousOn (P : EllOp A) (i : A.ι) {g : M → ℝ}
    (hg : ContDiffOn ℝ ∞ (g ∘ (A.ch i).symm) (A.ch i).target) :
    ContinuousOn (P.loc i g) (A.ch i).source := by
  have ho := (A.ch i).open_target
  have h1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ (g ∘ (A.ch i).symm) y) (A.ch i).target :=
    hg.fderiv_of_isOpen ho (by simp)
  have hc1 : ∀ v, ContDiffOn ℝ ∞ (fun y => fderiv ℝ (g ∘ (A.ch i).symm) y v) (A.ch i).target :=
    fun v => h1.clm_apply contDiffOn_const
  have hc2 : ∀ u v, ContinuousOn
      (fun z => fderiv ℝ (fun y => fderiv ℝ (g ∘ (A.ch i).symm) y v) z u) (A.ch i).target :=
    fun u v => ((hc1 v).continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  have hc3 : ∀ u, ContinuousOn (fun z => fderiv ℝ (g ∘ (A.ch i).symm) z u) (A.ch i).target :=
    fun u => (hg.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  have hG : ContinuousOn (fun z => ∑ j, ∑ l, P.a i z j l *
        fderiv ℝ (fun y => fderiv ℝ (g ∘ (A.ch i).symm) y (eb l)) z (eb j) +
      ∑ j, P.b i z j * fderiv ℝ (g ∘ (A.ch i).symm) z (eb j)) (A.ch i).target := by
    apply ContinuousOn.fun_add
    · apply continuousOn_finsetSum
      intro j _
      apply continuousOn_finsetSum
      intro l _
      exact (P.a_smooth i j l).continuousOn.mul (hc2 _ _)
    · apply continuousOn_finsetSum
      intro j _
      exact (P.b_smooth i j).continuousOn.mul (hc3 _)
  exact hG.comp (A.ch i).continuousOn (fun x hx => (A.ch i).map_source hx)

/-- The glued operator applied to a smooth function is continuous. -/
theorem op_continuous (P : EllOp A) {g : M → ℝ} (hg : A.Smooth g) : Continuous (P.op g) := by
  have e : P.op g = fun x => ∑ i, A.σ i x ^ 2 * P.loc i g x := rfl
  rw [e]
  refine continuous_finsetSum _ (fun i _ => ?_)
  refine ContinuousOn.continuous_of_tsupport_subset ?_ (A.ch i).open_source ?_
  · exact ((sigma_continuous A i).pow 2).continuousOn.mul (loc_continuousOn P i (hg i))
  · refine tsupport_mul_subset_left.trans ((closure_mono ?_).trans (A.σ_supp i))
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h
    apply hx
    simp [h]

end Atlas

section J

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] {A : Atlas M}

/-- Pointwise bound of `J ε` by the sup norm. -/
theorem J_abs_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ f : C(M, ℝ), ∀ x, |A.J ε f x| ≤ C * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ := J_sup A hε
  exact ⟨C, hC0, fun f x => hC f f.continuous ‖f‖
    (fun y => by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y) x⟩

/-- Bound of the chart expression of `L (J ε f)` on the support of `σ i`. -/
theorem loc_J_bound (P : EllOp A) {ε : ℝ} (hε : 0 < ε) (i : A.ι) :
    ∃ C, 0 ≤ C ∧ ∀ f : C(M, ℝ), ∀ x ∈ tsupport (A.σ i),
      |P.loc i (A.J ε f) x| ≤ C * ‖f‖ := by
  obtain ⟨C1, hC10, hC1⟩ := J_deriv_le' A hε 1
  obtain ⟨C2, hC20, hC2⟩ := J_deriv_le' A hε 2
  have ha : ∀ p : Fin 2 × Fin 2, ∃ C, ∀ z ∈ Katlas A i, ‖P.a i z p.1 p.2‖ ≤ C := fun p =>
    (Katlas_compact A i).exists_bound_of_continuousOn
      ((P.a_smooth i p.1 p.2).continuousOn.mono (Katlas_subset A i))
  have hb : ∀ j : Fin 2, ∃ C, ∀ z ∈ Katlas A i, ‖P.b i z j‖ ≤ C := fun j =>
    (Katlas_compact A i).exists_bound_of_continuousOn
      ((P.b_smooth i j).continuousOn.mono (Katlas_subset A i))
  choose Ca hCa using ha
  choose Cb hCb using hb
  obtain ⟨Ma, hMa⟩ := Finite.exists_le Ca
  obtain ⟨Mb, hMb⟩ := Finite.exists_le Cb
  refine ⟨4 * (max Ma 0 * C2) + 2 * (max Mb 0 * C1), by positivity, fun f x hx => ?_⟩
  have hxs : x ∈ (A.ch i).source := A.σ_supp i hx
  have hz : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hxs
  have hzK : A.ch i x ∈ Katlas A i := ⟨x, hx, rfl⟩
  rw [loc_eq P i (J_contDiffAt A hε f i hz 2 (by simp))]
  have key := abs_sum_le (fun j l => P.a i (A.ch i x) j l)
    (fun j l => iteratedFDeriv ℝ 2 (A.hat i (A.J ε f)) (A.ch i x) ![eb j, eb l])
    (fun j => P.b i (A.ch i x) j)
    (fun j => iteratedFDeriv ℝ 1 (A.hat i (A.J ε f)) (A.ch i x) ![eb j])
    (Ma := max Ma 0) (Mb := max Mb 0) (D2 := C2 * ‖f‖) (D1 := C1 * ‖f‖)
    (fun j l => by
      have := hCa (j, l) _ hzK
      rw [Real.norm_eq_abs] at this
      exact this.trans ((hMa (j, l)).trans (le_max_left _ _)))
    (fun j l => (abs_apply_le_norm _ _ (norm_vec_two j l)).trans (hC2 f i x hx))
    (fun j => by
      have := hCb j _ hzK
      rw [Real.norm_eq_abs] at this
      exact this.trans ((hMb j).trans (le_max_left _ _)))
    (fun j => (abs_apply_le_norm _ _ (norm_vec_one j)).trans (hC1 f i x hx))
  refine key.trans (le_of_eq ?_)
  ring

/-- `L (J ε f)` is bounded by the sup norm of `f`. -/
theorem op_J_bound (P : EllOp A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ f : C(M, ℝ), ∀ x, |P.op (A.J ε f) x| ≤ C * ‖f‖ := by
  have h := fun i => loc_J_bound P hε i
  choose C hC0 hC using h
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hC0 i), fun f x => ?_⟩
  simp only [EllOp.op]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hx : x ∈ tsupport (A.σ i)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc A.σ i x ^ 2 * |P.loc i (A.J ε f) x| ≤ 1 * (C i * ‖f‖) :=
          mul_le_mul (sigma_sq_le_one A i x) (hC i f x hx) (abs_nonneg _) zero_le_one
      _ = C i * ‖f‖ := one_mul _
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, abs_zero]
    exact mul_nonneg (hC0 i) (norm_nonneg f)

/-- `L (J ε ·)` is linear: the difference. -/
theorem op_J_sub (P : EllOp A) {ε : ℝ} (hε : 0 < ε) (f g : C(M, ℝ)) (x : M) :
    P.op (A.J ε ⇑(f - g)) x = P.op (A.J ε f) x - P.op (A.J ε g) x := by
  simp only [EllOp.op]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hσ : A.σ i x = 0
  · simp [hσ]
  have hxs : x ∈ (A.ch i).source := mem_source_of_ne A hσ
  have hz : A.ch i x ∈ (A.ch i).target := (A.ch i).map_source hxs
  rw [loc_eq P i (J_contDiffAt A hε (f - g) i hz 2 (by simp)),
    loc_eq P i (J_contDiffAt A hε f i hz 2 (by simp)),
    loc_eq P i (J_contDiffAt A hε g i hz 2 (by simp)),
    iteratedFDeriv_J_sub A hε i 2 f g hz, iteratedFDeriv_J_sub A hε i 1 f g hz]
  simp only [sub_apply, Fin.sum_univ_two]
  ring

end J

end Op

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

/-- `F (J ε f)` is continuous for continuous `f`. -/
theorem Fop_J_continuous (P : EllOp A) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ) {ε : ℝ}
    (hε : 0 < ε) (f : C(M, ℝ)) :
    Continuous (A.Fop P K k (A.J ε f)) := by
  have h1 : Continuous (A.J ε f) := J_continuous A hε f f.continuous
  have h2 : Continuous (P.op (A.J ε f)) := Op.op_continuous P (J_smooth A hε f f.continuous)
  have h3 : Continuous K := continuous_of_smooth A hK
  unfold Atlas.Fop
  fun_prop

/-- `f ↦ F (J ε f)` is Lipschitz on sup-norm balls. -/
theorem Fop_J_lipschitz (P : EllOp A) (K : M → ℝ) (hK : A.Smooth K) (k : ℝ) {ε : ℝ}
    (hε : 0 < ε) (R : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ f g : C(M, ℝ), ‖f‖ ≤ R → ‖g‖ ≤ R → ∀ x,
      |A.Fop P K k (A.J ε f) x - A.Fop P K k (A.J ε g) x| ≤ L * ‖f - g‖ := by
  obtain ⟨CJ, hCJ0, hCJ⟩ := Op.J_abs_le (A := A) hε
  obtain ⟨CP, hCP0, hCP⟩ := Op.op_J_bound P hε
  obtain ⟨KM, hKM⟩ :=
    isCompact_univ.exists_bound_of_continuousOn (continuous_of_smooth A hK).continuousOn
  set R' := max R 0 with hR'
  set KM' := max KM 0 with hKM'
  set E := Real.exp (2 * (CJ * R')) with hE
  have hR'0 : 0 ≤ R' := le_max_right _ _
  have hKM'0 : 0 ≤ KM' := le_max_right _ _
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  refine ⟨E * (2 * CJ) * (CP * R' + KM') + E * CP, by positivity, fun f g hf hg x => ?_⟩
  have hfR : ‖f‖ ≤ R' := hf.trans (le_max_left _ _)
  have hgR : ‖g‖ ≤ R' := hg.trans (le_max_left _ _)
  have hu : |A.J ε f x| ≤ CJ * R' := (hCJ f x).trans (mul_le_mul_of_nonneg_left hfR hCJ0)
  have hv : |A.J ε g x| ≤ CJ * R' := (hCJ g x).trans (mul_le_mul_of_nonneg_left hgR hCJ0)
  have huv : |A.J ε f x - A.J ε g x| ≤ CJ * ‖f - g‖ := by
    have := hCJ (f - g) x
    rwa [ContinuousMap.coe_sub, J_sub'] at this
  have hp : |P.op (A.J ε f) x| ≤ CP * R' :=
    (hCP f x).trans (mul_le_mul_of_nonneg_left hfR hCP0)
  have hpq : |P.op (A.J ε f) x - P.op (A.J ε g) x| ≤ CP * ‖f - g‖ := by
    rw [← Op.op_J_sub P hε f g x]
    exact hCP (f - g) x
  have hκ : |K x| ≤ KM' := by
    have := hKM x (mem_univ x)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hu' := abs_le.1 hu
  have hv' := abs_le.1 hv
  have hexp : |Real.exp (-2 * A.J ε f x) - Real.exp (-2 * A.J ε g x)| ≤
      E * |(-2 * A.J ε f x) - (-2 * A.J ε g x)| :=
    Op.abs_exp_sub_exp_le (by linarith) (by linarith)
  have hev : Real.exp (-2 * A.J ε g x) ≤ E := Real.exp_le_exp.2 (by linarith)
  have hdiff : |(-2 * A.J ε f x) - (-2 * A.J ε g x)| = 2 * |A.J ε f x - A.J ε g x| := by
    rw [show (-2 * A.J ε f x) - (-2 * A.J ε g x) = (-2) * (A.J ε f x - A.J ε g x) by ring,
      abs_mul]
    norm_num
  have hpk : |P.op (A.J ε f) x - K x| ≤ CP * R' + KM' :=
    (abs_sub _ _).trans (add_le_add hp hκ)
  have key : A.Fop P K k (A.J ε f) x - A.Fop P K k (A.J ε g) x =
      (Real.exp (-2 * A.J ε f x) - Real.exp (-2 * A.J ε g x)) * (P.op (A.J ε f) x - K x) +
        Real.exp (-2 * A.J ε g x) * (P.op (A.J ε f) x - P.op (A.J ε g) x) := by
    simp only [Atlas.Fop]
    ring
  rw [key]
  have hexp' : |Real.exp (-2 * A.J ε f x) - Real.exp (-2 * A.J ε g x)| ≤
      E * (2 * (CJ * ‖f - g‖)) := by
    calc |Real.exp (-2 * A.J ε f x) - Real.exp (-2 * A.J ε g x)|
        ≤ E * |(-2 * A.J ε f x) - (-2 * A.J ε g x)| := hexp
      _ = E * (2 * |A.J ε f x - A.J ε g x|) := by rw [hdiff]
      _ ≤ E * (2 * (CJ * ‖f - g‖)) := by gcongr
  calc |(Real.exp (-2 * A.J ε f x) - Real.exp (-2 * A.J ε g x)) * (P.op (A.J ε f) x - K x) +
        Real.exp (-2 * A.J ε g x) * (P.op (A.J ε f) x - P.op (A.J ε g) x)|
      ≤ |Real.exp (-2 * A.J ε f x) - Real.exp (-2 * A.J ε g x)| * |P.op (A.J ε f) x - K x| +
        Real.exp (-2 * A.J ε g x) * |P.op (A.J ε f) x - P.op (A.J ε g) x| := by
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    _ ≤ (E * (2 * (CJ * ‖f - g‖))) * (CP * R' + KM') + E * (CP * ‖f - g‖) := by
        gcongr
    _ = (E * (2 * CJ) * (CP * R' + KM') + E * CP) * ‖f - g‖ := by ring

end RF

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
