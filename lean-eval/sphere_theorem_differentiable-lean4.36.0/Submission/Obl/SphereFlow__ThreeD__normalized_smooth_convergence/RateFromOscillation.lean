import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Barrier
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TraceAlgebra
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.ScalarIco
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.TraceEstimates

/-!
# The power rate of the normalized Ricci defect from a spatial oscillation bound

Write `Q_t(x, v) = tr (u ↦ R(t,x)(u,v)v)` and `S(t,x)` for the scalar curvature. Assume the
oscillation bound `|Q_t(x,v) - Q_t(y,w)| ≤ C (T - t)^(α - 1)` for `g_t`-unit `v` at `x` and `w`
at `y`. Then:

* at each point `Q_t(x, ·)` lies between `(S/3 ∓ D) g_t` with `D = C (T - t)^(α - 1)`, and
  `|S(t,x) - S(t,y)| ≤ 3 D` (`TraceAlgebra`);
* the minimum principle (`∂ₜ S ≥ (2/3) S²` at a spatial minimum) gives
  `min S(t, ·) ≤ 3 / (2 (T - t))`;
* the maximum principle (`∂ₜ S ≤ 2 λ S` at a spatial maximum where `0 < Ric ≤ λ g`, with
  `λ = S/3 + D`) and the blow-up of `S` (from the roundness hypothesis) give
  `max S(t, ·) ≥ 1 / ((2/3)(T - t) + κ (T - t)^(1 + α))`;
* together: `|2 (T - t) Q_t(x,v) - g_t(v,v)| ≤ C' (T - t)^α g_t(v,v)` on `[0, T)`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

section Rate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Two-sided bounds of the Ricci form at a point by the scalar curvature and the anisotropy. -/
lemma ricInt_bounds_of_aniso (hdim : Module.finrank ℝ E = 3) (b : Module.Basis (Fin 3) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) (D : ℝ)
    (haniso : ∀ v w : E, g.inner x v v = 1 → g.inner x w w = 1 →
      |ricInt R x v v - ricInt R x w w| ≤ D) (v : E) :
    ricInt R x v v ≤
        (traceForm b (fun v w => g.inner x v w) (fun v w => ricInt R x v w) / 3 + D) *
          g.inner x v v ∧
      (traceForm b (fun v w => g.inner x v w) (fun v w => ricInt R x v w) / 3 - D) *
          g.inner x v v ≤ ricInt R x v v := by
  have h := form_bounds_of_aniso hdim (by norm_num) b (bil (E := E) (g.inner x)) (ricBil R x)
    (fun v w => g.symm x v w) (fun v hv => g.pos x v hv) D haniso v
  exact h

/-- Two-point comparison of the scalar curvature. -/
lemma traceForm_two_point_le (hdim : Module.finrank ℝ E = 3) (b : Module.Basis (Fin 3) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x y : M) (D : ℝ)
    (h : ∀ v w : E, g.inner x v v = 1 → g.inner y w w = 1 →
      |ricInt R x v v - ricInt R y w w| ≤ D) :
    |traceForm b (fun v w => g.inner x v w) (fun v w => ricInt R x v w) -
        traceForm b (fun v w => g.inner y v w) (fun v w => ricInt R y v w)| ≤ 3 * D := by
  have h' := abs_traceForm_sub_le hdim b (bil (E := E) (g.inner x)) (bil (E := E) (g.inner y))
    (ricBil R x) (ricBil R y) (fun v w => g.symm x v w) (fun v hv => g.pos x v hv)
    (fun v w => g.symm y v w) (fun v hv => g.pos y v hv) D h
  exact h'

/-- The scalar curvature as a sum over an orthonormal frame. -/
lemma traceForm_eq_sum_frame (hdim : Module.finrank ℝ E = 3) (b : Module.Basis (Fin 3) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M) :
    ∃ e : Fin 3 → E, (∀ i, g.inner x (e i) (e i) = 1) ∧
      traceForm b (fun v w => g.inner x v w) (fun v w => ricInt R x v w) =
        ∑ i, ricInt R x (e i) (e i) := by
  obtain ⟨e, he⟩ := exists_orthonormal_of_posDef hdim (bil (E := E) (g.inner x))
    (fun v w => g.symm x v w) (fun v hv => g.pos x v hv)
  refine ⟨e, fun i => by have h := he i i; simp only [ite_true] at h; exact h, ?_⟩
  have h := traceForm_eq_sum_orthonormal hdim b (bil (E := E) (g.inner x)) (ricBil R x)
    (fun v w => g.symm x v w) e he
  exact h

/-- The final arithmetic of the rate estimate at late times. -/
private lemma rate_algebra {u w Q s D p q C₁ κ : ℝ} (hu : 0 < u) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hC₁ : 0 ≤ C₁) (huD : u * D = C₁ * p) (huq : u * q = p)
    (hQup : Q ≤ (s / 3 + D) * w) (hQlo : (s / 3 - D) * w ≤ Q)
    (hsup : s ≤ 3 / (2 * u) + 3 * D) (hslo : 3 / (2 * u) - 9 * κ / 4 * q - 3 * D ≤ s) :
    |2 * u * Q - w| ≤ (4 * C₁ + 3 * κ / 2) * p * w := by
  have h3 : 3 / (2 * u) = 3 * (1 / (2 * u)) := by ring
  have hA : s / 3 + D ≤ 1 / (2 * u) + 2 * D := by linarith
  have hB : 1 / (2 * u) - 3 * κ / 4 * q - 2 * D ≤ s / 3 - D := by linarith
  have h1 : 2 * u * Q ≤ 2 * u * ((1 / (2 * u) + 2 * D) * w) :=
    mul_le_mul_of_nonneg_left (hQup.trans (mul_le_mul_of_nonneg_right hA hw)) (by positivity)
  have h2 : 2 * u * ((1 / (2 * u) - 3 * κ / 4 * q - 2 * D) * w) ≤ 2 * u * Q :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hB hw).trans hQlo) (by positivity)
  have e1 : 2 * u * ((1 / (2 * u) + 2 * D) * w) = w + 4 * (u * D) * w := by
    field_simp; ring
  have e2 : 2 * u * ((1 / (2 * u) - 3 * κ / 4 * q - 2 * D) * w) =
      w - 3 * κ / 2 * (u * q) * w - 4 * (u * D) * w := by
    field_simp; ring
  rw [huD] at e1 e2
  rw [huq] at e2
  rw [e1] at h1
  rw [e2] at h2
  have hκp : 0 ≤ 3 * κ / 2 * p * w := by positivity
  have hCp : 0 ≤ 4 * (C₁ * p) * w := by positivity
  rw [abs_le]
  constructor
  · have : -((4 * C₁ + 3 * κ / 2) * p * w) = -(4 * (C₁ * p) * w) - 3 * κ / 2 * p * w := by ring
    linarith
  · have : (4 * C₁ + 3 * κ / 2) * p * w = 4 * (C₁ * p) * w + 3 * κ / 2 * p * w := by ring
    linarith

variable [CompleteSpace E] [IsManifold I (⊤ : ℕ∞) M] [ModelWithCorners.Boundaryless I]
  [T2Space M] [CompactSpace M] [Nonempty M]

set_option maxHeartbeats 20000000 in
/-- **The power rate from the oscillation bound.** -/
theorem rate_of_oscillation (T : ℝ)
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hdim : Module.finrank ℝ E = 3) (hT : 0 < T)
    (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
      (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
      (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (E →L[ℝ] E →L[ℝ] ℝ) p.2
        ((g p.1).inner p.2)) (Set.prod (Set.Ico 0 T) Set.univ))
    (hflow : ∀ t ∈ Set.Ico 0 T,
      CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) ∧ (c t).torsion = 0 ∧
      @LeanEval.Geometry.SphereTheorem.IsMetricCompatible E _ _ H _ I M _ _ _
        (Bundle.RiemannianBundle.mk (g t)) (c t) ∧
      (∀ X Y Z : (x : M) → TangentSpace I x,
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (X x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
        ContMDiff I (ModelWithCorners.tangent I) (⊤ : ℕ∞)
          (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
        ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x) ∧
      (∀ x (v : TangentSpace I x), HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Set.Ico 0 T) t))
    (hsec : ∀ ε : ℝ, 0 < ε → ∃ t₀ ∈ Set.Ico 0 T, ∀ t ∈ Set.Ico t₀ T, ∀ x (u v : TangentSpace I x),
      |4 * (T - t) * (g t).inner x (R t x u v v) u -
          ((g t).inner x u u * (g t).inner x v v - (g t).inner x u v ^ 2)| ≤
        ε * ((g t).inner x u u * (g t).inner x v v))
    (hosc : ∃ C α : ℝ, 0 < α ∧ ∀ t ∈ Set.Ico 0 T, ∀ x y (v : TangentSpace I x)
      (w : TangentSpace I y), (g t).inner x v v = 1 → (g t).inner y w w = 1 →
      |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t y).flip w).flip w)| ≤ C * (T - t) ^ (α - 1)) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v : TangentSpace I x),
      |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) - (g t).inner x v v| ≤
        C * (T - t) ^ α * (g t).inner x v v := by
  obtain ⟨C₀, α₀, hα₀, hosc⟩ := hosc
  have hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) (⊤ : ℕ∞) :=
    fun t ht => (hflow t ht).1
  have htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0 := fun t ht => (hflow t ht).2.1
  have hmet := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).2.2.1
  have hR := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).2.2.2.1
  have hev := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).2.2.2.2
  set b : Module.Basis (Fin 3) ℝ E := Module.finBasisOfFinrankEq ℝ E hdim with hb
  set C₁ : ℝ := max C₀ 0 with hC₁def
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  set D : ℝ → ℝ := fun t => C₁ * (T - t) ^ (α₀ - 1) with hD
  have hDnn : ∀ t ∈ Ico 0 T, 0 ≤ D t := fun t ht =>
    mul_nonneg hC₁ (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  have hosc' : ∀ t ∈ Ico 0 T, ∀ x y (v w : E), (g t).inner x v v = 1 →
      (g t).inner y w w = 1 → |ricInt (R t) x v v - ricInt (R t) y w w| ≤ D t := by
    intro t ht x y v w hv hw
    refine (hosc t ht x y v w hv hw).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)
  -- pointwise bounds and the two-point comparison
  have hF1 : ∀ t ∈ Ico 0 T, ∀ x (v : E),
      ricInt (R t) x v v ≤ (Sint b g R t x / 3 + D t) * (g t).inner x v v ∧
        (Sint b g R t x / 3 - D t) * (g t).inner x v v ≤ ricInt (R t) x v v :=
    fun t ht x v => ricInt_bounds_of_aniso hdim b (g t) (R t) x (D t)
      (fun v w hv hw => hosc' t ht x x v w hv hw) v
  have hF2 : ∀ t ∈ Ico 0 T, ∀ x y, |Sint b g R t x - Sint b g R t y| ≤ 3 * D t :=
    fun t ht x y => traceForm_two_point_le hdim b (g t) (R t) x y (D t)
      (fun v w hv hw => hosc' t ht x y v w hv hw)
  -- roundness near the extinction time
  obtain ⟨t₁, ht₁, hround⟩ :=
    ricci_roundness_of_sectional_roundness T g R hdim hsec (1 / 2) (by norm_num)
  have ht₁0 : (0 : ℝ) ≤ t₁ := ht₁.1
  have hQlow : ∀ t ∈ Ico t₁ T, ∀ x (v : E),
      (g t).inner x v v / (4 * (T - t)) ≤ ricInt (R t) x v v := by
    intro t ht x v
    have h := hround t ht x v
    have hu : 0 < T - t := sub_pos.mpr ht.2
    rw [abs_le] at h
    rw [div_le_iff₀ (by positivity)]
    change (g t).inner x v v ≤ LinearMap.trace ℝ E (((R t x).flip v).flip v) * (4 * (T - t))
    nlinarith [h.1]
  have hpos : ∀ t ∈ Ico t₁ T, ∀ x (v : E), v ≠ 0 → 0 < ricInt (R t) x v v := by
    intro t ht x v hv
    have hu : 0 < 4 * (T - t) := by linarith [ht.2]
    exact lt_of_lt_of_le (div_pos ((g t).pos x v hv) hu) (hQlow t ht x v)
  have hSlow : ∀ t ∈ Ico t₁ T, ∀ x, 3 / (4 * (T - t)) ≤ Sint b g R t x := by
    intro t ht x
    obtain ⟨e, he, hS⟩ := traceForm_eq_sum_frame hdim b (g t) (R t) x
    change 3 / (4 * (T - t)) ≤ traceForm b _ _
    rw [hS]
    have h1 : ∀ i, 1 / (4 * (T - t)) ≤ ricInt (R t) x (e i) (e i) := by
      intro i
      have h := hQlow t ht x (e i)
      rwa [he i] at h
    calc 3 / (4 * (T - t)) = ∑ _i : Fin 3, 1 / (4 * (T - t)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul, Nat.cast_ofNat]
          ring
      _ ≤ ∑ i, ricInt (R t) x (e i) (e i) := Finset.sum_le_sum fun i _ => h1 i
  -- the maximum and minimum principles
  have hcont := Sint_continuousOn_Ico b T g c R hsm hcs htor hmet hR
  have hF4 := exists_le_extinction_of_min_evolution (fun t x => Sint b g R t x) hcont
    (fun t ht x hx => Sint_min_Ico b T g c R hsm hcs htor hmet hR hev rfl ht x hx)
  set K : ℝ := 8 * C₁ / 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hmax : ∀ t ∈ Ioo t₁ T, ∀ x, (∀ y, Sint b g R t y ≤ Sint b g R t x) →
      ∃ d, HasDerivAt (fun s => Sint b g R s x) d t ∧
        d ≤ (2 / 3 + K * (T - t) ^ α₀) * Sint b g R t x ^ 2 := by
    intro t ht x hx
    have htI : t ∈ Ico t₁ T := ⟨ht.1.le, ht.2⟩
    have ht0 : t ∈ Ico 0 T := ⟨ht₁0.trans ht.1.le, ht.2⟩
    have ht0' : t ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht₁0 ht.1, ht.2⟩
    obtain ⟨d, hd, hdle⟩ := Sint_max_Ico b T g c R hsm hcs htor hmet hR hev ht0' x hx
      (Sint b g R t x / 3 + D t) (hpos t htI x) (fun v => (hF1 t ht0 x v).1)
    refine ⟨d, hd, hdle.trans ?_⟩
    have hu : 0 < T - t := sub_pos.mpr ht.2
    have hSl := hSlow t htI x
    have hSpos : 0 < Sint b g R t x := lt_of_lt_of_le (by positivity) hSl
    have hDK : 2 * D t ≤ K * (T - t) ^ α₀ * Sint b g R t x := by
      have h1 : K * (T - t) ^ α₀ * (3 / (4 * (T - t))) = 2 * D t := by
        simp only [hD, hK]
        rw [Real.rpow_sub_one hu.ne']
        field_simp
        ring
      rw [← h1]
      gcongr
    nlinarith [mul_le_mul_of_nonneg_right hDK hSpos.le]
  have hblow : ∀ B : ℝ, ∃ t' ∈ Ico 0 T, ∀ t ∈ Ico t' T, ∀ x, B < Sint b g R t x := by
    intro B
    have hε : 0 < 3 / (4 * (|B| + 1)) := by positivity
    refine ⟨max t₁ (T - 3 / (4 * (|B| + 1))),
      ⟨ht₁0.trans (le_max_left _ _), max_lt ht₁.2 (by linarith)⟩, ?_⟩
    intro t ht x
    have htI : t ∈ Ico t₁ T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have hu : 0 < T - t := sub_pos.mpr ht.2
    have hsmall : T - t ≤ 3 / (4 * (|B| + 1)) := by
      have := (le_max_right _ _).trans ht.1
      linarith
    have h1 : |B| + 1 ≤ 3 / (4 * (T - t)) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hsmall
      nlinarith [abs_nonneg B]
    linarith [le_abs_self B, hSlow t htI x]
  have hF5 := exists_ge_of_max_evolution (fun t x => Sint b g R t x) ht₁0 ht₁.2 hK0 hα₀ hcont
    hmax hblow
  -- constants
  set κ : ℝ := K / (1 + α₀) + 1 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set K₂ : ℝ := 4 * C₁ + 3 * κ / 2 with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  -- bounds on the early interval `[0, t₁]`
  have hIcc : Icc 0 t₁ ⊆ Ico 0 T := Icc_subset_Ico_right ht₁.2
  obtain ⟨BS, hBS⟩ : ∃ BS : ℝ, ∀ t ∈ Icc 0 t₁, ∀ x, |Sint b g R t x| ≤ BS := by
    have hc' := hcont.mono (prod_mono hIcc subset_rfl)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc'
    exact ⟨B, fun t ht x => by simpa using hB (t, x) ⟨ht, mem_univ x⟩⟩
  obtain ⟨BD, hBD⟩ : ∃ BD : ℝ, ∀ t ∈ Icc 0 t₁, D t ≤ BD := by
    have hc : ContinuousOn D (Icc 0 t₁) := by
      intro t ht
      have hu : 0 < T - t := by linarith [ht.2, ht₁.2]
      exact (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl hu.ne'))).continuousWithinAt
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact ⟨B, fun t ht => (le_abs_self _).trans (by simpa using hB t ht)⟩
  set A₀ : ℝ := 2 * T * (|BS| / 3 + |BD|) + 1 with hA₀
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hTt₁ : 0 < T - t₁ := sub_pos.mpr ht₁.2
  set C₂ : ℝ := A₀ / (T - t₁) ^ α₀ with hC₂
  have hC₂0 : 0 ≤ C₂ := div_nonneg hA₀0 (Real.rpow_nonneg hTt₁.le _)
  refine ⟨max K₂ C₂, α₀, le_max_of_le_left hK₂0, hα₀, ?_⟩
  intro t ht x v
  have hu : 0 < T - t := sub_pos.mpr ht.2
  have hw : 0 ≤ (g t).inner x v v := ((g t).toCore x).re_inner_nonneg v
  have hupow : 0 ≤ (T - t) ^ α₀ := Real.rpow_nonneg hu.le _
  obtain ⟨hQup, hQlo⟩ := hF1 t ht x v
  change |2 * (T - t) * ricInt (R t) x v v - (g t).inner x v v| ≤ _
  set s := Sint b g R t x with hs
  set w := (g t).inner x v v with hwdef
  set Q := ricInt (R t) x v v with hQdef
  have huD : (T - t) * D t = C₁ * (T - t) ^ α₀ := by
    simp only [hD]
    rw [Real.rpow_sub_one hu.ne']
    field_simp
  rcases le_or_gt t t₁ with htt | htt
  · -- early times
    have htI : t ∈ Icc 0 t₁ := ⟨ht.1, htt⟩
    have hS := hBS t htI x
    have hDt := hBD t htI
    have hD0 := hDnn t ht
    have hQabs : |Q| ≤ (|BS| / 3 + |BD|) * w := by
      rw [abs_le]
      have hsabs : |s| ≤ |BS| := hS.trans (le_abs_self _)
      have hs1 : s / 3 + D t ≤ |BS| / 3 + |BD| := by
        have := le_abs_self s
        have := le_abs_self BD
        linarith
      have hs2 : -(|BS| / 3 + |BD|) ≤ s / 3 - D t := by
        have := neg_abs_le s
        have := le_abs_self BD
        linarith
      constructor
      · calc -((|BS| / 3 + |BD|) * w) = -(|BS| / 3 + |BD|) * w := by ring
          _ ≤ (s / 3 - D t) * w := mul_le_mul_of_nonneg_right hs2 hw
          _ ≤ Q := hQlo
      · exact hQup.trans (mul_le_mul_of_nonneg_right hs1 hw)
    have hTt : T - t ≤ T := by linarith [ht.1]
    have h1 : |2 * (T - t) * Q - w| ≤ A₀ * w := by
      calc |2 * (T - t) * Q - w| ≤ |2 * (T - t) * Q| + |w| := abs_sub _ _
        _ = 2 * (T - t) * |Q| + w := by
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * (T - t)), abs_of_nonneg hw]
        _ ≤ 2 * T * ((|BS| / 3 + |BD|) * w) + w := by
            gcongr
        _ = A₀ * w := by rw [hA₀]; ring
    have h2 : A₀ ≤ C₂ * (T - t) ^ α₀ := by
      rw [hC₂, div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hTt₁ _)]
      gcongr
    calc |2 * (T - t) * Q - w| ≤ A₀ * w := h1
      _ ≤ C₂ * (T - t) ^ α₀ * w := mul_le_mul_of_nonneg_right h2 hw
      _ ≤ max K₂ C₂ * (T - t) ^ α₀ * w := by gcongr; exact le_max_right _ _
  · -- late times
    have ht' : t ∈ Ioo t₁ T := ⟨htt, ht.2⟩
    obtain ⟨x₁, hx₁⟩ := hF4 t ⟨lt_of_le_of_lt ht₁0 htt, ht.2⟩
    obtain ⟨x₂, hx₂⟩ := hF5 t ht'
    have h1 := hF2 t ht x x₁
    have h2 := hF2 t ht x x₂
    rw [abs_le] at h1 h2
    have hD0 := hDnn t ht
    -- the lower barrier value
    have hL : 3 / (2 * (T - t)) - 9 * κ / 4 * (T - t) ^ (α₀ - 1) ≤
        1 / ((2 / 3) * (T - t) + (K / (1 + α₀) + 1) * (T - t) ^ (1 + α₀)) := by
      have hpow1 : (T - t) ^ (1 + α₀) = (T - t) * (T - t) ^ α₀ := by
        rw [Real.rpow_add hu, Real.rpow_one]
      have hpow2 : (T - t) ^ (α₀ - 1) = (T - t) ^ α₀ / (T - t) := Real.rpow_sub_one hu.ne' _
      rw [← hκ, hpow1, hpow2]
      set p := (T - t) ^ α₀
      set u := T - t
      have hp : 0 ≤ p := hupow
      set a := (2 / 3 : ℝ) * u with ha
      set e := κ * (u * p) with he
      have ha0 : 0 < a := by positivity
      have he0 : 0 ≤ e := by positivity
      have key : 3 / (2 * u) - 9 * κ / 4 * (p / u) = 1 / a - e / a ^ 2 := by
        rw [ha, he]; field_simp; ring
      rw [key]
      have hdiff : 1 / (a + e) - (1 / a - e / a ^ 2) = e ^ 2 / (a ^ 2 * (a + e)) := by
        field_simp; ring
      have : 0 ≤ e ^ 2 / (a ^ 2 * (a + e)) := by positivity
      linarith
    have hsup : s ≤ 3 / (2 * (T - t)) + 3 * D t := by
      have : s ≤ Sint b g R t x₁ + 3 * D t := by linarith [h1.2]
      exact this.trans (by linarith [hx₁])
    have hslo : 3 / (2 * (T - t)) - 9 * κ / 4 * (T - t) ^ (α₀ - 1) - 3 * D t ≤ s := by
      have : Sint b g R t x₂ - 3 * D t ≤ s := by linarith [h2.1]
      have h3 : 3 / (2 * (T - t)) - 9 * κ / 4 * (T - t) ^ (α₀ - 1) ≤ Sint b g R t x₂ :=
        hL.trans hx₂
      linarith
    have hupow' : (T - t) * (T - t) ^ (α₀ - 1) = (T - t) ^ α₀ := by
      rw [Real.rpow_sub_one hu.ne']
      field_simp
    have h := rate_algebra hu hw hupow hκ0 hC₁ huD hupow' hQup hQlo hsup hslo
    calc |2 * (T - t) * Q - w| ≤ (4 * C₁ + 3 * κ / 2) * (T - t) ^ α₀ * w := h
      _ = K₂ * (T - t) ^ α₀ * w := by rw [hK₂]
      _ ≤ max K₂ C₂ * (T - t) ^ α₀ * w := by gcongr; exact le_max_left _ _

end Rate

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
