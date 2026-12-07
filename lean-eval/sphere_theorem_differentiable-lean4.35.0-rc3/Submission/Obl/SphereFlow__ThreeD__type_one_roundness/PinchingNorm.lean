import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.TensorNorm
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.FlowBounds
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.HamiltonPinching

/-! Directional Ricci pinching bounds the intrinsic tracefree Ricci norm. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set
open scoped Manifold ContDiff
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

theorem matrix_tracefree_sq {n : ℕ} (hn : n = 3) (B : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, (B i j - ((∑ k, B k k) / 3) * (if i = j then 1 else 0)) ^ 2) =
      (∑ i, ∑ j, B i j ^ 2) - (∑ i, B i i) ^ 2 / 3 := by
  subst n
  simp only [Fin.sum_univ_three]
  norm_num
  ring

theorem positive_bilinear_sq_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ v w, B v w = B w v)
    (hpos : ∀ v, 0 ≤ B v v) (v w : V) : B v w ^ 2 ≤ B v v * B w w := by
  have h := discrim_le_zero (a := B v v) (b := 2 * B v w) (c := B w w) (fun r : ℝ => by
    have hp := hpos (r • v + w)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, ← hsym v w] at hp
    nlinarith only [hp])
  dsimp [discrim] at h
  nlinarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Trace and tracefree Ricci are orthogonal for the intrinsic tensor norm. -/
theorem tracefreeRicciSq_decomposition
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hdim : Module.finrank ℝ E = 3) (x : M) :
    tracefreeRicciSq g R x = tensorNormSq (I := I) g x (ricBil R x) -
      scalarTrace g R x ^ 2 / 3 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  rw [tracefreeRicciSq_eq_sum g R x b hb,
    tensorNormSq_eq_sum (I := I) g x (ricBil R x) b hb, scalarTrace_eq_sum g R x b hb]
  exact matrix_tracefree_sq hdim (fun i j => ricInt R x (b i) (b j))

/-- For nonnegative symmetric Ricci, its squared norm is at most the scalar square. -/
theorem tensorNormSq_ricci_le_scalarTrace_sq
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (x : M)
    (hsym : ∀ v w, ricInt R x v w = ricInt R x w v)
    (hpos : ∀ v, 0 ≤ ricInt R x v v) :
    tensorNormSq (I := I) g x (ricBil R x) ≤ scalarTrace g R x ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  rw [tensorNormSq_eq_sum (I := I) g x (ricBil R x) b hb, scalarTrace_eq_sum g R x b hb]
  change (∑ i, ∑ j, ricBil R x (b i) (b j) ^ 2) ≤ (∑ i, ricBil R x (b i) (b i)) ^ 2
  calc
    _ ≤ ∑ i, ∑ j, ricBil R x (b i) (b i) * ricBil R x (b j) (b j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        positive_bilinear_sq_le (ricBil R x) hsym hpos (b i) (b j)
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- A uniform spread bound on unit Ricci values bounds the tracefree norm. -/
theorem tracefreeRicciSq_le_of_spread
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hdim : Module.finrank ℝ E = 3) (x : M)
    (hsym : ∀ v w, ricInt R x v w = ricInt R x w v) (ρ : ℝ)
    (hρ : ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
      |LinearMap.trace ℝ E (((R x).flip v).flip v) -
        LinearMap.trace ℝ E (((R x).flip w).flip w)| ≤ ρ) :
    tracefreeRicciSq g R x ≤ 9 * ρ ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  have hn : 0 < Module.finrank ℝ E := by omega
  have h := ricci_sq_le_of_spread g R x hn b hb (fun i j => hsym (b i) (b j)) ρ hρ
  have hn3 : (Module.finrank ℝ E : ℝ) = 3 := by exact_mod_cast hdim
  rw [hn3] at h
  rw [tracefreeRicciSq_decomposition g R hdim x,
    tensorNormSq_eq_sum (I := I) g x (ricBil R x) b hb, scalarTrace_eq_sum g R x b hb]
  change (∑ i, ∑ j, ricInt R x (b i) (b j) ^ 2) -
    (∑ i, ricInt R x (b i) (b i)) ^ 2 / 3 ≤ 9 * ρ ^ 2
  norm_num at h
  exact sub_le_iff_le_add.mpr (h.trans_eq (add_comm _ _))

/-- Power comparison for a positive quantity bounded above and below by fixed multiples
of `S`. The exponent may have either sign. -/
theorem rpow_le_of_two_sided {q S a b p : ℝ}
    (hS : 0 < S) (ha : 0 < a) (hb : 0 < b)
    (hlo : a * S ≤ q) (hhi : q ≤ b * S) :
    q ^ p ≤ (a ^ p + b ^ p) * S ^ p := by
  have hq : 0 < q := (mul_pos ha hS).trans_le hlo
  have ha' : 0 ≤ a ^ p := Real.rpow_nonneg ha.le p
  have hb' : 0 ≤ b ^ p := Real.rpow_nonneg hb.le p
  have hS' : 0 ≤ S ^ p := Real.rpow_nonneg hS.le p
  by_cases hp : 0 ≤ p
  · have h := Real.rpow_le_rpow hq.le hhi hp
    rw [Real.mul_rpow hb.le hS.le] at h
    nlinarith
  · have h := Real.rpow_le_rpow_of_nonpos (mul_pos ha hS) hlo (le_of_not_ge hp)
    rw [Real.mul_rpow ha.le hS.le] at h
    nlinarith

/-- Sublinear directional pinching gives a subquadratic intrinsic tracefree norm bound. -/
theorem tracefreeRicciSq_power_bound
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hdim : Module.finrank ℝ E = 3)
    {κ δ C : ℝ} (hκ : 0 < κ) (x : M)
    (hS : 0 < scalarTrace g R x)
    (hsym : ∀ v w, ricInt R x v w = ricInt R x w v)
    (hpinch : ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
      κ * LinearMap.trace ℝ E (((R x).flip w).flip w) ≤
        LinearMap.trace ℝ E (((R x).flip v).flip v))
    (hsub : ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
      |LinearMap.trace ℝ E (((R x).flip v).flip v) -
        LinearMap.trace ℝ E (((R x).flip w).flip w)| ≤
          C * LinearMap.trace ℝ E (((R x).flip w).flip w) ^ (1 - δ)) :
    tracefreeRicciSq g R x ≤
      (9 * (|C| * ((κ / 3) ^ (1 - δ) + (1 / (3 * κ)) ^ (1 - δ))) ^ 2) *
        scalarTrace g R x ^ (2 - 2 * δ) := by
  let S := scalarTrace g R x
  let A := |C| * ((κ / 3) ^ (1 - δ) + (1 / (3 * κ)) ^ (1 - δ))
  have hspread : ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
      |LinearMap.trace ℝ E (((R x).flip v).flip v) -
        LinearMap.trace ℝ E (((R x).flip w).flip w)| ≤ A * S ^ (1 - δ) := by
    intro v w hv hw
    let q := LinearMap.trace ℝ E (((R x).flip w).flip w)
    have hc := scalarTrace_compare_unit g R hdim x hpinch w hw
    have hlo : (κ / 3) * S ≤ q := by dsimp [S, q]; linarith [hc.2]
    have hhi : q ≤ (1 / (3 * κ)) * S := by
      calc
        q ≤ S / (3 * κ) := by
          apply (le_div_iff₀ (show 0 < 3 * κ by positivity)).mpr
          dsimp [S, q]
          nlinarith [hc.1]
        _ = _ := by ring
    have hp := rpow_le_of_two_sided (p := 1 - δ) hS
      (show 0 < κ / 3 by positivity) (show 0 < 1 / (3 * κ) by positivity) hlo hhi
    have hq : 0 < q := (mul_pos (show 0 < κ / 3 by positivity) hS).trans_le hlo
    calc
      _ ≤ C * q ^ (1 - δ) := hsub v w hv hw
      _ ≤ |C| * q ^ (1 - δ) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hq.le _)
      _ ≤ |C| * (((κ / 3) ^ (1 - δ) + (1 / (3 * κ)) ^ (1 - δ)) * S ^ (1 - δ)) :=
        mul_le_mul_of_nonneg_left hp (abs_nonneg C)
      _ = _ := by dsimp [A]; ring
  have h := tracefreeRicciSq_le_of_spread g R hdim x hsym (A * S ^ (1 - δ)) hspread
  have hp : (S ^ (1 - δ)) ^ (2 : ℕ) = S ^ (2 - 2 * δ) := by
    rw [← Real.rpow_mul_natCast hS.le]
    congr 1
    ring
  rw [mul_pow, hp] at h
  change tracefreeRicciSq g R x ≤ 9 * A ^ 2 * S ^ (2 - 2 * δ)
  simpa only [mul_assoc] using h

variable [I.Boundaryless] [T2Space M] [CompactSpace M] [Nonempty M]
  {T : ℝ} {g : ℝ → RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}

/-- The Ricci form of the supplied flow is symmetric at every point, including time zero. -/
theorem FlowGeometry.ricci_symm (F : FlowGeometry T g c R)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M) (v w : TangentSpace I x) :
    ricInt (R t) x v w = ricInt (R t) x w v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g t⟩
  have hg := Submission.Obl.SphereFlow__Ricci__classical_test_field_bridge.metric_slice_smooth
    g (Ico 0 T) F.smooth ht
  let : IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) :=
    ⟨(g t).inner, hg, fun _ _ _ => rfl⟩
  let : (c t).ContMDiffCovariantDerivative ∞ := (F.connection t ht).1
  obtain ⟨hf, hl, hb⟩ :=
    Submission.Obl.SphereFlow__Ricci__sectional_full_tensor_bound.lowerCurvature_symmetries
      (c t) (F.connection t ht).2.1 (F.connection t ht).2.2.1
      (R t) (F.connection t ht).2.2.2 x
  let Q : TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ]
      TangentSpace I x →ₗ[ℝ] TangentSpace I x := R t x
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  change LinearMap.trace ℝ (TangentSpace I x) ((Q.flip v).flip w) =
    LinearMap.trace ℝ (TangentSpace I x) ((Q.flip w).flip v)
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change inner ℝ (b i) (Q (b i) v w) = inner ℝ (b i) (Q (b i) w v)
  have h1 := hf w (b i) v (b i)
  have h2 := hl v w (b i) (b i)
  have h3 := hb (b i) v w (b i)
  change inner ℝ (Q w (b i) v) (b i) = -inner ℝ (Q (b i) w v) (b i) at h1
  change inner ℝ (Q v w (b i)) (b i) = -inner ℝ (Q v w (b i)) (b i) at h2
  change inner ℝ (Q (b i) v w) (b i) + inner ℝ (Q v w (b i)) (b i) +
    inner ℝ (Q w (b i) v) (b i) = 0 at h3
  calc
    _ = inner ℝ (Q (b i) v w) (b i) := real_inner_comm _ _
    _ = inner ℝ (Q (b i) w v) (b i) := by linarith only [h1, h2, h3]
    _ = _ := real_inner_comm _ _

/-- The frozen positive sublinear pinching hypothesis supplies the additive smallness
of the intrinsic tracefree norm needed by Hamilton's gradient maximum principle. -/
theorem FlowGeometry.tracefreeRicciSq_additive
    (F : FlowGeometry T g c R) (hT : 0 < T) (hdim : Module.finrank ℝ E = 3)
    (hev : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      HasDerivWithinAt (fun s => (g s).inner x v v)
        (-2 * LinearMap.trace ℝ E (((R t x).flip v).flip v)) (Ico 0 T) t)
    {κ δ C : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hsub : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
          LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico 0 T, ∀ x,
      tracefreeRicciSq (g t) (R t) x ≤ ε * scalarTrace (g t) (R t) x ^ 2 + B := by
  have hn : 0 < Module.finrank ℝ E := by omega
  have hSpos (t : ℝ) (ht : t ∈ Ico 0 T) (x : M) :
      0 < scalarTrace (g t) (R t) x := scalarTrace_pos (g t) (R t) hn (hpos t ht) x
  obtain ⟨m, hm, hlow⟩ := F.scalar_uniform_positive hT hdim hev
    (hSpos 0 ⟨le_rfl, hT⟩)
  let A := 9 * (|C| * ((κ / 3) ^ (1 - δ) + (1 / (3 * κ)) ^ (1 - δ))) ^ 2
  intro ε hε
  obtain ⟨B, hB, hb⟩ := subquadratic_power_bound A (2 - 2 * δ) m ε (by linarith) hm hε
  refine ⟨B, hB, ?_⟩
  intro t ht x
  have h := tracefreeRicciSq_power_bound (g t) (R t) hdim hκ x (hSpos t ht x)
    (F.ricci_symm ht x) (hpinch t ht x) (hsub t ht x)
  exact h.trans (hb _ (hlow t ht x))

/-- The two scalar/Ricci norm comparisons used in the gradient evolution certificate. -/
theorem FlowGeometry.ricci_norm_bounds
    (F : FlowGeometry T g c R) (hdim : Module.finrank ℝ E = 3)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : M)
    (hpos : ∀ v : TangentSpace I x, v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) :
    scalarTrace (g t) (R t) x ^ 2 ≤
      3 * tensorNormSq (I := I) (g t) x (ricBil (R t) x) ∧
    tensorNormSq (I := I) (g t) x (ricBil (R t) x) ≤ scalarTrace (g t) (R t) x ^ 2 := by
  constructor
  · have h := tracefreeRicciSq_nonneg (g t) (R t) x
    rw [tracefreeRicciSq_decomposition (g t) (R t) hdim x] at h
    linarith
  · apply tensorNormSq_ricci_le_scalarTrace_sq (g t) (R t) x (F.ricci_symm ht x)
    intro v
    by_cases hv : v = 0
    · subst v
      simp [ricInt]
    · exact (hpos v hv).le

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
