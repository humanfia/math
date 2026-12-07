import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.ScalarGeometry

/-! Converting the directional Ricci pinching hypothesis into scalar trace estimates. -/

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

open Bundle Set Filter
open scoped Manifold ContDiff Topology
open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Directional pinching bounds every unit Ricci value above and below by the scalar trace. -/
theorem scalarTrace_compare_unit
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) {κ : ℝ} (x : M)
    (hpinch : ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
      κ * LinearMap.trace ℝ E (((R x).flip w).flip w) ≤
        LinearMap.trace ℝ E (((R x).flip v).flip v))
    (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    3 * κ * LinearMap.trace ℝ E (((R x).flip v).flip v) ≤ scalarTrace g R x ∧
      κ * scalarTrace g R x ≤ 3 * LinearMap.trace ℝ E (((R x).flip v).flip v) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  have hbunit : ∀ i, g.inner x (b i) (b i) = 1 := fun i => by simpa using hb i i
  rw [scalarTrace_eq_sum g R x b hb]
  constructor
  · have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) =>
      hpinch (b i) v (hbunit i) hv)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul,
      Nat.cast_ofNat, ← mul_assoc] using h
  · rw [Finset.mul_sum]
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E)))) =>
      hpinch v (b i) hv (hbunit i))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim, nsmul_eq_mul,
      Nat.cast_ofNat] using h

/-- Sublinear directional pinching controls the difference between scalar curvature and
three times any unit Ricci value. -/
theorem scalarTrace_pinching_unit
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) {C δ : ℝ} (x : M)
    (hpinch : ∀ v w : TangentSpace I x, g.inner x v v = 1 → g.inner x w w = 1 →
      |LinearMap.trace ℝ E (((R x).flip v).flip v) -
        LinearMap.trace ℝ E (((R x).flip w).flip w)| ≤
          C * LinearMap.trace ℝ E (((R x).flip w).flip w) ^ (1 - δ))
    (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    |scalarTrace g R x - 3 * LinearMap.trace ℝ E (((R x).flip v).flip v)| ≤
      3 * C * LinearMap.trace ℝ E (((R x).flip v).flip v) ^ (1 - δ) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := b.inner_eq_ite
  have hbunit : ∀ i, g.inner x (b i) (b i) = 1 := fun i => by simpa using hb i i
  calc
    _ = |∑ i, (LinearMap.trace ℝ E (((R x).flip (b i)).flip (b i)) -
        LinearMap.trace ℝ E (((R x).flip v).flip v))| := by
      rw [Finset.sum_sub_distrib]
      have hsum : (∑ _i : Fin (Module.finrank ℝ (TangentSpace I x)),
          LinearMap.trace ℝ E (((R x).flip v).flip v)) =
          3 * LinearMap.trace ℝ E (((R x).flip v).flip v) := by
        simp [show Module.finrank ℝ (TangentSpace I x) = 3 from hdim]
      rw [hsum]
      congr 2
      exact scalarTrace_eq_sum g R x b hb
    _ ≤ ∑ i, |LinearMap.trace ℝ E (((R x).flip (b i)).flip (b i)) -
        LinearMap.trace ℝ E (((R x).flip v).flip v)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ E),
        C * LinearMap.trace ℝ E (((R x).flip v).flip v) ^ (1 - δ) :=
      Finset.sum_le_sum (fun i _ => hpinch (b i) v (hbunit i) hv)
    _ = _ := by simp [hdim, mul_assoc]

/-- A bound on metric-unit Ricci values extends by homogeneity to all tangent vectors. -/
theorem ricci_bound_of_unit_bound
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) {B : ℝ} (x : M)
    (hunit : ∀ v : TangentSpace I x, g.inner x v v = 1 →
      |LinearMap.trace ℝ E (((R x).flip v).flip v)| ≤ B)
    (v : TangentSpace I x) :
    |LinearMap.trace ℝ E (((R x).flip v).flip v)| ≤ B * g.inner x v v := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g⟩
  change |ricBil R x v v| ≤ B * inner ℝ v v
  by_cases hv : v = 0
  · simp [hv]
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunitv : g.inner x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1 := by
    change inner ℝ (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = 1
    rw [real_inner_self_eq_norm_sq]
    simp [norm_smul, hnorm]
  have hb := hunit (‖v‖⁻¹ • v) hunitv
  change |ricBil R x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v)| ≤ B at hb
  have heq : ricBil R x v v = ‖v‖ ^ 2 * ricBil R x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    field_simp
  rw [real_inner_self_eq_norm_sq, heq, abs_mul, abs_of_nonneg (sq_nonneg _)]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb (sq_nonneg ‖v‖)

/-- Under positive directional pinching, a uniform scalar bound would bound the full
Ricci quadratic form. Consequently the continuation obstruction forces scalar blow-up. -/
theorem scalarTrace_unbounded
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) {T κ : ℝ} (hκ : 0 < κ)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hpinch : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        κ * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v))
    (hblow : ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |LinearMap.trace ℝ E (((R t x).flip v).flip v)| ≤ B * (g t).inner x v v) :
    ¬ ∃ B : ℝ, ∀ t ∈ Ico 0 T, ∀ x, scalarTrace (g t) (R t) x ≤ B := by
  rintro ⟨B, hB⟩
  apply hblow
  refine ⟨B / (3 * κ), ?_⟩
  intro t ht x v
  apply ricci_bound_of_unit_bound (g t) (R t) x _ v
  intro u hu
  have hu0 : u ≠ 0 := by intro h; simpa [h] using hu
  rw [abs_of_pos (hpos t ht x u hu0)]
  apply (le_div_iff₀ (show 0 < 3 * κ by positivity)).mpr
  have hc := (scalarTrace_compare_unit (g t) (R t) hdim x (hpinch t ht x) u hu).1
  nlinarith [hB t ht x]

/-- The sharp scalar rate and the sublinear pinching estimate give the sharp rate in
every unit Ricci direction. This conclusion feeds the sectional algebra in `Geometry`. -/
theorem ricci_rate_of_scalar_rate
    (g : ℝ → RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hdim : Module.finrank ℝ E = 3) {T κ C δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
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
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ))
    (hrate : ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T, ∀ x,
      |(2 / 3 : ℝ) * (T - t) * scalarTrace (g t) (R t) x - 1| ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ Ico 0 T, ∀ t ∈ Ico a T,
      ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
        |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) - 1| ≤ ε := by
  intro ε hε
  let ρ := min (1 / 2 : ℝ) (ε / 4)
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρhalf : ρ ≤ 1 / 2 := min_le_left _ _
  have hρε : 4 * ρ ≤ ε := by have := min_le_right (1 / 2 : ℝ) (ε / 4); linarith
  obtain ⟨B, hB, hthreshold⟩ := pinching_threshold C δ ρ hδ hρ
  obtain ⟨a, ha, hscalar⟩ := hrate ρ hρ
  let b := max a (T - κ / (4 * B))
  have hb : b ∈ Ico 0 T := by
    refine ⟨ha.1.trans (le_max_left _ _), max_lt ha.2 ?_⟩
    have : 0 < κ / (4 * B) := div_pos hκ (by positivity)
    linarith
  refine ⟨b, hb, ?_⟩
  intro t ht x v hv
  have hta : t ∈ Ico a T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
  have ht0 : t ∈ Ico 0 T := ⟨ha.1.trans hta.1, ht.2⟩
  let q := LinearMap.trace ℝ E (((R t x).flip v).flip v)
  let S := scalarTrace (g t) (R t) x
  have hq : 0 < q := hpos t ht0 x v (by intro h; simp [h] at hv)
  have hd : 0 < T - t := sub_pos.mpr ht.2
  have hsrate : |(2 / 3 : ℝ) * (T - t) * S - 1| ≤ ρ := hscalar t hta x
  have hcmp : κ * S ≤ 3 * q :=
    (scalarTrace_compare_unit (g t) (R t) hdim x (hpinch t ht0 x) v hv).2
  have hBd : B * (T - t) ≤ κ / 4 := by
    have htlow : T - κ / (4 * B) ≤ t := (le_max_right _ _).trans ht.1
    have hdt : T - t ≤ κ / (4 * B) := by linarith
    have hmul := (le_div_iff₀ (show 0 < 4 * B by positivity)).mp hdt
    nlinarith
  have hBq : B ≤ q := by
    have hslo := (abs_le.mp hsrate).1
    have h1 : 3 / 4 ≤ (T - t) * S := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 hκ.le
    have h3 := mul_le_mul_of_nonneg_left hcmp hd.le
    apply (mul_le_mul_iff_right₀ hd).mp
    nlinarith
  have hspread : |S - 3 * q| ≤ 3 * ρ * q := by
    have hh := scalarTrace_pinching_unit (g t) (R t) hdim x (hsub t ht0 x) v hv
    have hp := hthreshold q hBq
    calc
      _ ≤ 3 * C * q ^ (1 - δ) := hh
      _ ≤ _ := by nlinarith
  let u := 2 * (T - t) * q
  let s := (2 / 3 : ℝ) * (T - t) * S
  have hsu : |s - u| ≤ ρ * u := by
    have hh := mul_le_mul_of_nonneg_left hspread
      (show 0 ≤ (2 / 3 : ℝ) * (T - t) by positivity)
    have heq : s - u = ((2 / 3 : ℝ) * (T - t)) * (S - 3 * q) := by dsimp [s, u]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 / 3 : ℝ) * (T - t))]
    convert hh using 1 <;> dsimp [u] <;> ring
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu3 : u ≤ 3 := by
    have h1 := (abs_le.mp hsu).1
    have h2 := (abs_le.mp hsrate).2
    have h3 := mul_le_mul_of_nonneg_right hρhalf hu0
    change s - 1 ≤ ρ at h2
    nlinarith
  have herr : |u - 1| ≤ ρ * u + ρ := by
    apply (abs_sub_le u s 1).trans
    exact add_le_add (by simpa only [abs_sub_comm] using hsu) hsrate
  have hsmall := mul_le_mul_of_nonneg_left hu3 hρ.le
  change |u - 1| ≤ ε
  linarith

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
