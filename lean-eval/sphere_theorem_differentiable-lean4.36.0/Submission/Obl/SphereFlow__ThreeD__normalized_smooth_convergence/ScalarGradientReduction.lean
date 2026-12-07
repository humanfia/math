import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.IntrinsicGradient
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.RateFromOscillation
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.Anisotropy
import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.DecayReduction

/-!
# Reduction of the metric power rate to a scalar-gradient estimate

The supplied anisotropy controls the difference between a unit Ricci value and
one third of the scalar curvature. A power bound for the intrinsic scalar
gradient controls the remaining spatial variation. The compact early interval
is handled using the supplied positive directional pinching.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ModelWithCorners.Boundaryless I] [T2Space M]

section Regularity

variable {n : ℕ} (b : Module.Basis (Fin n) ℝ E)
  (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
  (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
  (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
  (hsm : ContMDiffOn (ModelWithCorners.prod (modelWithCornersSelf ℝ ℝ) I)
    (ModelWithCorners.prod I (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) (⊤ : ℕ∞)
    (fun p : ℝ × M => @Bundle.TotalSpace.mk' M
      (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      (E →L[ℝ] E →L[ℝ] ℝ) p.2 ((g p.1).inner p.2)) (Ico 0 T ×ˢ univ))
  (hcs : ∀ t ∈ Ico 0 T, CovariantDerivative.ContMDiffCovariantDerivative (c t) ∞)
  (htor : ∀ t ∈ Ico 0 T, (c t).torsion = 0)
  (hmet : ∀ t ∈ Ico 0 T, @LeanEval.Geometry.SphereTheorem.IsMetricCompatible
    E _ _ H _ I M _ _ _ (Bundle.RiemannianBundle.mk (g t)) (c t))
  (hR : ∀ t ∈ Ico 0 T, ∀ X Y Z : (x : M) → TangentSpace I x,
    ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (X x)) →
    ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Y x)) →
    ContMDiff I I.tangent ∞ (fun x => Bundle.TotalSpace.mk' E x (Z x)) →
    ∀ x, R t x (X x) (Y x) (Z x) = LeanEval.Geometry.SphereTheorem.curv (c t) X Y Z x)

include hsm hcs htor hmet hR in
/-- Scalar curvature is smooth on each time slice, including time zero. -/
theorem Sint_contMDiff_Ico {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContMDiff I (modelWithCornersSelf ℝ ℝ) ∞ (Sint b g R t) := by
  intro x
  let s := scal (DcoT I b T x) (gco b g x) (invMat (gco b g x))
  have hc : ContDiffOn ℝ ∞ (fun y => s (t, y)) (extChartAt I x).target :=
    (ScoT_contDiffOn b T g hsm x).comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun y hy => ⟨ht, hy⟩)
  have hx := hc.contDiffAt ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hs : ContMDiffAt I (modelWithCornersSelf ℝ ℝ) ∞
      (fun y => s (t, extChartAt I x y)) x :=
    hx.contMDiffAt.comp x (contMDiffAt_extChartAt' (mem_chart_source H x))
  have he : Sint b g R t =ᶠ[𝓝 x] (fun y => s (t, extChartAt I x y)) := by
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    exact Sint_eq_T b T g c R hsm hcs htor hmet hR x ht hy
  exact he.contMDiffAt_iff.mpr hs

end Regularity

omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- Fixed directional pinching bounds every unit Ricci value by the scalar trace. -/
lemma unit_ricci_le_scalar_of_ratio
    (hdim : Module.finrank ℝ E = 3) (b : Module.Basis (Fin 3) ℝ E)
    (g : Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) {ε : ℝ} (hε : 0 < ε)
    (hratio : ∀ x (v w : TangentSpace I x), g.inner x v v = 1 → g.inner x w w = 1 →
      ε * ricInt R x w w ≤ ricInt R x v v)
    (x : M) (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    ricInt R x v v ≤ traceForm b (fun v w => g.inner x v w)
      (fun v w => ricInt R x v w) / (3 * ε) := by
  obtain ⟨e, he, htrace⟩ := traceForm_eq_sum_frame hdim b g R x
  apply (le_div_iff₀ (by positivity : 0 < 3 * ε)).mpr
  rw [htrace]
  calc
    ricInt R x v v * (3 * ε) = ∑ _i : Fin 3, ε * ricInt R x v v := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      ring
    _ ≤ ∑ i, ricInt R x (e i) (e i) :=
      Finset.sum_le_sum fun i _ => hratio x (e i) v (he i) hv


omit [CompleteSpace E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
/-- Extend a unit Ricci oscillation bound from a late tail to the whole time
interval using compactness of the scalar curvature and fixed positive pinching. -/
theorem unit_ricci_oscillation_extend [CompactSpace M]
    (hdim : Module.finrank ℝ E = 3) (b : Module.Basis (Fin 3) ℝ E)
    (T : ℝ) (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E)
    (hcont : ContinuousOn (fun p : ℝ × M => Sint b g R p.1 p.2) (Ico 0 T ×ˢ univ))
    {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x), v ≠ 0 → 0 < ricInt (R t) x v v)
    (hratio : ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
      (g t).inner x v v = 1 → (g t).inner x w w = 1 →
      ε * ricInt (R t) x w w ≤ ricInt (R t) x v v)
    {a C α : ℝ} (ha : a ∈ Ico 0 T)
    (htail : ∀ t ∈ Ico a T, ∀ x y (v : TangentSpace I x) (w : TangentSpace I y),
      (g t).inner x v v = 1 → (g t).inner y w w = 1 →
      |ricInt (R t) x v v - ricInt (R t) y w w| ≤ C * (T - t) ^ (α - 1)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t ∈ Ico 0 T,
      ∀ x y (v : TangentSpace I x) (w : TangentSpace I y),
      (g t).inner x v v = 1 → (g t).inner y w w = 1 →
      |ricInt (R t) x v v - ricInt (R t) y w w| ≤ C' * (T - t) ^ (α - 1) := by
  have hI : Icc 0 a ⊆ Ico 0 T := Icc_subset_Ico_right ha.2
  let d : ℝ → ℝ := fun t => (T - t) ^ (1 - α)
  have hdc : ContinuousOn (fun p : ℝ × M => d p.1) (Icc 0 a ×ˢ univ) := by
    intro p hp
    have ht : p.1 < T := hp.1.2.trans_lt ha.2
    exact ((continuousAt_const.sub continuousAt_fst).rpow_const
      (Or.inl (sub_pos.mpr ht).ne')).continuousWithinAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    (hdc.mul (hcont.mono (prod_mono hI subset_rfl)))
  let L := |B| / (3 * ε)
  have hL : 0 ≤ L := div_nonneg (abs_nonneg B) (by positivity)
  let C' := max C (2 * L)
  refine ⟨C', hL.trans (by dsimp [C']; linarith [le_max_right C (2 * L)]), ?_⟩
  intro t ht x y v w hv hw
  by_cases hta : a ≤ t
  · exact (htail t ⟨hta, ht.2⟩ x y v w hv hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (sub_pos.mpr ht.2).le _))
  have hte : t ∈ Icc 0 a := ⟨ht.1, (lt_of_not_ge hta).le⟩
  have hd : 0 < d t := Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _
  have hunit : ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
      0 ≤ d t * ricInt (R t) x v v ∧ d t * ricInt (R t) x v v ≤ L := by
    intro x v hv
    have hvne : v ≠ 0 := by intro h; simp [h] at hv
    refine ⟨mul_nonneg hd.le (hpos t ht x v hvne).le, ?_⟩
    have hQ := unit_ricci_le_scalar_of_ratio hdim b (g t) (R t) hε (hratio t ht) x v hv
    have hS : d t * Sint b g R t x ≤ |B| := by
      have h := hB (t, x) ⟨hte, mem_univ _⟩
      have h' : |d t * Sint b g R t x| ≤ B := by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using h
      exact (le_abs_self _).trans (h'.trans (le_abs_self B))
    apply (le_div_iff₀ (by positivity : 0 < 3 * ε)).mpr
    have hQ' := (le_div_iff₀ (by positivity : 0 < 3 * ε)).mp hQ
    change ricInt (R t) x v v * (3 * ε) ≤ Sint b g R t x at hQ'
    have := mul_le_mul_of_nonneg_left hQ' hd.le
    nlinarith
  obtain ⟨hx0, hxL⟩ := hunit x v hv
  obtain ⟨hy0, hyL⟩ := hunit y w hw
  have habs : |d t * ricInt (R t) x v v - d t * ricInt (R t) y w w| ≤ 2 * L := by
    rw [abs_le]
    constructor <;> linarith
  rw [← mul_sub, abs_mul, abs_of_pos hd] at habs
  have he : d t * (T - t) ^ (α - 1) = 1 := by
    dsimp only [d]
    rw [← Real.rpow_add (sub_pos.mpr ht.2), show (1 - α) + (α - 1) = 0 by ring,
      Real.rpow_zero]
  apply (mul_le_mul_iff_right₀ hd).mp
  calc
    d t * |ricInt (R t) x v v - ricInt (R t) y w w| ≤ 2 * L := habs
    _ ≤ C' := le_max_right _ _
    _ = d t * (C' * (T - t) ^ (α - 1)) := by rw [mul_left_comm, he, mul_one]

variable [CompactSpace M] [ConnectedSpace M]

/-- The only extra input needed to obtain Ricci oscillation is an intrinsic
scalar-gradient power estimate. -/
theorem unit_ricci_oscillation_of_intrinsic_gradient (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
    (g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _))
    (c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _))
    (R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E) (hdim : Module.finrank ℝ E = 3)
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
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
        (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
        ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
          ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
            LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
          |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
              LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    (hgradient : ∃ a B β : ℝ, a ∈ Ico 0 T ∧ 0 ≤ B ∧ 0 < β ∧
      ∀ t ∈ Ico a T, ∀ x (v : TangentSpace I x),
        (mvfderiv I (Sint b g R t) x v) ^ 2 ≤
          B * (T - t) ^ (β - 3) * (g t).inner x v v) :
    ∃ C α : ℝ, 0 < α ∧ ∀ t ∈ Ico 0 T,
      ∀ x y (v : TangentSpace I x) (w : TangentSpace I y),
        (g t).inner x v v = 1 → (g t).inner y w w = 1 →
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            LinearMap.trace ℝ E (((R t y).flip w).flip w)| ≤ C * (T - t) ^ (α - 1) := by
  obtain ⟨ε, δ, C₀, hε, hδ, hpin⟩ := hpinch
  obtain ⟨a₀, B, β, ha₀, hB, hβ, hgrad⟩ := hgradient
  have hcs := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).1
  have htor := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).2.1
  have hmet := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).2.2.1
  have hR := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).2.2.2.1
  have hev := fun t (ht : t ∈ Ico 0 T) => (hflow t ht).2.2.2.2
  have hS := fun t (ht : t ∈ Ico 0 T) => Sint_contMDiff_Ico b T g c R hsm hcs htor hmet hR ht
  obtain ⟨aS, haS, CS, hCS, hoscS⟩ := scalar_oscillation_of_intrinsic_gradient T g R hdim
    hsm hev hsec (Sint b g R) hS ha₀ hB hβ hgrad
  obtain ⟨α₀, K, hα₀, hK, aA, haA, haniso⟩ :=
    normalized_ricci_anisotropy_decay T g R hdim hδ
      (fun t ht x v w hv hw => ((hpin t ht x v w).2 hv hw).2) hsec
  let α := min α₀ (β / 4)
  have hα : 0 < α := lt_min hα₀ (by positivity)
  let a := max aA (max aS (T - 1))
  have ha : a ∈ Ico 0 T :=
    ⟨haA.1.trans (le_max_left _ _), max_lt haA.2 (max_lt haS.2 (by linarith))⟩
  have htail : ∀ t ∈ Ico a T, ∀ x y (v : TangentSpace I x) (w : TangentSpace I y),
      (g t).inner x v v = 1 → (g t).inner y w w = 1 →
      |ricInt (R t) x v v - ricInt (R t) y w w| ≤
        (K + CS / 3) * (T - t) ^ (α - 1) := by
    intro t ht x y v w hv hw
    have htA : t ∈ Ico aA T := ⟨(le_max_left _ _).trans ht.1, ht.2⟩
    have htS : t ∈ Ico aS T :=
      ⟨(le_max_left _ _).trans ((le_max_right _ _).trans ht.1), ht.2⟩
    have hr : 0 < T - t := sub_pos.mpr ht.2
    have hr1 : T - t ≤ 1 := by
      have h := (le_max_right aS (T - 1)).trans ((le_max_right aA _).trans ht.1)
      linarith
    have hpA : (T - t) ^ (α₀ - 1) ≤ (T - t) ^ (α - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (sub_le_sub_right (min_le_left _ _) 1)
    have hpS : (T - t) ^ (β / 4 - 1) ≤ (T - t) ^ (α - 1) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (sub_le_sub_right (min_le_right _ _) 1)
    have han : ∀ x (v w : TangentSpace I x),
        (g t).inner x v v = 1 → (g t).inner x w w = 1 →
        |ricInt (R t) x v v - ricInt (R t) x w w| ≤
          (K / 2) * (T - t) ^ (α - 1) := by
      intro x v w hv hw
      have h := haniso t htA x v w hv hw
      change |2 * (T - t) * ricInt (R t) x v v -
        2 * (T - t) * ricInt (R t) x w w| ≤ K * (T - t) ^ α₀ at h
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * (T - t))] at h
      have he : (2 * (T - t)) * ((K / 2) * (T - t) ^ (α₀ - 1)) =
          K * (T - t) ^ α₀ := by
        rw [Real.rpow_sub_one hr.ne']
        field_simp
      have h1 : |ricInt (R t) x v v - ricInt (R t) x w w| ≤
          (K / 2) * (T - t) ^ (α₀ - 1) := by
        apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2 * (T - t))).mp
        rwa [he]
      exact h1.trans (mul_le_mul_of_nonneg_left hpA (by positivity))
    have hcenter : ∀ x (v : TangentSpace I x), (g t).inner x v v = 1 →
        |ricInt (R t) x v v - Sint b g R t x / 3| ≤
          (K / 2) * (T - t) ^ (α - 1) := by
      intro x v hv
      have h := ricInt_bounds_of_aniso hdim b (g t) (R t) x
        ((K / 2) * (T - t) ^ (α - 1)) (han x) v
      change ricInt (R t) x v v ≤ (Sint b g R t x / 3 + _) * (g t).inner x v v ∧
        (Sint b g R t x / 3 - _) * (g t).inner x v v ≤ ricInt (R t) x v v at h
      rw [hv, mul_one, mul_one] at h
      rw [abs_le]
      constructor <;> linarith [h.1, h.2]
    have hs : |Sint b g R t x - Sint b g R t y| ≤ CS * (T - t) ^ (α - 1) :=
      (hoscS t htS x y).trans (mul_le_mul_of_nonneg_left hpS hCS)
    have he : ricInt (R t) x v v - ricInt (R t) y w w =
        (ricInt (R t) x v v - Sint b g R t x / 3) +
        (Sint b g R t x - Sint b g R t y) / 3 +
        (Sint b g R t y / 3 - ricInt (R t) y w w) := by ring
    rw [he]
    calc
      _ ≤ |ricInt (R t) x v v - Sint b g R t x / 3| +
          |(Sint b g R t x - Sint b g R t y) / 3| +
          |Sint b g R t y / 3 - ricInt (R t) y w w| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (K / 2) * (T - t) ^ (α - 1) +
          (CS * (T - t) ^ (α - 1)) / 3 + (K / 2) * (T - t) ^ (α - 1) := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_sub_comm (Sint b g R t y / 3)]
        gcongr
        · exact hcenter x v hv
        · exact hcenter y w hw
      _ = _ := by ring
  obtain ⟨C, _, hC⟩ := unit_ricci_oscillation_extend hdim b T g R
    (Sint_continuousOn_Ico b T g c R hsm hcs htor hmet hR) hε
    (fun t ht x v hv => (hpin t ht x v v).1 hv)
    (fun t ht x v w hv hw => ((hpin t ht x v w).2 hv hw).1) ha htail
  exact ⟨C, α, hα, hC⟩

/-- A scalar-gradient power estimate supplies the full normalized Ricci-defect rate. -/
theorem ricci_rate_of_intrinsic_gradient (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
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
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
        (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
        ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
          ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
            LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
          |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
              LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    (hgradient : ∃ a B β : ℝ, a ∈ Ico 0 T ∧ 0 ≤ B ∧ 0 < β ∧
      ∀ t ∈ Ico a T, ∀ x (v : TangentSpace I x),
        (mvfderiv I (Sint b g R t) x v) ^ 2 ≤
          B * (T - t) ^ (β - 3) * (g t).inner x v v) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      |2 * (T - t) * LinearMap.trace ℝ E (((R t x).flip v).flip v) - (g t).inner x v v| ≤
        C * (T - t) ^ α * (g t).inner x v v :=
  rate_of_oscillation T g c R hdim hT hsm hflow hsec
    (unit_ricci_oscillation_of_intrinsic_gradient b T g c R hdim hsm hflow hsec hpinch hgradient)

/-- The metric lower-bound conclusion of the frozen theorem, conditional only on
an intrinsic scalar-gradient power estimate. -/
theorem normalized_metric_lower_bound_of_scalar_gradient (b : Module.Basis (Fin 3) ℝ E) (T : ℝ)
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
    (hpinch : ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧
      ∀ t ∈ Ico 0 T, ∀ x (v w : TangentSpace I x),
        (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
        ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
          ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
            LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
          |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
              LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
            C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)))
    (hgradient : ∃ a B β : ℝ, a ∈ Ico 0 T ∧ 0 ≤ B ∧ 0 < β ∧
      ∀ t ∈ Ico a T, ∀ x (v : TangentSpace I x),
        (mvfderiv I (Sint b g R t) x v) ^ 2 ≤
          B * (T - t) ^ (β - 3) * (g t).inner x v v) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, ∀ x (v : TangentSpace I x),
      κ * (g 0).inner x v v ≤ (4 * (T - t))⁻¹ * (g t).inner x v v :=
  normalized_metric_lower_bound_of_ricci_defect T g R hT
    (fun t ht x v => (hflow t ht).2.2.2.2 x v)
    (ricci_rate_of_intrinsic_gradient b T g c R hdim hT hsm hflow hsec hpinch hgradient)

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
