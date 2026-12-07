import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Intrinsic
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Inner
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Structure
import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.MaximumPrinciple

/-!
# Shi's estimates

With a uniform curvature bound and a uniform comparison with the initial metric, every
`|∇ᵐ Rm|²` is bounded on `[T/4, T) × M`. The proof is by induction on `m`: at a spatial maximum
of `|∇ᵐ Rm|²`, its Laplacian is nonpositive, so its time derivative is at most
`C (1 + |∇ᵐ Rm|²)`, and the maximum principle applies.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
namespace Shi

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open LocAlg

set_option linter.unusedSectionVars false

/-! ### Pointwise estimates in a differential ring -/

section RingBounds

variable {Rg : Type*} [CommRing Rg] [Algebra ℝ Rg] {n : ℕ}

theorem sb_ev_inner (ev : Rg →ₐ[ℝ] ℝ) (P : Fin n → Fin n → Rg) {k : ℕ} (S T : Ten Rg n k) :
    ev (inner P S T) =
      inner (fun a b => ev (P a b)) (fun I => ev (S I)) (fun I => ev (T I)) := by
  simp only [inner, map_sum, map_mul, map_prod]

theorem sb_abs_sum2_le {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) (B : ℝ)
    (hf : ∀ a b, |f a b| ≤ B) :
    |∑ a, ∑ b, f a b| ≤ (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * B := by
  calc |∑ a, ∑ b, f a b| ≤ ∑ a, |∑ b, f a b| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : α, ∑ b : β, |f a b| :=
        Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : α, ∑ b : β, B :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hf a b
    _ = (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * B := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

theorem sb_card_tuples (k : ℕ) : (Fintype.card (Fin k → Fin n) : ℝ) = (n : ℝ) ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

theorem sb_abs_prod_le {k : ℕ} (f : Fin k → ℝ) (B : ℝ) (hf : ∀ l, |f l| ≤ B) :
    |∏ l, f l| ≤ B ^ k := by
  rw [Finset.abs_prod]
  calc ∏ l, |f l| ≤ ∏ _l : Fin k, B :=
        Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) (fun l _ => hf l)
    _ = B ^ k := by simp

theorem sb_abs_inner_le (P : Fin n → Fin n → ℝ) {k : ℕ} (S T : (Fin k → Fin n) → ℝ)
    (BP BS BT : ℝ) (hBP : 0 ≤ BP) (hBS : 0 ≤ BS)
    (hP : ∀ a b, |P a b| ≤ BP) (hS : ∀ I, |S I| ≤ BS) (hT : ∀ I, |T I| ≤ BT) :
    |inner P S T| ≤ (n : ℝ) ^ k * (n : ℝ) ^ k * (BP ^ k * BS * BT) := by
  have h := sb_abs_sum2_le (fun I J : Fin k → Fin n => (∏ l, P (I l) (J l)) * S I * T J)
    (BP ^ k * BS * BT) (fun I J => by
      rw [abs_mul, abs_mul]
      have h1 := sb_abs_prod_le (fun l => P (I l) (J l)) BP (fun l => hP _ _)
      have h2 := hS I
      have h3 := hT J
      have h4 : 0 ≤ BP ^ k := pow_nonneg hBP k
      calc |∏ l, P (I l) (J l)| * |S I| * |T J| ≤ BP ^ k * BS * |T J| := by
            gcongr
        _ ≤ BP ^ k * BS * BT := by
            gcongr)
  rw [sb_card_tuples] at h
  exact h

theorem sb_deriv_prod (ev : Rg →ₐ[ℝ] ℝ) (δ : Derivation ℝ Rg Rg) {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Rg) (B B' : ℝ) (hB : 1 ≤ B) (hB' : 0 ≤ B')
    (hf : ∀ i, |ev (f i)| ≤ B) (hdf : ∀ i, |ev (δ (f i))| ≤ B') :
    |ev (∏ i ∈ s, f i)| ≤ B ^ s.card ∧
      |ev (δ (∏ i ∈ s, f i))| ≤ s.card * B ^ s.card * B' := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hB0 : 0 ≤ B := by linarith
    have hpow : 0 ≤ B ^ s.card := pow_nonneg hB0 _
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hl : δ (f a * ∏ i ∈ s, f i) = δ (f a) * ∏ i ∈ s, f i + f a * δ (∏ i ∈ s, f i) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      ring
    constructor
    · rw [map_mul, abs_mul, pow_succ]
      calc |ev (f a)| * |ev (∏ i ∈ s, f i)| ≤ B * B ^ s.card :=
            mul_le_mul (hf a) ih1 (abs_nonneg _) hB0
        _ = B ^ s.card * B := by ring
    · rw [hl, map_add, map_mul, map_mul]
      have e1 : |ev (δ (f a)) * ev (∏ i ∈ s, f i)| ≤ B' * B ^ s.card := by
        rw [abs_mul]
        exact mul_le_mul (hdf a) ih1 (abs_nonneg _) hB'
      have e2 : |ev (f a) * ev (δ (∏ i ∈ s, f i))| ≤ B * (s.card * B ^ s.card * B') := by
        rw [abs_mul]
        exact mul_le_mul (hf a) ih2 (abs_nonneg _) hB0
      have e3 : B' * B ^ s.card ≤ B' * B ^ s.card * B :=
        le_mul_of_one_le_right (mul_nonneg hB' hpow) hB
      calc |ev (δ (f a)) * ev (∏ i ∈ s, f i) + ev (f a) * ev (δ (∏ i ∈ s, f i))|
          ≤ |ev (δ (f a)) * ev (∏ i ∈ s, f i)| + |ev (f a) * ev (δ (∏ i ∈ s, f i))| :=
            abs_add_le _ _
        _ ≤ B' * B ^ s.card + B * (s.card * B ^ s.card * B') := add_le_add e1 e2
        _ ≤ ((s.card + 1 : ℕ) : ℝ) * B ^ (s.card + 1) * B' := by
            have e4 : ((s.card + 1 : ℕ) : ℝ) * B ^ (s.card + 1) * B' =
                B * (s.card * B ^ s.card * B') + B' * B ^ s.card * B := by
              push_cast
              ring
            rw [e4]
            linarith [e3]

namespace RFData

variable (D : RFData Rg n)

theorem sb_N0_apply (i j k l : Fin n) :
    D.N 0 ![i, j, k, l] = riemLow (fun k => ⇑(D.d k)) D.g D.P i j k l := rfl

theorem sb_abs_ricci (ev : Rg →ₐ[ℝ] ℝ) (BP N0 : ℝ) (hBP : 0 ≤ BP)
    (hP : ∀ a b, |ev (D.P a b)| ≤ BP) (hN : ∀ I, |ev (D.N 0 I)| ≤ N0) (j k : Fin n) :
    |ev (ricci (fun k => ⇑(D.d k)) D.g D.P j k)| ≤ (n : ℝ) * n * (BP * N0) := by
  have h := sb_abs_sum2_le (fun i l : Fin n => ev (D.P i l) * ev (D.N 0 ![i, j, k, l]))
    (BP * N0) (fun i l => by
      rw [abs_mul]
      exact mul_le_mul (hP i l) (hN _) (abs_nonneg _) hBP)
  simp only [Fintype.card_fin] at h
  simp only [ricci, map_sum, map_mul]
  exact h

theorem sb_abs_dtP (ev : Rg →ₐ[ℝ] ℝ) (BP N0 : ℝ) (hBP : 0 ≤ BP)
    (hP : ∀ a b, |ev (D.P a b)| ≤ BP) (hN : ∀ I, |ev (D.N 0 I)| ≤ N0) (i j : Fin n) :
    |ev (D.dt (D.P i j))| ≤ (n : ℝ) * n * (BP * (2 * ((n : ℝ) * n * (BP * N0))) * BP) := by
  have hg : ∀ a b, |ev (D.dt (D.g a b))| ≤ 2 * ((n : ℝ) * n * (BP * N0)) := by
    intro a b
    rw [D.hflow, map_neg, abs_neg, map_add]
    have h1 := D.sb_abs_ricci ev BP N0 hBP hP hN a b
    have h2 := D.sb_abs_ricci ev BP N0 hBP hP hN b a
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  have h := sb_abs_sum2_le (fun a b : Fin n => ev (D.P i a) * ev (D.dt (D.g a b)) * ev (D.P b j))
    (BP * (2 * ((n : ℝ) * n * (BP * N0))) * BP) (fun a b => by
      rw [abs_mul, abs_mul]
      have h0 : 0 ≤ 2 * ((n : ℝ) * n * (BP * N0)) := (abs_nonneg _).trans (hg a b)
      calc |ev (D.P i a)| * |ev (D.dt (D.g a b))| * |ev (D.P b j)|
          ≤ BP * (2 * ((n : ℝ) * n * (BP * N0))) * |ev (D.P b j)| := by
            gcongr
            exact hP i a
            exact hg a b
        _ ≤ BP * (2 * ((n : ℝ) * n * (BP * N0))) * BP := by
            gcongr
            exact hP b j)
  simp only [Fintype.card_fin] at h
  rw [D.dtP, map_neg, abs_neg]
  simp only [map_sum, map_mul]
  exact h

theorem sb_dt_inner_le (ev : Rg →ₐ[ℝ] ℝ) {k : ℕ} (S : Ten Rg n k) (BP BS BH BdP : ℝ)
    (hBP : 1 ≤ BP) (hBS : 0 ≤ BS) (hBdP : 0 ≤ BdP)
    (hP : ∀ a b, |ev (D.P a b)| ≤ BP) (hPd : (Matrix.of fun a b => ev (D.P a b)).PosDef)
    (hS : ∀ I, |ev (S I)| ≤ BS) (hH : ∀ I, |ev (D.heat S I)| ≤ BH)
    (hdP : ∀ a b, |ev (D.dt (D.P a b))| ≤ BdP)
    (hlap : ev (D.lap0 (inner D.P S S)) ≤ 0) :
    ev (D.dt (inner D.P S S)) ≤
      2 * ((n : ℝ) ^ k * (n : ℝ) ^ k * (BP ^ k * BS * BH)) +
        (n : ℝ) ^ k * (n : ℝ) ^ k * ((k * BP ^ k * BdP) * BS * BS) := by
  have hBP0 : 0 ≤ BP := by linarith
  have hev := congrArg ev (D.inner_evolution S)
  simp only [map_sub, map_add, map_mul, map_ofNat] at hev
  -- the heat term
  have h1 : |ev (inner D.P S (D.heat S))| ≤
      (n : ℝ) ^ k * (n : ℝ) ^ k * (BP ^ k * BS * BH) := by
    rw [sb_ev_inner]
    exact sb_abs_inner_le _ _ _ BP BS BH hBP0 hBS hP hS hH
  -- the gradient term
  have h2 : 0 ≤ ev (inner D.P (D.cv S) (D.cv S)) := by
    rw [sb_ev_inner]
    exact inner_self_nonneg _ hPd _
  -- the time derivative of the inverse metric
  have h3 : |ev (∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, D.dt (∏ l, D.P (I l) (J l)) * S I * S J)|
      ≤ (n : ℝ) ^ k * (n : ℝ) ^ k * ((k * BP ^ k * BdP) * BS * BS) := by
    simp only [map_sum, map_mul]
    have h := sb_abs_sum2_le
      (fun I J : Fin k → Fin n => ev (D.dt (∏ l, D.P (I l) (J l))) * ev (S I) * ev (S J))
      ((k * BP ^ k * BdP) * BS * BS) (fun I J => by
        rw [abs_mul, abs_mul]
        have hd := (sb_deriv_prod ev D.dt Finset.univ (fun l => D.P (I l) (J l)) BP BdP hBP hBdP
          (fun l => hP _ _) (fun l => hdP _ _)).2
        simp only [Finset.card_univ, Fintype.card_fin] at hd
        have h0 : 0 ≤ (k : ℝ) * BP ^ k * BdP := by positivity
        calc |ev (D.dt (∏ l, D.P (I l) (J l)))| * |ev (S I)| * |ev (S J)|
            ≤ (k * BP ^ k * BdP) * BS * |ev (S J)| := by
              gcongr
              exact hS I
          _ ≤ (k * BP ^ k * BdP) * BS * BS := by
              gcongr
              exact hS J)
    rw [sb_card_tuples] at h
    exact h
  have e1 := le_abs_self (ev (inner D.P S (D.heat S)))
  have e3 := le_abs_self (ev (∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n,
    D.dt (∏ l, D.P (I l) (J l)) * S I * S J))
  linarith

end RFData

end RingBounds


/-! ### A maximum principle for linear growth -/

theorem sb_bound_of_linear {K : Type*} [TopologicalSpace K] [CompactSpace K] (v : ℝ → K → ℝ)
    (a T C₁ : ℝ) (haT : a < T) (hC₁ : 0 ≤ C₁)
    (hcont : ContinuousOn (fun p : ℝ × K => v p.1 p.2) (Ico a T ×ˢ univ))
    (hmax : ∀ t ∈ Ioo a T, ∀ x, (∀ y, v t y ≤ v t x) →
      ∃ d, HasDerivAt (fun s => v s x) d t ∧ d ≤ C₁ * (1 + v t x)) :
    ∃ B, ∀ t ∈ Ico a T, ∀ x, v t x ≤ B := by
  have hc0 : ContinuousOn (fun x => v a x) univ :=
    (hcont.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x => ⟨⟨le_rfl, haT⟩, mem_univ x⟩)).continuousOn
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hc0
  have hw := maximum_bound_on_half_open_interval
    (fun t x => Real.exp (-C₁ * (t - a)) * (1 + v t x)) a T (1 + B₀) ?cont ?init ?max
  · refine ⟨(1 + B₀) * Real.exp (C₁ * (T - a)), fun t ht x => ?_⟩
    have h1 : Real.exp (-C₁ * (t - a)) * (1 + v t x) ≤ 1 + B₀ := hw t ht x
    have hB0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ x (mem_univ x))
    have hexp : Real.exp (-C₁ * (t - a)) * Real.exp (C₁ * (t - a)) = 1 := by
      rw [← Real.exp_add]; simp
    have hpos : 0 < Real.exp (C₁ * (t - a)) := Real.exp_pos _
    have h2 : 1 + v t x ≤ (1 + B₀) * Real.exp (C₁ * (t - a)) := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      calc 1 + v t x = Real.exp (-C₁ * (t - a)) * (1 + v t x) * Real.exp (C₁ * (t - a)) := by
            rw [mul_comm (Real.exp _) (1 + v t x), mul_assoc, hexp, mul_one]
        _ ≤ (1 + B₀) * Real.exp (C₁ * (t - a)) := this
    have h3 : Real.exp (C₁ * (t - a)) ≤ Real.exp (C₁ * (T - a)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC₁
    have h4 : (1 + B₀) * Real.exp (C₁ * (t - a)) ≤ (1 + B₀) * Real.exp (C₁ * (T - a)) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    linarith
  case cont =>
    refine ContinuousOn.mul ?_ (continuousOn_const.add hcont)
    exact (Real.continuous_exp.comp (continuous_const.mul
      (continuous_fst.sub continuous_const))).continuousOn
  case init =>
    intro x
    have h := hB₀ x (mem_univ x)
    rw [Real.norm_eq_abs] at h
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul]
    linarith [le_abs_self (v a x)]
  case max =>
    intro t ht x hx _
    have hx' : ∀ y, v t y ≤ v t x := by
      intro y
      have := hx y
      have hpos := Real.exp_pos (-C₁ * (t - a))
      have := le_of_mul_le_mul_left this hpos
      linarith
    obtain ⟨d, hd, hdle⟩ := hmax t ht x hx'
    have hE : HasDerivAt (fun s => Real.exp (-C₁ * (s - a)))
        (Real.exp (-C₁ * (t - a)) * (-C₁ * 1)) t :=
      (((hasDerivAt_id t).sub_const a).const_mul (-C₁)).exp
    refine ⟨Real.exp (-C₁ * (t - a)) * (-C₁ * 1) * (1 + v t x) + Real.exp (-C₁ * (t - a)) * d,
      hE.mul (hd.const_add 1), ?_⟩
    have hpos := Real.exp_pos (-C₁ * (t - a))
    have : Real.exp (-C₁ * (t - a)) * (-C₁ * 1) * (1 + v t x) + Real.exp (-C₁ * (t - a)) * d =
        Real.exp (-C₁ * (t - a)) * (d - C₁ * (1 + v t x)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (by linarith)

/-! ### Charts: evaluation, local maxima, time derivatives, uniform bounds -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R)

/-- Evaluation at a point of `Vc`, as an algebra homomorphism. -/
noncomputable def sbEv {x₀ : M} (p : Vc I T x₀) : smoothAlg (Vc I T x₀) →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ => ℝ) p).comp (smoothAlg (Vc I T x₀)).val

theorem sbEv_apply {x₀ : M} (p : Vc I T x₀) (h : smoothAlg (Vc I T x₀)) :
    sbEv p h = h.1 p := rfl

/-- The squared norm in the chart at `x₀`, as a ring element. -/
noncomputable abbrev sbU (x₀ : M) (m : ℕ) : smoothAlg (Vc I T x₀) :=
  inner (chartData b hF x₀).P ((chartData b hF x₀).N m) ((chartData b hF x₀).N m)

theorem sb_uI_eq_extU (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (m : ℕ) : uI b hF m t q = extU (Vc I T x₀) (sbU b hF x₀ m).1 (t, extChartAt I x₀ q) := by
  rw [uI_chart b hF x₀ q hq ht m]
  exact (extU_coe _ (cpt x₀ ht hq)).symm

theorem sb_isLocalMax (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (m : ℕ) (hmax : ∀ y, uI b hF m t y ≤ uI b hF m t q) :
    IsLocalMax (fun y => extU (Vc I T x₀) (sbU b hF x₀ m).1 (t, y)) (extChartAt I x₀ q) := by
  have hq' : q ∈ (extChartAt I x₀).source := by rwa [extChartAt_source]
  have hy : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ q) :=
    (isOpen_extChartAt_target x₀).mem_nhds ((extChartAt I x₀).map_source hq')
  unfold IsLocalMax IsMaxFilter
  filter_upwards [hy] with y hy
  have hy' : (extChartAt I x₀).symm y ∈ (chartAt H x₀).source := mem_source_of_mem_target hy
  have e1 := sb_uI_eq_extU b hF x₀ ((extChartAt I x₀).symm y) hy' ht m
  rw [(extChartAt I x₀).right_inv hy] at e1
  have e2 := sb_uI_eq_extU b hF x₀ q hq ht m
  rw [← e1, ← e2]
  exact hmax _

theorem sb_hasDerivAt (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (m : ℕ) :
    HasDerivAt (fun s => uI b hF m s q)
      (((chartData b hF x₀).dt (sbU b hF x₀ m)).1 (cpt x₀ ht hq)) t := by
  have h := hasDerivAt_time b hF x₀ (sbU b hF x₀ m) (cpt x₀ ht hq)
  refine h.congr_of_eventuallyEq ?_
  have hnhds : Ioo 0 T ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  filter_upwards [hnhds] with s hs
  exact sb_uI_eq_extU b hF x₀ q hq hs m

theorem sb_continuousOn_uI (m : ℕ) :
    ContinuousOn (fun p : ℝ × M => uI b hF m p.1 p.2) (Ioo 0 T ×ˢ univ) := by
  rintro ⟨t₀, q₀⟩ hp
  have ht₀ : t₀ ∈ Ioo 0 T := hp.1
  apply ContinuousAt.continuousWithinAt
  have hsm : ContDiffOn ℝ ∞ (extU (Vc I T q₀) (sbU b hF q₀ m).1) (Vc I T q₀) :=
    mem_smoothAlg.1 (sbU b hF q₀ m).2
  have hmem : (t₀, extChartAt I q₀ q₀) ∈ Vc I T q₀ := ⟨ht₀, mem_extChartAt_target q₀⟩
  have hcA : ContinuousAt (extU (Vc I T q₀) (sbU b hF q₀ m).1) (t₀, extChartAt I q₀ q₀) :=
    hsm.continuousOn.continuousAt ((isOpen_Vc q₀).mem_nhds hmem)
  have hφ : ContinuousAt (fun p : ℝ × M => (p.1, extChartAt I q₀ p.2)) (t₀, q₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (x := (t₀, q₀))
      (continuousAt_extChartAt (I := I) q₀) continuousAt_snd)
  have hcomp := ContinuousAt.comp (x := (t₀, q₀)) (g := extU (Vc I T q₀) (sbU b hF q₀ m).1)
    (f := fun p : ℝ × M => (p.1, extChartAt I q₀ p.2)) hcA hφ
  refine hcomp.congr ?_
  have hU : Ioo 0 T ×ˢ (chartAt H q₀).source ∈ 𝓝 (t₀, q₀) :=
    prod_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀.2)
      ((chartAt H q₀).open_source.mem_nhds (mem_chart_source H q₀))
  filter_upwards [hU] with p hp
  exact (sb_uI_eq_extU b hF q₀ p.2 hp.2 hp.1 m).symm

theorem sb_P_posDef (x₀ : M) (p : Vc I T x₀) :
    (Matrix.of fun a a' => sbEv p ((chartData b hF x₀).P a a')).PosDef := by
  have h1 : (Matrix.of fun a a' => sbEv p ((chartData b hF x₀).P a a')) =
      (Matrix.of fun i j => gco b g x₀ i j p.1)⁻¹ := by
    ext a a'
    simp only [Matrix.of_apply, sbEv_apply, chartData_P_val, invMat]
  rw [h1]
  exact (gram_posDef_of_mem b g x₀ p.2.2).inv

theorem sb_uI_nonneg (q : M) {t : ℝ} (ht : t ∈ Ioo 0 T) (m : ℕ) : 0 ≤ uI b hF m t q := by
  rw [uI_chart b hF q q (mem_chart_source H q) ht m, ← sbEv_apply, sb_ev_inner]
  exact inner_self_nonneg _ (sb_P_posDef b hF q _) _

theorem sb_metric_nonneg (G : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (v : TangentSpace I x) : 0 ≤ G.inner x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · exact (G.pos x v hv).le

theorem sb_gco_diag_nonneg (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) (t : ℝ) (i : Fin n) :
    0 ≤ gco b g x₀ i i (t, extChartAt I x₀ q) := by
  rw [gco_eq_frame b g x₀ t hq i i]
  exact sb_metric_nonneg _ _ _

theorem sb_abs_N_le (x₀ q : M) (hq : q ∈ (chartAt H x₀).source) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (j : ℕ) (BG V : ℝ) (hG : ∀ i, gco b g x₀ i i (t, extChartAt I x₀ q) ≤ BG)
    (hV : uI b hF j t q ≤ V) (J : Fin (j + 4) → Fin n) :
    |sbEv (cpt x₀ ht hq) ((chartData b hF x₀).N j J)| ≤ Real.sqrt (V * BG ^ (j + 4)) := by
  apply Real.abs_le_sqrt
  have h := sq_N_le_uI b hF x₀ q hq ht j J
  have hu := sb_uI_nonneg b hF q ht j
  have hprod0 : 0 ≤ ∏ l, gco b g x₀ (J l) (J l) (t, extChartAt I x₀ q) :=
    Finset.prod_nonneg fun l _ => sb_gco_diag_nonneg b x₀ q hq t _
  have hprod : ∏ l, gco b g x₀ (J l) (J l) (t, extChartAt I x₀ q) ≤ BG ^ (j + 4) := by
    calc ∏ l, gco b g x₀ (J l) (J l) (t, extChartAt I x₀ q) ≤ ∏ _l : Fin (j + 4), BG :=
          Finset.prod_le_prod₀ (fun l _ => sb_gco_diag_nonneg b x₀ q hq t _) (fun l _ => hG _)
      _ = BG ^ (j + 4) := by simp
  rw [sbEv_apply]
  calc _ ≤ uI b hF j t q * ∏ l, gco b g x₀ (J l) (J l) (t, extChartAt I x₀ q) := h
    _ ≤ V * BG ^ (j + 4) := mul_le_mul hV hprod hprod0 (hu.trans hV)

theorem sb_metric_abs_le (G : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M)
    (v w : TangentSpace I x) : |G.inner x v w| ≤ (G.inner x v v + G.inner x w w) / 2 := by
  have hp := sb_metric_nonneg G x (v + w)
  have hm := sb_metric_nonneg G x (v - w)
  simp only [map_add, map_sub, _root_.add_apply, _root_.sub_apply,
    G.symm x w v] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sb_quad_frame (x₀ : M) (t : ℝ) {q : M} (hq : q ∈ (chartAt H x₀).source)
    (x : Fin n → ℝ) :
    ∑ i, ∑ j, x i * gco b g x₀ i j (t, extChartAt I x₀ q) * x j =
      (g t).inner q (∑ i, x i • frameMap I x₀ q (b i)) (∑ i, x i • frameMap I x₀ q (b i)) := by
  have h : ∀ i j, gco b g x₀ i j (t, extChartAt I x₀ q) =
      (g t).inner q (frameMap I x₀ q (b i)) (frameMap I x₀ q (b j)) := by
    intro i j
    rw [gco_eq_frame b g x₀ t hq, frameBasis_apply, frameBasis_apply]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(g t).symm q (frameMap I x₀ q (b j))]
  ring

theorem sb_frame_sum_ne_zero (x₀ : M) {q : M} (hq : q ∈ (chartAt H x₀).source)
    (x : Fin n → ℝ) (hx : x ≠ 0) : (∑ i, x i • frameMap I x₀ q (b i)) ≠ 0 := by
  intro h0
  apply hx
  funext i
  have h1 : ∑ i, x i • frameBasis (I := I) b x₀ q hq i = 0 := by
    simp only [frameBasis_apply]
    exact h0
  exact Fintype.linearIndependent_iff.mp (frameBasis (I := I) b x₀ q hq).linearIndependent x h1 i

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem sb_quad_lower (G : Fin n → Fin n → ℝ) (lam : ℝ)
    (hpos : ∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, x i * G i j * x j)
    (hS : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 = 1 → lam ≤ ∑ i, ∑ j, x i * G i j * x j)
    (x : Fin n → ℝ) :
    lam * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, x i * G i j * x j := by
  have hr2 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hr2.eq_or_lt with h0 | hlt
  · rw [← h0, mul_zero]; exact hpos x
  · obtain ⟨r2, hr2d⟩ : ∃ r2, r2 = ∑ i, x i ^ 2 := ⟨_, rfl⟩
    rw [← hr2d] at hlt hr2 ⊢
    obtain ⟨r, hrd⟩ : ∃ r, r = Real.sqrt r2 := ⟨_, rfl⟩
    have hr : 0 < r := hrd ▸ Real.sqrt_pos.mpr hlt
    have hrr : r ^ 2 = r2 := hrd ▸ Real.sq_sqrt hr2
    have hy1 : ∑ i, (x i / r) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div, hrr, ← hr2d]
      exact div_self hlt.ne'
    have hQ : ∑ i, ∑ j, x i * G i j * x j = r2 * ∑ i, ∑ j, (x i / r) * G i j * (x j / r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hrr]
      field_simp
    rw [hQ, mul_comm]
    exact mul_le_mul_of_nonneg_left (hS _ hy1) hr2

include hF in
theorem sb_local_bounds (hT : 0 < T) (A : ℝ) (hA : 1 ≤ A)
    (hcomp : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v)
    (x₀ : M) (K : Set M) (hK : IsCompact K) (hKs : K ⊆ (chartAt H x₀).source) :
    ∃ BG BP : ℝ, ∀ q ∈ K, ∀ t ∈ Ico (0 : ℝ) T,
      (∀ i j, |gco b g x₀ i j (t, extChartAt I x₀ q)| ≤ BG) ∧
        (∀ i j, |invMat (gco b g x₀) i j (t, extChartAt I x₀ q)| ≤ BP) := by
  have hsrc : ∀ q ∈ (chartAt H x₀).source, extChartAt I x₀ q ∈ (extChartAt I x₀).target :=
    fun q hq => (extChartAt I x₀).map_source (by rwa [extChartAt_source])
  have hc : ∀ i j, ContinuousOn (fun q => gco b g x₀ i j (0, extChartAt I x₀ q))
      (chartAt H x₀).source := by
    intro i j
    have h1 := (coordMetric_contDiffOn g (Ico 0 T) hF.sm x₀ (b i) (b j)).continuousOn
    have h2 : ContinuousOn (fun q : M => ((0 : ℝ), extChartAt I x₀ q)) (chartAt H x₀).source :=
      continuousOn_const.prodMk (by rw [← extChartAt_source I]; exact continuousOn_extChartAt x₀)
    exact h1.comp h2 (fun q hq => ⟨⟨le_rfl, hT⟩, hsrc q hq⟩)
  -- the quadratic form at time `0`
  obtain ⟨Q, hQdef⟩ : ∃ Q : M → (Fin n → ℝ) → ℝ, Q = fun q x =>
      ∑ i, ∑ j, x i * gco b g x₀ i j (0, extChartAt I x₀ q) * x j := ⟨_, rfl⟩
  have hQpos : ∀ q ∈ (chartAt H x₀).source, ∀ x : Fin n → ℝ, x ≠ 0 → 0 < Q q x := by
    intro q hq x hx
    rw [hQdef]
    dsimp only
    rw [sb_quad_frame b x₀ 0 hq x]
    exact (g 0).pos _ _ (sb_frame_sum_ne_zero b x₀ hq x hx)
  have hQnn : ∀ q ∈ (chartAt H x₀).source, ∀ x : Fin n → ℝ, 0 ≤ Q q x := by
    intro q hq x
    by_cases hx : x = 0
    · simp [hQdef, hx]
    · exact (hQpos q hq x hx).le
  -- the unit sphere
  obtain ⟨Sph, hSph_def⟩ : ∃ Sph : Set (Fin n → ℝ), Sph = {x | ∑ i, x i ^ 2 = 1} := ⟨_, rfl⟩
  have hSph : IsCompact Sph := by
    rw [hSph_def]
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
        continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun x hx => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h1 : x i ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
          (Finset.mem_univ i)
        rw [show ∑ j, x j ^ 2 = 1 from hx] at this
        exact this
      rw [Real.norm_eq_abs]
      exact (sq_le_one_iff_abs_le_one _).mp h1
  have hQc : ContinuousOn (fun p : M × (Fin n → ℝ) => Q p.1 p.2) (K ×ˢ Sph) := by
    have : ContinuousOn (fun p : M × (Fin n → ℝ) => Q p.1 p.2)
        ((chartAt H x₀).source ×ˢ univ) := by
      rw [hQdef]
      refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
      refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
      · exact ((continuous_apply i).comp continuous_snd).continuousOn
      · exact (hc i j).comp continuousOn_fst (fun p hp => hp.1)
      · exact ((continuous_apply j).comp continuous_snd).continuousOn
    exact this.mono (prod_mono hKs (subset_univ _))
  obtain ⟨lam, hlam, hlamK⟩ : ∃ lam : ℝ, 0 < lam ∧ ∀ q ∈ K, ∀ x : Fin n → ℝ,
      lam * ∑ i, x i ^ 2 ≤ Q q x := by
    rcases (K ×ˢ Sph).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun q hq x => ?_⟩
      have h := sb_quad_lower (fun i j => gco b g x₀ i j (0, extChartAt I x₀ q)) 1
        (fun x => by have := hQnn q (hKs hq) x; rw [hQdef] at this; exact this)
        (fun y hy => by
          have : (q, y) ∈ K ×ˢ Sph := ⟨hq, by rw [hSph_def]; exact hy⟩
          rw [he] at this
          exact absurd this (notMem_empty _)) x
      rw [hQdef]
      exact h
    · obtain ⟨⟨q₁, x₁⟩, hmem, hmin⟩ := (hK.prod hSph).exists_isMinOn hne hQc
      refine ⟨Q q₁ x₁, hQpos q₁ (hKs hmem.1) x₁ ?_, fun q hq x => ?_⟩
      · intro h0
        have h1 : x₁ ∈ Sph := hmem.2
        rw [hSph_def, h0] at h1
        simp at h1
      · have h := sb_quad_lower (fun i j => gco b g x₀ i j (0, extChartAt I x₀ q)) (Q q₁ x₁)
          (fun x => by have := hQnn q (hKs hq) x; rw [hQdef] at this; exact this)
          (fun y hy => by
            have := (isMinOn_iff.mp hmin) (q, y) ⟨hq, by rw [hSph_def]; exact hy⟩
            rw [hQdef] at this ⊢
            exact this) x
        rw [hQdef] at h ⊢
        exact h
  -- the diagonal at time `0`
  have hdiag : ContinuousOn (fun q => ∑ i, gco b g x₀ i i (0, extChartAt I x₀ q))
      (chartAt H x₀).source :=
    continuousOn_finsetSum _ fun i _ => hc i i
  obtain ⟨c0, hc0⟩ := hK.exists_bound_of_continuousOn (hdiag.mono hKs)
  refine ⟨A * c0, A / lam, fun q hq t ht => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · have hqs := hKs hq
    have hdi : ∀ i, gco b g x₀ i i (t, extChartAt I x₀ q) ≤ A * c0 := by
      intro i
      have e1 := (hcomp t ht q (frameBasis (I := I) b x₀ q hqs i)).2
      rw [← gco_eq_frame b g x₀ t hqs, ← gco_eq_frame b g x₀ 0 hqs] at e1
      have e2 : gco b g x₀ i i (0, extChartAt I x₀ q) ≤ c0 := by
        have := hc0 q hq
        rw [Real.norm_eq_abs] at this
        refine le_trans ?_ ((le_abs_self _).trans this)
        exact Finset.single_le_sum (f := fun i => gco b g x₀ i i (0, extChartAt I x₀ q))
          (fun i _ => sb_gco_diag_nonneg b x₀ q hqs 0 i) (Finset.mem_univ i)
      have hA0 : 0 ≤ A := by linarith
      exact e1.trans (mul_le_mul_of_nonneg_left e2 hA0)
    have := sb_metric_abs_le (g t) q (frameBasis (I := I) b x₀ q hqs i)
      (frameBasis (I := I) b x₀ q hqs j)
    simp only [← gco_eq_frame b g x₀ t hqs] at this
    linarith [hdi i, hdi j]
  · have hqs := hKs hq
    have hA0 : 0 < A := by linarith
    have hlam' : 0 < A⁻¹ * lam := mul_pos (inv_pos.mpr hA0) hlam
    have hG : ∀ x : Fin n → ℝ, A⁻¹ * lam * ∑ i, x i ^ 2 ≤
        ∑ i, ∑ j, x i * gco b g x₀ i j (t, extChartAt I x₀ q) * x j := by
      intro x
      rw [sb_quad_frame b x₀ t hqs x]
      have e1 := (hcomp t ht q (∑ i, x i • frameMap I x₀ q (b i))).1
      rw [← sb_quad_frame b x₀ 0 hqs x] at e1
      have e2 := hlamK q hq x
      rw [hQdef] at e2
      have e3 : A⁻¹ * (lam * ∑ i, x i ^ 2) ≤
          A⁻¹ * ∑ i, ∑ j, x i * gco b g x₀ i j (0, extChartAt I x₀ q) * x j :=
        mul_le_mul_of_nonneg_left e2 (inv_nonneg.mpr hA0.le)
      calc A⁻¹ * lam * ∑ i, x i ^ 2 = A⁻¹ * (lam * ∑ i, x i ^ 2) := by ring
        _ ≤ _ := e3
        _ ≤ _ := e1
    have hdet := det_ne_zero_of_mem b g x₀ (p := (t, extChartAt I x₀ q)) (hsrc q hqs)
    have hGP : ∀ i j, ∑ a, gco b g x₀ i a (t, extChartAt I x₀ q) *
        invMat (gco b g x₀) a j (t, extChartAt I x₀ q) = if i = j then 1 else 0 := by
      intro i j
      have := congrFun (congrFun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)) i) j
      simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply] at this
      simpa only [invMat] using this
    have := abs_inv_le (G := fun i j => gco b g x₀ i j (t, extChartAt I x₀ q))
      (P := fun i j => invMat (gco b g x₀) i j (t, extChartAt I x₀ q))
      (A⁻¹ * lam) hlam' hG hGP i j
    calc _ ≤ 1 / (A⁻¹ * lam) := this
      _ = A / lam := by field_simp

include hF in
theorem sb_chart_bounds [CompactSpace M] (hT : 0 < T) (A : ℝ) (hA : 1 ≤ A)
    (hcomp : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v) :
    ∃ BG BP : ℝ, 1 ≤ BG ∧ 1 ≤ BP ∧ ∀ q : M, ∃ x₀ : M, ∃ _hq : q ∈ (chartAt H x₀).source,
      ∀ t ∈ Ico (0 : ℝ) T, (∀ i j, |gco b g x₀ i j (t, extChartAt I x₀ q)| ≤ BG) ∧
        (∀ i j, |invMat (gco b g x₀) i j (t, extChartAt I x₀ q)| ≤ BP) := by
  have hloc : ∀ x : M, ∃ K : Set M, IsCompact K ∧ x ∈ interior K ∧ K ⊆ (chartAt H x).source :=
    fun x => exists_compact_subset (chartAt H x).open_source (mem_chart_source H x)
  choose K hK hxK hKs using hloc
  have hB := fun x => sb_local_bounds b hF hT A hA hcomp x (K x) (hK x) (hKs x)
  choose BG BP hBGP using hB
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun x => isOpen_interior) (fun x _ => mem_iUnion.2 ⟨x, hxK x⟩)
  have hsG : 0 ≤ ∑ x ∈ s, |BG x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hsP : 0 ≤ ∑ x ∈ s, |BP x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  refine ⟨1 + ∑ x ∈ s, |BG x|, 1 + ∑ x ∈ s, |BP x|, by linarith, by linarith, fun q => ?_⟩
  obtain ⟨x, hxs, hqx⟩ : ∃ x ∈ s, q ∈ interior (K x) := by
    have := hs (mem_univ q)
    simpa only [mem_iUnion, exists_prop] using this
  have hqK : q ∈ K x := interior_subset hqx
  refine ⟨x, hKs x hqK, fun t ht => ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · calc |gco b g x i j (t, extChartAt I x q)| ≤ BG x := ((hBGP x q hqK t ht).1 i j)
      _ ≤ |BG x| := le_abs_self _
      _ ≤ ∑ y ∈ s, |BG y| :=
          Finset.single_le_sum (f := fun y => |BG y|) (fun y _ => abs_nonneg _) hxs
      _ ≤ 1 + ∑ y ∈ s, |BG y| := by linarith
  · calc |invMat (gco b g x) i j (t, extChartAt I x q)| ≤ BP x := ((hBGP x q hqK t ht).2 i j)
      _ ≤ |BP x| := le_abs_self _
      _ ≤ ∑ y ∈ s, |BP y| :=
          Finset.single_le_sum (f := fun y => |BP y|) (fun y _ => abs_nonneg _) hxs
      _ ≤ 1 + ∑ y ∈ s, |BP y| := by linarith

end Chart


/-! ### The induction step -/

section Step

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R)

/-- The induction step: given bounds for `|∇ʲ Rm|²`, `j ≤ m`, the time derivative of
`|∇ᵐ⁺¹ Rm|²` at a spatial maximum is at most `C₁ (1 + |∇ᵐ⁺¹ Rm|²)`. -/
theorem sb_step [CompactSpace M] (hT : 0 < T) (A : ℝ) (hA : 1 ≤ A)
    (hcomp : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v)
    (m : ℕ) (L : ℝ) (hL : ∀ j ≤ m, ∀ t ∈ Ico (T / 4) T, ∀ q : M, uI b hF j t q ≤ L) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t ∈ Ioo (T / 4) T, ∀ q : M,
      (∀ y, uI b hF (m + 1) t y ≤ uI b hF (m + 1) t q) →
      ∃ d, HasDerivAt (fun s => uI b hF (m + 1) s q) d t ∧
        d ≤ C₁ * (1 + uI b hF (m + 1) t q) := by
  obtain ⟨BG, BP, hBG, hBP, hcov⟩ := sb_chart_bounds b hF hT A hA hcomp
  obtain ⟨Cf, hCf⟩ := heat_N_bound n (m + 1)
  have hBG0 : 0 ≤ BG := by linarith
  have hBP0 : 0 ≤ BP := by linarith
  -- constants
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.sqrt (max L 0 * BG ^ (m + 4)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = Real.sqrt (BG ^ (m + 1 + 4)) := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := hℓ ▸ Real.sqrt_nonneg _
  have hβ0 : 0 ≤ β := hβ ▸ Real.sqrt_nonneg _
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = (n : ℝ) ^ (m + 1 + 4) * (n : ℝ) ^ (m + 1 + 4) :=
    ⟨_, rfl⟩
  have hN20 : 0 ≤ N2 := by rw [hN2]; positivity
  obtain ⟨BdP, hBdP⟩ : ∃ BdP : ℝ,
      BdP = (n : ℝ) * n * (BP * (2 * ((n : ℝ) * n * (BP * ℓ))) * BP) := ⟨_, rfl⟩
  have hBdP0 : 0 ≤ BdP := by
    rw [hBdP]
    have := mul_nonneg hBP0 hℓ0
    positivity
  have hBPk : 0 ≤ BP ^ (m + 1 + 4) := pow_nonneg hBP0 _
  obtain ⟨cH, hcH⟩ : ∃ cH : ℝ, cH = |Cf BP| * ((m : ℝ) + 2) := ⟨_, rfl⟩
  have hcH0 : 0 ≤ cH := by rw [hcH]; positivity
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 2 * N2 * BP ^ (m + 1 + 4) * β * cH * ℓ ^ 2 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 2 * N2 * BP ^ (m + 1 + 4) * β ^ 2 * cH * ℓ +
      N2 * (((m + 1 + 4 : ℕ) : ℝ) * BP ^ (m + 1 + 4) * BdP) * β ^ 2 := ⟨_, rfl⟩
  have h20 : (0 : ℝ) ≤ 2 := by norm_num
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h20 hN20) hBPk) hβ0) hcH0)
      (sq_nonneg ℓ)
  have hc₂0 : 0 ≤ c₂ := by
    rw [hc₂]
    have h2 : 0 ≤ ((m + 1 + 4 : ℕ) : ℝ) * BP ^ (m + 1 + 4) * BdP :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBPk) hBdP0
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h20 hN20) hBPk)
      (sq_nonneg β)) hcH0) hℓ0) (mul_nonneg (mul_nonneg hN20 h2) (sq_nonneg β))
  refine ⟨c₁ + c₂, by linarith, ?_⟩
  intro t ht q hmax
  obtain ⟨x₀, hq, hb⟩ := hcov q
  have ht0 : t ∈ Ioo 0 T := ⟨by linarith [ht.1], ht.2⟩
  have htI : t ∈ Ico (0 : ℝ) T := ⟨by linarith [ht.1], ht.2⟩
  have htI' : t ∈ Ico (T / 4) T := ⟨ht.1.le, ht.2⟩
  obtain ⟨hGb, hPb⟩ := hb t htI
  have hGd : ∀ i, gco b g x₀ i i (t, extChartAt I x₀ q) ≤ BG :=
    fun i => (le_abs_self _).trans (hGb i i)
  obtain ⟨u, hu⟩ : ∃ u, u = uI b hF (m + 1) t q := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := hu ▸ sb_uI_nonneg b hF q ht0 (m + 1)
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt u := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hss : s ^ 2 = u := hs ▸ Real.sq_sqrt hu0
  have hs1 : s ≤ 1 + u := by
    have h := sq_nonneg (s - 1 / 2)
    have e : 1 + u - s = (s - 1 / 2) ^ 2 + 3 / 4 := by rw [← hss]; ring
    linarith
  refine ⟨((chartData b hF x₀).dt (sbU b hF x₀ (m + 1))).1 (cpt x₀ ht0 hq),
    sb_hasDerivAt b hF x₀ q hq ht0 (m + 1), ?_⟩
  rw [← hu]
  -- bounds at the point
  have hPev : ∀ a a', |sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).P a a')| ≤ BP := by
    intro a a'
    rw [sbEv_apply, chartData_P_val]
    exact hPb a a'
  have hNj : ∀ j ≤ m, ∀ J, |sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).N j J)| ≤ ℓ := by
    intro j hj J
    have h1 := sb_abs_N_le b hF x₀ q hq ht0 j BG L hGd (hL j hj t htI' q) J
    refine h1.trans ?_
    rw [hℓ]
    apply Real.sqrt_le_sqrt
    exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hBG (by omega)) (pow_nonneg hBG0 _)
      (le_max_right _ _)
  have hNm : ∀ J, |sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).N (m + 1) J)| ≤ β * s := by
    intro J
    have h1 := sb_abs_N_le b hF x₀ q hq ht0 (m + 1) BG u hGd hu.ge J
    rw [Real.sqrt_mul hu0, ← hs, ← hβ] at h1
    exact h1.trans_eq (mul_comm s β)
  -- the heat bound
  obtain ⟨Nb, hNb⟩ : ∃ Nb : ℕ → ℝ, Nb = fun j => if j = m + 1 then β * s else ℓ := ⟨_, rfl⟩
  have hNb0 : ∀ j, 0 ≤ Nb j := by
    intro j
    rw [hNb]
    dsimp only
    split_ifs
    · exact mul_nonneg hβ0 hs0
    · exact hℓ0
  have hNbb : ∀ j ≤ m + 1, ∀ J, |sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).N j J)| ≤ Nb j := by
    intro j hj J
    rw [hNb]
    dsimp only
    split_ifs with h
    · subst h
      exact hNm J
    · exact hNj j (by omega) J
  have hheat := hCf _ (chartData b hF x₀) (sbEv (cpt x₀ ht0 hq)) BP Nb hBP0 hPev hNb0 hNbb
  have hβs : 0 ≤ β * s := mul_nonneg hβ0 hs0
  have hsum : ∑ i ∈ Finset.range (m + 1 + 1), Nb i * Nb (m + 1 - i) ≤
      ((m : ℝ) + 2) * (ℓ * (ℓ + β * s)) := by
    have hterm : ∀ i ∈ Finset.range (m + 1 + 1), Nb i * Nb (m + 1 - i) ≤ ℓ * (ℓ + β * s) := by
      intro i hi
      rw [hNb]
      dsimp only
      split_ifs with h1 h2 h2
      · omega
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (by linarith) hℓ0
      · exact mul_le_mul_of_nonneg_left (by linarith) hℓ0
      · exact mul_le_mul_of_nonneg_left (by linarith) hℓ0
    calc ∑ i ∈ Finset.range (m + 1 + 1), Nb i * Nb (m + 1 - i)
        ≤ ∑ _i ∈ Finset.range (m + 1 + 1), ℓ * (ℓ + β * s) := Finset.sum_le_sum hterm
      _ = ((m : ℝ) + 2) * (ℓ * (ℓ + β * s)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  have hsum0 : 0 ≤ ∑ i ∈ Finset.range (m + 1 + 1), Nb i * Nb (m + 1 - i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hNb0 _) (hNb0 _)
  have hH : ∀ J, |sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).heat
      ((chartData b hF x₀).N (m + 1)) J)| ≤ cH * (ℓ * (ℓ + β * s)) := by
    intro J
    refine (hheat J).trans ?_
    calc Cf BP * ∑ i ∈ Finset.range (m + 1 + 1), Nb i * Nb (m + 1 - i)
        ≤ |Cf BP| * ∑ i ∈ Finset.range (m + 1 + 1), Nb i * Nb (m + 1 - i) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hsum0
      _ ≤ |Cf BP| * (((m : ℝ) + 2) * (ℓ * (ℓ + β * s))) :=
          mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
      _ = cH * (ℓ * (ℓ + β * s)) := by rw [hcH]; ring
  have hdP : ∀ a a', |sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).dt
      ((chartData b hF x₀).P a a'))| ≤ BdP := by
    intro a a'
    rw [hBdP]
    exact (chartData b hF x₀).sb_abs_dtP (sbEv (cpt x₀ ht0 hq)) BP ℓ hBP0 hPev
      (hNj 0 (Nat.zero_le _)) a a'
  have hlap : sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).lap0 (sbU b hF x₀ (m + 1))) ≤ 0 :=
    lap0_nonpos_of_isLocalMax b hF x₀ _ (cpt x₀ ht0 hq)
      (sb_isLocalMax b hF x₀ q hq ht0 (m + 1) hmax)
  have hmain := (chartData b hF x₀).sb_dt_inner_le (sbEv (cpt x₀ ht0 hq))
    ((chartData b hF x₀).N (m + 1)) BP (β * s) (cH * (ℓ * (ℓ + β * s))) BdP hBP hβs hBdP0
    hPev (sb_P_posDef b hF x₀ _) hNm hH hdP hlap
  rw [← hN2] at hmain
  have hexp : 2 * (N2 * (BP ^ (m + 1 + 4) * (β * s) * (cH * (ℓ * (ℓ + β * s))))) +
      N2 * ((((m + 1 + 4 : ℕ) : ℝ) * BP ^ (m + 1 + 4) * BdP) * (β * s) * (β * s)) =
      c₁ * s + c₂ * s ^ 2 := by
    rw [hc₁, hc₂]
    ring
  have h1 : c₁ * s ≤ c₁ * (1 + u) := mul_le_mul_of_nonneg_left hs1 hc₁0
  have h2 : c₂ * u ≤ c₂ * (1 + u) := mul_le_mul_of_nonneg_left (by linarith) hc₂0
  calc ((chartData b hF x₀).dt (sbU b hF x₀ (m + 1))).1 (cpt x₀ ht0 hq)
      = sbEv (cpt x₀ ht0 hq) ((chartData b hF x₀).dt (sbU b hF x₀ (m + 1))) := rfl
    _ ≤ _ := hmain
    _ = c₁ * s + c₂ * s ^ 2 := hexp
    _ = c₁ * s + c₂ * u := by rw [hss]
    _ ≤ c₁ * (1 + u) + c₂ * (1 + u) := add_le_add h1 h2
    _ = (c₁ + c₂) * (1 + u) := by ring

end Step



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (hF : Flow T g c R)

/-- Shi's estimates: every `|∇ᵐ Rm|²` is bounded on `[T/4, T) × M`. -/
theorem uI_bounded (hT : 0 < T) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ a b d e : TangentSpace I x,
      |(g t).inner x (R t x a b d) e| ≤ C * Real.sqrt ((g t).inner x a a) *
        Real.sqrt ((g t).inner x b b) * Real.sqrt ((g t).inner x d d) *
        Real.sqrt ((g t).inner x e e))
    (A : ℝ) (hA : 1 ≤ A)
    (hcomp : ∀ t ∈ Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      A⁻¹ * (g 0).inner x v v ≤ (g t).inner x v v ∧ (g t).inner x v v ≤ A * (g 0).inner x v v)
    (m : ℕ) : ∃ K : ℝ, ∀ t ∈ Ico (T / 4) T, ∀ q : M, uI b hF m t q ≤ K := by
  have key : ∀ m : ℕ, ∃ L : ℝ, ∀ j ≤ m, ∀ t ∈ Ico (T / 4) T, ∀ q : M, uI b hF j t q ≤ L := by
    intro m
    induction m with
    | zero =>
      refine ⟨(n : ℝ) ^ 4 * C ^ 2, fun j hj t ht q => ?_⟩
      obtain rfl : j = 0 := Nat.le_zero.mp hj
      exact uI_zero_le b hF C hC0 hC ⟨by linarith [ht.1], ht.2⟩ q
    | succ m ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨C₁, hC₁, hstep⟩ := sb_step b hF hT A hA hcomp m L hL
      obtain ⟨K, hK⟩ := sb_bound_of_linear (fun t q => uI b hF (m + 1) t q) (T / 4) T C₁
        (by linarith) hC₁
        ((sb_continuousOn_uI b hF (m + 1)).mono
          (prod_mono (fun t ht => ⟨by linarith [ht.1], ht.2⟩) subset_rfl))
        hstep
      refine ⟨max L K, fun j hj t ht q => ?_⟩
      rcases Nat.lt_or_ge j (m + 1) with h | h
      · exact (hL j (Nat.lt_succ_iff.mp h) t ht q).trans (le_max_left _ _)
      · obtain rfl : j = m + 1 := le_antisymm hj h
        exact (hK t ht q).trans (le_max_right _ _)
  obtain ⟨L, hL⟩ := key m
  exact ⟨L, hL m le_rfl⟩

end Shi
end Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets
