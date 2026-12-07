import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Coord
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.LocalAlg
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.MaxPrinciple

/-!
# The three maximum-principle steps, and the conversion

For a flow satisfying `FlowHyp` on a closed three-manifold with positive initial Ricci form,
with a basis `b` of `E`:

* `scal_pos`: the scalar curvature stays above its initial minimum `m > 0`;
* `cone_preserved`: for some `0 < ε ≤ 1/3`, `Ric ≥ ε S g` (`coneB b ε ≥ 0`) on `[0, T)`;

`pinching_bound` and `final_bounds` are in `Pinch.lean`.

Each step is a maximum principle (`MaxPrinciple`) whose local computation at a spatial extremum
is done in the local ring of the chart (`Coord`) by the algebraic lemmas of `LocalAlg`.
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime LocAlg

/-! ### Algebraic helpers -/

section Helpers

theorem steps_quadF_sub_mul {n : ℕ} (A G : Fin n → Fin n → ℝ) (k : ℝ) (v : Fin n → ℝ) :
    quadF (fun i j => A i j - k * G i j) v v = quadF A v v - k * quadF G v v := by
  simp only [quadF, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem steps_quadF_pos {n : ℕ} (G : Fin n → Fin n → ℝ) (hG : (Matrix.of G).PosDef)
    {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < quadF G v v := by
  have h := hG.dotProduct_mulVec_pos hv
  have e : dotProduct (star v) ((Matrix.of G).mulVec v) = quadF G v v := by
    simp only [quadF, dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rwa [e] at h

theorem steps_quadF_nonneg {n : ℕ} (G : Fin n → Fin n → ℝ) (hG : (Matrix.of G).PosDef)
    (v : Fin n → ℝ) : 0 ≤ quadF G v v := by
  by_cases hv : v = 0
  · subst hv; simp only [quadF, Pi.zero_apply, mul_zero, Finset.sum_const_zero, le_refl]
  · exact (steps_quadF_pos G hG hv).le

theorem steps_quadF_zero {n : ℕ} (G : Fin n → Fin n → ℝ) : quadF G (0 : Fin n → ℝ) 0 = 0 := by
  simp only [quadF, Pi.zero_apply, mul_zero, Finset.sum_const_zero]

theorem steps_quadF_algHom {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ} (φ : R →ₐ[ℝ] ℝ)
    (A : Fin n → Fin n → R) (v w : Fin n → R) :
    φ (quadF A v w) = quadF (fun i j => φ (A i j)) (fun i => φ (v i)) (fun i => φ (w i)) := by
  simp only [quadF, map_sum, map_mul]

theorem steps_hasDerivAt_quadF {n : ℕ} (A : Fin n → Fin n → ℝ → ℝ) (A' : Fin n → Fin n → ℝ)
    (v : Fin n → ℝ) {t : ℝ} (h : ∀ j k, HasDerivAt (A j k) (A' j k) t) :
    HasDerivAt (fun s => quadF (fun j k => A j k s) v v) (quadF A' v v) t := by
  unfold quadF
  refine HasDerivAt.fun_sum fun j _ => ?_
  refine HasDerivAt.fun_sum fun k _ => ?_
  exact ((h j k).mul_const (v j)).mul_const (v k)

end Helpers

section TestField

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- First derivatives of the test field: `∂ₐVⁱ = -Γⁱₐₘ cᵐ`, so that `∇V = 0` at the point. -/
noncomputable def stepsTfC1 (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (φ : R →ₐ[ℝ] ℝ) (c : Fin n → ℝ) (i a : Fin n) : ℝ :=
  -∑ m, φ (christ (fun k => ⇑(d k)) g P i a m) * c m

/-- The part of `∂ₐ(∇_b V)ⁱ` not involving second derivatives of `V`. -/
noncomputable def stepsTfZ (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (φ : R →ₐ[ℝ] ℝ) (c : Fin n → ℝ) (i a b : Fin n) : ℝ :=
  ∑ m, (φ (christ (fun k => ⇑(d k)) g P i b m) * stepsTfC1 d g P φ c m a
    + c m * φ (d a (christ (fun k => ⇑(d k)) g P i b m)))

/-- Second derivatives of the test field, chosen so that `ΔV = 0` at the point. -/
noncomputable def stepsTfC2 (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (φ : R →ₐ[ℝ] ℝ) (c : Fin n → ℝ) (i a b : Fin n) : ℝ :=
  -(1 / 3 : ℝ) * (∑ a', ∑ b', φ (P a' b') * stepsTfZ d g P φ c i a' b') * φ (g a b)

theorem stepsTfC2_symm (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (hg : ∀ i j, g i j = g j i) (φ : R →ₐ[ℝ] ℝ) (c : Fin n → ℝ) (i a b : Fin n) :
    stepsTfC2 d g P φ c i a b = stepsTfC2 d g P φ c i b a := by
  simp only [stepsTfC2, hg a b]

theorem steps_covV_eval_zero (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (φ : R →ₐ[ℝ] ℝ) (c : Fin n → ℝ) (V : Fin n → R) (hV : ∀ i, φ (V i) = c i)
    (hd1 : ∀ i k, φ (d k (V i)) = stepsTfC1 d g P φ c i k) (a i : Fin n) :
    φ (covV (fun k => ⇑(d k)) g P V a i) = 0 := by
  simp only [covV, map_add, map_sum, map_mul, hV, hd1, stepsTfC1]
  ring

theorem steps_lapV_eval_zero (d : Fin 3 → Derivation ℝ R R) (g P : Fin 3 → Fin 3 → R)
    (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i k, ∑ j, P i j * g j k = if i = k then 1 else 0) (φ : R →ₐ[ℝ] ℝ)
    (c : Fin 3 → ℝ) (V : Fin 3 → R) (hV : ∀ i, φ (V i) = c i)
    (hd1 : ∀ i k, φ (d k (V i)) = stepsTfC1 d g P φ c i k)
    (hd2 : ∀ i k l, φ (d k (d l (V i))) = stepsTfC2 d g P φ c i k l) (i : Fin 3) :
    φ (lapV (fun k => ⇑(d k)) g P V i) = 0 := by
  have hcov := steps_covV_eval_zero d g P φ c V hV hd1
  have htr : ∑ a, ∑ b, φ (P a b) * φ (g a b) = 3 := by
    have h1 : ∀ a, ∑ b, φ (P a b) * φ (g a b) = 1 := by
      intro a
      have := congrArg φ (hPg a a)
      simp only [↓reduceIte, map_one, map_sum, map_mul] at this
      rw [← this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hg]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have key : ∀ a b, φ (d a (covV (fun k => ⇑(d k)) g P V b i)) =
      stepsTfC2 d g P φ c i a b + stepsTfZ d g P φ c i a b := by
    intro a b
    simp only [covV, map_add, map_sum, Derivation.leibniz, smul_eq_mul, map_mul, hd2, hd1, hV,
      stepsTfZ]
  simp only [lapV, map_sum, map_mul, map_add, map_sub, hcov, mul_zero, Finset.sum_const_zero,
    sub_zero, add_zero, key]
  simp only [stepsTfC2, mul_add, Finset.sum_add_distrib]
  have e : ∀ a b, φ (P a b) * (-(1 / 3 : ℝ) * (∑ a', ∑ b', φ (P a' b') * stepsTfZ d g P φ c i a' b')
      * φ (g a b)) = -(1 / 3 : ℝ) * (∑ a', ∑ b', φ (P a' b') * stepsTfZ d g P φ c i a' b')
      * (φ (P a b) * φ (g a b)) := fun a b => by ring
  simp only [e, ← Finset.mul_sum, htr]
  ring

/-- The test function `(Ric - ε S g)(V, V) - u₀ g(V, V)` of the barrier computation. -/
noncomputable def stepsConeTest (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R) (ε u₀ : ℝ)
    (V : Fin n → R) : R :=
  quadF (coneT (fun k => ⇑(d k)) g P ε) V V - u₀ • quadF g V V

theorem stepsConeTest_eval (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R) (ε u₀ : ℝ)
    (V : Fin n → R) (φ : R →ₐ[ℝ] ℝ) :
    φ (stepsConeTest d g P ε u₀ V) =
      quadF (fun i j => φ (coneT (fun k => ⇑(d k)) g P ε i j)) (fun i => φ (V i))
          (fun i => φ (V i))
        - u₀ * quadF (fun i j => φ (g i j)) (fun i => φ (V i)) (fun i => φ (V i)) := by
  rw [stepsConeTest, map_sub, map_smul, steps_quadF_algHom, steps_quadF_algHom, smul_eq_mul]

end TestField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  (b : Module.Basis (Fin 3) ℝ E)

/-- The time derivative of a coordinate function represented by an element of the local ring. -/
theorem steps_hasDerivAt_time_of_val (x₀ : M) {t : ℝ} (ht : t ∈ Ioo 0 T) {y : E}
    (hy : y ∈ (extChartAt I x₀).target) (h : smoothAlg (domO I T x₀)) (f : ℝ × E → ℝ)
    (hf : ∀ q : domO I T x₀, (h : domO I T x₀ → ℝ) q = f q.1) :
    HasDerivAt (fun s => f (s, y))
      (evAt (domO I T x₀) ⟨(t, y), ⟨ht, hy⟩⟩ (dTm x₀ h)) t := by
  have h1 := hasDerivAt_time_evAt (isOpen_domO x₀) h (show (t, y) ∈ domO I T x₀ from ⟨ht, hy⟩)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  rw [extU_apply_mem h (show (s, y) ∈ domO I T x₀ from ⟨hs, hy⟩), hf]

/-- The values of the ring element `Ric - ε S g`: the coordinate expression. -/
theorem steps_coneT_val (hF : FlowHyp T g c R) (x₀ : M) (ε : ℝ) (q : domO I T x₀) (i j : Fin 3) :
    evAt (domO I T x₀) q
        (coneT (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) ε i j) =
      ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j q.1
        - ε * scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) q.1
          * gco b g x₀ i j q.1 := by
  have hq : q.1 ∈ Ioo 0 T ×ˢ (extChartAt I x₀).target := q.2
  have hq1 : q.1.1 ∈ Ico 0 T := Ioo_subset_Ico_self hq.1
  simp only [coneT, map_sub, map_smul, map_mul, smul_eq_mul, evAt_apply]
  rw [ricRing_apply, scalRing_apply, gRing_apply, scalB_eq_coord b hF x₀ hq1 hq.2, Prod.mk.eta]
  ring

/-- `local_scal_min` in the local ring of the chart at `x₀`. -/
theorem steps_local_scal_min (hF : FlowHyp T g c R) (x₀ : M)
    (φ : smoothAlg (domO I T x₀) →ₐ[ℝ] ℝ)
    (hφP : (Matrix.of fun i j => φ (pRing b hF x₀ i j)).PosDef)
    (hlap : 0 ≤ φ (lap (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)
      (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)))) :
    0 ≤ φ (dTm x₀ (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))) :=
  @local_scal_min (smoothAlg (domO I T x₀)) _ _ (dS b x₀) (dTm x₀) (dS_comm b x₀)
    (dTm_dS_comm b x₀) (gRing b hF x₀) (pRing b hF x₀) (gRing_symm b hF x₀)
    (pRing_symm b hF x₀) (gRing_mul_pRing b hF x₀) (pRing_mul_gRing b hF x₀)
    (gRing_flow b hF x₀) φ hφP hlap

/-- `local_cone_min` in the local ring of the chart at `x₀`. -/
theorem steps_local_cone_min (hF : FlowHyp T g c R) (x₀ : M)
    (φ : smoothAlg (domO I T x₀) →ₐ[ℝ] ℝ)
    (hφP : (Matrix.of fun i j => φ (pRing b hF x₀ i j)).PosDef)
    (ε : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (cv : Fin 3 → ℝ) (hc : quadF (fun i j => φ (gRing b hF x₀ i j)) cv cv = 1)
    (u₀ : ℝ) (hu₀ : u₀ < 0)
    (hmin : ∀ v : Fin 3 → ℝ, u₀ * quadF (fun i j => φ (gRing b hF x₀ i j)) v v ≤
      quadF (fun i j => φ (coneT (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
        (pRing b hF x₀) ε i j)) v v)
    (hu₀c : quadF (fun i j => φ (coneT (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀)
      (pRing b hF x₀) ε i j)) cv cv = u₀)
    (V : Fin 3 → smoothAlg (domO I T x₀)) (hV : ∀ i, φ (V i) = cv i)
    (hcovV : ∀ a i, φ (covV (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)
      V a i) = 0)
    (hlapV : ∀ i, φ (lapV (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)
      V i) = 0)
    (hlap : 0 ≤ φ (lap (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)
      (stepsConeTest (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀)
        (pRing b hF x₀) ε u₀ V)))
    (κ : ℝ) (hκ : |φ (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))|
      + 2 * |u₀| < κ) :
    κ * u₀ < quadF (fun j k => φ (dTm x₀ (coneT (fun k => ⇑(dS (T := T) b x₀ k))
        (gRing b hF x₀) (pRing b hF x₀) ε j k))) cv cv
      - u₀ * quadF (fun j k => φ (dTm x₀ (gRing b hF x₀ j k))) cv cv :=
  @local_cone_min (smoothAlg (domO I T x₀)) _ _ (dS b x₀) (dTm x₀) (dS_comm b x₀)
    (dTm_dS_comm b x₀) (gRing b hF x₀) (pRing b hF x₀) (gRing_symm b hF x₀)
    (pRing_symm b hF x₀) (gRing_mul_pRing b hF x₀) (pRing_mul_gRing b hF x₀)
    (gRing_flow b hF x₀) φ hφP ε hε hε3 cv hc u₀ hu₀ hmin hu₀c V hV hcovV hlapV hlap κ hκ

/-- At a spatial minimum (at a positive time) the scalar curvature does not decrease. -/
theorem steps_scal_min_hasDerivAt (hF : FlowHyp T g c R) {t : ℝ} (ht : t ∈ Ioo 0 T) (x₀ : M)
    (hmin : ∀ y, scalB b g R t x₀ ≤ scalB b g R t y) :
    ∃ d, HasDerivAt (fun s => scalB b g R s x₀) d t ∧ 0 ≤ d := by
  have hW : IsOpen (domO I T x₀) := isOpen_domO x₀
  set y₀ := extChartAt I x₀ x₀ with hy₀def
  have hy₀ : y₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hp : (t, y₀) ∈ domO I T x₀ := ⟨ht, hy₀⟩
  set φ := evAt (domO I T x₀) ⟨(t, y₀), hp⟩ with hφ
  set Sr := scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) with hSr
  have hval : ∀ q (hq : q ∈ domO I T x₀), extU (domO I T x₀) (Sr : domO I T x₀ → ℝ) q =
      scalB b g R q.1 ((extChartAt I x₀).symm q.2) := by
    intro q hq
    rw [extU_apply_mem Sr hq, hSr, scalRing_apply]
  have hx₀ : (extChartAt I x₀).symm y₀ = x₀ := extChartAt_to_inv x₀
  refine ⟨φ (dTm x₀ Sr), ?_, ?_⟩
  · have h := hasDerivAt_time_evAt hW Sr hp
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    rw [hval (s, y₀) ⟨hs, hy₀⟩, hx₀]
  · have hPd : (Matrix.of fun i j => φ (pRing b hF x₀ i j)).PosDef := by
      have h := (gram_posDef_of_mem b g x₀ (p := (t, y₀)) hy₀).inv
      convert h using 1
      ext i j
      simp only [hφ, evAt_apply, pRing_apply, invMat, Matrix.of_apply]
    have hlocmin : IsLocalMin (fun y' => extU (domO I T x₀) (Sr : domO I T x₀ → ℝ) (t, y'))
        y₀ := by
      filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy₀] with y hy
      rw [hval (t, y) ⟨ht, hy⟩, hval (t, y₀) hp, hx₀]
      exact hmin _
    have hlap := lap_nonneg_of_isLocalMin_evAt hW (fun k => b k) (gRing b hF x₀) (pRing b hF x₀)
      Sr hp hlocmin hPd
    exact steps_local_scal_min b hF x₀ φ hPd hlap

/-- The scalar curvature stays above a positive constant. -/
theorem scal_pos (hF : FlowHyp T g c R)
    (hpos : ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v)) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Ico 0 T, ∀ x, m ≤ scalB b g R t x := by
  have hT : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hF.pos⟩
  have hcont0 : Continuous (fun x => scalB b g R 0 x) := by
    have h1 : Continuous (fun x : M => ((0:ℝ), x)) := continuous_const.prodMk continuous_id
    have h2 : ∀ x : M, ((0:ℝ), x) ∈ Ico (0:ℝ) T ×ˢ (univ : Set M) := fun x => ⟨hT, trivial⟩
    have h3 := (continuousOn_scalB b hF).comp_continuous h1 h2
    exact h3
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcont0.continuousOn
  have hx₁' : ∀ x, scalB b g R 0 x₁ ≤ scalB b g R 0 x := fun x =>
    isMinOn_iff.mp hx₁ x (mem_univ x)
  refine ⟨scalB b g R 0 x₁, ?_, ?_⟩
  · have h := Sint_pos_zero b g R (by norm_num) hpos x₁
    exact h
  · have h := min_principle T (scalB b g R) (continuousOn_scalB b hF) (scalB b g R 0 x₁) hx₁'
      (fun t ht x hmin _ => steps_scal_min_hasDerivAt b hF ht x hmin)
    exact h

set_option maxHeartbeats 20000000 in
/-- At time `0` the cone condition holds strictly for a small `ε`. -/
theorem steps_cone_init (hF : FlowHyp T g c R)
    (hpos : ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ∀ x, 0 < coneB b ε g R 0 x := by
  have hT : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl, hF.pos⟩
  have h1 : Continuous (fun x : M => ((0:ℝ), x)) := continuous_const.prodMk continuous_id
  have h2 : ∀ x : M, ((0:ℝ), x) ∈ Ico (0:ℝ) T ×ˢ (univ : Set M) := fun x => ⟨hT, trivial⟩
  have hcS : Continuous (fun x => scalB b g R 0 x) := by
    have h3 := (continuousOn_scalB b hF).comp_continuous h1 h2
    exact h3
  have hcC : Continuous (fun x => coneB b 0 g R 0 x) := by
    have h3 := (continuousOn_coneB b hF 0).comp_continuous h1 h2
    exact h3
  have hC0 : ∀ x, 0 < coneB b 0 g R 0 x := by
    intro x
    obtain ⟨cv, hcG, hcA⟩ := exists_minRay (by norm_num : 0 < 3)
      (fun i j => rMat b R 0 x i j - 0 * scalB b g R 0 x * gMat b g 0 x i j) (gMat b g 0 x)
      (gMat_posDef b g 0 x)
    have e : coneB b 0 g R 0 x = quadF (fun i j => rMat b R 0 x i j
        - 0 * scalB b g R 0 x * gMat b g 0 x i j) cv cv := hcA.symm
    have hcne : cv ≠ 0 := by
      intro h0
      rw [h0, steps_quadF_zero] at hcG
      exact zero_ne_one hcG
    rw [e, steps_quadF_sub_mul, zero_mul, zero_mul, sub_zero, quadF_rMat]
    apply hpos
    intro hv
    apply hcne
    funext i
    exact Fintype.linearIndependent_iff.mp b.linearIndependent cv hv i
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hcC.continuousOn
  have hx₁' : ∀ x, coneB b 0 g R 0 x₁ ≤ coneB b 0 g R 0 x := fun x =>
    isMinOn_iff.mp hx₁ x (mem_univ x)
  obtain ⟨Cs, hCs⟩ := isCompact_univ.exists_bound_of_continuousOn hcS.continuousOn
  obtain ⟨m₀, hm₀def⟩ : ∃ m₀, m₀ = coneB b 0 g R 0 x₁ := ⟨_, rfl⟩
  have hm₀ : 0 < m₀ := by rw [hm₀def]; exact hC0 x₁
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (1/3 : ℝ) (m₀ / (2 * (|Cs| + 1))) := ⟨_, rfl⟩
  have hε : 0 < ε := hεdef ▸ lt_min (by norm_num) (div_pos hm₀ (by positivity))
  have hε3 : ε ≤ 1/3 := hεdef ▸ min_le_left _ _
  have hε2 : ε ≤ m₀ / (2 * (|Cs| + 1)) := hεdef ▸ min_le_right _ _
  refine ⟨ε, hε, hε3, fun x => ?_⟩
  have hkey : m₀ - ε * |Cs| ≤ coneB b ε g R 0 x := by
    apply le_minRay (by norm_num : 0 < 3) _ _ (gMat_posDef b g 0 x)
    intro v
    rw [steps_quadF_sub_mul]
    have hG := steps_quadF_nonneg _ (gMat_posDef b g 0 x) v
    have hA : coneB b 0 g R 0 x * quadF (gMat b g 0 x) v v ≤ quadF (rMat b R 0 x) v v := by
      have := minRay_mul_le (fun i j => rMat b R 0 x i j - 0 * scalB b g R 0 x * gMat b g 0 x i j)
        (gMat b g 0 x) (gMat_posDef b g 0 x) v
      have e2 : quadF (fun i j => rMat b R 0 x i j - 0 * scalB b g R 0 x * gMat b g 0 x i j) v v
          = quadF (rMat b R 0 x) v v := by
        rw [steps_quadF_sub_mul]; ring
      rw [e2] at this
      exact this
    have hS0 : ‖scalB b g R 0 x‖ ≤ Cs := hCs x (mem_univ x)
    rw [Real.norm_eq_abs] at hS0
    have hS : scalB b g R 0 x ≤ |Cs| := le_trans (le_abs_self _) (le_trans hS0 (le_abs_self _))
    have hm : m₀ ≤ coneB b 0 g R 0 x := by rw [hm₀def]; exact hx₁' x
    nlinarith [mul_le_mul_of_nonneg_right hm hG,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hε.le) hG]
  have hpos' : 0 < m₀ - ε * |Cs| := by
    have h3 : ε * |Cs| ≤ m₀ / (2 * (|Cs| + 1)) * |Cs| :=
      mul_le_mul_of_nonneg_right hε2 (abs_nonneg _)
    have h4 : m₀ / (2 * (|Cs| + 1)) * |Cs| < m₀ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg Cs]
    linarith
  linarith

/-- The barrier at a spatial minimum of `coneB` with a negative value. -/
theorem steps_cone_min_barrier (hF : FlowHyp T g c R) {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x₀ : M)
    (hmin : ∀ y, coneB b ε g R t x₀ ≤ coneB b ε g R t y)
    (hneg : coneB b ε g R t x₀ < 0) (κ : ℝ)
    (hκ : |scalB b g R t x₀| + 2 * |coneB b ε g R t x₀| < κ) :
    ∃ φ : ℝ → ℝ, ∃ d : ℝ, (∀ s ∈ Ico 0 t, coneB b ε g R s x₀ ≤ φ s) ∧
      φ t = coneB b ε g R t x₀ ∧ HasDerivAt φ d t ∧ κ * coneB b ε g R t x₀ < d := by
  have hW : IsOpen (domO I T x₀) := isOpen_domO x₀
  have ht' : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
  obtain ⟨y₀, hy₀def⟩ : ∃ y₀, y₀ = extChartAt I x₀ x₀ := ⟨_, rfl⟩
  have hy₀ : y₀ ∈ (extChartAt I x₀).target := hy₀def ▸ mem_extChartAt_target x₀
  have hx₀ : (extChartAt I x₀).symm y₀ = x₀ := hy₀def ▸ extChartAt_to_inv x₀
  have hp : (t, y₀) ∈ domO I T x₀ := ⟨ht, hy₀⟩
  obtain ⟨Gc, hGc⟩ : ∃ Gc : Fin 3 → Fin 3 → ℝ × E → ℝ, Gc = gco b g x₀ := ⟨_, rfl⟩
  obtain ⟨Fc, hFc⟩ : ∃ Fc : Fin 3 → Fin 3 → ℝ × E → ℝ, Fc = fun i j q =>
      ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j q
        - ε * scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) q * gco b g x₀ i j q :=
    ⟨_, rfl⟩
  have hcone : ∀ s ∈ Ico 0 T, ∀ y ∈ (extChartAt I x₀).target,
      coneB b ε g R s ((extChartAt I x₀).symm y) =
        minRay (fun i j => Fc i j (s, y)) (fun i j => Gc i j (s, y)) := by
    intro s hs y hy
    rw [coneB_eq_coord b hF x₀ ε hs hy, hFc, hGc]
  have hGpd : ∀ s, ∀ y ∈ (extChartAt I x₀).target,
      (Matrix.of fun i j => Gc i j (s, y)).PosDef := by
    intro s y hy
    rw [hGc]
    exact gram_posDef_of_mem b g x₀ (p := (s, y)) hy
  have hu₀ : coneB b ε g R t x₀ =
      minRay (fun i j => Fc i j (t, y₀)) (fun i j => Gc i j (t, y₀)) := by
    have h := hcone t ht' y₀ hy₀
    rw [hx₀] at h
    exact h
  obtain ⟨cv, hcG, hcF⟩ := exists_minRay (by norm_num : 0 < 3) (fun i j => Fc i j (t, y₀))
    (fun i j => Gc i j (t, y₀)) (hGpd t y₀ hy₀)
  have hcne : cv ≠ 0 := by
    intro h0
    rw [h0, steps_quadF_zero] at hcG
    exact zero_ne_one hcG
  -- values of the ring elements
  have hvalG : ∀ (q : domO I T x₀) i j,
      evAt (domO I T x₀) q (gRing b hF x₀ i j) = Gc i j q.1 := by
    intro q i j
    rw [evAt_apply, gRing_apply, hGc]
  have hvalF : ∀ (q : domO I T x₀) i j, evAt (domO I T x₀) q
      (coneT (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) ε i j) = Fc i j q.1 := by
    intro q i j
    rw [steps_coneT_val b hF x₀ ε q i j, hFc]
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = evAt (domO I T x₀) ⟨(t, y₀), hp⟩ := ⟨_, rfl⟩
  have hφG : ∀ i j, φ (gRing b hF x₀ i j) = Gc i j (t, y₀) := fun i j => by
    rw [hφ, hvalG]
  have hφF : ∀ i j, φ (coneT (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) ε i j) =
      Fc i j (t, y₀) := fun i j => by
    rw [hφ, hvalF]
  have hφS : φ (scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)) =
      scalB b g R t x₀ := by
    rw [hφ, evAt_apply, scalRing_apply]
    exact congrArg (scalB b g R t) hx₀
  have hPd : (Matrix.of fun i j => φ (pRing b hF x₀ i j)).PosDef := by
    have h := (gram_posDef_of_mem b g x₀ (p := (t, y₀)) hy₀).inv
    convert h using 1
    ext i j
    simp only [hφ, evAt_apply, pRing_apply, invMat, Matrix.of_apply]
  -- the hypotheses of `local_cone_min`
  have hc1 : quadF (fun i j => φ (gRing b hF x₀ i j)) cv cv = 1 := by
    simp only [hφG]; exact hcG
  have hminφ : ∀ v : Fin 3 → ℝ,
      coneB b ε g R t x₀ * quadF (fun i j => φ (gRing b hF x₀ i j)) v v ≤
        quadF (fun i j => φ (coneT (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) ε
          i j)) v v := by
    intro v
    simp only [hφG, hφF]
    rw [hu₀]
    exact minRay_mul_le _ _ (hGpd t y₀ hy₀) v
  have hu₀c : quadF (fun i j => φ (coneT (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀)
      (pRing b hF x₀) ε i j)) cv cv = coneB b ε g R t x₀ := by
    simp only [hφF]; rw [hcF, hu₀]
  -- the test field
  have hex : ∀ i, ∃ V : smoothAlg (domO I T x₀), evAt (domO I T x₀) ⟨(t, y₀), hp⟩ V = cv i ∧
      dDer hW ((1 : ℝ), (0 : E)) V = 0 ∧
      (∀ k, evAt (domO I T x₀) ⟨(t, y₀), hp⟩ (dDer hW ((0 : ℝ), b k) V) =
        stepsTfC1 (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀) (pRing b hF x₀)
          φ cv i k) ∧
      (∀ k l, evAt (domO I T x₀) ⟨(t, y₀), hp⟩
          (dDer hW ((0 : ℝ), b k) (dDer hW ((0 : ℝ), b l) V)) =
        stepsTfC2 (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀) (pRing b hF x₀)
          φ cv i k l) := fun i =>
    exists_quadratic_elem hW b ⟨(t, y₀), hp⟩ (cv i) _ _
      (stepsTfC2_symm (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀)
        (pRing b hF x₀) (gRing_symm b hF x₀) φ cv i)
  choose V hV0 _ hV1 hV2 using hex
  have hV : ∀ i, φ (V i) = cv i := fun i => by rw [hφ]; exact hV0 i
  have hd1 : ∀ i k, φ (dS (T := T) b x₀ k (V i)) =
      stepsTfC1 (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀) (pRing b hF x₀)
        φ cv i k := fun i k => by
    have h := hV1 i k
    rw [← hφ] at h
    exact h
  have hd2 : ∀ i k l, φ (dS (T := T) b x₀ k (dS (T := T) b x₀ l (V i))) =
      stepsTfC2 (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀) (pRing b hF x₀)
        φ cv i k l := fun i k l => by
    have h := hV2 i k l
    rw [← hφ] at h
    exact h
  have hcovV := steps_covV_eval_zero (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀)
    (gRing b hF x₀) (pRing b hF x₀) φ cv V hV hd1
  have hlapV := steps_lapV_eval_zero (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀)
    (gRing b hF x₀) (pRing b hF x₀) (gRing_symm b hF x₀) (pRing_mul_gRing b hF x₀) φ cv V hV
    hd1 hd2
  -- the test function `(Ric - ε S g)(V, V) - u₀ g(V, V)` has a spatial minimum at `y₀`
  obtain ⟨hfun, hhfun⟩ : ∃ h : smoothAlg (domO I T x₀), h =
      stepsConeTest (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀)
        (pRing b hF x₀) ε (coneB b ε g R t x₀) V := ⟨_, rfl⟩
  have hval_h : ∀ (y : E) (hq : (t, y) ∈ domO I T x₀), evAt (domO I T x₀) ⟨(t, y), hq⟩ hfun =
      quadF (fun i j => Fc i j (t, y)) (fun i => evAt (domO I T x₀) ⟨(t, y), hq⟩ (V i))
          (fun i => evAt (domO I T x₀) ⟨(t, y), hq⟩ (V i))
        - coneB b ε g R t x₀ * quadF (fun i j => Gc i j (t, y))
          (fun i => evAt (domO I T x₀) ⟨(t, y), hq⟩ (V i))
          (fun i => evAt (domO I T x₀) ⟨(t, y), hq⟩ (V i)) := by
    intro y hq
    rw [hhfun, stepsConeTest_eval]
    simp only [hvalF, hvalG]
  have hlocmin : IsLocalMin (fun y' => extU (domO I T x₀) (hfun : domO I T x₀ → ℝ) (t, y'))
      y₀ := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy₀] with y hy
    have hq : (t, y) ∈ domO I T x₀ := ⟨ht, hy⟩
    rw [extU_apply_mem hfun hq, extU_apply_mem hfun hp]
    change evAt (domO I T x₀) ⟨(t, y₀), hp⟩ hfun ≤ evAt (domO I T x₀) ⟨(t, y), hq⟩ hfun
    rw [hval_h y₀ hp, hval_h y hq]
    have e0 : (fun i => evAt (domO I T x₀) ⟨(t, y₀), hp⟩ (V i)) = cv := funext fun i => hV0 i
    rw [e0, hcG, hcF, ← hu₀, mul_one, sub_self]
    have h1 := minRay_mul_le (fun i j => Fc i j (t, y)) (fun i j => Gc i j (t, y)) (hGpd t y hy)
      (fun i => evAt (domO I T x₀) ⟨(t, y), hq⟩ (V i))
    rw [← hcone t ht' y hy] at h1
    have h2 := hmin ((extChartAt I x₀).symm y)
    have h3 := steps_quadF_nonneg _ (hGpd t y hy)
      (fun i => evAt (domO I T x₀) ⟨(t, y), hq⟩ (V i))
    nlinarith [mul_le_mul_of_nonneg_right h2 h3]
  have hlap0 := lap_nonneg_of_isLocalMin_evAt hW (fun k => b k) (gRing b hF x₀) (pRing b hF x₀)
    hfun hp hlocmin (by rw [← hφ]; exact hPd)
  have hlap : 0 ≤ φ (lap (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)
      (stepsConeTest (R := smoothAlg (domO I T x₀)) (dS (T := T) b x₀) (gRing b hF x₀)
        (pRing b hF x₀) ε (coneB b ε g R t x₀) V)) := by
    rw [hφ, ← hhfun]; exact hlap0
  -- the local computation
  have hκ' : |φ (scal (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀))|
      + 2 * |coneB b ε g R t x₀| < κ := by
    rw [hφS]; exact hκ
  have hD := steps_local_cone_min b hF x₀ φ hPd ε hε hε3 cv hc1 (coneB b ε g R t x₀) hneg hminφ
    hu₀c V hV hcovV hlapV hlap κ hκ'
  -- the barrier: the Rayleigh quotient of `cv` along `s ↦ (s, y₀)`
  have hderF : ∀ i j, HasDerivAt (fun s => Fc i j (s, y₀))
      (φ (dTm x₀ (coneT (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) ε
        i j))) t := by
    intro i j
    rw [hφ]
    have h := steps_hasDerivAt_time_of_val x₀ ht hy₀
      (coneT (fun k => ⇑(dS (T := T) b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) ε i j) (Fc i j)
      (fun q => hvalF q i j)
    exact h
  have hderG : ∀ i j, HasDerivAt (fun s => Gc i j (s, y₀))
      (φ (dTm x₀ (gRing b hF x₀ i j))) t := by
    intro i j
    rw [hφ]
    have h := steps_hasDerivAt_time_of_val x₀ ht hy₀ (gRing b hF x₀ i j) (Gc i j)
      (fun q => hvalG q i j)
    exact h
  have hN := steps_hasDerivAt_quadF (fun i j s => Fc i j (s, y₀)) _ cv hderF
  have hDn := steps_hasDerivAt_quadF (fun i j s => Gc i j (s, y₀)) _ cv hderG
  have hDt : quadF (fun i j => Gc i j (t, y₀)) cv cv ≠ 0 := by rw [hcG]; exact one_ne_zero
  have hQ := hN.fun_div hDn hDt
  refine ⟨fun s => quadF (fun i j => Fc i j (s, y₀)) cv cv /
    quadF (fun i j => Gc i j (s, y₀)) cv cv, _, ?_, ?_, hQ, ?_⟩
  · intro s hs
    have hsT : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have h1 := hcone s hsT y₀ hy₀
    rw [hx₀] at h1
    beta_reduce
    rw [h1, le_div_iff₀ (steps_quadF_pos _ (hGpd s y₀ hy₀) hcne)]
    exact minRay_mul_le _ _ (hGpd s y₀ hy₀) cv
  · beta_reduce
    rw [hcG, hcF, div_one, ← hu₀]
  · simp only [hcG, hcF, ← hu₀, mul_one, one_pow, div_one]
    exact hD

/-- Hamilton's cone `Ric ≥ ε S g` is preserved. -/
theorem cone_preserved (hF : FlowHyp T g c R)
    (hpos : ∀ x (v : TangentSpace I x), v ≠ 0 →
      0 < LinearMap.trace ℝ E (((R 0 x).flip v).flip v)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ coneB b ε g R t x := by
  obtain ⟨ε, hε, hε3, h0⟩ := steps_cone_init b hF hpos
  refine ⟨ε, hε, hε3, ?_⟩
  refine min_principle_barrier T (coneB b ε g R) (continuousOn_coneB b hF ε) h0 ?_
  intro t₁ ht₁
  have hK : IsCompact (Icc 0 t₁ ×ˢ (univ : Set M)) := isCompact_Icc.prod isCompact_univ
  have hsub : Icc 0 t₁ ×ˢ (univ : Set M) ⊆ Ico 0 T ×ˢ univ :=
    prod_mono (Icc_subset_Ico_right ht₁.2) subset_rfl
  obtain ⟨Cs, hCs⟩ := hK.exists_bound_of_continuousOn ((continuousOn_scalB b hF).mono hsub)
  refine ⟨Cs + 3, fun t ht x hmin hneg hge => ?_⟩
  have htT : t ∈ Ioo 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₁.2⟩
  apply steps_cone_min_barrier b hF hε hε3 htT x hmin hneg
  have h1 : ‖scalB b g R t x‖ ≤ Cs := hCs (t, x) ⟨⟨ht.1.le, ht.2⟩, trivial⟩
  rw [Real.norm_eq_abs] at h1
  have h2 : |coneB b ε g R t x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  linarith

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
