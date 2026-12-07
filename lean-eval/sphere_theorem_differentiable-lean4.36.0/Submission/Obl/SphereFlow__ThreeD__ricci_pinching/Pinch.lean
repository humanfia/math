import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.Coord
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.LocalAlg
import Submission.Obl.SphereFlow__ThreeD__ricci_pinching.MaxPrinciple

set_option linter.constructorNameAsVariable false

/-!
# The pinching estimate, and the conversion

For a flow satisfying `FlowHyp` on a closed three-manifold, with a basis `b` of `E`, given the
results of `Steps.lean` (`S ≥ m > 0`, `Ric ≥ ε S g`):

* `pinching_bound`: `|Ric|² - S²/3 ≤ C₀ S^(2 - ε²)` on `[0, T)`;
* `final_bounds`: the conclusion of `ricci_pinching` from these three.

The estimate is a maximum principle (`MaxPrinciple`) whose local computation at a spatial
maximum is done in the local ring of the chart (`Coord`) by `local_pinch_max` (`LocalAlg`).
-/

open Bundle Set Filter
open scoped Manifold ContDiff Topology

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__ThreeD__ricci_pinching

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime LocAlg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [ModelWithCorners.Boundaryless I] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {g : ℝ → Bundle.RiemannianMetric (TangentSpace I : M → Type _)}
  {c : ℝ → CovariantDerivative I E (TangentSpace I : M → Type _)}
  {R : ℝ → M → E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E}
  (b : Module.Basis (Fin 3) ℝ E)

/-! ### Pointwise linear algebra in the basis `b` -/

private theorem pinch_quadF_sub_mul {n : ℕ} (A G : Fin n → Fin n → ℝ) (k : ℝ) (v : Fin n → ℝ) :
    quadF (fun i j => A i j - k * G i j) v v = quadF A v v - k * quadF G v v := by
  simp only [quadF, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem pinch_quadF_gMat_nonneg {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (t : ℝ) (x : M)
    (v : Fin n → ℝ) : 0 ≤ quadF (gMat b g t x) v v := by
  rw [quadF_gMat]
  have key : ∀ u : TangentSpace I x, 0 ≤ (g t).inner x u u := fun u => by
    rcases eq_or_ne u 0 with h | h
    · rw [h]; simp
    · exact ((g t).pos x _ h).le
  exact key _

private theorem pinch_gMat_symm {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (t : ℝ) (x : M)
    (i j : Fin n) : gMat b g t x i j = gMat b g t x j i :=
  (g t).symm x (b i) (b j)

private theorem pinch_gMat_mul_pMat {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (t : ℝ) (x : M)
    (i k : Fin n) : ∑ j, gMat b g t x i j * pMat b g t x j k = if i = k then 1 else 0 := by
  have := congrFun (congrFun (Matrix.mul_nonsing_inv (Matrix.of (gMat b g t x))
    (isUnit_iff_ne_zero.2 (gMat_posDef b g t x).det_pos.ne')) i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, pMat] using this

private theorem pinch_pMat_symm {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (t : ℝ) (x : M)
    (i j : Fin n) : pMat b g t x i j = pMat b g t x j i := by
  have hT : (Matrix.of (gMat b g t x)).transpose = Matrix.of (gMat b g t x) := by
    ext a c
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    exact pinch_gMat_symm b t x c a
  have := congrFun (congrFun (Matrix.transpose_nonsing_inv (Matrix.of (gMat b g t x))) j) i
  rw [hT] at this
  simpa [pMat] using this

private theorem pinch_cone_quad {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (ε : ℝ) (t : ℝ) (x : M)
    (hcone : 0 ≤ coneB b ε g R t x) (v : Fin n → ℝ) :
    ε * scalB b g R t x * quadF (gMat b g t x) v v ≤ quadF (rMat b R t x) v v := by
  have h1 := minRay_mul_le (fun i j => rMat b R t x i j - ε * scalB b g R t x * gMat b g t x i j)
    (gMat b g t x) (gMat_posDef b g t x) v
  rw [pinch_quadF_sub_mul] at h1
  have h2 : 0 ≤ minRay (fun i j => rMat b R t x i j - ε * scalB b g R t x * gMat b g t x i j)
      (gMat b g t x) * quadF (gMat b g t x) v v :=
    mul_nonneg hcone (pinch_quadF_gMat_nonneg b t x v)
  linarith

private theorem pinch_quadF_nonneg_of_posDef {n : ℕ} {G : Fin n → Fin n → ℝ}
    (hG : (Matrix.of G).PosDef) (v : Fin n → ℝ) : 0 ≤ quadF G v v := by
  have h := hG.posSemidef.dotProduct_mulVec_nonneg v
  have e : star v ⬝ᵥ (Matrix.of G).mulVec v = quadF G v v := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, quadF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  linarith

/-! ### The maximum principle for Hamilton's pinching function -/

/-- The inverse metric of the local ring is positive definite at every point. -/
private theorem pinch_P_posDef (hF : FlowHyp T g c R) (x₀ : M) {t : ℝ} {y : E}
    (hp : (t, y) ∈ domO I T x₀) :
    (Matrix.of fun i j => evAt (domO I T x₀) ⟨(t, y), hp⟩ (pRing b hF x₀ i j)).PosDef := by
  have h := (gram_posDef_of_mem b g x₀ (p := (t, y)) hp.2).inv
  convert h using 1
  ext i j
  rw [Matrix.of_apply, evAt_apply, pRing_apply]
  rfl

/-- The pinching `Ric ≥ ε S g` in the local ring, at a point of the chart. -/
private theorem pinch_cone_at (hF : FlowHyp T g c R) (ε : ℝ)
    (hcone : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ coneB b ε g R t x) (x₀ : M) {t : ℝ} {y : E}
    (hp : (t, y) ∈ domO I T x₀) (v : Fin 3 → ℝ) :
    ε * evAt (domO I T x₀) ⟨(t, y), hp⟩
        (scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)) *
      quadF (fun i j => evAt (domO I T x₀) ⟨(t, y), hp⟩ (gRing b hF x₀ i j)) v v ≤
      quadF (fun i j => evAt (domO I T x₀) ⟨(t, y), hp⟩
        (ricci (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) i j)) v v := by
  have htI : t ∈ Ico 0 T := Ioo_subset_Ico_self hp.1
  have hy : y ∈ (extChartAt I x₀).target := hp.2
  have hc := hcone t htI ((extChartAt I x₀).symm y)
  rw [coneB_eq_coord b hF x₀ ε htI hy] at hc
  have hGpd := gram_posDef_of_mem b g x₀ (p := (t, y)) hy
  have h1 := minRay_mul_le (fun i j =>
    ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j (t, y) -
      ε * scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, y) *
        gco b g x₀ i j (t, y)) _ hGpd v
  rw [pinch_quadF_sub_mul] at h1
  have h2 := mul_nonneg hc (pinch_quadF_nonneg_of_posDef hGpd v)
  have e1 : evAt (domO I T x₀) ⟨(t, y), hp⟩
      (scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)) =
      scal (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) (t, y) := by
    rw [evAt_apply, scalRing_apply]
    exact scalB_eq_coord b hF x₀ htI hy
  have e2 : (fun i j => evAt (domO I T x₀) ⟨(t, y), hp⟩ (gRing b hF x₀ i j)) =
      fun i j => gco b g x₀ i j (t, y) := by
    funext i j
    rw [evAt_apply, gRing_apply]
  have e3 : (fun i j => evAt (domO I T x₀) ⟨(t, y), hp⟩
      (ricci (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) i j)) =
      fun i j => ricci (DcoT I b T x₀) (gco b g x₀) (invMat (gco b g x₀)) i j (t, y) := by
    funext i j
    rw [evAt_apply, ricRing_apply]
  rw [e1, e2, e3]
  linarith

set_option maxHeartbeats 20000000 in
/-- The values of Hamilton's function in the local ring. -/
private theorem pinch_F_val (hF : FlowHyp T g c R) (ε : ℝ) (x₀ : M) (hW : IsOpen (domO I T x₀))
    (hSpos : ∀ q : domO I T x₀,
      0 < ((scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) :
        smoothAlg (domO I T x₀)) : domO I T x₀ → ℝ) q) (q : domO I T x₀) :
    evAt (domO I T x₀) q (pinchF (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀)
      (rpowElem hW _ hSpos (-(2 - ε ^ 2)))) =
      (ricSqB b g R q.1.1 ((extChartAt I x₀).symm q.1.2)
        - scalB b g R q.1.1 ((extChartAt I x₀).symm q.1.2) ^ 2 / 3) *
        scalB b g R q.1.1 ((extChartAt I x₀).symm q.1.2) ^ (-(2 - ε ^ 2)) := by
  rw [pinchF, map_mul, map_sub, map_smul, map_pow, smul_eq_mul, evAt_apply, evAt_apply,
    evAt_apply, rpowElem_apply, scalRing_apply, ricSqRing_apply]
  ring

set_option maxHeartbeats 20000000 in
/-- The local step of the maximum principle: at a spatial maximum `x₀` (at a time `t ∈ (0, T)`) of
Hamilton's function `(|Ric|² - S²/3) S^(-(2 - ε²))`, its time derivative is `≤ 0`. Computed in the
local ring of the chart at `x₀` by `local_pinch_max`. -/
private theorem pinch_local_step (hF : FlowHyp T g c R) (ε : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hcone : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ coneB b ε g R t x)
    (m : ℝ) (hm : 0 < m) (hS : ∀ t ∈ Ico 0 T, ∀ x, m ≤ scalB b g R t x)
    {t : ℝ} (ht : t ∈ Ioo 0 T) (x₀ : M)
    (hmax : ∀ y, (ricSqB b g R t y - scalB b g R t y ^ 2 / 3) * scalB b g R t y ^ (-(2 - ε ^ 2)) ≤
      (ricSqB b g R t x₀ - scalB b g R t x₀ ^ 2 / 3) * scalB b g R t x₀ ^ (-(2 - ε ^ 2))) :
    ∃ d, HasDerivAt (fun s => (ricSqB b g R s x₀ - scalB b g R s x₀ ^ 2 / 3) *
      scalB b g R s x₀ ^ (-(2 - ε ^ 2))) d t ∧ d ≤ 0 := by
  have hW : IsOpen (domO I T x₀) := isOpen_domO x₀
  have hy₀ : extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target := mem_extChartAt_target x₀
  have hsy₀ : (extChartAt I x₀).symm (extChartAt I x₀ x₀) = x₀ := extChartAt_to_inv x₀
  have hp : (t, extChartAt I x₀ x₀) ∈ domO I T x₀ := ⟨ht, hy₀⟩
  have hIco : ∀ q : domO I T x₀, q.1.1 ∈ Ico 0 T := fun q => Ioo_subset_Ico_self q.2.1
  have hSpos : ∀ q : domO I T x₀,
      0 < ((scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) :
        smoothAlg (domO I T x₀)) : domO I T x₀ → ℝ) q := by
    intro q
    rw [scalRing_apply]
    exact lt_of_lt_of_le hm (hS _ (hIco q) _)
  set Sr := scal (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) with hSr
  set w := rpowElem hW Sr hSpos (-(2 - ε ^ 2)) with hw
  set s := rpowElem hW Sr hSpos (-1) with hs
  set F := pinchF (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) w with hFdef
  set p₀ : domO I T x₀ := ⟨(t, extChartAt I x₀ x₀), hp⟩ with hp₀
  -- values of `F`
  have hFval : ∀ q : domO I T x₀, evAt (domO I T x₀) q F =
      (ricSqB b g R q.1.1 ((extChartAt I x₀).symm q.1.2)
        - scalB b g R q.1.1 ((extChartAt I x₀).symm q.1.2) ^ 2 / 3) *
        scalB b g R q.1.1 ((extChartAt I x₀).symm q.1.2) ^ (-(2 - ε ^ 2)) :=
    pinch_F_val b hF ε x₀ hW hSpos
  -- the spatial maximum in the chart
  have hlocmax : IsLocalMax (fun y' => extU (domO I T x₀) (F : domO I T x₀ → ℝ) (t, y'))
      (extChartAt I x₀ x₀) := by
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hy₀] with y hy
    rw [extU_apply_mem F (show (t, y) ∈ domO I T x₀ from ⟨ht, hy⟩), extU_apply_mem F hp,
      ← evAt_apply, ← evAt_apply, hFval, hFval]
    dsimp only
    rw [hsy₀]
    exact hmax _
  -- the inverse metric is positive definite at `p₀`, and the pinching there
  have hφP := pinch_P_posDef b hF x₀ hp
  have hpinch := pinch_cone_at b hF ε hcone x₀ hp
  -- the derivatives of the powers of `S`
  have hsS : s * Sr = 1 := rpowElem_neg_one_mul hW Sr hSpos
  have hwd : ∀ a, dS b x₀ a w = (-(2 - ε ^ 2)) • (w * s * dS b x₀ a Sr) := fun a =>
    dDer_rpowElem hW Sr hSpos _ ((0 : ℝ), b a)
  have hsd : ∀ a, dS b x₀ a s = -(s * s * dS b x₀ a Sr) := fun a => by
    have h := dDer_rpowElem hW Sr hSpos (-1) ((0 : ℝ), b a)
    rw [neg_one_smul] at h
    exact h
  have hwt : dTm x₀ w = (-(2 - ε ^ 2)) • (w * s * dTm x₀ Sr) :=
    dDer_rpowElem hW Sr hSpos _ ((1 : ℝ), (0 : E))
  have hwpos : 0 < evAt (domO I T x₀) p₀ w := by
    rw [evAt_apply, hw, rpowElem_apply]
    exact Real.rpow_pos_of_pos (hSpos p₀) _
  have hSp : 0 < evAt (domO I T x₀) p₀ Sr := hSpos p₀
  have hcrit : ∀ a, evAt (domO I T x₀) p₀ (dS b x₀ a F) = 0 := fun a =>
    evAt_dDer_eq_zero_of_isLocalMax hW F hp hlocmax (b a)
  have hlap : evAt (domO I T x₀) p₀
      (lap (fun k => ⇑(dS b x₀ k)) (gRing b hF x₀) (pRing b hF x₀) F) ≤ 0 :=
    lap_nonpos_of_isLocalMax_evAt hW (⇑b) (gRing b hF x₀) (pRing b hF x₀) F hp hlocmax hφP
  have h1 := hasDerivAt_time_evAt hW F hp
  have hev : ∀ᶠ s' in 𝓝 t, (ricSqB b g R s' x₀ - scalB b g R s' x₀ ^ 2 / 3) *
      scalB b g R s' x₀ ^ (-(2 - ε ^ 2)) =
        extU (domO I T x₀) (F : domO I T x₀ → ℝ) (s', extChartAt I x₀ x₀) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s' hs'
    rw [extU_apply_mem F (show (s', extChartAt I x₀ x₀) ∈ domO I T x₀ from ⟨hs', hy₀⟩),
      ← evAt_apply, hFval]
    dsimp only
    rw [hsy₀]
  clear_value p₀ F s w Sr
  subst hFdef hs hw hSr hp₀
  -- `local_pinch_max`; its statement uses the ring structure of `smoothAlg` coming from
  -- `CommRing`, whence the `convert`s
  have hloc := local_pinch_max (R := smoothAlg (domO I T x₀)) (dS b x₀) (dTm x₀)
    (dS_comm b x₀) (dTm_dS_comm b x₀) (gRing b hF x₀) (pRing b hF x₀) (gRing_symm b hF x₀)
    (pRing_symm b hF x₀) (gRing_mul_pRing b hF x₀) (pRing_mul_gRing b hF x₀) (gRing_flow b hF x₀)
    (evAt (domO I T x₀) ⟨(t, extChartAt I x₀ x₀), hp⟩) hφP ε (ε ^ 2) hε hε3 (by positivity)
    le_rfl (rpowElem hW _ hSpos (-(2 - ε ^ 2))) (rpowElem hW _ hSpos (-1))
    (by convert hsS using 0) (fun a => by convert hwd a using 0)
    (fun a => by convert hsd a using 0) (by convert hwt using 0) hwpos (by convert hSp using 0)
    (fun v => by convert hpinch v using 0) (fun a => by convert hcrit a using 0)
    (by convert hlap using 0)
  refine ⟨_, h1.congr_of_eventuallyEq hev, ?_⟩
  have e : (dTm (T := T) x₀ : Derivation ℝ (smoothAlg (domO I T x₀)) (smoothAlg (domO I T x₀))) =
      dDer hW ((1 : ℝ), (0 : E)) := rfl
  rw [← e]
  convert hloc using 0

/-- Hamilton's pinching estimate. -/
theorem pinching_bound (hF : FlowHyp T g c R) (ε : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hcone : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ coneB b ε g R t x)
    (m : ℝ) (hm : 0 < m) (hS : ∀ t ∈ Ico 0 T, ∀ x, m ≤ scalB b g R t x) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ t ∈ Ico 0 T, ∀ x,
      ricSqB b g R t x - scalB b g R t x ^ 2 / 3 ≤ C₀ * scalB b g R t x ^ (2 - ε ^ 2) := by
  have hT := hF.pos
  have hcont : ContinuousOn (fun p : ℝ × M =>
      (ricSqB b g R p.1 p.2 - scalB b g R p.1 p.2 ^ 2 / 3) * scalB b g R p.1 p.2 ^ (-(2 - ε ^ 2)))
      (Ico 0 T ×ˢ univ) := by
    have h1 := continuousOn_scalB b hF
    have h2 := continuousOn_ricSqB b hF
    refine (h2.sub ((h1.pow 2).div_const 3)).mul (h1.rpow_const ?_)
    intro p hp
    left
    exact (lt_of_lt_of_le hm (hS p.1 hp.1 p.2)).ne'
  have hcont0 : Continuous (fun x : M => (ricSqB b g R 0 x - scalB b g R 0 x ^ 2 / 3) *
      scalB b g R 0 x ^ (-(2 - ε ^ 2))) := by
    have hf : Continuous (fun x : M => ((0 : ℝ), x)) := continuous_const.prodMk continuous_id
    have h := hcont.comp_continuous hf (fun x => ⟨⟨le_refl 0, hT⟩, trivial⟩)
    exact h
  obtain ⟨C₁, hC₁⟩ := (isCompact_range hcont0).bddAbove
  have h0 : ∀ x, (ricSqB b g R 0 x - scalB b g R 0 x ^ 2 / 3) *
      scalB b g R 0 x ^ (-(2 - ε ^ 2)) ≤ C₁ := fun x => hC₁ ⟨x, rfl⟩
  have hmp := max_principle T (fun t x => (ricSqB b g R t x - scalB b g R t x ^ 2 / 3) *
      scalB b g R t x ^ (-(2 - ε ^ 2))) hcont C₁ h0
    (fun t ht x hx _ => pinch_local_step b hF ε hε hε3 hcone m hm hS ht x hx)
  refine ⟨max C₁ 0, le_max_right _ _, fun t ht x => ?_⟩
  have hSx : 0 < scalB b g R t x := lt_of_lt_of_le hm (hS t ht x)
  have h1 : (ricSqB b g R t x - scalB b g R t x ^ 2 / 3) * scalB b g R t x ^ (-(2 - ε ^ 2)) ≤
      max C₁ 0 := (hmp t ht x).trans (le_max_left _ _)
  have h2 : 0 < scalB b g R t x ^ (2 - ε ^ 2) := Real.rpow_pos_of_pos hSx _
  have h3 : (ricSqB b g R t x - scalB b g R t x ^ 2 / 3) * scalB b g R t x ^ (-(2 - ε ^ 2)) *
      scalB b g R t x ^ (2 - ε ^ 2) = ricSqB b g R t x - scalB b g R t x ^ 2 / 3 := by
    rw [Real.rpow_neg hSx.le, mul_assoc, inv_mul_cancel₀ h2.ne', mul_one]
  rw [← h3]
  exact mul_le_mul_of_nonneg_right h1 h2.le

/-- The conclusion of `ricci_pinching` from the three steps. -/
theorem final_bounds (hF : FlowHyp T g c R) (ε : ℝ) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hcone : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ coneB b ε g R t x)
    (m : ℝ) (hm : 0 < m) (hS : ∀ t ∈ Ico 0 T, ∀ x, m ≤ scalB b g R t x)
    (C₀ : ℝ) (hC₀ : 0 ≤ C₀) (hpinch : ∀ t ∈ Ico 0 T, ∀ x,
      ricSqB b g R t x - scalB b g R t x ^ 2 / 3 ≤ C₀ * scalB b g R t x ^ (2 - ε ^ 2)) :
    ∃ ε δ C : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ t ∈ Set.Ico 0 T, ∀ x (v w : TangentSpace I x),
      (v ≠ 0 → 0 < LinearMap.trace ℝ E (((R t x).flip v).flip v)) ∧
      ((g t).inner x v v = 1 → (g t).inner x w w = 1 →
        ε * LinearMap.trace ℝ E (((R t x).flip w).flip w) ≤
          LinearMap.trace ℝ E (((R t x).flip v).flip v) ∧
        |LinearMap.trace ℝ E (((R t x).flip v).flip v) -
            LinearMap.trace ℝ E (((R t x).flip w).flip w)| ≤
          C * LinearMap.trace ℝ E (((R t x).flip w).flip w) ^ (1 - δ)) := by
  refine ⟨ε, ε ^ 2 / 2, 2 * Real.sqrt C₀ / ε ^ (1 - ε ^ 2 / 2), hε, by positivity, ?_⟩
  intro t ht x v w
  set S := scalB b g R t x with hSdef
  have hSpos : 0 < S := lt_of_lt_of_le hm (hS t ht x)
  have hQ : ∀ u : E, LinearMap.trace ℝ E (((R t x).flip u).flip u) =
      quadF (rMat b R t x) (b.repr u) (b.repr u) := by
    intro u
    rw [quadF_rMat, b.sum_repr]
    rfl
  have hG : ∀ u : E, (g t).inner x u u =
      quadF (gMat b g t x) (b.repr u) (b.repr u) := by
    intro u
    have e : (∑ i, b.repr u i • b i : TangentSpace I x) = u := b.sum_repr u
    rw [quadF_gMat, e]
  have hcq : ∀ u : E,
      ε * S * (g t).inner x u u ≤ LinearMap.trace ℝ E (((R t x).flip u).flip u) := by
    intro u
    rw [hQ u, hG u]
    exact pinch_cone_quad b ε t x (hcone t ht x) _
  refine ⟨fun hv => ?_, fun hv hw => ?_⟩
  · have h1 := (g t).pos x v hv
    have h2 := hcq v
    have h3 : 0 < ε * S * (g t).inner x v v := by positivity
    linarith
  · set Qv := LinearMap.trace ℝ E (((R t x).flip v).flip v) with hQvdef
    set Qw := LinearMap.trace ℝ E (((R t x).flip w).flip w) with hQwdef
    have hεv : ε * S ≤ Qv := by have := hcq v; rw [hv, mul_one] at this; exact this
    have hεw : ε * S ≤ Qw := by have := hcq w; rw [hw, mul_one] at this; exact this
    have hGs := pinch_gMat_symm (g := g) b t x
    have hGpd := gMat_posDef b g t x
    have hPs := pinch_pMat_symm (g := g) b t x
    have hGP := pinch_gMat_mul_pMat (g := g) b t x
    have hAs := rMat_symm b hF ht x
    have hnn : ∀ c : Fin 3 → ℝ, 0 ≤ quadF (rMat b R t x) c c := by
      intro c
      have h1 := pinch_cone_quad b ε t x (hcone t ht x) c
      have h2 := pinch_quadF_gMat_nonneg (g := g) b t x c
      have h3 : 0 ≤ ε * S * quadF (gMat b g t x) c c := by positivity
      linarith
    have hQwS : Qw ≤ S := by
      have h1 := quad_le_tr _ _ _ hGs hGpd hPs hGP hAs hnn (b.repr w)
      rw [← hG w, hw, mul_one, ← hQ w] at h1
      exact h1
    have hsq : ∀ u : E, (g t).inner x u u = 1 →
        |LinearMap.trace ℝ E (((R t x).flip u).flip u) - S / 3| ≤
          Real.sqrt (ricSqB b g R t x - S ^ 2 / 3) := by
      intro u hu
      have h1 := quad_sub_tr_le (by norm_num) _ _ _ hGs hGpd hPs hGP hAs (b.repr u)
      rw [← hG u, hu, ← hQ u] at h1
      have e3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      simp only [mul_one, e3] at h1
      exact h1
    have hvS := hsq v hv
    have hwS := hsq w hw
    have hδpos : 0 ≤ 1 - ε ^ 2 / 2 := by nlinarith
    refine ⟨by nlinarith, ?_⟩
    have hsqrt : Real.sqrt (ricSqB b g R t x - S ^ 2 / 3) ≤
        Real.sqrt C₀ * S ^ (1 - ε ^ 2 / 2) := by
      calc Real.sqrt (ricSqB b g R t x - S ^ 2 / 3) ≤ Real.sqrt (C₀ * S ^ (2 - ε ^ 2)) :=
            Real.sqrt_le_sqrt (hpinch t ht x)
        _ = Real.sqrt C₀ * Real.sqrt (S ^ (2 - ε ^ 2)) := Real.sqrt_mul hC₀ _
        _ = Real.sqrt C₀ * S ^ (1 - ε ^ 2 / 2) := by
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hSpos.le]
            congr 1
            ring
    have hSQ : S ^ (1 - ε ^ 2 / 2) ≤ Qw ^ (1 - ε ^ 2 / 2) / ε ^ (1 - ε ^ 2 / 2) := by
      rw [← Real.div_rpow (by nlinarith) hε.le]
      apply Real.rpow_le_rpow hSpos.le _ hδpos
      rw [le_div_iff₀ hε]
      linarith
    have habs : |Qv - Qw| ≤ |Qv - S / 3| + |Qw - S / 3| := by
      have := abs_sub_le Qv (S / 3) Qw
      rw [abs_sub_comm (S / 3) Qw] at this
      exact this
    calc |Qv - Qw| ≤ 2 * Real.sqrt (ricSqB b g R t x - S ^ 2 / 3) := by linarith
      _ ≤ 2 * (Real.sqrt C₀ * S ^ (1 - ε ^ 2 / 2)) := by linarith
      _ ≤ 2 * (Real.sqrt C₀ * (Qw ^ (1 - ε ^ 2 / 2) / ε ^ (1 - ε ^ 2 / 2))) := by
          gcongr
      _ = 2 * Real.sqrt C₀ / ε ^ (1 - ε ^ 2 / 2) * Qw ^ (1 - ε ^ 2 / 2) := by ring

end Submission.Obl.SphereFlow__ThreeD__ricci_pinching
