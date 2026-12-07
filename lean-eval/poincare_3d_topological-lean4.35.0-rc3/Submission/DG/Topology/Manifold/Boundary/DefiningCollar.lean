-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Manifold/Interval/ShorterStrip.lean, DifferentialGeometry/Topology/Manifold/IntegralCurve/ScalarRate.lean, DifferentialGeometry/Topology/Manifold/BoundaryCollar/Height.lean, DifferentialGeometry/Topology/Manifold/Boundary/DefiningCollar.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Topology.Manifold.BoundaryCollar.Diffeomorph
import Submission.DG.Topology.Manifold.Boundary.DefiningFunction
import Submission.DG.Topology.Compactness.Nonvanishing

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Manifold/Interval/ShorterStrip.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Manifold TopologicalSpace
open scoped ContDiff Topology
namespace DifferentialGeometry.Manifold.Interval


def shorterStripDiffeomorph
    {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace B] [ChartedSpace H B]
    (J : ModelWithCorners ℝ E H)
    {a ε : ℝ} [Fact ((0 : ℝ) < a)] [Fact ((0 : ℝ) < ε)] (haε : a ≤ ε) :
    let U : Opens (B × Icc (0 : ℝ) a) :=
      ⟨{q | q.2.val < a}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
    let V : Opens (B × Icc (0 : ℝ) ε) :=
      ⟨{q | q.2.val < a}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
    Diffeomorph (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) U V ∞ := by
  intro U V
  let f : U → V := fun q =>
    ⟨(q.val.1, ⟨q.val.2.val, q.val.2.property.1, q.val.2.property.2.trans haε⟩), q.property⟩
  let g : V → U := fun q =>
    ⟨(q.val.1, ⟨q.val.2.val, q.val.2.property.1, q.property.le⟩), q.property⟩
  have hf : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff V f).mp
    apply (contMDiff_fst.comp contMDiff_subtype_val).prodMk
    apply (contMDiff_iff_comp_subtypeVal_Icc (n := ∞)).mpr
    exact ⟨by fun_prop, (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := a)).comp
      (contMDiff_snd.comp contMDiff_subtype_val)⟩
  have hg : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff U g).mp
    apply (contMDiff_fst.comp contMDiff_subtype_val).prodMk
    apply (contMDiff_iff_comp_subtypeVal_Icc (n := ∞)).mpr
    exact ⟨by fun_prop, (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := ε)).comp
      (contMDiff_snd.comp contMDiff_subtype_val)⟩
  exact ⟨⟨f, g, (fun _ => rfl), (fun _ => rfl)⟩, hf, hg⟩

end DifferentialGeometry.Manifold.Interval
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Interval/ShorterStrip.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/IntegralCurve/ScalarRate.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function
open scoped Manifold Topology
namespace DifferentialGeometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H}


theorem hasDerivWithinAt_scalar_comp_integralCurve {f : M → ℝ} {γ : ℝ → M}
    {V : (x : M) → TangentSpace I x} {s : Set ℝ} {t : ℝ}
    (hγ : IsMIntegralCurveOn γ V s) (ht : t ∈ s)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) :
    HasDerivWithinAt (f ∘ γ) ((mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (V (γ t))) s t := by
  let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (γ t)
  have hh := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
  have hd : HasFDerivWithinAt (f ∘ γ)
      (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ t)))) s t := hh.hasFDerivWithinAt
  have he : (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (show E from V (γ t)))) 1 = D (V (γ t)) := by
    change D ((1 : ℝ) • (show E from V (γ t))) = D (V (γ t))
    rw [one_smul]
  exact he ▸ hd.hasDerivWithinAt


theorem scalar_eq_affine_of_integralCurve_constant_rate {f : M → ℝ} {γ : ℝ → M}
    {V : (x : M) → TangentSpace I x} {s : Set ℝ} {a k : ℝ}
    (hγ : IsMIntegralCurveOn γ V s) (hs : Convex ℝ s) (ha : a ∈ s)
    (hf : ∀ t ∈ s, MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t))
    (hrate : ∀ t ∈ s, (mfderiv I 𝓘(ℝ, ℝ) f (γ t)) (V (γ t)) = k) :
    EqOn (f ∘ γ) (fun t => f (γ a) + k * (t-a)) s := by
  have hD : ∀ t ∈ s, HasDerivWithinAt (fun u => f (γ u) - k*u) 0 s t := by
    intro t ht
    have hh := hasDerivWithinAt_scalar_comp_integralCurve hγ ht (hf t ht)
    rw [hrate t ht] at hh
    have hsub := hh.sub (((hasDerivAt_id t).const_mul k).hasDerivWithinAt (s := s))
    convert hsub using 1 <;> first | rfl | simp
  intro t ht
  have hn := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD
    (C := 0) (fun _ _ => by simp) hs ha ht
  have he : (f (γ t) - k*t) - (f (γ a) - k*a) = 0 :=
    norm_le_zero_iff.mp (by simpa only [zero_mul] using hn)
  change f (γ t) = f (γ a) + k*(t-a)
  linarith

end DifferentialGeometry.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/IntegralCurve/ScalarRate.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/BoundaryCollar/Height.lean ======
section


open Set Function Manifold Topology TopologicalSpace
open scoped ContDiff
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Manifold.BoundaryCollar


theorem exists_boundary_flow_collar_diffeomorph_height
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] (hK : IsCompact ((𝓡∂ (n + 1)).boundary M))
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : ∀ p : BoundaryManifold (𝓡∂ (n + 1)) M,
      0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p))
    {U : Opens M} (hKU : (𝓡∂ (n + 1)).boundary M ⊆ U)
    {ε : ℝ} [Fact ((0 : ℝ) < ε)] {F : M × ℝ → M}
    (hF : ContMDiffOn ((𝓡∂ (n + 1)).prod 𝓘(ℝ, ℝ)) (𝓡∂ (n + 1)) ∞ F
      ((U : Set M) ×ˢ Icc (0 : ℝ) ε))
    (hzero : ∀ q ∈ U, F (q, 0) = q)
    (hcurve : ∀ q ∈ U, IsMIntegralCurveOn (fun t => F (q, t)) V (Icc (0 : ℝ) ε))
    (hi : ∀ q ∈ U, ∀ t ∈ Ioc (0 : ℝ) ε, (𝓡∂ (n + 1)).IsInteriorPoint (F (q, t)))
    (N : Opens M) (hKN : (𝓡∂ (n + 1)).boundary M ⊆ N)
    {r : M → ℝ} (hr : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) r)
    (hrzero : ∀ p : BoundaryManifold (𝓡∂ (n + 1)) M, r p = 0)
    (hunit : ∀ y ∈ N, (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) r y) (V y) = (1 : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      let S : Opens (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε) :=
        ⟨{q | (q.2 : ℝ) < δ},
          isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
      ∃ Y : Opens M, (𝓡∂ (n + 1)).boundary M ⊆ Y ∧ Y ≤ N ∧
        ∃ d : Diffeomorph ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
          (𝓡∂ (n + 1)) S Y ∞,
          (∀ q : S, (d q : M) = F ((q.val.1 : M), (q.val.2 : ℝ))) ∧
          ∀ q : S, r (d q : M) = (q.val.2 : ℝ) := by
  obtain ⟨δ,hδ,hδε,Y,hKY,hYN,d,hd⟩ :=
    exists_boundary_flow_collar_diffeomorph hK hV hpos hKU hF hzero hcurve hi N hKN
  refine ⟨δ,hδ,hδε,Y,hKY,hYN,d,hd,?_⟩
  intro q
  let p := q.val.1
  let t : ℝ := q.val.2
  have ht : t ∈ Icc (0 : ℝ) ε := q.val.2.property
  have htδ : t < δ := q.property
  have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) ε := Icc_subset_Icc le_rfl ht.2
  have hinN : ∀ s ∈ Icc (0 : ℝ) t, F ((p : M),s) ∈ N := by
    intro s hs
    let qs : {q : BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε | (q.2 : ℝ) < δ} :=
      ⟨(p,⟨s,hsub hs⟩),hs.2.trans_lt htδ⟩
    have he : (d qs : M) = F ((p : M),s) := hd qs
    rw [← he]
    exact hYN (d qs).property
  have hh := scalar_eq_affine_of_integralCurve_constant_rate
    ((hcurve (p : M) (hKU p.property)).mono hsub) (convex_Icc (0 : ℝ) t)
    (a := 0) (k := 1) ⟨le_rfl,ht.1⟩ (fun s _ => hr (F ((p : M),s)))
    (fun s hs => hunit _ (hinN s hs)) ⟨ht.1,le_rfl⟩
  rw [hd]
  change r (F ((p : M),t)) = t
  change r (F ((p : M),t)) = r (F ((p : M),0)) + 1*(t-0) at hh
  simpa only [hzero (p : M) (hKU p.property),hrzero p,one_mul,sub_zero,zero_add] using hh


theorem exists_unit_height_boundary_collar
    {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [T2Space M] (hK : IsCompact ((𝓡∂ (n + 1)).boundary M))
    {V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y}
    (hV : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓡∂ (n + 1)) M)))
    (hpos : ∀ p : BoundaryManifold (𝓡∂ (n + 1)) M,
      0 < (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))) (V p))
    (N : Opens M) (hKN : (𝓡∂ (n + 1)).boundary M ⊆ N)
    {r : M → ℝ} (hr : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) r)
    (hrzero : ∀ p : BoundaryManifold (𝓡∂ (n + 1)) M, r p = 0)
    (hunit : ∀ y ∈ N, (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) r y) (V y) = (1 : ℝ)) :
    ∃ (ε : ℝ) (hε : 0 < ε),
      let : Fact ((0 : ℝ) < ε) := ⟨hε⟩
      ∃ (δ : ℝ) (hδ : 0 < δ), δ < ε ∧
        let S : Opens (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) ε) :=
          ⟨{q | (q.2 : ℝ) < δ},
            isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
        ∃ Y : Opens M, (𝓡∂ (n + 1)).boundary M ⊆ Y ∧ Y ≤ N ∧
          ∃ d : Diffeomorph ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
            (𝓡∂ (n + 1)) S Y ∞,
            (∀ p, (d ⟨(p, ⟨0, ⟨le_rfl, hε.le⟩⟩), hδ⟩ : M) =
              boundaryInclusion (𝓡∂ (n + 1)) M p) ∧
            ∀ q : S, r (d q : M) = (q.val.2 : ℝ) := by
  obtain ⟨U,hKU,ε,hε,F,hF,hzero,hcurve,hi,_⟩ :=
    exists_uniform_boundary_flow_of_inward hV hpos hK
  refine ⟨ε,hε,?_⟩
  let : Fact ((0 : ℝ) < ε) := ⟨hε⟩
  obtain ⟨δ,hδ,hδε,Y,hKY,hYN,d,hd,hheight⟩ :=
    exists_boundary_flow_collar_diffeomorph_height hK hV hpos hKU hF hzero hcurve hi N hKN hr hrzero hunit
  refine ⟨δ,hδ,hδε,Y,hKY,hYN,d,?_,hheight⟩
  intro p
  rw [hd]
  exact hzero p.val (hKU p.property)

end DifferentialGeometry.Manifold.BoundaryCollar
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/BoundaryCollar/Height.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/Boundary/DefiningCollar.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Manifold Topology TopologicalSpace
open scoped ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace DifferentialGeometry.Manifold.Boundary

theorem exists_definingFunction_sublevel_collar
    {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] :
    ∃ r : C(M, ℝ), ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ r ∧
      (∀ x, 0 ≤ r x) ∧ (∀ x, r x = 0 ↔ (𝓡∂ (n + 1)).IsBoundaryPoint x) ∧
      ∃ (a : ℝ) (ha : 0 < a),
        let _ : Fact ((0 : ℝ) < a) := ⟨ha⟩
        ∃ c : C(BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a, M),
          IsClosedEmbedding c ∧
          ContMDiff ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
            (𝓡∂ (n + 1)) ∞ c ∧
          (∀ p, c (p, ⟨0, ⟨le_rfl, ha.le⟩⟩) = p.val) ∧
          (∀ q, r (c q) = q.2.val) ∧ range c = {x | r x ≤ a} ∧
          let U : Opens (BoundaryManifold (𝓡∂ (n + 1)) M × Icc (0 : ℝ) a) :=
            ⟨{q | q.2.val < a}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
          ∃ Y : Opens M, (Y : Set M) = {x | r x < a} ∧
            ∃ d : Diffeomorph ((HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))).prod (𝓡∂ 1))
              (𝓡∂ (n + 1)) U Y ∞, ∀ q : U, (d q).val = c q.val := by
  let I := 𝓡∂ (n + 1)
  let B := BoundaryManifold I M
  let J := HasSmoothBoundary.boundaryModel I
  have hK : IsCompact (I.boundary M) := (I.isClosed_boundary (n := ∞) (by simp)).isCompact
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hK
  obtain ⟨r, W, hr, hrn, hrzero, _, hBW, V, hV, _, hunit, hpos⟩ :=
    exists_global_boundary_definingFunction hK
  obtain ⟨ε, hε, δ, hδ, hδε, Y, hBY, _, e, he0, heh⟩ :=
    BoundaryCollar.exists_unit_height_boundary_collar hK hV hpos W hBW
      (hr.mdifferentiable (by simp)) (fun p => (hrzero p.val).mpr p.property) hunit
  let _ : Fact ((0 : ℝ) < ε) := ⟨hε⟩
  obtain ⟨η, hη, hηr⟩ := DifferentialGeometry.Topology.exists_pos_lt_norm_of_isCompact
    Y.isOpen.isClosed_compl.isCompact hr.continuous.continuousOn
    (fun x hx hz => hx (hBY ((hrzero x).mp hz)))
  let a := min (δ / 2) (η / 2)
  have ha : 0 < a := lt_min (half_pos hδ) (half_pos hη)
  have haδ : a < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have haη : a < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  let _ : Fact ((0 : ℝ) < a) := ⟨ha⟩
  let S : Opens (B × Icc (0 : ℝ) ε) :=
    ⟨{q | q.2.val < δ}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
  let j : B × Icc (0 : ℝ) a → S := fun q =>
    ⟨(q.1, ⟨q.2.val, q.2.property.1, q.2.property.2.trans (haδ.le.trans hδε.le)⟩),
      q.2.property.2.trans_lt haδ⟩
  have hj : ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ j := by
    apply (ContMDiff.subtypeVal_comp_iff S j).mp
    apply contMDiff_fst.prodMk
    apply (contMDiff_iff_comp_subtypeVal_Icc (n := ∞)).mpr
    exact ⟨by fun_prop, (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := a)).comp contMDiff_snd⟩
  let c : C(B × Icc (0 : ℝ) a, M) :=
    ⟨fun q => (e (j q)).val, continuous_subtype_val.comp (e.continuous.comp hj.continuous)⟩
  have hcs : ContMDiff (J.prod (𝓡∂ 1)) I ∞ c :=
    contMDiff_subtype_val.comp (e.contMDiff.comp hj)
  have hcinj : Injective c := by
    intro q p hqp
    have hh := congrArg Subtype.val (e.injective (Subtype.ext hqp))
    have hbase : q.1 = p.1 := congrArg (fun z : B × Icc (0 : ℝ) ε => z.1) hh
    have ht : q.2.val = p.2.val := congrArg (fun z : B × Icc (0 : ℝ) ε => z.2.val) hh
    exact Prod.ext hbase (Subtype.ext ht)
  refine ⟨⟨r, hr.continuous⟩, hr, hrn, hrzero, a, ha, c,
    c.continuous.isClosedEmbedding hcinj, hcs, ?_, ?_, ?_, ?_⟩
  · intro p
    exact he0 p
  · intro q
    exact heh (j q)
  · ext x
    constructor
    · rintro ⟨q, rfl⟩
      change r (e (j q)).val ≤ a
      rw [heh]
      exact q.2.property.2
    · intro hx
      change r x ≤ a at hx
      have hxY : x ∈ Y := by
        by_contra h
        have hh := hηr x h
        rw [Real.norm_eq_abs, abs_of_nonneg (hrn x)] at hh
        linarith
      let q := e.symm ⟨x, hxY⟩
      have hqe : (e q).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxY⟩)
      have hqt : q.val.2.val = r x := (heh q).symm.trans (congrArg r hqe)
      let p : B × Icc (0 : ℝ) a := (q.val.1, ⟨q.val.2.val, q.val.2.property.1, hqt ▸ hx⟩)
      exact ⟨p, hqe⟩
  · let Uε : Opens (B × Icc (0 : ℝ) ε) :=
      ⟨{q | q.2.val < a}, isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩
    have hUεS : Uε ≤ S := fun q hq => hq.trans haδ
    obtain ⟨Y', _, _, d, hd, _⟩ := DifferentialGeometry.Manifold.Diffeomorph.exists_restrict_opens e Uε hUεS
    have hY'eq : (Y' : Set M) = {x | r x < a} := by
      ext x
      constructor
      · intro hx
        let q := d.symm ⟨x, hx⟩
        have hxq : (d q).val = x := congrArg Subtype.val (d.apply_symm_apply ⟨x, hx⟩)
        have hh : r (d q).val = q.val.2.val := (congrArg r (hd q)).trans (heh _)
        change r x < a
        rw [← hxq, hh]
        exact q.property
      · intro hx
        change r x < a at hx
        have hxY : x ∈ Y := by
          by_contra h
          have hh := hηr x h
          rw [Real.norm_eq_abs, abs_of_nonneg (hrn x)] at hh
          linarith
        let q := e.symm ⟨x, hxY⟩
        have hqe : (e q).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxY⟩)
        have hqt : q.val.2.val = r x := (heh q).symm.trans (congrArg r hqe)
        let q' : Uε := ⟨q.val, by change q.val.2.val < a; rw [hqt]; exact hx⟩
        exact ((hd q').trans hqe) ▸ (d q').property
    let D := (Interval.shorterStripDiffeomorph J (haδ.le.trans hδε.le)).trans d
    refine ⟨Y', hY'eq, D, ?_⟩
    intro q
    exact hd _

end DifferentialGeometry.Manifold.Boundary
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/Boundary/DefiningCollar.lean ======
