-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Morse/RegularLevel/RelativeFamily.lean, DifferentialGeometry/Topology/Morse/RegularLevel/SaddleQuadraticFamily.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Morse.RegularLevel.Family
import Submission.DG.Topology.Morse.RegularLevel.RelativeVectorField
import Submission.DG.Topology.Morse.NormalForm.SaddleField
import Submission.DG.Topology.Morse.RegularLevel.QuadraticField
import Submission.DG.Analysis.ODE.IntegralCurveNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/RelativeFamily.lean ======
section


open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.Morse

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_diffeomorph_family_level_transport_relative
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hregular : ∀ x ∈ f ⁻¹' Icc a b, ¬ IsCriticalPointAt I f x)
    {ι : Type*} {C U : ι → Set M} (hC : IsCompact (⋃ i, C i))
    (hU : ∀ i, IsOpen (U i)) (hCU : ∀ i, C i ⊆ U i)
    (W : ι → (x : M) → TangentSpace I x)
    (hW : ∀ i, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, W i x⟩ : TangentBundle I M)) (U i))
    (hWdf : ∀ i, ∀ x ∈ U i,
      (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (W i x)) = -1)
    (hagree : ∀ i j, ∀ x ∈ U i ∩ U j, W i x = W j x) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      Φ a = Diffeomorph.refl I M ∞ ∧
      (∀ t ∈ Icc a b, (Φ t '' (f ⁻¹' {a}) = f ⁻¹' {t}) ∧
        (Φ t '' sublevel f a = sublevel f t)) ∧
      ∀ i, ∃ O : Set M, IsOpen O ∧ C i ⊆ O ∧ O ⊆ U i ∧
        ∀ x : M, IsMIntegralCurveOn (fun t => Φ (a - t) x) (W i)
          ((fun t => Φ (a - t) x) ⁻¹' O) := by
  obtain ⟨V, hV, hsupp, hdf, hrate, hVW⟩ :=
    exists_unitSpeedVectorField_eq_nhds_on_union hf hcompact hregular hC hU hCU W hW hWdf hagree
  let hc := exists_globalIntegralCurve_of_compactSupport V hV hsupp
  let Φ : ℝ → M ≃ₘ⟮I, I⟯ M := fun t => curveAtDiffeomorph V hV hc (a - t)
  have hflow := contMDiff_curveAt V hV hc
  refine ⟨Φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact hflow.comp ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd)
  · exact hflow.comp ((contMDiff_const.sub contMDiff_fst).neg.prodMk contMDiff_snd)
  · change curveAtDiffeomorph V hV hc (a - a) = _
    rw [sub_self, curveAtDiffeomorph_zero]
  · intro t ht
    have hdf' : ∀ x ∈ f ⁻¹' Icc a t,
        (NormedSpace.fromTangentSpace (f x)) (mfderiv I 𝓘(ℝ, ℝ) f x (V x)) = -1 :=
      fun x hx => hdf x ⟨hx.1, hx.2.trans ht.2⟩
    exact ⟨curveAtDiffeomorph_image_level hf ht.1 V hV hsupp hdf' hrate,
      sublevel_transport_of_stripUnitSpeedVectorField f hf ht.1 V
        (hV.of_le (by norm_num)) hdf' hrate hc⟩
  · intro i
    obtain ⟨O, hO, hCO, hOVW⟩ := eventually_nhdsSet_iff_exists.mp (hVW i)
    refine ⟨O ∩ U i, hO.inter (hU i), fun x hx => ⟨hCO hx, hCU i hx⟩,
      inter_subset_right, ?_⟩
    intro x
    have heq : (fun t => Φ (a - t) x) = curveAt V hc x := by
      funext t
      change curveAt V hc x (a - (a - t)) = _
      rw [sub_sub_cancel]
    rw [heq]
    intro t ht
    rw [← hOVW (curveAt V hc x t) ht.1]
    exact (curveAt_integralCurve V hc x t).hasMFDerivWithinAt

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/RelativeFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/SaddleQuadraticFamily.lean ======
section


open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

theorem exists_diffeomorph_family_level_transport_saddle_quadratic
    {E P F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (hdim : Module.finrank ℝ F = 2)
    {e : M → E × ℝ} (he : ContMDiff I 𝓘(ℝ, E × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] E) {β : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ β U)
    {c s : ℝ} (hgraph : ∀ z ∈ U,
      e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (κ : PartialDiffeomorph 𝓘(ℝ, P) I P M ∞)
    {d α : ℝ} (hα : α ≠ 0)
    (hnormal : ∀ y ∈ κ.source, (e (κ y)).2 = d + α / 2 * ‖y‖ ^ 2)
    {a b : ℝ} (hcompact : IsCompact ((fun x => (e x).2) ⁻¹' Icc a b))
    (hregular : ∀ x ∈ (fun x => (e x).2) ⁻¹' Icc a b,
      ¬ IsCriticalPointAt I (fun x => (e x).2) x)
    {C₀ C₁ : Set M} (hC₀ : IsCompact C₀) (hC₁ : IsCompact C₁)
    (hC₀β : C₀ ⊆ β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0})
    (hC₁κ : C₁ ⊆ κ '' (κ.source \ {0}))
    {r : ℝ} (hbelow : ∀ x ∈ C₀, (e x).2 < r) (habove : ∀ x ∈ C₁, r < (e x).2) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => (Φ p.1).symm p.2) ∧
      Φ a = Diffeomorph.refl I M ∞ ∧
      (∀ t ∈ Icc a b, (Φ t '' {x | (e x).2 = a} = {x | (e x).2 = t}) ∧
        (Φ t '' sublevel (fun x => (e x).2) a = sublevel (fun x => (e x).2) t)) ∧
      ∃ O₀ O₁ : Set M, IsOpen O₀ ∧ IsOpen O₁ ∧ C₀ ⊆ O₀ ∧ C₁ ⊆ O₁ ∧
        O₀ ⊆ (β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0}) ∩ {x | (e x).2 < r} ∧
        O₁ ⊆ (κ '' (κ.source \ {0})) ∩ {x | r < (e x).2} ∧
        (∀ x : M, IsIntegralCurveOn (fun t => B.symm (e (Φ (a - t) x)).1)
          (fun _ z => (0, -((1 - z.1 ^ 2) * z.2)⁻¹))
          ((fun t => Φ (a - t) x) ⁻¹' O₀)) ∧
        ∀ x : M, IsIntegralCurveOn (fun t => κ.symm (Φ (a - t) x))
          (fun _ y => -(α * ‖y‖ ^ 2)⁻¹ • y)
          ((fun t => Φ (a - t) x) ⁻¹' O₁) := by
  let _ : FiniteDimensional ℝ F := FiniteDimensional.of_finrank_pos (by omega)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => (e x).2) := contDiff_snd.contMDiff.comp he
  obtain ⟨χ, hsource, _, hχ, _, W₀, hW₀, hcoords₀, hdf₀⟩ :=
    exists_unitSpeedVectorField_on_saddle_band hdim he B hU hβ hgraph
  obtain ⟨W₁, hW₁, hcoords₁, hdf₁⟩ := exists_unitSpeedVectorField_on_quadratic_chart
    (f := fun x => (e x).2) κ hα hnormal
  let U₀ := (β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0}) ∩ {x | (e x).2 < r}
  let U₁ := (κ '' (κ.source \ {0})) ∩ {x | r < (e x).2}
  have hU₀ : IsOpen U₀ := by
    have hmodel : IsOpen {z : ℝ × ℝ | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0} :=
      hU.inter (isOpen_ne.preimage (by fun_prop))
    have himage : IsOpen (β '' {z | z ∈ U ∧ (1 - z.1 ^ 2) * z.2 ≠ 0}) := by
      rw [← hχ]
      exact χ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hmodel
        (fun z hz => hsource.symm ▸ hz.1)
    exact himage.inter (isOpen_lt hf.continuous continuous_const)
  have hU₁ : IsOpen U₁ :=
    (κ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (κ.open_source.sdiff isClosed_singleton) sdiff_subset).inter
        (isOpen_lt continuous_const hf.continuous)
  let C : Bool → Set M := fun i => if i then C₁ else C₀
  let VU : Bool → Set M := fun i => if i then U₁ else U₀
  let W : Bool → (x : M) → TangentSpace I x := fun i => if i then W₁ else W₀
  have hC : IsCompact (⋃ i, C i) := by
    apply isCompact_iUnion
    intro i
    cases i
    · exact hC₀
    · exact hC₁
  have hVU : ∀ i, IsOpen (VU i) := by
    intro i
    cases i
    · exact hU₀
    · exact hU₁
  have hCVU : ∀ i, C i ⊆ VU i := by
    intro i x hx
    cases i
    · exact ⟨hC₀β hx, hbelow x hx⟩
    · exact ⟨hC₁κ hx, habove x hx⟩
  have hW : ∀ i, ContMDiffOn I I.tangent ∞
      (fun x => (⟨x, W i x⟩ : TangentBundle I M)) (VU i) := by
    intro i
    cases i
    · exact hW₀.mono inter_subset_left
    · exact hW₁.mono inter_subset_left
  have hWdf : ∀ i, ∀ x ∈ VU i,
      (NormedSpace.fromTangentSpace ((e x).2))
        (mfderiv I 𝓘(ℝ, ℝ) (fun x => (e x).2) x (W i x)) = -1 := by
    intro i x hx
    cases i
    · exact hdf₀ x hx.1
    · exact hdf₁ x hx.1
  have hagree : ∀ i j, ∀ x ∈ VU i ∩ VU j, W i x = W j x := by
    intro i j x hx
    cases i <;> cases j
    · rfl
    · have h0 : (e x).2 < r := hx.1.2
      have h1 : r < (e x).2 := hx.2.2
      exact False.elim (lt_asymm h0 h1)
    · have h0 : (e x).2 < r := hx.2.2
      have h1 : r < (e x).2 := hx.1.2
      exact False.elim (lt_asymm h0 h1)
    · rfl
  obtain ⟨Φ, hΦ, hΦinv, hΦa, htrans, hlocal⟩ :=
    exists_diffeomorph_family_level_transport_relative
      hf hcompact hregular hC hVU hCVU W hW hWdf hagree
  obtain ⟨O₀, hO₀, hC₀O, hO₀U, hcurve₀⟩ := hlocal false
  obtain ⟨O₁, hO₁, hC₁O, hO₁U, hcurve₁⟩ := hlocal true
  refine ⟨Φ, hΦ, hΦinv, hΦa, htrans, O₀, O₁, hO₀, hO₁, hC₀O, hC₁O,
    hO₀U, hO₁U, ?_, ?_⟩
  · intro x
    have hG : ContMDiff I 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => B.symm (e x).1) :=
      B.symm.contMDiff.comp (contDiff_fst.contMDiff.comp he)
    apply isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    exact (hcurve₀ x).map (fun t _ => hG.mdifferentiable (by simp) _)
      (fun t ht => hcoords₀ _ (hO₀U ht).1)
  · intro x
    apply isMIntegralCurveOn_iff_isIntegralCurveOn.mp
    apply (hcurve₁ x).map
    · intro t ht
      obtain ⟨y, hy, hyx⟩ := (hO₁U ht).1
      have hy' : κ y ∈ κ.target := κ.map_source hy.1
      rw [hyx] at hy'
      exact κ.symm.mdifferentiableAt (by simp) hy'
    · intro t ht
      exact hcoords₁ _ (hO₁U ht).1

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/SaddleQuadraticFamily.lean ======
