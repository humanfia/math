-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Embedding/LevelFamily.lean, DifferentialGeometry/Topology/Morse/CriticalSet.lean, DifferentialGeometry/Topology/SphereSeparation/HeightStraightening.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.AmbientIsotopy
import Submission.DG.Topology.Embedding.Factor
import Submission.DG.Analysis.Calculus.Cutoff.Compact
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.DiscreteSubset
import Submission.DG.Topology.Morse.Defs
import Submission.DG.Topology.SphereSeparation.HeightLevel
import Submission.DG.Topology.Morse.RegularLevel.Family
import Submission.DG.Topology.Embedding.LinearEquiv
import Submission.DG.Analysis.InnerProductSpace.EuclideanSplit

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Embedding/LevelFamily.lean ======
section


open Set
open scoped ContDiff Topology

namespace Manifold

private theorem exists_height_preserving_diffeomorph_of_ambient_isotopy
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : ℝ × M → F × ℝ} {a b c : ℝ} (hc : c ∈ Icc a b)
    (hheight : ∀ t ∈ Icc a b, ∀ x, (e (t, x)).2 = t)
    (Φ : ℝ → F ≃ₘ[ℝ] F)
    (hΦ : ContDiff ℝ ∞ (fun q : ℝ × F => Φ q.1 q.2))
    (hΦi : ContDiff ℝ ∞ (fun q : ℝ × F => (Φ q.1).symm q.2))
    (hΦe : ∀ t ∈ Icc a b, ∀ x,
      Φ t (e (a, x)).1 = (e (t, x)).1 ∧
      (Φ t).symm (e (t, x)).1 = (e (a, x)).1)
    {K U : Set F} (hK : IsCompact K) (hKU : K ⊆ U)
    (hfix : ∀ t : ℝ, EqOn (Φ t) id Kᶜ ∧ EqOn (Φ t).symm id Kᶜ)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : (F × ℝ) ≃ₘ[ℝ] (F × ℝ),
      (∀ y, (D y).2 = y.2) ∧
      (∀ y, D (y, c) = (y, c)) ∧
      (∀ t ∈ Icc a b, ∀ x, D ((e (c, x)).1, t) = e (t, x)) ∧
      D '' (range (fun x => (e (c, x)).1) ×ˢ Icc a b) = e '' (Icc a b ×ˢ univ) ∧
      ∃ K : Set (F × ℝ), IsCompact K ∧ K ⊆ U ×ˢ W ∧ EqOn D id Kᶜ := by
  obtain ⟨ρ, hρ, hρc, hρone, hρW, _⟩ :=
    DifferentialGeometry.Analysis.exists_bump_compact isCompact_Icc hW habW
  let θ : ℝ → ℝ := fun t => c + ρ t * (t - c)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.add (hρ.mul (contDiff_id.sub contDiff_const))
  have hθc : θ c = c := by simp [θ]
  have hθeq (t : ℝ) (ht : t ∈ Icc a b) : θ t = t := by
    have hρt : ρ t = 1 := hρone.self_of_nhdsSet ht
    simp [θ, hρt]
  let D : (F × ℝ) ≃ₘ[ℝ] (F × ℝ) :=
    { toEquiv := Equiv.prodCongrLeft (fun t => ((Φ c).symm.trans (Φ (θ t))).toEquiv)
      contMDiff_toFun := ((hΦ.comp ((hθ.comp contDiff_snd).prodMk
        ((Φ c).symm.contMDiff.contDiff.comp contDiff_fst))).prodMk contDiff_snd).contMDiff
      contMDiff_invFun := (((Φ c).contMDiff.contDiff.comp
        (hΦi.comp ((hθ.comp contDiff_snd).prodMk contDiff_fst))).prodMk contDiff_snd).contMDiff }
  have hDe (t : ℝ) (ht : t ∈ Icc a b) (x : M) : D ((e (c, x)).1, t) = e (t, x) := by
    apply Prod.ext
    · change Φ (θ t) ((Φ c).symm (e (c, x)).1) = (e (t, x)).1
      rw [hθeq t ht, ← (hΦe c hc x).1, (Φ c).symm_apply_apply]
      exact (hΦe t ht x).1
    · exact (hheight t ht x).symm
  refine ⟨D, fun _ => rfl, ?_, hDe, ?_, K ×ˢ tsupport ρ, hK.prod hρc,
    prod_mono hKU hρW, ?_⟩
  · intro y
    change (Φ (θ c) ((Φ c).symm y), c) = (y, c)
    rw [hθc, (Φ c).apply_symm_apply]
  · ext z
    constructor
    · rintro ⟨⟨y, t⟩, ⟨⟨x, rfl⟩, ht⟩, rfl⟩
      exact ⟨(t, x), ⟨ht, mem_univ x⟩, (hDe t ht x).symm⟩
    · rintro ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
      exact ⟨((e (c, x)).1, t), ⟨mem_range_self x, ht⟩, hDe t ht x⟩
  · rintro ⟨y, t⟩ hyt
    apply Prod.ext
    · change Φ (θ t) ((Φ c).symm y) = y
      by_cases hy : y ∈ K
      · have ht : t ∉ tsupport ρ := fun ht => hyt ⟨hy, ht⟩
        have hθt : θ t = c := by simp [θ, image_eq_zero_of_notMem_tsupport ht]
        rw [hθt, (Φ c).apply_symm_apply]
      · rw [(hfix c).2 hy]
        exact (hfix (θ t)).1 hy
    · rfl

variable {E F H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M]

theorem exists_height_preserving_diffeomorph_of_level_family_at
    {e : ℝ × M → F × ℝ} {a b c : ℝ} (hc : c ∈ Icc a b)
    (he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F × ℝ) ∞ e (Icc a b ×ˢ univ))
    (hemb : ∀ t ∈ Icc a b, IsSmoothEmbedding I 𝓘(ℝ, F × ℝ) ∞ (fun x => e (t, x)))
    (hheight : ∀ t ∈ Icc a b, ∀ x, (e (t, x)).2 = t)
    {U : Set F} (hU : IsOpen U)
    (heU : (fun p => (e p).1) '' (Icc a b ×ˢ univ) ⊆ U)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : (F × ℝ) ≃ₘ[ℝ] (F × ℝ),
      (∀ y, (D y).2 = y.2) ∧
      (∀ y, D (y, c) = (y, c)) ∧
      (∀ t ∈ Icc a b, ∀ x, D ((e (c, x)).1, t) = e (t, x)) ∧
      D '' (range (fun x => (e (c, x)).1) ×ˢ Icc a b) = e '' (Icc a b ×ˢ univ) ∧
      ∃ K : Set (F × ℝ), IsCompact K ∧ K ⊆ U ×ˢ W ∧ EqOn D id Kᶜ := by
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F) ∞ (fun p => (e p).1)
      (Icc a b ×ˢ univ) := contDiff_fst.contMDiff.comp_contMDiffOn he
  have hpe (t : ℝ) (ht : t ∈ Icc a b) :
      IsSmoothEmbedding I 𝓘(ℝ, F) ∞ (fun x => (e (t, x)).1) :=
    (hemb t ht).fst_of_snd_eq_const (by simp) (hheight t ht)
  obtain ⟨Φ, hΦ, hΦi, _, hΦe, K, hK, hKU, hfix⟩ :=
    exists_contDiff_compact_ambient_isotopy_Icc hp hpe hU heU
  exact exists_height_preserving_diffeomorph_of_ambient_isotopy hc hheight Φ hΦ hΦi hΦe
    hK hKU hfix hW habW

theorem exists_height_preserving_diffeomorph_of_level_family
    {e : ℝ × M → F × ℝ} {a b : ℝ}
    (he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, F × ℝ) ∞ e (Icc a b ×ˢ univ))
    (hemb : ∀ t ∈ Icc a b, IsSmoothEmbedding I 𝓘(ℝ, F × ℝ) ∞ (fun x => e (t, x)))
    (hheight : ∀ t ∈ Icc a b, ∀ x, (e (t, x)).2 = t)
    {U : Set F} (hU : IsOpen U)
    (heU : (fun p => (e p).1) '' (Icc a b ×ˢ univ) ⊆ U)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : (F × ℝ) ≃ₘ[ℝ] (F × ℝ),
      (∀ y, (D y).2 = y.2) ∧
      (∀ y, D (y, a) = (y, a)) ∧
      (∀ t ∈ Icc a b, ∀ x, D ((e (a, x)).1, t) = e (t, x)) ∧
      D '' (range (fun x => (e (a, x)).1) ×ˢ Icc a b) = e '' (Icc a b ×ˢ univ) ∧
      ∃ K : Set (F × ℝ), IsCompact K ∧ K ⊆ U ×ˢ W ∧ EqOn D id Kᶜ := by
  by_cases hab : a ≤ b
  · exact exists_height_preserving_diffeomorph_of_level_family_at (c := a)
      ⟨le_rfl, hab⟩ he hemb hheight hU heU hW habW
  · have hempty : Icc a b = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hab)
    refine ⟨Diffeomorph.refl 𝓘(ℝ, F × ℝ) (F × ℝ) ∞, fun _ => rfl,
      fun _ => rfl, ?_, ?_, ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩
    · intro t ht
      simp only [hempty, mem_empty_iff_false] at ht
    · simp only [hempty, prod_empty, empty_prod, image_empty]

theorem exists_height_preserving_diffeomorph_of_halfspace_level_family_at
    {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) ∞ M]
    [CompactSpace M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {e : ℝ × M → F} {a b c : ℝ} (hc : c ∈ Icc a b)
    (he : ContMDiffOn (𝓘(ℝ).prod (𝓡∂ (d + 1))) 𝓘(ℝ, F) ∞ e (Icc a b ×ˢ univ))
    (hemb : ∀ t ∈ Icc a b, IsSmoothEmbedding (𝓡∂ (d + 1)) 𝓘(ℝ, F) ∞ (fun x => e (t, x)))
    {U : Set F} (hU : IsOpen U) (heU : e '' (Icc a b ×ˢ univ) ⊆ U)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : (F × ℝ) ≃ₘ[ℝ] (F × ℝ),
      (∀ y, (D y).2 = y.2) ∧
      (∀ y, D (y, c) = (y, c)) ∧
      (∀ t ∈ Icc a b, ∀ x, D (e (c, x), t) = (e (t, x), t)) ∧
      D '' (range (fun x => e (c, x)) ×ˢ Icc a b) =
        (fun q : ℝ × M => (e q, q.1)) '' (Icc a b ×ˢ univ) ∧
      ∃ K : Set (F × ℝ), IsCompact K ∧ K ⊆ U ×ˢ W ∧ EqOn D id Kᶜ := by
  obtain ⟨Φ, hΦ, hΦi, _, hΦe, K, hK, hKU, hfix⟩ :=
    exists_contDiff_compact_ambient_isotopy_halfspace_Icc he hemb hU heU
  exact exists_height_preserving_diffeomorph_of_ambient_isotopy
    (e := fun q => (e q, q.1)) hc (fun _ _ _ => rfl) Φ hΦ hΦi hΦe hK hKU hfix hW habW

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/LevelFamily.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/CriticalSet.lean ======
section


open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Topology.Morse

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_nhds_fderiv_injOn [FiniteDimensional ℝ E]
    {g : E → ℝ} {a : E} (hg : ContDiffAt ℝ 2 g a)
    (hnd : (QuadraticMap.associated (R := ℝ) (chartHessianAt g a)).SeparatingLeft) :
    ∃ s ∈ nhds a, Set.InjOn (fderiv ℝ g) s := by
  have hsymm : ∀ u v, chartHessianBilinAt g a u v = chartHessianBilinAt g a v u := by
    intro u v
    exact (hg.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq u v
  have hB : QuadraticMap.associated (R := ℝ) (chartHessianAt g a) =
      chartHessianBilinAt g a :=
    QuadraticMap.associated_left_inverse ℝ hsymm
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ g) a) := by
    apply (injective_iff_map_eq_zero (fderiv ℝ (fderiv ℝ g) a)).2
    intro u hu
    apply hnd u
    intro v
    rw [hB]
    change fderiv ℝ (fderiv ℝ g) a u v = 0
    rw [hu]
    rfl
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    calc
      Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) := (Subspace.dual_finrank_eq).symm
      _ = Module.finrank ℝ (E →L[ℝ] ℝ) :=
        (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq
  let L : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    ((fderiv ℝ (fderiv ℝ g) a).toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (fderiv ℝ g) (L : E →L[ℝ] (E →L[ℝ] ℝ)) a := by
    exact (hg.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (by norm_num)
  let e := hstrict.toOpenPartialHomeomorph (fderiv ℝ g)
  exact ⟨e.source, e.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source, e.injOn⟩

variable {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [I.Boundaryless]

private theorem contDiffAt_chart {n : WithTop ℕ∞} [IsManifold I n M]
    {f : M → ℝ} {p : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) n f p) :
    ContDiffAt ℝ n (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p) := by
  have hs : ContMDiffAt 𝓘(ℝ, E) I n (extChartAt I p).symm (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds
        ((extChartAt I p).map_source (mem_extChartAt_source p)))
  have hfep : ContMDiffAt I 𝓘(ℝ, ℝ) n f ((extChartAt I p).symm (extChartAt I p p)) := by
    simpa only [extChartAt_to_inv] using hf
  exact contMDiffAt_iff_contDiffAt.mp (hfep.comp (extChartAt I p p) hs)

private theorem mfderiv_eq_chart_fderiv
    {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    mfderiv I 𝓘(ℝ, ℝ) f p =
      fderiv ℝ (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p) := by
  classical
  change (if MDifferentiableAt I 𝓘(ℝ, ℝ) f p then
    fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) p f) (Set.range I) (extChartAt I p p)
    else (0 : E →L[ℝ] ℝ)) = _
  rw [ite_eq_left hf, I.range_eq_univ, fderivWithin_univ]
  rfl

private theorem chart_fderiv_eq_zero_of_critical [IsManifold I 1 M]
    {f : M → ℝ} (p q : M) (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f q)
    (hq : q ∈ (extChartAt I p).source) (hcrit : IsCriticalPointAt I f q) :
    fderiv ℝ (fun y => f ((extChartAt I p).symm y)) (extChartAt I p q) = 0 := by
  have hinv : (extChartAt I p).symm (extChartAt I p q) = q := (extChartAt I p).left_inv hq
  have hs : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p q) :=
    ((contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hq))).mdifferentiableAt
      (n := 1) one_ne_zero
  have hfq : MDifferentiableAt I 𝓘(ℝ, ℝ) f
      ((extChartAt I p).symm (extChartAt I p q)) :=
    hinv.symm ▸ hf
  have hc := mfderiv_comp (extChartAt I p q) hfq hs
  rw [hinv, hcrit] at hc
  simp only [mfderiv_eq_fderiv] at hc
  change fderiv ℝ (f ∘ (extChartAt I p).symm) (extChartAt I p q) =
    (0 : E →L[ℝ] ℝ).comp
      (mfderiv 𝓘(ℝ, E) I (extChartAt I p).symm (extChartAt I p q)) at hc
  exact hc.trans (by ext v; rfl)

private theorem eventually_not_isCriticalPointAt [IsManifold I 1 M]
    {f : M → ℝ} {p : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p)
    (hp : ¬ IsCriticalPointAt I f p) :
    ∀ᶠ q in nhds p, ¬ IsCriticalPointAt I f q := by
  have hne : fderiv ℝ (fun y => f ((extChartAt I p).symm y)) (extChartAt I p p) ≠ 0 := by
    intro hz
    apply hp
    exact (mfderiv_eq_chart_fderiv I (hf.mdifferentiableAt one_ne_zero)).trans hz
  have hc := ((contDiffAt_chart I hf).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hc' := hc.comp (continuousAt_extChartAt (I := I) p)
  have hev := hc'.eventually (isOpen_compl_singleton.mem_nhds hne)
  have hnear : ∀ᶠ q in nhds p, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf
  filter_upwards [hev, extChartAt_source_mem_nhds (I := I) p, hnear] with q hq hsrc hfq
  intro hcrit
  exact hq (chart_fderiv_eq_zero_of_critical I p q (hfq.mdifferentiableAt one_ne_zero) hsrc hcrit)

theorem isClosed_setOf_isCriticalPointAt [IsManifold I 1 M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) :
    IsClosed {p | IsCriticalPointAt I f p} := by
  rw [← isOpen_compl_iff]
  exact isOpen_iff_mem_nhds.mpr fun p hp => eventually_not_isCriticalPointAt I (hf p) hp

theorem isOpen_setOf_regular_values [IsManifold I 1 M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) (hclosed : IsClosedMap f) :
    IsOpen {a : ℝ | ∀ x, f x = a → ¬ IsCriticalPointAt I f x} := by
  convert! (hclosed _ (isClosed_setOf_isCriticalPointAt I hf)).isOpen_compl using 1
  ext a
  constructor
  · intro ha
    rintro ⟨x, hx, hfx⟩
    exact ha x hfx hx
  · intro ha x hfx hx
    exact ha ⟨x, hx, hfx⟩


theorem IsNondegenerateCriticalPointAt.isolated [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {f : M → ℝ} {p : M} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p)
    (hnd : IsNondegenerateCriticalPointAt I f p) :
    ∀ᶠ q in nhds p, IsCriticalPointAt I f q → q = p := by
  obtain ⟨s, hs, hinj⟩ := exists_nhds_fderiv_injOn (contDiffAt_chart I hf) hnd.2
  have hs' := (continuousAt_extChartAt (I := I) p).preimage_mem_nhds hs
  have hp : extChartAt I p p ∈ s := mem_of_mem_nhds hs
  have hf1 : ContMDiffAt I 𝓘(ℝ, ℝ) 1 f p := hf.of_le (by norm_num)
  have hnear : ∀ᶠ q in nhds p, ContMDiffAt I 𝓘(ℝ, ℝ) 1 f q :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hf1
  filter_upwards [hs', extChartAt_source_mem_nhds (I := I) p, hnear] with q hq hsrc hfq
  intro hcrit
  apply (extChartAt I p).injOn hsrc (mem_extChartAt_source p)
  apply hinj hq hp
  rw [chart_fderiv_eq_zero_of_critical I p q (hfq.mdifferentiableAt one_ne_zero) hsrc hcrit,
    chart_fderiv_eq_zero_of_critical I p p (hf1.mdifferentiableAt one_ne_zero)
      (mem_extChartAt_source p) hnd.1]

theorem finite_critical_points_of_isCompact [FiniteDimensional ℝ E] [IsManifold I 2 M]
    {f : M → ℝ} {K : Set M} (hK : IsCompact K)
    (hf : ∀ p ∈ K, ContMDiffAt I 𝓘(ℝ, ℝ) 2 f p)
    (hnd : ∀ p ∈ K, IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p) :
    {p ∈ K | IsCriticalPointAt I f p}.Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : IsClosed {p : K | IsCriticalPointAt I f p} := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact continuous_subtype_val.continuousAt.eventually
      (eventually_not_isCriticalPointAt I ((hf p p.property).of_le (by norm_num)) hp)
  have hcompact : IsCompact {p ∈ K | IsCriticalPointAt I f p} := by
    convert hc.isCompact.image continuous_subtype_val using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    tauto
  apply hcompact.finite
  apply IsDiscrete.of_nhdsWithin
  intro p hp
  rw [Filter.le_pure_iff]
  filter_upwards [((hnd p hp.1 hp.2).isolated I (hf p hp.1)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q hq hcrit
  exact hq hcrit.2

theorem finite_critical_points [FiniteDimensional ℝ E] [IsManifold I 2 M] [CompactSpace M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f)
    (hnd : ∀ p, IsCriticalPointAt I f p → IsNondegenerateCriticalPointAt I f p) :
    {p | IsCriticalPointAt I f p}.Finite := by
  simpa only [Set.mem_univ, true_and] using finite_critical_points_of_isCompact I
    isCompact_univ (fun p _ => hf p) (fun p _ => hnd p)

end
end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/CriticalSet.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightStraightening.lean ======
section


open Set Manifold
open scoped ContDiff
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

noncomputable def heightLift (t : ℝ) (z : EuclideanThree) : EuclideanThree :=
  (EuclideanSpace.equivProdLast 2).symm ((EuclideanSpace.equivProdLast 2 z).1, t)

@[simp] theorem heightLift_height (t : ℝ) (z : EuclideanThree) : heightLift t z 2 = t := by
  exact EuclideanSpace.equivProdLast_symm_last 2 _

theorem preimage_height_section_eq {S : Set EuclideanThree} {D : EuclideanThree → EuclideanThree}
    (hD : Function.Injective D) (hheight : ∀ z, D z 2 = z 2) {a t : ℝ}
    (hlevels : D '' (heightLift t '' (S ∩ {z | z 2 = a})) = S ∩ {z | z 2 = t}) :
    (fun y : EuclideanSpace ℝ (Fin 2) => D ((EuclideanSpace.equivProdLast 2).symm (y, t))) ⁻¹' S =
      (fun y : EuclideanSpace ℝ (Fin 2) => (EuclideanSpace.equivProdLast 2).symm (y, a)) ⁻¹' S := by
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  ext y
  constructor
  · intro hy
    have hheight : D (L.symm (y, t)) 2 = t :=
      (hheight _).trans (EuclideanSpace.equivProdLast_symm_last 2 _)
    obtain ⟨w, ⟨z, hz, rfl⟩, hze⟩ := hlevels.symm.subset ⟨hy, hheight⟩
    have heq := hD hze
    change L.symm ((L z).1, t) = L.symm (y, t) at heq
    have hxy : (L z).1 = y := congrArg Prod.fst (L.symm.injective heq)
    have hzL : L.symm (y, a) = z := by
      apply L.injective
      rw [L.apply_symm_apply]
      exact Prod.ext hxy.symm hz.2.symm
    change L.symm (y, a) ∈ S
    rw [hzL]
    exact hz.1
  · intro hy
    have hlift : heightLift t (L.symm (y, a)) = L.symm (y, t) := by
      change L.symm ((L (L.symm (y, a))).1, t) = _
      rw [L.apply_symm_apply]
    have h := hlevels.subset
      ⟨L.symm (y, t), ⟨L.symm (y, a),
        ⟨hy, EuclideanSpace.equivProdLast_symm_last 2 _⟩, hlift⟩, rfl⟩
    exact h.1

theorem exists_height_preserving_regular_slab_diffeomorph_at
    {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {a b c : ℝ} (hc : c ∈ Icc a b)
    (hr : ∀ x, e x 2 ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
      (∀ z, D z 2 = z 2) ∧
      (∀ z, z 2 = c → D z = z) ∧
      (∀ t ∈ Icc a b,
        D '' (heightLift t '' (range e ∩ {z | z 2 = c})) = range e ∩ {z | z 2 = t}) ∧
      ∃ K : Set EuclideanThree, IsCompact K ∧ K ⊆ {z | z 2 ∈ W} ∧ EqOn D id Kᶜ := by
  let f : SphereTwo → ℝ := fun x => e x 2
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hcompact : IsCompact (f ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage hf.continuous).isCompact
  obtain ⟨Φ, hΦ, _, _, htrans⟩ := exists_diffeomorph_family_level_transport hf hcompact hr
  have hra (x : SphereTwo) (hx : e x 2 = a) := hr x (by rw [hx]; exact ⟨le_rfl, hc.1.trans hc.2⟩)
  obtain ⟨C, S, hinc, _, _, _⟩ := exists_height_level_manifold he a hra
  let _ := C
  let _ := S
  let L := {x : SphereTwo // f x = a}
  let : CompactSpace L :=
    isCompact_iff_compactSpace.mp (isClosed_eq hf.continuous continuous_const).isCompact
  let A := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let H : ℝ × L → EuclideanSpace ℝ (Fin 2) × ℝ := fun p => A (e (Φ p.1 p.2.val))
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MorseModel 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ H :=
    A.contDiff.contMDiff.comp (he.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk
      (hinc.contMDiff.comp contMDiff_snd))))
  have hHemb (t : ℝ) : IsSmoothEmbedding 𝓘(ℝ, MorseModel 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (fun x => H (t, x)) := by
    have hD :=
      DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      (Φ t).isLocalDiffeomorph (Φ t).injective
    exact (he.comp (hD.comp hinc (by simp)) (by simp)).continuousLinearEquiv_comp A
  have hheight (t : ℝ) (ht : t ∈ Icc a b) (x : L) : (H (t, x)).2 = t :=
    (htrans t ht).1.subset ⟨x.val, x.property, rfl⟩
  obtain ⟨P, hPheight, hPc, hPe, _, K, hK, hKW, hPfix⟩ :=
    exists_height_preserving_diffeomorph_of_level_family_at hc hH.contMDiffOn
      (fun t _ => hHemb t) hheight
      isOpen_univ (subset_univ _) hW habW
  let D := A.toDiffeomorph.trans (P.trans A.symm.toDiffeomorph)
  have hDe (t : ℝ) (ht : t ∈ Icc a b) (x : L) :
      D (heightLift t (e (Φ c x.val))) = e (Φ t x.val) := by
    change A.symm (P (A (A.symm ((A (e (Φ c x.val))).1, t)))) = _
    rw [A.apply_symm_apply]
    change A.symm (P ((H (c, x)).1, t)) = _
    rw [hPe t ht x]
    exact A.symm_apply_apply _
  refine ⟨D, ?_, ?_, ?_, A.symm '' K, hK.image A.symm.continuous, ?_, ?_⟩
  · intro z
    change (A.symm (P (A z))) 2 = z 2
    exact (EuclideanSpace.equivProdLast_symm_last 2 _).trans (hPheight (A z))
  · intro z hz
    change A.symm (P (A z)) = z
    have hAz : A z = ((A z).1, c) := Prod.ext rfl hz
    rw [hAz, hPc, ← hAz, A.symm_apply_apply]
  · intro t ht
    ext z
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (htrans c hc).1.symm.subset hx
      rw [← hyx, hDe t ht ⟨y, hy⟩]
      exact ⟨mem_range_self _, hheight t ht ⟨y, hy⟩⟩
    · rintro ⟨⟨x, rfl⟩, hx⟩
      obtain ⟨y, hy, hyx⟩ := (htrans t ht).1.symm.subset hx
      refine ⟨heightLift t (e (Φ c y)),
        ⟨e (Φ c y), ⟨mem_range_self _, hheight c hc ⟨y, hy⟩⟩, rfl⟩, ?_⟩
      rw [hDe t ht ⟨y, hy⟩, hyx]
  · rintro z ⟨y, hy, rfl⟩
    change ((EuclideanSpace.equivProdLast 2).symm y) (Fin.last 2) ∈ W
    rw [EuclideanSpace.equivProdLast_symm_last]
    exact (hKW hy).2
  · intro z hz
    have hzK : A z ∉ K := fun h => hz ⟨A z, h, A.symm_apply_apply z⟩
    change A.symm (P (A z)) = z
    rw [hPfix hzK]
    exact A.symm_apply_apply z

theorem exists_height_preserving_regular_slab_diffeomorph
    {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {a b : ℝ} (hab : a ≤ b)
    (hr : ∀ x, e x 2 ∈ Icc a b →
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (habW : Icc a b ⊆ W) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
      (∀ z, D z 2 = z 2) ∧
      (∀ z, z 2 = a → D z = z) ∧
      (∀ t ∈ Icc a b,
        D '' (heightLift t '' (range e ∩ {z | z 2 = a})) = range e ∩ {z | z 2 = t}) ∧
      ∃ K : Set EuclideanThree, IsCompact K ∧ K ⊆ {z | z 2 ∈ W} ∧ EqOn D id Kᶜ := by
  exact exists_height_preserving_regular_slab_diffeomorph_at he ⟨le_rfl, hab⟩ hr hW habW

theorem exists_height_preserving_regular_level_diffeomorph
    {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) {a : ℝ}
    (hr : ∀ x, e x 2 = a → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0)
    {W : Set ℝ} (hW : IsOpen W) (haW : a ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ Icc (a - ε) (a + ε) ⊆ W ∧
      ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
        (∀ z, D z 2 = z 2) ∧
        (∀ z, z 2 = a → D z = z) ∧
        (∀ t ∈ Icc (a - ε) (a + ε),
          D '' (heightLift t '' (range e ∩ {z | z 2 = a})) = range e ∩ {z | z 2 = t}) ∧
        ∃ K : Set EuclideanThree, IsCompact K ∧ K ⊆ {z | z 2 ∈ W} ∧ EqOn D id Kᶜ := by
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hregular := isOpen_setOf_regular_values (𝓡 2) (hf.of_le (by simp))
    hf.continuous.isClosedMap
  have hnear : IsOpen (W ∩ {t : ℝ | ∀ x, e x 2 = t →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x}) := hW.inter hregular
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hnear a ⟨haW, hr⟩
  let ε := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hsub : Icc (a - ε) (a + ε) ⊆
      W ∩ {t : ℝ | ∀ x, e x 2 = t → ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x} := by
    intro t ht
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq]
    have hbound : |t - a| ≤ ε := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hbound.trans_lt (half_lt_self hδ)
  have hreg (x : SphereTwo) (hx : e x 2 ∈ Icc (a - ε) (a + ε)) :
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0 := (hsub hx).2 x rfl
  have ha : a ∈ Icc (a - ε) (a + ε) := ⟨by linarith, by linarith⟩
  obtain ⟨D, hD, hDa, hlevels, K, hK, hKW, hfix⟩ :=
    exists_height_preserving_regular_slab_diffeomorph_at he ha hreg hW
      (fun _ ht => (hsub ht).1)
  exact ⟨ε, hε, fun _ ht => (hsub ht).1, D, hD, hDa, hlevels, K, hK, hKW, hfix⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightStraightening.lean ======
