-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Diffeomorph/QuadraticCapExtension.lean, DifferentialGeometry/Topology/Embedding/SaddleQuadraticIsotopy.lean, DifferentialGeometry/Topology/Morse/RegularLevel/SaddleQuadraticVelocity.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapComponent.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapSaddleIsotopy.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapRegion.lean, DifferentialGeometry/Topology/SphereSeparation/HeightCapChart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Diffeomorph.Fiberwise
import Submission.DG.Topology.Diffeomorph.QuadraticFiberFlow
import Submission.DG.Analysis.Calculus.SmoothMax
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Topology.Embedding.RelativeAmbientIsotopy
import Submission.DG.Topology.Diffeomorph.SaddleFiberFlow
import Submission.DG.Topology.Morse.RegularLevel.SaddleQuadraticFamily
import Submission.DG.Topology.SphereSeparation.HeightNormalForm
import Submission.DG.Topology.Morse.ExtremumIndex
import Submission.DG.Topology.Morse.QuadraticComponent
import Submission.DG.Topology.SphereSeparation.HeightLevel
import Submission.DG.Topology.LevelSet.QuadraticGraph
import Submission.DG.Topology.Embedding.Factor
import Submission.DG.Topology.Embedding.LinearEquiv
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Submission.DG.Topology.FiberwiseHomeomorph
import Submission.DG.Topology.Diffeomorph.IsotopyInterpolation
import Submission.DG.Topology.PlanarJordan.InnermostDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/QuadraticCapExtension.lean ======
section


open Set Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.ODE

namespace Diffeomorph

private theorem exists_contDiff_upper_clamp {b d : ℝ} (hbd : b < d) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧
      (∀ t ≤ b, σ t = t) ∧ (∀ t, σ t ≤ d) ∧ (∀ t, b ≤ t → b ≤ σ t) := by
  let ε := (d - b) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let σ : ℝ → ℝ := fun t => -Real.smoothMax ε (-t) (-d)
  have hσ : ContDiff ℝ ∞ σ :=
    ((Real.smoothMax.contDiff ε).comp (contDiff_id.neg.prodMk contDiff_const)).neg
  have heq (t : ℝ) (ht : t ≤ b) : σ t = t := by
    dsimp [σ]
    rw [Real.smoothMax.eq_max_of_le hε (by
      rw [show -t - -d = d - t by ring, abs_of_nonneg (by linarith)]
      dsimp [ε]
      linarith), max_eq_left (by linarith), neg_neg]
  refine ⟨σ, hσ, heq, ?_, ?_⟩
  · intro t
    have h := (le_max_right (-t) (-d)).trans (Real.smoothMax.max_le hε (-t) (-d))
    dsimp [σ]
    linarith
  · intro t ht
    have h := Real.smoothMax.monotone_left ε (-d) (show -t ≤ -b by linarith)
    have hb := heq b le_rfl
    dsimp [σ] at *
    linarith

theorem exists_diffeomorph_eqOn_quadratic_cap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E ≃ₘ[ℝ] E)
    (hG : ContDiff ℝ ∞ (fun z : ℝ × E => G z.1 z.2))
    (hGi : ContDiff ℝ ∞ (fun z : ℝ × E => (G z.1).symm z.2))
    (A : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hA : ∀ p, (A p).2 = p.2)
    {b c δ r R : ℝ} (hbc : b < c) (hδ : 0 < δ) (hr : 0 ≤ r) (hrR : r < R)
    (hmodel : ∀ t ∈ Icc (b - δ) (b + δ), ∀ x ∈ closedBall (0 : E) R,
      G t x = (A (quadraticLevelScaling b c x t, t)).1) :
    ∃ D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ), (∀ p, (D p).2 = p.2) ∧
      (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (G t x, t)) ∧
      ∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : E) ρ, D (x, t) = A (x, t) := by
  let ρ := (r + R) / 2
  have hrρ : r < ρ := by dsimp [ρ]; linarith
  have hρR : ρ < R := by dsimp [ρ]; linarith
  have hρ : 0 < ρ := lt_of_le_of_lt hr hrρ
  let k : ℝ → ℝ := fun t => (Real.sqrt ((t - c) / (b - c)))⁻¹
  have hkb : k b = 1 := by simp [k, sub_ne_zero.mpr hbc.ne]
  have hk : ContinuousAt k b :=
    ((Real.continuous_sqrt.comp
      ((continuous_id.sub continuous_const).div_const _)).continuousAt).inv₀
      (by simp [sub_ne_zero.mpr hbc.ne])
  have hnear : ∀ᶠ t in 𝓝 b, k t * ρ < R :=
    (hk.mul_const ρ).eventually
      (isOpen_Iio.mem_nhds (by simpa only [mem_Iio, hkb, one_mul] using hρR))
  obtain ⟨η, hη, hηbound⟩ := Metric.eventually_nhds_iff.mp hnear
  let d := b + min η (min δ (c - b)) / 2
  have hbd : b < d := by
    have hm : 0 < min η (min δ (c - b)) := lt_min hη (lt_min hδ (sub_pos.mpr hbc))
    dsimp [d]
    linarith
  have hdη : d - b < η := by dsimp [d]; have := min_le_left η (min δ (c - b)); linarith
  have hdδ : d < b + δ := by
    have hh := (min_le_right η (min δ (c - b))).trans (min_le_left δ (c - b))
    dsimp [d]
    linarith
  have hdc : d < c := by
    have hh := (min_le_right η (min δ (c - b))).trans (min_le_right δ (c - b))
    dsimp [d]
    linarith
  obtain ⟨σ, hσ, hσlo, hσd, hσhi⟩ := exists_contDiff_upper_clamp hbd
  have hσc (t : ℝ) : σ t < c := (hσd t).trans_lt hdc
  have hratio (t : ℝ) : 0 < (σ t - c) / (b - c) :=
    div_pos_of_neg_of_neg (sub_neg.mpr (hσc t)) (sub_neg.mpr hbc)
  have hsqrt : ContDiff ℝ ∞ (fun t => Real.sqrt ((σ t - c) / (b - c))) :=
    ((hσ.sub contDiff_const).div_const _).sqrt (fun t => (hratio t).ne')
  have hkσ : ContDiff ℝ ∞ (fun t => k (σ t)) :=
    hsqrt.inv (fun t => (Real.sqrt_pos.mpr (hratio t)).ne')
  have hkσpos (t : ℝ) : 0 < k (σ t) := inv_pos.mpr (Real.sqrt_pos.mpr (hratio t))
  let S := Diffeomorph.fiberwiseSmul (E := E) hkσ (fun t => (hkσpos t).ne')
  let A' : (E × ℝ) ≃ₘ⟮(𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ), (𝓘(ℝ, E)).prod 𝓘(ℝ, ℝ)⟯ (E × ℝ) :=
    { toEquiv := A.toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.symm.contMDiff }
  let P : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := Equiv.prodCongrLeft (fun t => (G (σ t)).toEquiv)
      contMDiff_toFun := ((hG.comp ((hσ.comp contDiff_snd).prodMk contDiff_fst)).prodMk
        contDiff_snd).contMDiff
      contMDiff_invFun := ((hGi.comp ((hσ.comp contDiff_snd).prodMk contDiff_fst)).prodMk
        contDiff_snd).contMDiff }
  let Q : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := Equiv.prodCongrLeft (fun t => (A'.restrictFiber hA (σ t)).symm.toEquiv)
      contMDiff_toFun := ((A.symm.contDiff.comp
        (contDiff_fst.prodMk (hσ.comp contDiff_snd))).fst.prodMk contDiff_snd).contMDiff
      contMDiff_invFun := ((A.contDiff.comp
        (contDiff_fst.prodMk (hσ.comp contDiff_snd))).fst.prodMk contDiff_snd).contMDiff }
  let D := S.trans (P.trans (Q.trans A))
  have hD (x : E) (t : ℝ) :
      D (x, t) = A ((A.symm (G (σ t) (k (σ t) • x), σ t)).1, t) := rfl
  have hscale (t : ℝ) (x : E) :
      quadraticLevelScaling b c (k (σ t) • x) (σ t) = x := by
    rw [quadraticLevelScaling, smul_smul]
    change (Real.sqrt ((σ t - c) / (b - c)) *
      (Real.sqrt ((σ t - c) / (b - c)))⁻¹) • x = x
    rw [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hratio t)).ne', one_smul]
  refine ⟨D, ?_, ?_, ρ, hrρ, ?_⟩
  · intro p
    rw [show p = (p.1, p.2) from rfl, hD, hA]
  · intro t ht x
    have hst := hσlo t ht
    have hpos : 0 < Real.sqrt ((t - c) / (b - c)) :=
      Real.sqrt_pos.mpr (div_pos_of_neg_of_neg (sub_neg.mpr (ht.trans_lt hbc)) (sub_neg.mpr hbc))
    have hcancel : k t • quadraticLevelScaling b c x t = x := by
      dsimp only [k, quadraticLevelScaling]
      rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    rw [hD, hst, hcancel]
    have hAt : (A.symm (G t x, t)).2 = t :=
      (hA (A.symm (G t x, t))).symm.trans (congrArg Prod.snd (A.apply_symm_apply _))
    have hp : ((A.symm (G t x, t)).1, t) = A.symm (G t x, t) :=
      Prod.ext rfl hAt.symm
    rw [hp, A.apply_symm_apply]
  · intro t ht x hx
    have hbt := hσhi t ht
    have hmem : σ t ∈ Icc (b - δ) (b + δ) := ⟨by linarith, (hσd t).trans hdδ.le⟩
    have hbound : k (σ t) * ρ < R := hηbound (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbt)]
      linarith [hσd t])
    have hxR : k (σ t) • x ∈ closedBall (0 : E) R := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hkσpos t).le]
      have hxn : ‖x‖ < ρ := mem_ball_zero_iff.mp hx
      exact ((mul_lt_mul_of_pos_left hxn (hkσpos t)).trans hbound).le
    rw [hD, hmodel (σ t) hmem _ hxR, hscale]
    have hp : ((A (x, σ t)).1, σ t) = A (x, σ t) := Prod.ext rfl (hA (x, σ t)).symm
    rw [hp, A.symm_apply_apply]

end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/QuadraticCapExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Embedding/SaddleQuadraticIsotopy.lean ======
section


open Set Metric Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Analysis.ODE

namespace Manifold

private theorem isOpen_saddle_curve_domain (a : ℝ) :
    IsOpen {p : ℝ × (ℝ × ℝ) | 1 - p.2.1 ^ 2 ≠ 0 ∧ p.2.2 ≠ 0 ∧
      0 < 1 + 2 * (1 - p.2.1 ^ 2)⁻¹ * (p.1 - a) / p.2.2 ^ 2} := by
  let D : Set (ℝ × (ℝ × ℝ)) := {p | 1 - p.2.1 ^ 2 ≠ 0 ∧ p.2.2 ≠ 0}
  let q : ℝ × (ℝ × ℝ) → ℝ :=
    fun p => 1 + 2 * (1 - p.2.1 ^ 2)⁻¹ * (p.1 - a) / p.2.2 ^ 2
  have hD : IsOpen D :=
    (isOpen_ne_fun (continuous_const.sub (continuous_snd.fst.pow 2)) continuous_const).inter
      (isOpen_ne_fun continuous_snd.snd continuous_const)
  have hq : ContinuousOn q D := by
    apply continuousOn_const.add
    apply ContinuousOn.div
    · exact ((continuousOn_const.mul ((continuousOn_const.sub
        (continuousOn_snd.fst.pow 2)).inv₀ (s := D) (fun _ hp => hp.1))).mul
        (continuousOn_fst.sub continuousOn_const))
    · exact continuousOn_snd.snd.pow 2
    · exact fun _ hp => pow_ne_zero 2 hp.2
  have h : IsOpen (D ∩ q ⁻¹' Ioi 0) := hq.isOpen_inter_preimage hD isOpen_Ioi
  convert h using 1
  ext p
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, D, q, and_assoc]

private theorem continuousOn_saddle_curve_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] E) (a : ℝ) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => (p.1, B (saddleBandCurve p.2 (p.1 - a))))
      {p | 1 - p.2.1 ^ 2 ≠ 0 ∧ p.2.2 ≠ 0 ∧
        0 < 1 + 2 * (1 - p.2.1 ^ 2)⁻¹ * (p.1 - a) / p.2.2 ^ 2} := by
  have hshift : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => (p.1 - a, p.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  have hcurve := B.contDiffOn_comp_saddleBandCurve.comp
    (s := {p : ℝ × (ℝ × ℝ) | 1 - p.2.1 ^ 2 ≠ 0 ∧ p.2.2 ≠ 0 ∧
      0 < 1 + 2 * (1 - p.2.1 ^ 2)⁻¹ * (p.1 - a) / p.2.2 ^ 2})
    hshift.contDiffOn (fun _ hp => hp)
  exact continuousOn_fst.prodMk hcurve.continuousOn

private theorem exists_saddle_curve_neighborhood
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (ℝ × ℝ) ≃ₘ[ℝ] E) {a : ℝ} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hreg : ∀ z ∈ K, (1 - z.1 ^ 2) * z.2 ≠ 0)
    {V : Set (ℝ × E)} (hV : IsOpen V) (hKV : ∀ z ∈ K, (a, B z) ∈ V) :
    ∃ W : Set (ℝ × ℝ), IsOpen W ∧ K ⊆ W ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc (a - δ) (a + δ), ∀ z ∈ W,
        (1 - z.1 ^ 2 ≠ 0 ∧ z.2 ≠ 0 ∧
          0 < 1 + 2 * (1 - z.1 ^ 2)⁻¹ * (t - a) / z.2 ^ 2) ∧
          (t, B (saddleBandCurve z (t - a))) ∈ V := by
  let D' : Set (ℝ × (ℝ × ℝ)) :=
    {p | 1 - p.2.1 ^ 2 ≠ 0 ∧ p.2.2 ≠ 0 ∧
      0 < 1 + 2 * (1 - p.2.1 ^ 2)⁻¹ * (p.1 - a) / p.2.2 ^ 2}
  have hD' : IsOpen D' := isOpen_saddle_curve_domain a
  let T : ℝ × (ℝ × ℝ) → ℝ × E := fun p => (p.1, B (saddleBandCurve p.2 (p.1 - a)))
  have hT : ContinuousOn T D' := continuousOn_saddle_curve_shift B a
  have hN : IsOpen (D' ∩ T ⁻¹' V) := hT.isOpen_inter_preimage hD' hV
  have hbase : {a} ×ˢ K ⊆ D' ∩ T ⁻¹' V := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have ht' : t = a := ht
    subst t
    refine ⟨⟨(mul_ne_zero_iff.mp (hreg z hz)).1,
      (mul_ne_zero_iff.mp (hreg z hz)).2, ?_⟩, ?_⟩
    · simp only [sub_self, mul_zero, zero_div, add_zero]; norm_num
    · simpa only [mem_preimage, T, sub_self, saddleBandCurve_zero] using hKV z hz
  obtain ⟨O, W, hO, hW, haO, hKW, hOW⟩ :=
    generalized_tube_lemma isCompact_singleton hK hN hbase
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.mp hO a (haO (mem_singleton a))
  refine ⟨W, hW, hKW, η / 2, half_pos hη, ?_⟩
  intro t ht z hz
  have htO : t ∈ O := hηO (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  exact hOW (a := (t, z)) ⟨htO, hz⟩

theorem exists_contDiff_compact_ambient_isotopy_eqOn_saddle_quadratic_models
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ℝ × M → V} {a b c δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hpos : ∀ t ∈ Icc (b - δ) (b + δ), 0 < (t - c) / (b - c))
    (he : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ e (Icc a b ×ˢ univ))
    (hemb : ∀ t ∈ Icc a b, IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (fun x => e (t, x)))
    (B : (ℝ × ℝ) ≃ₘ[ℝ] V) (A : (V × ℝ) ≃ₘ[ℝ] (V × ℝ))
    (hA : ∀ z, (A z).2 = z.2)
    {U₀ U₁ : Set (ℝ × V)} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hdisj : Disjoint U₀ U₁)
    (hD : ∀ z ∈ U₀, (1 - (B.symm z.2).1 ^ 2) * (B.symm z.2).2 ≠ 0)
    (hUc : ∀ z ∈ U₁, z.1 ≠ c)
    (hv₀ : ∀ t ∈ Icc a b, ∀ x, (t, e (t, x)) ∈ U₀ →
      HasDerivWithinAt (fun s => e (s, x)) (B.saddleFiberVectorField (e (t, x))) (Icc a b) t)
    (hv₁ : ∀ t ∈ Icc a b, ∀ x, (t, e (t, x)) ∈ U₁ →
      HasDerivWithinAt (fun s => e (s, x))
        (A.quadraticFiberVectorField c (t, e (t, x))) (Icc a b) t)
    {K₀ : Set (ℝ × ℝ)} (hK₀ : IsCompact K₀)
    (hK₀U : ∀ z ∈ K₀, (a, B z) ∈ U₀)
    {K₁ : Set V} (hK₁ : IsCompact K₁)
    (hK₁U : ∀ t ∈ Icc (b - δ) (b + δ), ∀ z ∈ K₁,
      (t, (A (quadraticLevelScaling b c z t, t)).1) ∈ U₁) :
    ∃ Φ : ℝ → (V ≃ₘ[ℝ] V),
      ContDiff ℝ ∞ (fun z : ℝ × V => Φ z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × V => (Φ z.1).symm z.2) ∧
      Φ a = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      (∀ t ∈ Icc a b, ∀ x, Φ t (e (a, x)) = e (t, x)) ∧
      (∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧
        ∀ t ∈ Icc (a - δ₀) (a + δ₀), ∀ z ∈ cthickening ε K₀,
          Φ t (B z) = B (saddleBandCurve z (t - a))) ∧
      (∀ t ∈ Icc (b - δ) (b + δ), ∀ z ∈ K₁,
        Φ t ((Φ b).symm (A (z, b)).1) =
          (A (quadraticLevelScaling b c z t, t)).1) ∧
      ∃ S : Set V, IsCompact S ∧ ∀ t : ℝ,
        EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ := by
  let L : V ≃L[ℝ] (ℝ × ℝ) :=
    (B.symm.isLocalDiffeomorph 0).mfderivToContinuousLinearEquiv (by simp)
  let : FiniteDimensional ℝ V := FiniteDimensional.of_injective L.toLinearMap L.injective
  have hKreg (z : ℝ × ℝ) (hz : z ∈ K₀) : (1 - z.1 ^ 2) * z.2 ≠ 0 := by
    simpa only [B.symm_apply_apply] using hD (a, B z) (hK₀U z hz)
  obtain ⟨N, hN, hKN, δ₀, hδ₀, hmodelN⟩ :=
    exists_saddle_curve_neighborhood B hK₀ hKreg hU₀ hK₀U
  obtain ⟨ε, hε, hεN⟩ := hK₀.exists_cthickening_subset_open hN hKN
  have hmodel₀ (t : ℝ) (ht : t ∈ Icc (a - δ₀) (a + δ₀))
      (z : ℝ × ℝ) (hz : z ∈ cthickening ε K₀) := hmodelN t ht z (hεN hz)
  let K := cthickening ε K₀
  let T₀ : ℝ × (ℝ × ℝ) → ℝ × V :=
    fun z => (z.1, B (saddleBandCurve z.2 (z.1 - a)))
  let T₁ : ℝ × V → ℝ × V :=
    fun z => (z.1, (A (quadraticLevelScaling b c z.2 z.1, z.1)).1)
  have hT₀ : ContDiffOn ℝ ∞ T₀ (Icc (a - δ₀) (a + δ₀) ×ˢ K) :=
    contDiffOn_fst.prodMk ((B.contDiffOn_comp_saddleBandCurve).comp
      ((contDiffOn_fst.sub contDiffOn_const).prodMk contDiffOn_snd)
      (fun z hz => (hmodel₀ z.1 hz.1 z.2 hz.2).1))
  have hT₁ : Continuous T₁ := continuous_fst.prodMk
    (A.continuous_fst_comp_quadraticLevelScaling b c)
  let C : Bool → Set (ℝ × V) := fun i =>
    if i then T₁ '' (Icc (b - δ) (b + δ) ×ˢ K₁)
    else T₀ '' (Icc (a - δ₀) (a + δ₀) ×ˢ K)
  let O : Bool → Set (ℝ × V) := fun i => if i then U₁ else U₀
  let W : Bool → ℝ × V → V :=
    fun i => if i then A.quadraticFiberVectorField c else fun z => B.saddleFiberVectorField z.2
  let P : Bool → Type _ := fun i => if i then K₁ else ULift K
  let γ : (i : Bool) → P i → ℝ → V := fun i =>
    match i with
    | false => fun z t => B (saddleBandCurve z.down.val (t - a))
    | true => fun z t => (A (quadraticLevelScaling b c z.val t, t)).1
  let l : (i : Bool) → P i → ℝ := fun i _ => if i then b - δ else a - δ₀
  let u : (i : Bool) → P i → ℝ := fun i _ => if i then b + δ else a + δ₀
  have hV (i : Bool) : IsOpen (O i) := by cases i <;> assumption
  have hcompC : IsCompact (⋃ i, C i) := isCompact_iUnion fun i => by
    cases i
    · exact (isCompact_Icc.prod hK₀.cthickening).image_of_continuousOn hT₀.continuousOn
    · exact (isCompact_Icc.prod hK₁).image hT₁
  have hCV (i : Bool) : C i ⊆ O i ∩ (univ ×ˢ univ) := by
    cases i
    · rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      exact ⟨(hmodel₀ t ht z hz).2, mem_univ _, mem_univ _⟩
    · rintro _ ⟨⟨t, z⟩, ⟨ht, hz⟩, rfl⟩
      exact ⟨hK₁U t ht z hz, mem_univ _, mem_univ _⟩
  have hW (i : Bool) : ContDiffOn ℝ ∞ (W i) (O i) := by
    cases i
    · exact B.contDiffOn_saddleFiberVectorField.comp contDiffOn_snd (fun _ hz => hD _ hz)
    · exact (A.contDiffOn_quadraticFiberVectorField c).mono hUc
  have hWe (i : Bool) (t : ℝ) (ht : t ∈ Icc a b) (x : M)
      (hx : (t, e (t, x)) ∈ O i) :
      HasDerivWithinAt (fun s => e (s, x)) (W i (t, e (t, x))) (Icc a b) t := by
    cases i
    · exact hv₀ t ht x hx
    · exact hv₁ t ht x hx
  have hagree (i j : Bool) : EqOn (W i) (W j) (O i ∩ O j) := by
    cases i <;> cases j
    · exact fun _ _ => rfl
    · exact fun _ hz => (Set.disjoint_left.mp hdisj hz.1 hz.2).elim
    · exact fun _ hz => (Set.disjoint_left.mp hdisj hz.2 hz.1).elim
    · exact fun _ _ => rfl
  have hγ (i : Bool) (z : P i) : ContinuousOn (γ i z) (Icc (l i z) (u i z)) := by
    cases i
    · exact (hT₀.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨ht, z.down.property⟩)).snd
    · exact ((A.continuous_fst_comp_quadraticLevelScaling b c).comp
        (continuous_id.prodMk continuous_const)).continuousOn
  have hγ' (i : Bool) (z : P i) (t : ℝ) (ht : t ∈ Ico (l i z) (u i z)) :
      HasDerivWithinAt (γ i z) (W i (t, γ i z t)) (Ici t) t := by
    cases i
    · have hm := (hmodel₀ t ⟨ht.1, ht.2.le⟩ z.down.val z.down.property).1
      have hd := (B.hasDerivAt_comp_saddleBandCurve hm.2.1 hm.2.2).scomp t
        ((hasDerivAt_id t).sub_const a)
      simpa only [γ, W, Bool.false_eq_true, ↓reduceIte, Function.comp_def, id_eq, one_smul]
        using hd.hasDerivWithinAt (s := Ici t)
    · exact (A.hasDerivAt_fst_comp_quadraticLevelScaling hA b c z.val
        (hpos t ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt
  have hγC (i : Bool) (z : P i) (t : ℝ) (ht : t ∈ Icc (l i z) (u i z)) :
      (t, γ i z t) ∈ C i := by
    cases i
    · exact ⟨(t, z.down.val), ⟨ht, z.down.property⟩, rfl⟩
    · exact ⟨(t, z.val), ⟨ht, z.property⟩, rfl⟩
  obtain ⟨Φ, hΦ, hΦinv, hΦa, hΦJe, hΦγ, S, hS, _, hfix⟩ :=
    exists_contDiff_compact_ambient_isotopy_Icc_eqOn_integralCurve_family hab
      he hemb isOpen_univ (subset_univ _) hV hcompC hCV W hW hWe hagree
      hγ hγ' hγC
  have hΦJ (t : ℝ) (ht : t ∈ Icc a b) (x : M) : Φ t (e (a, x)) = e (t, x) :=
    (hΦJe t ht x).1
  have hsupport : ∃ S : Set (V), IsCompact S ∧ ∀ t : ℝ,
      EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ := ⟨S, hS, hfix⟩
  have hΦsaddle (t : ℝ) (ht : t ∈ Icc (a - δ₀) (a + δ₀))
      (z : ℝ × ℝ) (hz : z ∈ cthickening ε K₀) :
      Φ t (B z) = B (saddleBandCurve z (t - a)) := by
    have haδ : a ∈ Icc (a - δ₀) (a + δ₀) := ⟨by linarith, by linarith⟩
    have hbase := hΦγ false ⟨⟨z, hz⟩⟩ a haδ
    have htrack := hΦγ false ⟨⟨z, hz⟩⟩ t ht
    have hbase' : (Φ (a - δ₀)).symm (γ false ⟨⟨z, hz⟩⟩ (a - δ₀)) = B z := by
      simpa only [γ, hΦa, Diffeomorph.coe_refl, id_eq, l, Bool.false_eq_true, ↓reduceIte,
        sub_self, saddleBandCurve_zero] using hbase
    simpa only [l, Bool.false_eq_true, ↓reduceIte, hbase'] using htrack
  have hΦcap (t : ℝ) (ht : t ∈ Icc (b - δ) (b + δ))
      (z : V) (hz : z ∈ K₁) :
      Φ t ((Φ b).symm (A (z, b)).1) =
        (A (quadraticLevelScaling b c z t, t)).1 := by
    have hbδ : b ∈ Icc (b - δ) (b + δ) := ⟨by linarith, by linarith⟩
    have hbase := hΦγ true ⟨z, hz⟩ b hbδ
    have htrack := hΦγ true ⟨z, hz⟩ t ht
    have hbase' : (Φ (b - δ)).symm (γ true ⟨z, hz⟩ (b - δ)) =
        (Φ b).symm (A (z, b)).1 := by
      have hbne : b ≠ c := by
        intro hbc
        have hp := hpos b ⟨by linarith, by linarith⟩
        simp only [hbc, sub_self, div_zero] at hp
        exact (lt_irrefl 0 hp)
      have hbmodel : γ true ⟨z, hz⟩ b = (A (z, b)).1 := by
        simp only [γ, quadraticLevelScaling_self hbne]
      rw [← hbmodel, ← hbase, (Φ b).symm_apply_apply]
      rfl
    simpa only [l, ↓reduceIte, hbase'] using htrack
  exact ⟨Φ, hΦ, hΦinv, hΦa, hΦJ, ⟨ε, δ₀, hε, hδ₀, hΦsaddle⟩, hΦcap, hsupport⟩

end Manifold
end
-- ====== end DifferentialGeometry/Topology/Embedding/SaddleQuadraticIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/RegularLevel/SaddleQuadraticVelocity.lean ======
section


open Set Filter Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.Morse

theorem exists_diffeomorph_family_level_transport_saddle_quadratic_velocity
    {E F H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ F H} [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] (hdim : Module.finrank ℝ F = 2)
    {e : M → E × ℝ} (he : ContMDiff I 𝓘(ℝ, E × ℝ) ∞ e)
    (B : (ℝ × ℝ) ≃ₘ[ℝ] E) {β : ℝ × ℝ → M} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ β U)
    {c s : ℝ} (hgraph : ∀ z ∈ U,
      e (β z) = (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (κ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (A : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hA : ∀ z, (A z).2 = z.2)
    {d α : ℝ} (hα : α ≠ 0)
    (hnormal : ∀ y ∈ κ.source, e (κ y) = A (y, d + α / 2 * ‖y‖ ^ 2))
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
        (∀ t x, Φ t x ∈ O₀ → HasDerivAt (fun s => (e (Φ s x)).1)
          (B.saddleFiberVectorField (e (Φ t x)).1) t) ∧
        ∀ t x, (e (Φ t x)).2 = t → Φ t x ∈ O₁ →
          HasDerivAt (fun s => (e (Φ s x)).1)
            (A.quadraticFiberVectorField d (t, (e (Φ t x)).1)) t := by
  have hn (y : E) (hy : y ∈ κ.source) : (e (κ y)).2 = d + α / 2 * ‖y‖ ^ 2 := by
    rw [hnormal y hy, hA]
  obtain ⟨Φ, hΦ, hΦinv, hΦa, htrans, O₀, O₁, hO₀, hO₁, hC₀O, hC₁O, hO₀U, hO₁U,
      hcurve₀, hcurve₁⟩ := exists_diffeomorph_family_level_transport_saddle_quadratic
    hdim he B hU hβ hgraph κ hα hn hcompact hregular hC₀ hC₁ hC₀β hC₁κ hbelow habove
  have hcont (x : M) : Continuous (fun t => Φ t x) :=
    (hΦ.comp (contMDiff_id.prodMk contMDiff_const)).continuous
  have hrev (x : M) : Continuous (fun t => Φ (a - t) x) :=
    (hcont x).comp (continuous_const.sub continuous_id)
  have htarget {x : M} (hx : x ∈ O₁) : x ∈ κ.target := by
    obtain ⟨y, hy, rfl⟩ := (hO₁U hx).1
    exact κ.map_source hy.1
  refine ⟨Φ, hΦ, hΦinv, hΦa, htrans, O₀, O₁, hO₀, hO₁, hC₀O, hC₁O, hO₀U, hO₁U, ?_, ?_⟩
  · intro t x hx
    have hmem : (a - t) ∈ (fun s => Φ (a - s) x) ⁻¹' O₀ := by
      simpa only [mem_preimage, sub_sub_cancel] using hx
    have hd := (hcurve₀ x (a - t) hmem).hasDerivAt
      ((hO₀.preimage (hrev x)).mem_nhds hmem)
    have hds := hd.scomp t ((hasDerivAt_const t a).sub (hasDerivAt_id t))
    have hcoord : HasDerivAt (fun s => B.symm (e (Φ s x)).1)
        (saddleBandVectorField (B.symm (e (Φ t x)).1)) t := by
      simpa only [Function.comp_def, sub_sub_cancel, sub_zero, zero_sub, Prod.smul_mk,
        smul_eq_mul, neg_mul, one_mul, mul_zero, neg_neg, saddleBandVectorField] using hds
    have hD := (B.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hcoord
    simpa only [Function.comp_def, B.apply_symm_apply, Diffeomorph.saddleFiberVectorField] using hD
  · intro t x hheight hx
    let y : ℝ → E := fun s => κ.symm (Φ s x)
    have hmem : (a - t) ∈ (fun s => Φ (a - s) x) ⁻¹' O₁ := by
      simpa only [mem_preimage, sub_sub_cancel] using hx
    have hd := (hcurve₁ x (a - t) hmem).hasDerivAt
      ((hO₁.preimage (hrev x)).mem_nhds hmem)
    have hds := hd.scomp t ((hasDerivAt_const t a).sub (hasDerivAt_id t))
    have hy : HasDerivAt y ((α * ‖y t‖ ^ 2)⁻¹ • y t) t := by
      simpa only [Function.comp_def, sub_sub_cancel, sub_zero, zero_sub, neg_smul,
        one_smul, smul_smul, neg_mul, one_mul, neg_neg, y] using hds
    have hyne : y t ≠ 0 := by
      obtain ⟨z, hz, hzx⟩ := (hO₁U hx).1
      change κ.symm (Φ t x) ≠ 0
      have hκz : κ.symm (κ z) = z := κ.left_inv hz.1
      rw [← hzx, hκz]
      exact fun h => hz.2 (mem_singleton_iff.mpr h)
    have hnormal' : e (Φ t x) = A (y t, d + α / 2 * ‖y t‖ ^ 2) := by
      have h := hnormal (y t) (κ.map_target (htarget hx))
      rw [show κ (y t) = Φ t x from κ.right_inv (htarget hx)] at h
      exact h
    have hqt : d + α / 2 * ‖y t‖ ^ 2 = t := by
      have h := congrArg Prod.snd hnormal'
      rw [hA, hheight] at h
      exact h.symm
    have hq : HasDerivAt (fun s => d + α / 2 * ‖y s‖ ^ 2) (1 : ℝ) t := by
      have h := (((hasStrictFDerivAt_norm_sq (y t)).hasFDerivAt.const_mul (α / 2)).const_add d).comp_hasDerivAt t hy
      apply h.congr_deriv
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply,
        inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hα, norm_ne_zero_iff.mpr hyne]
      simp only [nsmul_eq_mul]
      field_simp [hα]
      norm_num
    have hD := (A.contMDiff.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hy.prodMk hq)
    have hDf := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp_hasDerivAt t hD
    have heq : (fun s => (e (Φ s x)).1) =ᶠ[𝓝 t]
        (fun s => (A (y s, d + α / 2 * ‖y s‖ ^ 2)).1) := by
      filter_upwards [(hcont x).continuousAt (hO₁.mem_nhds hx)] with s hs
      have h := hnormal (y s) (κ.map_target (htarget hs))
      rw [show κ (y s) = Φ s x from κ.right_inv (htarget hs)] at h
      exact congrArg Prod.fst h
    have hp : ((e (Φ t x)).1, t) = A (y t, t) := by
      have h := hnormal'
      rw [hqt] at h
      have hp' : ((e (Φ t x)).1, t) = e (Φ t x) := by
        apply Prod.ext
        · rfl
        · exact hheight.symm
      exact hp'.trans h
    apply (hDf.congr_of_eventuallyEq heq).congr_deriv
    unfold Diffeomorph.quadraticFiberVectorField
    rw [hp, A.symm_apply_apply]
    simp only [quadraticLevelVectorField, hqt, ContinuousLinearMap.coe_fst']
    rw [show 2 * (t - d) = α * ‖y t‖ ^ 2 by linarith [hqt]]

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/RegularLevel/SaddleQuadraticVelocity.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapComponent.lean ======
section


open Set Metric
open Manifold
open scoped Manifold ContDiff
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_global_height_preserving_local_maximum_cap {e : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanThree) ∞ e)
    {p : SphereTwo}
    (hnd : IsNondegenerateCriticalPointAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x => e x 2) p)
    (hmax : IsLocalMax (fun x => e x 2) p) :
    ∃ R : ℝ, 0 < R ∧ ∃ t : ℝ, 0 < t ∧
      ∃ χ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) SphereTwo ∞,
        ∃ Φ : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
          closedBall 0 R ⊆ χ.source ∧ χ 0 = p ∧ (∀ z, Φ z 2 = z 2) ∧
          (∀ y ∈ χ.source,
            e (χ y) 2 = e p 2 + (-1) / 2 * ‖y‖ ^ 2 ∧
            Φ ((EuclideanSpace.equivProdLast 2).symm
              (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) = e (χ y)) ∧
          ((closedBall 0 R ×ˢ closedBall (e p 2) t) ∩
              range (fun x => EuclideanSpace.equivProdLast 2 (Φ.symm (e x))) =
            (fun y => (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 R) ∧
          ∀ r : ℝ, 0 ≤ r → r ≤ R →
            χ '' closedBall 0 r =
              connectedComponentIn {x | e p 2 + (-1) / 2 * r ^ 2 ≤ e x 2} p ∧
            χ '' sphere 0 r =
              connectedComponentIn {x | e p 2 + (-1) / 2 * r ^ 2 ≤ e x 2} p ∩
                {x | e x 2 = e p 2 + (-1) / 2 * r ^ 2} := by
  have hf : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p).symm y) 2)
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p p)) = 2 := by
    simpa using maximum_morse_index_eq_finrank hf hnd hmax
  obtain ⟨R, hR, t, ht, χ, Φ, hsource, hχ0, hheight, hnormal, _, hgraph⟩ :=
    exists_global_height_preserving_normal_neighborhood he 2 le_rfl hnd hindex
  have hquad (y : EuclideanSpace ℝ (Fin 2)) : morseNormalForm (le_refl 2) (e p 2)
      (EuclideanSpace.equiv (Fin 2) ℝ y) = e p 2 + (-1) / 2 * ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [morseNormalForm, posIdx, negIdx, Fin.sum_univ_two]
    ring
  simp_rw [hquad] at hnormal hgraph
  let χ' := DifferentialGeometry.Topology.PartialDiffeomorph.restrict χ (ball 0 R) isOpen_ball
  have hsource' : χ'.source = ball 0 R :=
    inter_eq_right.mpr (ball_subset_closedBall.trans hsource)
  have hRs : closedBall 0 (R / 2) ⊆ χ'.source := by
    rw [hsource']
    exact closedBall_subset_ball (half_lt_self hR)
  have hnormal' (y) (hy : y ∈ χ'.source) :
      e (χ' y) 2 = e p 2 + (-1) / 2 * ‖y‖ ^ 2 ∧
      Φ ((EuclideanSpace.equivProdLast 2).symm
        (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) = e (χ' y) := by
    have hn := hnormal y (ball_subset_closedBall (hsource' ▸ hy))
    refine ⟨?_, hn⟩
    change e (χ y) 2 = _
    rw [← hn, hheight]
    exact EuclideanSpace.equivProdLast_symm_last (n := 2) _
  have hsmall : closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R / 2) ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (half_le_self hR.le)
  have hgraph' : (closedBall 0 (R / 2) ×ˢ closedBall (e p 2) t) ∩
      range (fun x => EuclideanSpace.equivProdLast 2 (Φ.symm (e x))) =
        (fun y => (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 (R / 2) := by
    apply Subset.antisymm
    · intro z hz
      obtain ⟨y, hy, hyz⟩ := hgraph.subset ⟨⟨hsmall hz.1.1, hz.1.2⟩, hz.2⟩
      refine ⟨y, ?_, hyz⟩
      simpa only [← hyz] using hz.1.1
    · rintro z ⟨y, hy, rfl⟩
      have hz := hgraph.symm.subset (mem_image_of_mem _ (hsmall hy))
      exact ⟨⟨hy, hz.1.2⟩, hz.2⟩
  refine ⟨R / 2, half_pos hR, t, ht, χ', Φ, hRs, hχ0, hheight, hnormal', hgraph', ?_⟩
  intro r hr hrR
  have hrs : closedBall 0 r ⊆ χ'.source :=
    (closedBall_subset_closedBall hrR).trans hRs
  have hχ0' : χ'.toOpenPartialHomeomorph 0 = p := hχ0
  have hcomponent := χ'.toOpenPartialHomeomorph.closedBall_image_eq_connectedComponentIn_superlevel
    hr (isCompact_closedBall 0 r) hrs (by norm_num : (-1 : ℝ) < 0)
    (f := fun x => e x 2) (fun y hy => by
      change e (χ' y) 2 = e (χ' 0) 2 + (-1) / 2 * ‖y‖ ^ 2
      simpa only [show χ' 0 = p from hχ0] using (hnormal' y hy).1)
  change χ' '' closedBall 0 r = _ at hcomponent
  simp only [hχ0'] at hcomponent
  change χ' '' closedBall 0 r =
    connectedComponentIn {x | e p 2 + (-1) / 2 * r ^ 2 ≤ e x 2} p at hcomponent
  refine ⟨hcomponent, ?_⟩
  rw [← hcomponent]
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨mem_image_of_mem χ' (sphere_subset_closedBall hy), ?_⟩
    change e (χ' y) 2 = _
    rw [(hnormal' y (hrs (sphere_subset_closedBall hy))).1,
      mem_sphere_zero_iff_norm.mp hy]
  · rintro x ⟨⟨y, hy, rfl⟩, hlevel⟩
    refine ⟨y, ?_, rfl⟩
    rw [mem_sphere_zero_iff_norm]
    apply (sq_eq_sq₀ (norm_nonneg y) hr).mp
    have hn := (hnormal' y (hrs hy)).1
    change e (χ' y) 2 = _ at hlevel
    nlinarith

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapSaddleIsotopy.lean ======
section


open Set Metric Filter Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_height_level_isotopy_saddle_cap_normal_form
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p : SphereTwo} (hnd : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hmax : IsLocalMax (fun x => e x 2) p)
    (B₀ : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : ℝ × ℝ → SphereTwo} {Uβ : Set (ℝ × ℝ)}
    (hUβ : IsOpen Uβ) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β Uβ)
    {c₀ s : ℝ} (hgraphβ : ∀ z ∈ Uβ,
      EuclideanSpace.equivProdLast 2 (e (β z)) =
        (B₀ z, c₀ + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    {a : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKUβ : K ⊆ Uβ)
    (hKreg : ∀ z ∈ K, (1 - z.1 ^ 2) * z.2 ≠ 0)
    (hKlevel : ∀ z ∈ K, c₀ + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = a)
    (ha : a < e p 2)
    (hregular : ∀ x, e x 2 ∈ Ico a (e p 2) →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) :
    ∃ r : ℝ, 0 < r ∧ a < e p 2 - r ^ 2 / 2 ∧
      ∃ A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
        (∀ z, (A z).2 = z.2) ∧
        (∃ R τ : ℝ, r < R ∧ 0 < τ ∧ r ^ 2 / 2 < τ ∧
          ((closedBall 0 R ×ˢ closedBall (e p 2) τ) ∩
              range (fun x => A.symm (EuclideanSpace.equivProdLast 2 (e x)))) =
            (fun y => (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 R) ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) ''
            connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
          (fun y => A (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        ∃ Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 z.2) ∧
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ z.1).symm z.2) ∧
          Φ a = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
          (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
            Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
              {x | e x 2 = a}) =
              (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) ∧
          (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
            ((fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ∩
                ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) =
              (fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                (A (y, e p 2 - r ^ 2 / 2)).1)) '' sphere 0 r) ∧
          (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsCompact S ∧ ∀ t : ℝ,
            EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ) ∧
          (∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧
            ∀ t ∈ Icc (a - δ₀) (a + δ₀), ∀ z ∈ cthickening ε K,
              Φ t (B₀ z) = B₀ (saddleBandCurve z (t - a))) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, r < R ∧
            ∀ t ∈ Icc (e p 2 - r ^ 2 / 2 - δ) (e p 2 - r ^ 2 / 2 + δ),
              ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
                Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm (A (x, e p 2 - r ^ 2 / 2)).1) =
                  (A (quadraticLevelScaling (e p 2 - r ^ 2 / 2) (e p 2) x t, t)).1 := by
  obtain ⟨R₀, hR₀, τ, hτ, χ, B, hsource, hχ0, hB, hnormal, hgraph, hcap⟩ :=
    exists_global_height_preserving_local_maximum_cap he hnd hmax
  let c := e p 2
  let r := min (R₀ / 4) (min (Real.sqrt τ / 2) (Real.sqrt (c - a) / 4))
  have hca : 0 < c - a := sub_pos.mpr ha
  have hr : 0 < r := lt_min (by positivity)
    (lt_min (half_pos (Real.sqrt_pos.mpr hτ)) (by positivity : 0 < Real.sqrt (c - a) / 4))
  have hrR : r ≤ R₀ / 4 := min_le_left _ _
  have hrτ : r ≤ Real.sqrt τ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hra : r ≤ Real.sqrt (c - a) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hrτsq : r ^ 2 ≤ τ / 4 := by
    have hsq := (sq_le_sq₀ hr.le (by positivity : 0 ≤ Real.sqrt τ / 2)).mpr hrτ
    nlinarith [Real.sq_sqrt hτ.le]
  have hrasq : r ^ 2 ≤ (c - a) / 16 := by
    have hsq := (sq_le_sq₀ hr.le (by positivity : 0 ≤ Real.sqrt (c - a) / 4)).mpr hra
    nlinarith [Real.sq_sqrt hca.le]
  let b := c - r ^ 2 / 2
  have hab : a < b := by dsimp [b]; nlinarith
  have hbc : b < c := by dsimp [b]; nlinarith [sq_pos_of_pos hr]
  let δ := r ^ 2 / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδr : δ = r ^ 2 / 32 := rfl
  have hbcδ : b + δ < c := by dsimp [b]; nlinarith [sq_pos_of_pos hr]
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let A := L.symm.toDiffeomorph.trans (B.trans L.toDiffeomorph)
  have hA (z : EuclideanSpace ℝ (Fin 2) × ℝ) : (A z).2 = z.2 :=
    (hB (L.symm z)).trans (EuclideanSpace.equivProdLast_symm_last 2 z)
  have hn (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ χ.source) :
      L (e (χ y)) = A (y, c + (-1) / 2 * ‖y‖ ^ 2) :=
    congrArg L (hnormal y hy).2.symm
  have hAinv (x : SphereTwo) : A.symm (L (e x)) = L (B.symm (e x)) := by
    change L (B.symm (L.symm (L (e x)))) = _
    rw [L.symm_apply_apply]
  have hnormalbox : ((closedBall 0 R₀ ×ˢ closedBall c τ) ∩
      range (fun x => A.symm (L (e x)))) =
        (fun y => (y, c + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 R₀ := by
    simpa only [hAinv] using hgraph
  have hrR₀ : r < R₀ := by linarith
  have hrτ₀ : r ^ 2 / 2 < τ := by linarith
  let C : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 (2 * r) \ ball 0 (r / 2)
  have hC : IsCompact C := (isCompact_closedBall 0 (2 * r)).diff isOpen_ball
  have hCχ : C ⊆ χ.source \ {0} := by
    intro x hx
    refine ⟨hsource ((closedBall_subset_closedBall (by linarith : 2 * r ≤ R₀)) hx.1), ?_⟩
    rintro rfl
    exact hx.2 (mem_ball_self (half_pos hr))
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  have hstrip : IsCompact ((fun x => e x 2) ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage hf.continuous).isCompact
  have hreg (x : SphereTwo) (hx : e x 2 ∈ Icc a b) :
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x :=
    hregular x ⟨hx.1, hx.2.trans_lt hbc⟩
  have hC₀ : IsCompact (β '' K) := hK.image_of_continuousOn
    (hβ.continuousOn.mono hKUβ)
  have hC₁ : IsCompact (χ '' C) := hC.image_of_continuousOn
    (χ.contMDiffOn.continuousOn.mono (fun _ hx => (hCχ hx).1))
  have hβlevel (z : ℝ × ℝ) (hz : z ∈ K) : e (β z) 2 = a :=
    (congrArg Prod.snd (hgraphβ z (hKUβ hz))).trans (hKlevel z hz)
  obtain ⟨F, hF, _, hFa, hFlevels, O₀, O₁, hO₀, hO₁, hC₀O, hC₁O,
      hO₀U, hO₁U, hv₀, hv₁⟩ :=
    exists_diffeomorph_family_level_transport_saddle_quadratic_velocity
      (e := fun x => L (e x)) (a := a) (b := b) (r := (a + c) / 2)
      (by simp) (L.contDiff.contMDiff.comp he.contMDiff)
      B₀ hUβ hβ hgraphβ χ A hA (by norm_num : (-1 : ℝ) ≠ 0) hn hstrip hreg
      hC₀ hC₁
      (by rintro x ⟨z, hz, rfl⟩; exact ⟨z, ⟨hKUβ hz, hKreg z hz⟩, rfl⟩)
      (image_mono hCχ)
      (by rintro x ⟨z, hz, rfl⟩; change e (β z) 2 < (a + c) / 2; rw [hβlevel z hz]; linarith)
      (by
        rintro x ⟨z, hz, rfl⟩
        rw [hn z (hCχ hz).1, hA]
        have hnorm := mem_closedBall_zero_iff.mp hz.1
        have hnormsq := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ 2 * r)).mpr hnorm
        nlinarith)
  have hra (x : SphereTwo) (hx : e x 2 = a) :
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => e y 2) x ≠ 0 :=
    hregular x ⟨hx.ge, hx ▸ ha⟩
  obtain ⟨Cs, Ms, hinc, _, _, _⟩ := exists_height_level_manifold he a hra
  let _ := Cs
  let _ := Ms
  let T := {x : SphereTwo // e x 2 = a}
  let : CompactSpace T := isCompact_iff_compactSpace.mp
    (isClosed_eq hf.continuous continuous_const).isCompact
  let G : ℝ × T → EuclideanSpace ℝ (Fin 2) × ℝ := fun z => L (e (F z.1 z.2.val))
  let J : ℝ × T → EuclideanSpace ℝ (Fin 2) := fun z => (G z).1
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MorseModel 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ G :=
    L.contDiff.contMDiff.comp (he.contMDiff.comp (hF.comp (contMDiff_fst.prodMk
      (hinc.contMDiff.comp contMDiff_snd))))
  have hJ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, MorseModel 1)) (𝓡 2) ∞ J :=
    contDiff_fst.contMDiff.comp hG
  have hGemb (t : ℝ) : IsSmoothEmbedding 𝓘(ℝ, MorseModel 1)
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞ (fun x => G (t, x)) := by
    have hD := DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_isLocalDiffeomorph_of_injective
      (F t).isLocalDiffeomorph (F t).injective
    exact (he.comp (hD.comp hinc (by simp)) (by simp)).continuousLinearEquiv_comp L
  have hheight (t : ℝ) (ht : t ∈ Icc a b) (x : T) : (G (t, x)).2 = t :=
    (hFlevels t ht).1.subset ⟨x.val, x.property, rfl⟩
  have hJemb (t : ℝ) (ht : t ∈ Icc a b) :
      IsSmoothEmbedding 𝓘(ℝ, MorseModel 1) (𝓡 2) ∞ (fun x => J (t, x)) :=
    (hGemb t).fst_of_snd_eq_const (by simp) (hheight t ht)
  let U : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {z | z.1 ∈ Ioo (b - 2 * δ) (b + 2 * δ) ∧
      (A.symm (z.2, z.1)).1 ∈ ball 0 (2 * r)}
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_ball.preimage (A.symm.contMDiff.continuous.comp
      (continuous_snd.prodMk continuous_fst)).fst)
  have hUc (z : ℝ × EuclideanSpace ℝ (Fin 2)) (hz : z ∈ U) : z.1 ≠ c := by
    have hz' := hz.1.2
    dsimp [b] at hz'
    nlinarith [sq_pos_of_pos hr]
  have hJU (t : ℝ) (ht : t ∈ Icc a b) (x : T) (hx : (t, J (t, x)) ∈ U) :
      F t x.val ∈ χ '' C := by
    let y := (A.symm (J (t, x), t)).1
    have hy : y ∈ ball 0 (2 * r) := hx.2
    have hcoord : A.symm (G (t, x)) = (y, t) := by
      have hGJ : G (t, x) = (J (t, x), t) := Prod.ext rfl (hheight t ht x)
      rw [hGJ]
      refine Prod.ext ?_ ?_
      · rfl
      change (A.symm (J (t, x), t)).2 = t
      rw [← hA (A.symm (J (t, x), t)), A.apply_symm_apply]
    have hcoord' : L (B.symm (e (F t x.val))) = (y, t) :=
      (hAinv (F t x.val)).symm.trans hcoord
    have hytarget : (y, t) ∈
        (closedBall 0 R₀ ×ˢ closedBall c τ) ∩
          range (fun x => L (B.symm (e x))) := by
      refine ⟨⟨?_, ?_⟩, ⟨F t x.val, hcoord'⟩⟩
      · exact (closedBall_subset_closedBall (by linarith : 2 * r ≤ R₀))
          (ball_subset_closedBall hy)
      · rw [mem_closedBall, Real.dist_eq, abs_le]
        have htlo := hx.1.1
        have hthi := hx.1.2
        dsimp [b] at htlo hthi
        constructor <;> nlinarith
    obtain ⟨w, hw, hwyt⟩ := hgraph.subset hytarget
    have hwy : w = y := congrArg Prod.fst hwyt
    subst w
    have hqyt : c + (-1) / 2 * ‖y‖ ^ 2 = t := congrArg Prod.snd hwyt
    have hysource : y ∈ χ.source := hsource hw
    have hχy : χ y = F t x.val := by
      apply he.isEmbedding.injective
      apply L.injective
      rw [hn y hysource, hqyt, ← hcoord]
      exact A.apply_symm_apply _
    refine ⟨y, ⟨ball_subset_closedBall hy, ?_⟩, hχy⟩
    rw [mem_ball_zero_iff]
    intro hsmall
    have hsq := (sq_lt_sq₀ (norm_nonneg y) (half_pos hr).le).mpr hsmall
    have htupper := hx.1.2
    dsimp [b] at htupper
    nlinarith
  have hvJ (t : ℝ) (ht : t ∈ Icc a b) (x : T) (hx : (t, J (t, x)) ∈ U) :
      HasDerivWithinAt (fun s => J (s, x))
        (A.quadraticFiberVectorField c (t, J (t, x))) (Icc a b) t :=
    (hv₁ t x.val (hheight t ht x) (hC₁O (hJU t ht x hx))).hasDerivWithinAt
  have hKU (t : ℝ) (ht : t ∈ Icc (b - δ) (b + δ))
      (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ closedBall 0 (3 * r / 2)) :
      (t, (A (quadraticLevelScaling b c x t, t)).1) ∈ U := by
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    have hpair : ((A (quadraticLevelScaling b c x t, t)).1, t) =
        A (quadraticLevelScaling b c x t, t) :=
      Prod.ext rfl (hA (quadraticLevelScaling b c x t, t)).symm
    rw [hpair, A.symm_apply_apply, mem_ball_zero_iff]
    have hpos : 0 < (t - c) / (b - c) :=
      div_pos_of_neg_of_neg (by dsimp [b] at ht; nlinarith [ht.2, sq_pos_of_pos hr])
        (sub_neg.mpr hbc)
    have hratio : (t - c) / (b - c) < 3 / 2 := by
      rw [div_lt_iff_of_neg (sub_neg.mpr hbc)]
      dsimp [b] at *
      nlinarith [ht.1, sq_pos_of_pos hr]
    have hnorm : ‖x‖ ^ 2 ≤ (3 * r / 2) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg x) (by positivity)).mpr (mem_closedBall_zero_iff.mp hx)
    have hscale := norm_sq_quadraticLevelScaling b c x hpos.le
    have hbound := mul_le_mul_of_nonneg_left hnorm hpos.le
    have hbound' := mul_lt_mul_of_pos_right hratio (sq_pos_of_pos (by positivity : 0 < 3 * r / 2))
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * r)).mp
    nlinarith
  have hLe : Topology.IsInducing (fun x => L (e x)) :=
    L.toHomeomorph.isEmbedding.isInducing.comp he.isEmbedding.isInducing
  obtain ⟨V₀, hV₀, hpreV₀⟩ := hLe.isOpen_iff.mp hO₀
  let U₀ : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {z | (z.2, z.1) ∈ V₀ ∧
      (1 - (B₀.symm z.2).1 ^ 2) * (B₀.symm z.2).2 ≠ 0 ∧ z.1 < (a + c) / 2}
  have hU₀ : IsOpen U₀ :=
    (hV₀.preimage (continuous_snd.prodMk continuous_fst)).inter
      ((isOpen_ne_fun ((continuous_const.sub
        ((B₀.symm.continuous.comp continuous_snd).fst.pow 2)).mul
          (B₀.symm.continuous.comp continuous_snd).snd) continuous_const).inter
            (isOpen_Iio.preimage continuous_fst))
  have hKU₀ (z : ℝ × ℝ) (hz : z ∈ K) : (a, B₀ z) ∈ U₀ := by
    refine ⟨?_, ?_, by linarith⟩
    · have hx : β z ∈ (fun x => L (e x)) ⁻¹' V₀ :=
        hpreV₀.symm ▸ hC₀O (mem_image_of_mem _ hz)
      change L (e (β z)) ∈ V₀ at hx
      rw [hgraphβ z (hKUβ hz), hKlevel z hz] at hx
      exact hx
    · simpa only [B₀.symm_apply_apply] using hKreg z hz
  have hvJ₀ (t : ℝ) (ht : t ∈ Icc a b) (x : T) (hx : (t, J (t, x)) ∈ U₀) :
      HasDerivWithinAt (fun s => J (s, x))
        (B₀.saddleFiberVectorField (J (t, x))) (Icc a b) t := by
    apply (hv₀ t x.val ?_).hasDerivWithinAt
    rw [← hpreV₀]
    change G (t, x) ∈ V₀
    have hGJ : G (t, x) = (J (t, x), t) := Prod.ext rfl (hheight t ht x)
    rw [hGJ]
    exact hx.1
  have hdisj : Disjoint U₀ U := by
    rw [disjoint_left]
    intro z hz₀ hz₁
    have hlo := hz₁.1.1
    have hhi := hz₀.2.2
    dsimp [b] at hlo
    nlinarith
  obtain ⟨Φ, hΦ, hΦinv, hΦa, hΦJ, hΦsaddle, hΦcap, hsupport⟩ :=
    exists_contDiff_compact_ambient_isotopy_eqOn_saddle_quadratic_models hab hδ
      (by
        intro t ht
        exact div_pos_of_neg_of_neg (sub_neg.mpr (ht.2.trans_lt hbcδ)) (sub_neg.mpr hbc))
      hJ.contMDiffOn hJemb B₀ A hA hU₀ hU hdisj (fun _ hz => hz.2.1) hUc
      hvJ₀ hvJ hK hKU₀ (isCompact_closedBall 0 (3 * r / 2)) hKU
  have hrange (t : ℝ) (ht : t ∈ Icc a b) :
      range (fun x : T => J (t, x)) =
        (fun x => (L (e x)).1) '' {x | e x 2 = t} := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨F t x.val, (hFlevels t ht).1.subset ⟨x.val, x.property, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := (hFlevels t ht).1.symm.subset hx
      exact ⟨⟨y, hy⟩, congrArg (fun z => (L (e z)).1) hyx⟩
  have hlevels (t : ℝ) (ht : t ∈ Icc a b) :
      Φ t '' ((fun x => (L (e x)).1) '' {x | e x 2 = a}) =
        (fun x => (L (e x)).1) '' {x | e x 2 = t} := by
    rw [← hrange a ⟨le_rfl, hab.le⟩, ← range_comp]
    exact (congrArg range (funext (hΦJ t ht))).trans (hrange t ht)
  have hbase : ((fun y => (A (y, b)).1) '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ∩
      ((fun x => (L (e x)).1) '' {x | e x 2 = b}) =
        (fun y => (A (y, b)).1) '' sphere 0 r := by
    have heqb : c + (-1 : ℝ) / 2 * r ^ 2 = b := by dsimp [b]; ring
    have hbτ : c + (-1 : ℝ) / 2 * r ^ 2 ∈ closedBall c τ := by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> nlinarith only [hrτsq, hτ, sq_nonneg r]
    have hh := Equiv.image_closedBall_inter_image_level_eq_of_quadratic_graph
      (fun x => L (e x)) A.toEquiv hA (by norm_num : (-1 : ℝ) ≠ 0)
      hr.le hrR₀.le hbτ hnormalbox
    simpa only [heqb, Diffeomorph.coe_toEquiv, L, EuclideanSpace.equivProdLast_snd,
      show (Fin.last 2 : Fin 3) = 2 by decide] using hh
  have hseparation (t : ℝ) (ht : t ∈ Icc a b) :
      ((fun y => Φ t ((Φ b).symm (A (y, b)).1)) '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ∩
          ((fun x => (L (e x)).1) '' {x | e x 2 = t}) =
        (fun y => Φ t ((Φ b).symm (A (y, b)).1)) '' sphere 0 r := by
    let Q : (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)) := (Φ b).symm.trans (Φ t)
    have hpre : (Φ b).symm '' ((fun x => (L (e x)).1) '' {x | e x 2 = b}) =
        (fun x => (L (e x)).1) '' {x | e x 2 = a} := by
      rw [← hlevels b ⟨hab.le, le_rfl⟩, image_image]
      simp only [(Φ b).symm_apply_apply, image_id']
    have hQlevel : Q '' ((fun x => (L (e x)).1) '' {x | e x 2 = b}) =
        (fun x => (L (e x)).1) '' {x | e x 2 = t} := by
      change ((Φ t) ∘ (Φ b).symm) '' _ = _
      rw [image_comp, hpre, hlevels t ht]
    have hQbase := congrArg (Q '' ·) hbase
    rw [image_inter (show Function.Injective (fun x => Q x) from Q.injective),
      hQlevel, image_image, image_image] at hQbase
    exact hQbase
  refine ⟨r, hr, hab, A, hA, ⟨R₀, τ, hrR₀, hτ, hrτ₀, hnormalbox⟩, ?_, Φ, hΦ, hΦinv, hΦa, hlevels, hseparation, hsupport, hΦsaddle,
    δ, hδ, 3 * r / 2, by linarith, hΦcap⟩
  · have hcut : c + (-1) / 2 * r ^ 2 = c - r ^ 2 / 2 := by ring
    have hcapr := (hcap r hr.le (by linarith)).1
    rw [hcut] at hcapr
    rw [← hcapr, image_image]
    apply image_congr
    intro y hy
    exact hn y (hsource ((closedBall_subset_closedBall (by linarith : r ≤ R₀)) hy))

theorem exists_height_level_isotopy_eqOn_saddle_and_local_maximum_neighborhoods
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p : SphereTwo} (hnd : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hmax : IsLocalMax (fun x => e x 2) p)
    (B₀ : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : ℝ × ℝ → SphereTwo} {Uβ : Set (ℝ × ℝ)}
    (hUβ : IsOpen Uβ) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β Uβ)
    {c₀ s : ℝ} (hgraphβ : ∀ z ∈ Uβ,
      EuclideanSpace.equivProdLast 2 (e (β z)) =
        (B₀ z, c₀ + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    {a : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKUβ : K ⊆ Uβ)
    (hKreg : ∀ z ∈ K, (1 - z.1 ^ 2) * z.2 ≠ 0)
    (hKlevel : ∀ z ∈ K, c₀ + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = a)
    (ha : a < e p 2)
    (hregular : ∀ x, e x 2 ∈ Ico a (e p 2) →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) :
    ∃ r : ℝ, 0 < r ∧ a < e p 2 - r ^ 2 / 2 ∧
      ∃ A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
        (∀ z, (A z).2 = z.2) ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) ''
            connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
          (fun y => A (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        ∃ Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 z.2) ∧
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ z.1).symm z.2) ∧
          Φ a = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
          (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
            Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
              {x | e x 2 = a}) =
              (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) ∧
          (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
            ((fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ∩
                ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) =
              (fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                (A (y, e p 2 - r ^ 2 / 2)).1)) '' sphere 0 r) ∧
          (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsCompact S ∧ ∀ t : ℝ,
            EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ) ∧
          (∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧
            ∀ t ∈ Icc (a - δ₀) (a + δ₀), ∀ z ∈ cthickening ε K,
              Φ t (B₀ z) = B₀ (saddleBandCurve z (t - a))) ∧
          ∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, r < R ∧
            ∀ t ∈ Icc (e p 2 - r ^ 2 / 2 - δ) (e p 2 - r ^ 2 / 2 + δ),
              ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
                Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm (A (x, e p 2 - r ^ 2 / 2)).1) =
                  (A (quadraticLevelScaling (e p 2 - r ^ 2 / 2) (e p 2) x t, t)).1 := by
  obtain ⟨r, hr, hab, A, hA, _, hcap, Φ, hΦ, hΦinv, hΦa, hlevels, hseparation,
      hsupport, hsaddle, hmodel⟩ :=
    exists_height_level_isotopy_saddle_cap_normal_form he hnd hmax B₀ hUβ hβ hgraphβ
      hK hKUβ hKreg hKlevel ha hregular
  exact ⟨r, hr, hab, A, hA, hcap, Φ, hΦ, hΦinv, hΦa, hlevels, hseparation,
    hsupport, hsaddle, hmodel⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapSaddleIsotopy.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapRegion.lean ======
section


open Set Metric

namespace DifferentialGeometry.Topology.SphereSeparation

def heightCapRegion {E : Type*} [NormedAddCommGroup E]
    (G : ℝ → E → E) (A : E × ℝ → E × ℝ) (a b c r : ℝ) : Set (E × ℝ) :=
  (fun p : E × ℝ => (G p.2 p.1, p.2)) '' (closedBall 0 r ×ˢ Icc a b) ∪
    A '' {p | p.1 ∈ closedBall 0 r ∧ p.2 ∈ Icc b (c - ‖p.1‖ ^ 2 / 2)}

theorem heightCapRegion_eq_of_image_closedBall_eq
    {E : Type*} [NormedAddCommGroup E] {G H : ℝ → E → E}
    {A : E × ℝ → E × ℝ} {a b c r : ℝ}
    (himage : ∀ t ∈ Icc a b, G t '' closedBall 0 r = H t '' closedBall 0 r) :
    heightCapRegion G A a b c r = heightCapRegion H A a b c r := by
  unfold heightCapRegion
  congr 1
  ext z
  constructor
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    obtain ⟨x, hx, hxy⟩ := (himage t ht).subset ⟨y, hy, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, Prod.ext hxy rfl⟩
  · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
    obtain ⟨x, hx, hxy⟩ := (himage t ht).symm.subset ⟨y, hy, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, Prod.ext hxy rfl⟩

theorem isCompact_heightCapRegion {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {G : ℝ → E → E} {A : E × ℝ → E × ℝ} (a b c r : ℝ)
    (hG : ContinuousOn (fun p : E × ℝ => G p.2 p.1) (closedBall 0 r ×ˢ Icc a b))
    (hA : ContinuousOn A
      {p | p.1 ∈ closedBall 0 r ∧ p.2 ∈ Icc b (c - ‖p.1‖ ^ 2 / 2)}) :
    IsCompact (heightCapRegion G A a b c r) := by
  apply IsCompact.union
  · exact (isCompact_closedBall 0 r |>.prod isCompact_Icc).image_of_continuousOn
      (hG.prodMk continuous_snd.continuousOn)
  · have hclosed : IsClosed {p : E × ℝ |
        p.1 ∈ closedBall 0 r ∧ p.2 ∈ Icc b (c - ‖p.1‖ ^ 2 / 2)} :=
      (isClosed_closedBall.preimage continuous_fst).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd
            (continuous_const.sub ((continuous_fst.norm.pow 2).div_const 2))))
    have hsub : {p : E × ℝ | p.1 ∈ closedBall 0 r ∧ p.2 ∈ Icc b (c - ‖p.1‖ ^ 2 / 2)} ⊆
        closedBall 0 r ×ˢ Icc b c := by
      intro p hp
      exact ⟨hp.1, hp.2.1, hp.2.2.trans (by linarith [sq_nonneg ‖p.1‖])⟩
    exact IsCompact.image_of_continuousOn
      ((isCompact_closedBall 0 r |>.prod isCompact_Icc).of_isClosed_subset hclosed hsub) hA

private theorem image_cylinder_inter_range {M E : Type*} [NormedAddCommGroup E]
    (f : M → E × ℝ) (G : ℝ → E → E) {a b r : ℝ}
    (hlevels : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        G t '' sphere 0 r) :
      ((fun p : E × ℝ => (G p.2 p.1, p.2)) '' (closedBall 0 r ×ˢ Icc a b)) ∩ range f =
        (fun p : E × ℝ => (G p.2 p.1, p.2)) '' (sphere 0 r ×ˢ Icc a b) :=
  Set.image_prod_inter_range f G hlevels

private theorem image_quadratic_cap_inter_range {M E : Type*} [NormedAddCommGroup E]
    (f : M → E × ℝ) (A : (E × ℝ) ≃ (E × ℝ))
    {b c r R τ : ℝ} (hb : b = c - r ^ 2 / 2) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hrτ : r ^ 2 / 2 ≤ τ)
    (hgraph : (closedBall 0 R ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) =
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R) :
      (A '' {p : E × ℝ | p.1 ∈ closedBall 0 r ∧ p.2 ∈ Icc b (c - ‖p.1‖ ^ 2 / 2)}) ∩ range f =
        (fun y => A (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 r := by
  apply Subset.antisymm
  · rintro z ⟨⟨p, hp, rfl⟩, x, hx⟩
    have hpτ : p.2 ∈ closedBall c τ := by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      have hlo := hp.2.1
      rw [hb] at hlo
      constructor <;> linarith [hp.2.2, sq_nonneg ‖p.1‖]
    have hmem : p ∈ (closedBall 0 R ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) :=
      ⟨⟨(closedBall_subset_closedBall hrR) hp.1, hpτ⟩,
        x, by simp only [Function.comp_def, hx, A.symm_apply_apply]⟩
    obtain ⟨y, _, hyp⟩ := hgraph.subset hmem
    have hy : y ∈ closedBall (0 : E) r := by
      rw [show y = p.1 from congrArg Prod.fst hyp]
      exact hp.1
    exact ⟨y, hy, congrArg A hyp⟩
  · rintro z ⟨y, hy, rfl⟩
    have hyq : b ≤ c - ‖y‖ ^ 2 / 2 := by
      have hn := mem_closedBall_zero_iff.mp hy
      have hsq := (sq_le_sq₀ (norm_nonneg y) hr).mpr hn
      rw [hb]
      linarith
    have hmem := hgraph.symm.subset (mem_image_of_mem
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) ((closedBall_subset_closedBall hrR) hy))
    obtain ⟨x, hx⟩ := hmem.2
    have hf : f x = A (y, c - ‖y‖ ^ 2 / 2) := by
      have h := congrArg A hx
      simpa only [Function.comp_def, A.apply_symm_apply] using h
    exact ⟨mem_image_of_mem A ⟨hy, hyq, le_rfl⟩, x, hf⟩

theorem heightCapRegion_inter_range {M E : Type*} [NormedAddCommGroup E]
    (f : M → E × ℝ) (G : ℝ → E → E) (A : (E × ℝ) ≃ (E × ℝ))
    {a b c r R τ : ℝ} (hb : b = c - r ^ 2 / 2) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hrτ : r ^ 2 / 2 ≤ τ)
    (hgraph : (closedBall 0 R ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) =
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R)
    (hlevels : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        G t '' sphere 0 r) :
    heightCapRegion G A a b c r ∩ range f =
      (fun p : E × ℝ => (G p.2 p.1, p.2)) '' (sphere 0 r ×ˢ Icc a b) ∪
        (fun y => A (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 r := by
  rw [heightCapRegion, union_inter_distrib_right,
    image_cylinder_inter_range f G hlevels,
    image_quadratic_cap_inter_range f A hb hr hrR hrτ hgraph]

theorem heightCapRegion_sdiff_range {M E : Type*} [NormedAddCommGroup E]
    (f : M → E × ℝ) (G : ℝ → E → E) (A : (E × ℝ) ≃ (E × ℝ))
    {a b c r R τ : ℝ} (hb : b = c - r ^ 2 / 2) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hrτ : r ^ 2 / 2 ≤ τ)
    (hgraph : (closedBall 0 R ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) =
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R)
    (hlevels : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        G t '' sphere 0 r)
    (hG : ∀ t ∈ Icc a b, InjOn (G t) (closedBall 0 r)) :
    heightCapRegion G A a b c r \ range f =
      (fun p : E × ℝ => (G p.2 p.1, p.2)) '' (ball 0 r ×ˢ Icc a b) ∪
        A '' {p | p.1 ∈ closedBall 0 r ∧ b ≤ p.2 ∧ p.2 < c - ‖p.1‖ ^ 2 / 2} := by
  have hcyl := image_cylinder_inter_range f G hlevels
  have hcap := image_quadratic_cap_inter_range f A hb hr hrR hrτ hgraph
  rw [heightCapRegion, union_sdiff_distrib]
  congr 1
  · apply Subset.antisymm
    · rintro z ⟨⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩, hz⟩
      refine ⟨(y, t), ⟨?_, ht⟩, rfl⟩
      rw [← closedBall_sdiff_sphere]
      refine ⟨hy, fun hys => hz ?_⟩
      exact (hcyl.symm.subset (mem_image_of_mem _ ⟨hys, ht⟩)).2
    · rintro z ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨ball_subset_closedBall hy, ht⟩, fun hz => ?_⟩
      obtain ⟨⟨w, u⟩, ⟨hw, _⟩, hwt⟩ := hcyl.subset
        ⟨mem_image_of_mem _ ⟨ball_subset_closedBall hy, ht⟩, hz⟩
      have hut : u = t := congrArg Prod.snd hwt
      subst u
      have hwy : w = y := hG t ht (sphere_subset_closedBall hw)
        (ball_subset_closedBall hy) (congrArg Prod.fst hwt)
      exact disjoint_left.mp sphere_disjoint_ball (hwy ▸ hw) hy
  · apply Subset.antisymm
    · rintro z ⟨⟨p, hp, rfl⟩, hz⟩
      refine ⟨p, ⟨hp.1, hp.2.1, lt_of_le_of_ne hp.2.2 ?_⟩, rfl⟩
      intro heq
      apply hz
      exact (hcap.symm.subset ⟨p.1, hp.1,
        congrArg A (show (p.1, c - ‖p.1‖ ^ 2 / 2) = p from Prod.ext rfl heq.symm)⟩).2
    · rintro z ⟨p, hp, rfl⟩
      refine ⟨mem_image_of_mem _ ⟨hp.1, hp.2.1, hp.2.2.le⟩, fun hz => ?_⟩
      obtain ⟨y, _, hyp⟩ := hcap.subset
        ⟨mem_image_of_mem _ ⟨hp.1, hp.2.1, hp.2.2.le⟩, hz⟩
      have hyp' := A.injective hyp
      have hy : y = p.1 := congrArg Prod.fst hyp'
      have ht := congrArg Prod.snd hyp'
      rw [hy] at ht
      exact hp.2.2.ne ht.symm

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapRegion.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/HeightCapChart.lean ======
section


open Set Metric Manifold
open Schoenflies (Plane)
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Analysis.ODE

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_diffeomorph_heightCapRegion
    {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : M → E × ℝ) (G : ℝ → E ≃ₘ[ℝ] E)
    (hG : ContDiff ℝ ∞ (fun z : ℝ × E => G z.1 z.2))
    (hGi : ContDiff ℝ ∞ (fun z : ℝ × E => (G z.1).symm z.2))
    (A : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hA : ∀ p, (A p).2 = p.2)
    {a b c r R R₀ τ δ : ℝ} (hab : a ≤ b) (hb : b = c - r ^ 2 / 2)
    (hr : 0 < r) (hrR : r < R) (hrR₀ : r ≤ R₀) (hrτ : r ^ 2 / 2 ≤ τ) (hδ : 0 < δ)
    (hmodel : ∀ t ∈ Icc (b - δ) (b + δ), ∀ x ∈ closedBall (0 : E) R,
      G t x = (A (quadraticLevelScaling b c x t, t)).1)
    (hgraph : (closedBall 0 R₀ ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) =
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R₀)
    (hlevels : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        G t '' sphere 0 r) :
    ∃ D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ), (∀ p, (D p).2 = p.2) ∧
      (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (G t x, t)) ∧
      (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : E) ρ, D (x, t) = A (x, t)) ∧
      D '' {p | a ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
        heightCapRegion (fun t => G t) A a b c r ∧
      heightCapRegion (fun t => G t) A a b c r ∩ range f =
        D '' {p | a ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} := by
  have hbc : b < c := by rw [hb]; nlinarith [sq_pos_of_pos hr]
  obtain ⟨D, hD, hlo, ρ, hrρ, hhi⟩ :=
    Diffeomorph.exists_diffeomorph_eqOn_quadratic_cap G hG hGi A hA hbc hδ hr.le hrR hmodel
  have hhi' (t : ℝ) (ht : b ≤ t) (x : E) (hx : x ∈ closedBall 0 r) : D (x, t) = A (x, t) :=
    hhi t ht x (closedBall_subset_ball hrρ hx)
  refine ⟨D, hD, hlo, ⟨ρ, hrρ, hhi⟩, ?_, ?_⟩
  · exact Function.image_paraboloid_cap_eq_union D A (fun t x => (G t x, t)) hr hab hb hlo hhi'
  · have hinter := heightCapRegion_inter_range f (fun t => G t) A.toEquiv
      hb hr.le hrR₀ hrτ hgraph hlevels
    simp only [Diffeomorph.coe_toEquiv] at hinter
    exact hinter.trans (Function.image_paraboloid_graph_eq_union D A
      (fun t x => (G t x, t)) hr hab hb hlo hhi').symm

theorem exists_diffeomorph_heightCapRegion_of_image_closedBall_eq
    {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : M → E × ℝ) (G H : ℝ → E ≃ₘ[ℝ] E)
    (hH : ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2))
    (hHi : ContDiff ℝ ∞ (fun z : ℝ × E => (H z.1).symm z.2))
    (A : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hA : ∀ p, (A p).2 = p.2)
    {a b c r R R₀ τ δ : ℝ} (hab : a ≤ b) (hb : b = c - r ^ 2 / 2)
    (hr : 0 < r) (hrR : r < R) (hrR₀ : r ≤ R₀) (hrτ : r ^ 2 / 2 ≤ τ) (hδ : 0 < δ)
    (hmodel : ∀ t ∈ Icc (b - δ) (b + δ), ∀ x ∈ closedBall (0 : E) R,
      G t x = (A (quadraticLevelScaling b c x t, t)).1)
    (hgraph : (closedBall 0 R₀ ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) =
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R₀)
    (hlevels : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        G t '' sphere 0 r)
    (himages : ∀ t ∈ Icc a b, H t '' closedBall 0 r = G t '' closedBall 0 r)
    (hupper : ∀ t ∈ Icc (b - δ) (b + δ), EqOn (H t) (G t) (closedBall 0 R)) :
    ∃ D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ), (∀ p, (D p).2 = p.2) ∧
      (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (H t x, t)) ∧
      (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : E) ρ, D (x, t) = A (x, t)) ∧
      D '' {p | a ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
        heightCapRegion (fun t => G t) A a b c r ∧
      heightCapRegion (fun t => G t) A a b c r ∩ range f =
        D '' {p | a ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} := by
  have hspheres (t : ℝ) (ht : t ∈ Icc a b) : H t '' sphere 0 r = G t '' sphere 0 r := by
    have hh := congrArg frontier (himages t ht)
    change frontier ((H t).toHomeomorph '' closedBall 0 r) =
      frontier ((G t).toHomeomorph '' closedBall 0 r) at hh
    rw [← (H t).toHomeomorph.image_frontier, ← (G t).toHomeomorph.image_frontier,
      frontier_closedBall _ hr.ne'] at hh
    exact hh
  have hcontact (t : ℝ) (ht : t ∈ Icc a b) :
      (H t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        H t '' sphere 0 r := by
    rw [himages t ht, hspheres t ht]
    exact hlevels t ht
  obtain ⟨D, hD, hlo, hhi, hregion, hinter⟩ :=
    exists_diffeomorph_heightCapRegion f H hH hHi A hA hab hb hr hrR hrR₀ hrτ hδ
      (fun t ht x hx => (hupper t ht hx).trans (hmodel t ht x hx)) hgraph hcontact
  have heq := heightCapRegion_eq_of_image_closedBall_eq (A := A) (c := c) himages
  rw [heq] at hregion hinter
  exact ⟨D, hD, hlo, hhi, hregion, hinter⟩

theorem exists_diffeomorph_heightCapRegion_eqOn_of_image_sphere_eq
    {M : Type*} (f : M → Plane × ℝ) (G P : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hG : ContDiff ℝ ∞ (fun z : ℝ × Plane => G z.1 z.2))
    (hGi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (G z.1).symm z.2))
    (hP : ContDiff ℝ ∞ (fun z : ℝ × Plane => P z.1 z.2))
    (hPi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (P z.1).symm z.2))
    (A : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (hA : ∀ p, (A p).2 = p.2)
    {a b c r R R₀ τ δ u v t₀ : ℝ}
    (hau : a ≤ u) (hut₀ : u < t₀) (ht₀v : t₀ < v) (hvb : v < b)
    (hb : b = c - r ^ 2 / 2) (hr : 0 < r) (hrR : r < R)
    (hrR₀ : r ≤ R₀) (hrτ : r ^ 2 / 2 ≤ τ) (hδ : 0 < δ)
    (hmodel : ∀ t ∈ Icc (b - δ) (b + δ), ∀ x ∈ closedBall (0 : Plane) R,
      G t x = (A (quadraticLevelScaling b c x t, t)).1)
    (hgraph : (closedBall 0 R₀ ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) =
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R₀)
    (hlevels : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        G t '' sphere 0 r)
    (hP₀ : P t₀ = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞)
    (hcircle : ∀ t ∈ Ioo u v, P t '' (G t₀ '' sphere 0 r) = G t '' sphere 0 r) :
    ∃ ε > 0, Ioo (t₀ - ε) (t₀ + ε) ⊆ Ioo a b ∧
      ∃ F : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => F z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (F z.1).symm z.2) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ x, F t x = P t (G t₀ x)) ∧
        EqOn F G (Ioo u v)ᶜ ∧
        (∀ t, F t '' closedBall 0 r = G t '' closedBall 0 r) ∧
      ∃ D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ p, (D p).2 = p.2) ∧
        (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (F t x, t)) ∧
        (∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), ∀ x,
          D (quadraticLevelScaling b c x t, t) = (P t (G t₀ x), t)) ∧
        (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : Plane) ρ, D (x, t) = A (x, t)) ∧
        D '' {p | a ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
          heightCapRegion (fun t => G t) A a b c r ∧
        heightCapRegion (fun t => G t) A a b c r ∩ range f =
          D '' {p | a ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} := by
  let Q (t : ℝ) := (G t₀).trans (P t)
  have hQ : ContDiff ℝ ∞ (fun z : ℝ × Plane => Q z.1 z.2) :=
    hP.comp (contDiff_fst.prodMk ((G t₀).contDiff.comp contDiff_snd))
  have hQi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (Q z.1).symm z.2) :=
    (G t₀).symm.contDiff.comp hPi
  have hQ₀ : Q t₀ = G t₀ := by
    ext x : 1
    change P t₀ (G t₀ x) = G t₀ x
    rw [hP₀]
    rfl
  have hQcircle (t : ℝ) (ht : t ∈ Ioo u v) : Q t '' sphere 0 r = G t '' sphere 0 r := by
    change (fun x => P t (G t₀ x)) '' sphere 0 r = _
    rw [← image_image]
    exact hcircle t ht
  have hQdisk (t : ℝ) (ht : t ∈ Ioo u v) :
      Q t '' closedBall 0 r = G t '' closedBall 0 r := by
    exact DifferentialGeometry.Topology.PlanarJordan.image_closedBall_eq_of_image_sphere_eq
      (Q t).toHomeomorph (G t).toHomeomorph 0 0 hr hr (hQcircle t ht)
  obtain ⟨ψ, ε, hε, _, _, hεsub, _, _, F, hF, hFi, _, hFQ, hFout, hFdisk⟩ :=
    Diffeomorph.exists_contDiff_family_eqOn_of_image_eq G Q hG hGi hQ hQi hut₀ ht₀v hQ₀ hQdisk
  have hεab : Ioo (t₀ - ε) (t₀ + ε) ⊆ Ioo a b := by
    intro t ht
    exact ⟨hau.trans_lt (hεsub ht).1, (hεsub ht).2.trans hvb⟩
  let δ₁ := min δ ((b - v) / 2)
  have hδ₁ : 0 < δ₁ := lt_min hδ (half_pos (sub_pos.mpr hvb))
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  have hδ₁v : δ₁ ≤ (b - v) / 2 := min_le_right _ _
  have hupper (t : ℝ) (ht : t ∈ Icc (b - δ₁) (b + δ₁)) : F t = G t := by
    apply hFout
    intro htuv
    linarith [ht.1, htuv.2]
  have hmodel₁ (t : ℝ) (ht : t ∈ Icc (b - δ₁) (b + δ₁))
      (x : Plane) (hx : x ∈ closedBall 0 R) :
      G t x = (A (quadraticLevelScaling b c x t, t)).1 :=
    hmodel t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
  obtain ⟨D, hD, hlo, hhi, hregion, hinter⟩ :=
    exists_diffeomorph_heightCapRegion_of_image_closedBall_eq f G F hF hFi A hA
      (hau.trans (hut₀.trans (ht₀v.trans hvb)).le) hb hr hrR hrR₀ hrτ hδ₁
      hmodel₁ hgraph hlevels (fun t _ => hFdisk t)
      (fun t ht x _ => congrArg (fun Z : Plane ≃ₘ[ℝ] Plane => Z x) (hupper t ht))
  refine ⟨ε, hε, hεab, F, hF, hFi, ?_, hFout, hFdisk, D, hD, hlo, ?_, hhi,
    hregion, hinter⟩
  · intro t ht x
    exact congrArg (fun Z : Plane ≃ₘ[ℝ] Plane => Z x) (hFQ ht)
  · intro t ht x
    rw [hlo t (hεab ht).2.le x, hFQ ht]
    rfl

theorem exists_height_cap_diffeomorph_and_level_isotopy
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    {p : SphereTwo} (hnd : IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) p)
    (hmax : IsLocalMax (fun x => e x 2) p)
    (B₀ : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : ℝ × ℝ → SphereTwo} {Uβ : Set (ℝ × ℝ)}
    (hUβ : IsOpen Uβ) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β Uβ)
    {c₀ s : ℝ} (hgraphβ : ∀ z ∈ Uβ,
      EuclideanSpace.equivProdLast 2 (e (β z)) =
        (B₀ z, c₀ + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    {a : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKUβ : K ⊆ Uβ)
    (hKreg : ∀ z ∈ K, (1 - z.1 ^ 2) * z.2 ≠ 0)
    (hKlevel : ∀ z ∈ K, c₀ + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2 = a)
    (ha : a < e p 2)
    (hregular : ∀ x, e x 2 ∈ Ico a (e p 2) →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) :
    ∃ r : ℝ, 0 < r ∧ a < e p 2 - r ^ 2 / 2 ∧
      ∃ A : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
        (∀ z, (A z).2 = z.2) ∧
        (∃ R τ : ℝ, r < R ∧ 0 < τ ∧ r ^ 2 / 2 < τ ∧
          ((closedBall 0 R ×ˢ closedBall (e p 2) τ) ∩
              range (fun x => A.symm (EuclideanSpace.equivProdLast 2 (e x)))) =
            (fun y => (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 R) ∧
        (EuclideanSpace.equivProdLast 2 ∘ e) ''
            connectedComponentIn {x | e p 2 - r ^ 2 / 2 ≤ e x 2} p =
          (fun y => A (y, e p 2 + (-1) / 2 * ‖y‖ ^ 2)) '' closedBall 0 r ∧
        ∃ Φ : ℝ → (EuclideanSpace ℝ (Fin 2)) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2)),
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 z.2) ∧
          ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (Φ z.1).symm z.2) ∧
          Φ a = Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞ ∧
          (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
            Φ t '' ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) ''
              {x | e x 2 = a}) =
              (fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) ∧
          (∀ t ∈ Icc a (e p 2 - r ^ 2 / 2),
            ((fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                (A (y, e p 2 - r ^ 2 / 2)).1)) '' closedBall 0 r) ∩
                ((fun x => (EuclideanSpace.equivProdLast 2 (e x)).1) '' {x | e x 2 = t}) =
              (fun y => Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm
                (A (y, e p 2 - r ^ 2 / 2)).1)) '' sphere 0 r) ∧
          (∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsCompact S ∧ ∀ t : ℝ,
            EqOn (Φ t) id Sᶜ ∧ EqOn (Φ t).symm id Sᶜ) ∧
          (∃ ε δ₀ : ℝ, 0 < ε ∧ 0 < δ₀ ∧
            ∀ t ∈ Icc (a - δ₀) (a + δ₀), ∀ z ∈ cthickening ε K,
              Φ t (B₀ z) = B₀ (saddleBandCurve z (t - a))) ∧
          (∃ δ : ℝ, 0 < δ ∧ ∃ R : ℝ, r < R ∧
            ∀ t ∈ Icc (e p 2 - r ^ 2 / 2 - δ) (e p 2 - r ^ 2 / 2 + δ),
              ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
                Φ t ((Φ (e p 2 - r ^ 2 / 2)).symm (A (x, e p 2 - r ^ 2 / 2)).1) =
                  (A (quadraticLevelScaling (e p 2 - r ^ 2 / 2) (e p 2) x t, t)).1) ∧
          let c := e p 2
          let b := c - r ^ 2 / 2
          let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
            fun t y => Φ t ((Φ b).symm (A (y, b)).1)
          ∃ D : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ[ℝ] (EuclideanSpace ℝ (Fin 2) × ℝ),
            (∀ z, (D z).2 = z.2) ∧
            (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (G t x, t)) ∧
            (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ρ,
              D (x, t) = A (x, t)) ∧
            D '' {z | a ≤ z.2 ∧ z.2 ≤ c - ‖z.1‖ ^ 2 / 2} = heightCapRegion G A a b c r ∧
            heightCapRegion G A a b c r ∩ range (EuclideanSpace.equivProdLast 2 ∘ e) =
              D '' {z | a ≤ z.2 ∧ z.2 = c - ‖z.1‖ ^ 2 / 2} := by
  obtain ⟨r, hr, hab, A, hA, hbox, hcap, Φ, hΦ, hΦi, hΦa, hlevels, hdisks,
      hsupport, hlower, hupper⟩ :=
    exists_height_level_isotopy_saddle_cap_normal_form he hnd hmax B₀ hUβ hβ hgraphβ
      hK hKUβ hKreg hKlevel ha hregular
  refine ⟨r, hr, hab, A, hA, hbox, hcap, Φ, hΦ, hΦi, hΦa, hlevels, hdisks,
    hsupport, hlower, hupper, ?_⟩
  let c := e p 2
  let b := c - r ^ 2 / 2
  let A' : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ),
      (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    { toEquiv := A.toEquiv
      contMDiff_toFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.contMDiff
      contMDiff_invFun := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.symm.contMDiff }
  let A_b := A'.restrictFiber hA b
  let G (t : ℝ) := A_b.trans ((Φ b).symm.trans (Φ t))
  have hG : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => G z.1 z.2) :=
    hΦ.comp (contDiff_fst.prodMk ((Φ b).symm.contDiff.comp (A_b.contDiff.comp contDiff_snd)))
  have hGi : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (G z.1).symm z.2) :=
    A_b.symm.contDiff.comp ((Φ b).contDiff.comp hΦi)
  obtain ⟨R₀, τ, hrR₀, _, hrτ, hnormal⟩ := hbox
  obtain ⟨δ, hδ, R, hrR, hmodel⟩ := hupper
  have hnormal' : (closedBall 0 R₀ ×ˢ closedBall c τ) ∩
      range (A.symm ∘ (EuclideanSpace.equivProdLast 2 ∘ e)) =
        (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R₀ := by
    simpa only [Function.comp_def, neg_div, one_div, neg_mul, one_mul,
      sub_eq_add_neg, div_eq_mul_inv, mul_comm] using hnormal
  have hGcoe (t : ℝ) : ⇑(G t) = fun y => Φ t ((Φ b).symm (A (y, b)).1) := rfl
  have hlevels' : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩
          ((fun x => ((EuclideanSpace.equivProdLast 2 ∘ e) x).1) ''
            {x | ((EuclideanSpace.equivProdLast 2 ∘ e) x).2 = t}) = G t '' sphere 0 r := by
    simpa only [hGcoe, Function.comp_def, EuclideanSpace.equivProdLast_snd,
      show (Fin.last 2 : Fin 3) = 2 by decide] using hdisks
  exact exists_diffeomorph_heightCapRegion (EuclideanSpace.equivProdLast 2 ∘ e) G hG hGi
    A hA hab.le rfl hr hrR hrR₀.le hrτ.le hδ hmodel hnormal' hlevels'

theorem exists_diffeomorph_eqOn_upper_half_space_of_level_family
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P F : ℝ → E ≃ₘ[ℝ] E)
    (hP : ContDiff ℝ ∞ (fun z : ℝ × E => P z.1 z.2))
    (hPi : ContDiff ℝ ∞ (fun z : ℝ × E => (P z.1).symm z.2))
    (hF : ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 z.2))
    (hFi : ContDiff ℝ ∞ (fun z : ℝ × E => (F z.1).symm z.2))
    (D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hD : ∀ p, (D p).2 = p.2)
    {b c d ε : ℝ} (hε : 0 < ε) (heq : EqOn P F (Ioo (d - ε) (d + ε)))
    (hmodel : ∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (F t x, t)) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => (H z.1).symm z.2) ∧
      EqOn H P (Iio (d + ε)) ∧ EqOn H F (Ioi (d - ε)) ∧
      ∃ D' : (E × ℝ) ≃ₘ[ℝ] (E × ℝ), (∀ p, (D' p).2 = p.2) ∧
        EqOn D' D {p | d - ε < p.2} ∧
        (∀ t ≤ b, ∀ x, D' (quadraticLevelScaling b c x t, t) = (H t x, t)) ∧
        (∀ S ⊆ {p : E × ℝ | d ≤ p.2}, D' '' S = D '' S) ∧
        ∀ t ≤ b, t < d + ε → ∀ x,
          D' (quadraticLevelScaling b c x t, t) = (P t x, t) := by
  obtain ⟨H, hH, hHi, hHP, hHF⟩ :=
    Diffeomorph.exists_contDiff_family_eqOn_Iio_Ioi P F hP hPi hF hFi hε heq
  let Ξ : (E × ℝ) ≃ₘ[ℝ] (E × ℝ) :=
    { toEquiv := Equiv.prodCongrLeft (fun t => ((F t).symm.trans (H t)).toEquiv)
      contMDiff_toFun :=
        ((hH.comp (contDiff_snd.prodMk
          (hFi.comp (contDiff_snd.prodMk contDiff_fst)))).prodMk contDiff_snd).contMDiff
      contMDiff_invFun :=
        ((hF.comp (contDiff_snd.prodMk
          (hHi.comp (contDiff_snd.prodMk contDiff_fst)))).prodMk contDiff_snd).contMDiff }
  let D' := D.trans Ξ
  have hD' (p : E × ℝ) : D' p = (H p.2 ((F p.2).symm (D p).1), p.2) := by
    change (H (D p).2 ((F (D p).2).symm (D p).1), (D p).2) = _
    rw [hD p]
  have heqD : EqOn D' D {p | d - ε < p.2} := by
    intro p hp
    rw [hD', hHF hp, (F p.2).apply_symm_apply]
    exact Prod.ext rfl (hD p).symm
  have hmodel' (t : ℝ) (ht : t ≤ b) (x : E) :
      D' (quadraticLevelScaling b c x t, t) = (H t x, t) := by
    rw [hD', hmodel t ht]
    simp only [Diffeomorph.symm_apply_apply]
  refine ⟨H, hH, hHi, hHP, hHF, D', (by intro p; rw [hD']),
    heqD, hmodel', ?_, ?_⟩
  · intro S hS
    apply image_congr
    intro p hp
    have hpd : d ≤ p.2 := hS hp
    exact heqD (by change d - ε < p.2; linarith)
  · intro t ht htd x
    rw [hmodel' t ht, hHP htd]

theorem exists_diffeomorph_heightCapRegion_eqOn_lower_family
    {M E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : M → E × ℝ) (G P F : ℝ → E ≃ₘ[ℝ] E)
    (hP : ContDiff ℝ ∞ (fun z : ℝ × E => P z.1 z.2))
    (hPi : ContDiff ℝ ∞ (fun z : ℝ × E => (P z.1).symm z.2))
    (hF : ContDiff ℝ ∞ (fun z : ℝ × E => F z.1 z.2))
    (hFi : ContDiff ℝ ∞ (fun z : ℝ × E => (F z.1).symm z.2))
    (A D : (E × ℝ) ≃ₘ[ℝ] (E × ℝ)) (hD : ∀ p, (D p).2 = p.2)
    {a b c d r ε : ℝ} (had : a ≤ d) (hdb : d ≤ b)
    (hb : b = c - r ^ 2 / 2) (hr : 0 < r) (hε : 0 < ε)
    (hP₀ : P d = Diffeomorph.refl 𝓘(ℝ, E) E ∞)
    (hFP : ∀ t ∈ Ioo (d - ε) (d + ε), ∀ x, F t x = P t (G d x))
    (hFdisk : ∀ t ∈ Icc d b, F t '' closedBall 0 r = G t '' closedBall 0 r)
    (hlo : ∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (F t x, t))
    (hhi : ∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : E) ρ, D (x, t) = A (x, t))
    (hregion : D '' {p | a ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
      heightCapRegion (fun t => G t) A a b c r)
    (hinter : heightCapRegion (fun t => G t) A a b c r ∩ range f =
      D '' {p | a ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2}) :
    ∃ H : ℝ → E ≃ₘ[ℝ] E,
      ContDiff ℝ ∞ (fun z : ℝ × E => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × E => (H z.1).symm z.2) ∧
      H d = G d ∧
      (∀ t < d + ε, H t = (G d).trans (P t)) ∧
      (∀ t, d - ε < t → H t = F t) ∧
      ∃ D' : (E × ℝ) ≃ₘ[ℝ] (E × ℝ), (∀ p, (D' p).2 = p.2) ∧
        EqOn D' D {p | d - ε < p.2} ∧
        (∀ t ≤ b, ∀ x, D' (quadraticLevelScaling b c x t, t) = (H t x, t)) ∧
        (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : E) ρ, D' (x, t) = A (x, t)) ∧
        D' '' {p | d ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
          heightCapRegion (fun t => G t) A d b c r ∧
        heightCapRegion (fun t => G t) A d b c r ∩ range f =
          D' '' {p | d ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} ∧
        ∀ t ≤ b, t < d + ε → ∀ x,
          D' (quadraticLevelScaling b c x t, t) = (P t (G d x), t) := by
  let Q (t : ℝ) := (G d).trans (P t)
  have hQ : ContDiff ℝ ∞ (fun z : ℝ × E => Q z.1 z.2) :=
    hP.comp (contDiff_fst.prodMk ((G d).contDiff.comp contDiff_snd))
  have hQi : ContDiff ℝ ∞ (fun z : ℝ × E => (Q z.1).symm z.2) :=
    (G d).symm.contDiff.comp hPi
  have hQF : EqOn Q F (Ioo (d - ε) (d + ε)) := by
    intro t ht
    ext x : 1
    exact (hFP t ht x).symm
  obtain ⟨H, hH, hHi, hHQ, hHF, D', hD', hD'eq, hD'lo, hD'images, hD'lower⟩ :=
    exists_diffeomorph_eqOn_upper_half_space_of_level_family Q F hQ hQi hF hFi D hD hε hQF hlo
  have hH₀ : H d = G d := by
    rw [hHQ (by change d < d + ε; linarith)]
    ext x : 1
    change P d (G d x) = _
    rw [hP₀]
    rfl
  obtain ⟨ρ, hrρ, hρ⟩ := hhi
  have hD'hi (t : ℝ) (ht : b ≤ t) (x : E) (hx : x ∈ ball 0 ρ) :
      D' (x, t) = A (x, t) := by
    rw [hD'eq (by change d - ε < t; linarith)]
    exact hρ t ht x hx
  have hDhi (t : ℝ) (ht : b ≤ t) (x : E) (hx : x ∈ closedBall 0 r) :
      D (x, t) = A (x, t) := hρ t ht x (closedBall_subset_ball hrρ hx)
  have hraised : D '' {p | d ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
      heightCapRegion (fun t => G t) A d b c r := by
    have hh := Function.image_paraboloid_cap_eq_union D A (fun t x => (F t x, t))
      hr hdb hb hlo hDhi
    exact hh.trans (heightCapRegion_eq_of_image_closedBall_eq hFdisk)
  have hraisedcontact :
      (D '' {p | d ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2}) ∩ range f =
        D '' {p | d ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} := by
    have hcontact :
        (D '' {p | a ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2}) ∩ range f =
          D '' {p | a ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} := by
      rw [hregion]
      exact hinter
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      obtain ⟨z, hz, hzx⟩ := hcontact.subset ⟨⟨x, ⟨had.trans hx.1, hx.2⟩, rfl⟩, hy⟩
      have heq : z = x := D.injective hzx
      subst z
      exact ⟨x, ⟨hx.1, hz.2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, ⟨hx.1, hx.2.le⟩, rfl⟩,
        (hcontact.symm.subset ⟨x, ⟨had.trans hx.1, hx.2⟩, rfl⟩).2⟩
  have hcapimages : D' '' {p | d ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
      D '' {p | d ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} :=
    hD'images _ (fun _ hp => hp.1)
  have hgraphimages : D' '' {p | d ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} =
      D '' {p | d ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} :=
    hD'images _ (fun _ hp => hp.1)
  refine ⟨H, hH, hHi, hH₀, hHQ, hHF, D', hD', hD'eq, hD'lo,
    ⟨ρ, hrρ, hD'hi⟩, hcapimages.trans hraised, ?_, hD'lower⟩
  rw [← hraised, hraisedcontact, ← hgraphimages]

theorem exists_diffeomorph_heightCapRegion_lower_family_of_image_sphere_eq
    {M : Type*} (f : M → Plane × ℝ) (G P : ℝ → Plane ≃ₘ[ℝ] Plane)
    (hG : ContDiff ℝ ∞ (fun z : ℝ × Plane => G z.1 z.2))
    (hGi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (G z.1).symm z.2))
    (hP : ContDiff ℝ ∞ (fun z : ℝ × Plane => P z.1 z.2))
    (hPi : ContDiff ℝ ∞ (fun z : ℝ × Plane => (P z.1).symm z.2))
    (A : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ)) (hA : ∀ p, (A p).2 = p.2)
    {a b c d r R R₀ τ δ η : ℝ}
    (ha : a ≤ d - η) (hbnd : d + η < b) (hη : 0 < η)
    (hb : b = c - r ^ 2 / 2) (hr : 0 < r) (hrR : r < R)
    (hrR₀ : r ≤ R₀) (hrτ : r ^ 2 / 2 ≤ τ) (hδ : 0 < δ)
    (hmodel : ∀ t ∈ Icc (b - δ) (b + δ), ∀ x ∈ closedBall (0 : Plane) R,
      G t x = (A (quadraticLevelScaling b c x t, t)).1)
    (hgraph : (closedBall 0 R₀ ×ˢ closedBall c τ) ∩ range (A.symm ∘ f) =
      (fun y => (y, c - ‖y‖ ^ 2 / 2)) '' closedBall 0 R₀)
    (hlevels : ∀ t ∈ Icc a b,
      (G t '' closedBall 0 r) ∩ ((fun x => (f x).1) '' {x | (f x).2 = t}) =
        G t '' sphere 0 r)
    (hP₀ : P d = Diffeomorph.refl 𝓘(ℝ, Plane) Plane ∞)
    (hcircle : ∀ t ∈ Ioo (d - η) (d + η),
      P t '' (G d '' sphere 0 r) = G t '' sphere 0 r) :
    ∃ ε > 0, ε ≤ η ∧ Ioo (d - ε) (d + ε) ⊆ Ioo a b ∧
      ∃ F : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => F z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (F z.1).symm z.2) ∧
        (∀ t ∈ Ioo (d - ε) (d + ε), ∀ x, F t x = P t (G d x)) ∧
        EqOn F G (Ioo (d - η) (d + η))ᶜ ∧
        (∀ t, F t '' closedBall 0 r = G t '' closedBall 0 r) ∧
      ∃ D : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ p, (D p).2 = p.2) ∧
        (∀ t ≤ b, ∀ x, D (quadraticLevelScaling b c x t, t) = (F t x, t)) ∧
        (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : Plane) ρ, D (x, t) = A (x, t)) ∧
        D '' {p | a ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
          heightCapRegion (fun t => G t) A a b c r ∧
        heightCapRegion (fun t => G t) A a b c r ∩ range f =
          D '' {p | a ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} ∧
      ∃ H : ℝ → Plane ≃ₘ[ℝ] Plane,
        ContDiff ℝ ∞ (fun z : ℝ × Plane => H z.1 z.2) ∧
        ContDiff ℝ ∞ (fun z : ℝ × Plane => (H z.1).symm z.2) ∧
        H d = G d ∧
        (∀ t < d + ε, H t = (G d).trans (P t)) ∧
        (∀ t, d - ε < t → H t = F t) ∧
      ∃ D' : (Plane × ℝ) ≃ₘ[ℝ] (Plane × ℝ), (∀ p, (D' p).2 = p.2) ∧
        EqOn D' D {p | d - ε < p.2} ∧
        (∀ t ≤ b, ∀ x, D' (quadraticLevelScaling b c x t, t) = (H t x, t)) ∧
        (∃ ρ > r, ∀ t, b ≤ t → ∀ x ∈ ball (0 : Plane) ρ, D' (x, t) = A (x, t)) ∧
        D' '' {p | d ≤ p.2 ∧ p.2 ≤ c - ‖p.1‖ ^ 2 / 2} =
          heightCapRegion (fun t => G t) A d b c r ∧
        heightCapRegion (fun t => G t) A d b c r ∩ range f =
          D' '' {p | d ≤ p.2 ∧ p.2 = c - ‖p.1‖ ^ 2 / 2} ∧
        ∀ t ≤ b, t < d + ε → ∀ x,
          D' (quadraticLevelScaling b c x t, t) = (P t (G d x), t) := by
  obtain ⟨ε₀, hε₀, hε₀sub, F, hF, hFi, hFP, hFout, hFdisk,
      D, hD, hlo, _, hhi, hregion, hinter⟩ :=
    exists_diffeomorph_heightCapRegion_eqOn_of_image_sphere_eq f G P hG hGi hP hPi A hA
      ha (by linarith) (by linarith) hbnd hb hr hrR hrR₀ hrτ hδ
      hmodel hgraph hlevels hP₀ hcircle
  let ε := min ε₀ η
  have hε : 0 < ε := lt_min hε₀ hη
  have hε₀le : ε ≤ ε₀ := min_le_left _ _
  have hεη : ε ≤ η := min_le_right _ _
  have hεsub : Ioo (d - ε) (d + ε) ⊆ Ioo (d - ε₀) (d + ε₀) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hFP' : ∀ t ∈ Ioo (d - ε) (d + ε), ∀ x, F t x = P t (G d x) :=
    fun t ht => hFP t (hεsub ht)
  obtain ⟨H, hH, hHi, hH₀, hHP, hHF, D', hD', hD'eq, hD'lo,
      hD'hi, hraised, hcontact, hD'lower⟩ :=
    exists_diffeomorph_heightCapRegion_eqOn_lower_family f G P F hP hPi hF hFi A D hD
      (by linarith : a ≤ d) (by linarith : d ≤ b) hb hr hε hP₀ hFP'
      (fun t _ => hFdisk t) hlo hhi hregion hinter
  exact ⟨ε, hε, hεη, hεsub.trans hε₀sub, F, hF, hFi, hFP', hFout, hFdisk,
    D, hD, hlo, hhi, hregion, hinter, H, hH, hHi, hH₀, hHP, hHF,
    D', hD', hD'eq, hD'lo, hD'hi, hraised, hcontact, hD'lower⟩

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/HeightCapChart.lean ======
