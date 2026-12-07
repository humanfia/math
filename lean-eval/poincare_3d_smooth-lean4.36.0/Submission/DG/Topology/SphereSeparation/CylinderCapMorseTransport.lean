-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Morse/EmbeddingNaturality.lean, DifferentialGeometry/Topology/Morse/ReplacementTransport.lean, DifferentialGeometry/Topology/Diffeomorph/CylinderCapTranslation.lean, DifferentialGeometry/Topology/SphereSeparation/CylinderCapTransport.lean, DifferentialGeometry/Topology/SphereSeparation/CylinderCapMorseTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.Diffeomorph
import Submission.DG.Topology.Morse.CriticalPoint
import Submission.DG.Topology.Morse.Naturality
import Submission.DG.Topology.Morse.ConstantGerm
import Mathlib.Topology.Order.IntermediateValue
import Submission.DG.Topology.Embedding.CylinderCap
import Submission.DG.Topology.Diffeomorph.Translation
import Submission.DG.Topology.SphereSeparation.CylinderCap

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Morse/EmbeddingNaturality.lean ======
section


open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.Morse

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] {r : ℕ∞ω}

theorem criticalPoints_comp_diffeomorph_eq_of_fixed
    (φ : Diffeomorph I I M M r) (hr : r ≠ 0) (f : M → ℝ)
    (hfix : ∀ x, IsCriticalPointAt I f x → φ x = x) :
    criticalPoints I (f ∘ φ) = criticalPoints I f := by
  ext x
  change IsCriticalPointAt I (f ∘ φ) x ↔ IsCriticalPointAt I f x
  rw [isCriticalPointAt_comp_diffeomorph_iff φ hr]
  constructor
  · intro hx
    have heq : φ x = x := φ.injective (hfix (φ x) hx)
    rwa [heq] at hx
  · intro hx
    rwa [hfix x hx]

theorem criticalPoints_comp_diffeomorph_comp_eq_of_fixed
    [IsManifold J r N] {e : M → N} (he : Manifold.IsSmoothEmbedding I J r e)
    (Φ : Diffeomorph J J N N r) (hr : r ≠ 0) (h : N → ℝ)
    (himage : Φ '' Set.range e = Set.range e)
    (hfix : ∀ x, IsCriticalPointAt I (h ∘ e) x → Φ (e x) = e x) :
    criticalPoints I (h ∘ Φ ∘ e) = criticalPoints I (h ∘ e) := by
  have hrange : Set.range (Φ ∘ e) = Set.range e := by
    rw [Set.range_comp, himage]
  let φ := (he.diffeomorph_comp Φ).diffeomorphOfRangeEq he hrange
  have hφ (x : M) : e (φ x) = Φ (e x) :=
    (he.diffeomorph_comp Φ).comp_diffeomorphOfRangeEq he hrange x
  have heq : h ∘ Φ ∘ e = (h ∘ e) ∘ φ := by
    funext x
    exact congrArg h (hφ x).symm
  rw [heq]
  apply criticalPoints_comp_diffeomorph_eq_of_fixed φ hr
  intro x hx
  exact he.isEmbedding.injective ((hφ x).trans (hfix x hx))

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/EmbeddingNaturality.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/ReplacementTransport.lean ======
section


open Set Filter
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Morse

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' : Type} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  {e f : M → N} {h : N → ℝ} {D : Set M}

theorem criticalPoints_comp_diffeomorph_replacement_eq
    [IsManifold J ∞ N]
    (he : Manifold.IsSmoothEmbedding I J ∞ e) (Φ : Diffeomorph J J N N ∞)
    (hD : IsClosed D) (hfix : EqOn f e Dᶜ)
    (himage : Φ '' range e = range e)
    (hΦfix : ∀ x, IsCriticalPointAt I (h ∘ e) x → Φ (e x) = e x)
    (hshift : ∀ x ∈ D, ∃ a : ℝ,
      (h ∘ Φ ∘ f) =ᶠ[𝓝 x] (fun y => h (f y) + a)) :
    criticalPoints I (h ∘ Φ ∘ f) = criticalPoints I (h ∘ f) := by
  have hcrit := criticalPoints_comp_diffeomorph_comp_eq_of_fixed he Φ (by simp) h
    himage hΦfix
  ext x
  change IsCriticalPointAt I (h ∘ Φ ∘ f) x ↔ IsCriticalPointAt I (h ∘ f) x
  by_cases hx : x ∈ D
  · obtain ⟨a, ha⟩ := hshift x hx
    exact (isCriticalPointAt_congr_of_eventuallyEq ha).trans
      (isCriticalPointAt_add_const_iff (h ∘ f) a x)
  · have heq : f =ᶠ[𝓝 x] e :=
      Filter.eventuallyEq_of_mem (hD.isOpen_compl.mem_nhds hx) hfix
    have hcritx : IsCriticalPointAt I (h ∘ Φ ∘ e) x ↔
        IsCriticalPointAt I (h ∘ e) x := Set.ext_iff.mp hcrit x
    exact (isCriticalPointAt_congr_of_eventuallyEq (heq.fun_comp (h ∘ Φ))).trans
      (hcritx.trans (isCriticalPointAt_congr_of_eventuallyEq (heq.fun_comp h)).symm)

theorem exists_eventuallyEq_add_const_comp_diffeomorph_replacement
    (Φ : Diffeomorph J J N N ∞) (hD : IsClosed D) (hfix : EqOn f e Dᶜ)
    (hΦnear : ∀ x, IsCriticalPointAt I (h ∘ e) x → (Φ ∘ e) =ᶠ[𝓝 x] e)
    (hshift : ∀ x ∈ D, ∃ a : ℝ,
      (h ∘ Φ ∘ f) =ᶠ[𝓝 x] (fun y => h (f y) + a))
    {x : M} (hx : IsCriticalPointAt I (h ∘ f) x) :
    ∃ a : ℝ, (h ∘ Φ ∘ f) =ᶠ[𝓝 x] (fun y => h (f y) + a) := by
  by_cases hxD : x ∈ D
  · exact hshift x hxD
  · have heq : f =ᶠ[𝓝 x] e :=
      Filter.eventuallyEq_of_mem (hD.isOpen_compl.mem_nhds hxD) hfix
    have hc := (isCriticalPointAt_congr_of_eventuallyEq (heq.fun_comp h)).mp hx
    refine ⟨0, ?_⟩
    have hh := (heq.fun_comp (h ∘ Φ)).trans
      (((hΦnear x hc).fun_comp h).trans (heq.fun_comp h).symm)
    simpa only [add_zero, Function.comp_def] using hh

theorem chartHessianAt_comp_diffeomorph_replacement_eq
    [I.Boundaryless] [IsManifold I ∞ M]
    (Φ : Diffeomorph J J N N ∞) (hD : IsClosed D) (hfix : EqOn f e Dᶜ)
    (hΦnear : ∀ x, IsCriticalPointAt I (h ∘ e) x → (Φ ∘ e) =ᶠ[𝓝 x] e)
    (hshift : ∀ x ∈ D, ∃ a : ℝ,
      (h ∘ Φ ∘ f) =ᶠ[𝓝 x] (fun y => h (f y) + a))
    {x : M} (hx : IsCriticalPointAt I (h ∘ f) x) :
    chartHessianAt (fun y => h (Φ (f ((extChartAt I x).symm y)))) (extChartAt I x x) =
      chartHessianAt (fun y => h (f ((extChartAt I x).symm y))) (extChartAt I x x) := by
  obtain ⟨a, ha⟩ := exists_eventuallyEq_add_const_comp_diffeomorph_replacement
    Φ hD hfix hΦnear hshift hx
  exact (DifferentialGeometry.Morse.chartHessianAt_eq_of_eventuallyEq_add_const
    (I := I) BoundarylessManifold.isInteriorPoint ha :)

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/ReplacementTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/Diffeomorph/CylinderCapTranslation.lean ======
section


open Set Metric
open scoped ContDiff Manifold

namespace Diffeomorph

private theorem image_union_inter_zero_of_vertical_motion
    {E : Type*} [NormedAddCommGroup E]
    {A K : Set (E × ℝ)} {R ε d σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hd : 0 < d)
    (Φ : (E × ℝ) ≃ₜ (E × ℝ)) (hfst : ∀ p, (Φ p).1 = p.1)
    (hfix : EqOn Φ id (ball (0 : E) R ×ˢ Ioo (-ε) ε)ᶜ)
    (hzero : ∀ x ∈ sphere (0 : E) 1, Φ (x, 0) = (x, σ * d))
    (hA : ∀ p ∈ A ∩ (ball (0 : E) R ×ˢ Ioo (-ε) ε), ‖p.1‖ = 1 ∧ 0 < σ * p.2)
    (hK : ∀ p ∈ K, 0 < σ * (Φ p).2) :
    Φ '' (A ∪ K) ∩ (univ ×ˢ ({0} : Set ℝ)) = A ∩ (univ ×ˢ ({0} : Set ℝ)) := by
  have hmono (x : E) : StrictMono (fun t : ℝ => (Φ (x, t)).2) := by
    have hc : Continuous (fun t : ℝ => (Φ (x, t)).2) :=
      Φ.continuous.snd.comp (continuous_const.prodMk continuous_id)
    have hi : Function.Injective (fun t : ℝ => (Φ (x, t)).2) := by
      intro t u htu
      exact congrArg Prod.snd (Φ.injective (Prod.ext
        ((hfst (x, t)).trans (hfst (x, u)).symm) htu))
    rcases hc.strictMono_of_inj hi with hm | hm
    · exact hm
    · have h₀ : Φ (x, ε) = (x, ε) := hfix (fun h => (lt_irrefl ε) h.2.2)
      have h₁ : Φ (x, ε + 1) = (x, ε + 1) := hfix (fun h => by linarith [h.2.2])
      have hh : (Φ (x, ε + 1)).2 < (Φ (x, ε)).2 := hm (by linarith : ε < ε + 1)
      rw [h₀, h₁] at hh
      linarith
  have hpositive {p : E × ℝ} (hp : p ∈ A ∩ (ball (0 : E) R ×ˢ Ioo (-ε) ε)) :
      0 < σ * (Φ p).2 := by
    obtain ⟨hn, ht⟩ := hA p hp
    have hbase := hzero p.1 (mem_sphere_zero_iff_norm.mpr hn)
    rcases hσ with rfl | rfl
    · have hp0 : 0 < p.2 := by simpa only [one_mul] using ht
      have hh : (Φ (p.1, 0)).2 < (Φ p).2 := hmono p.1 hp0
      rw [hbase] at hh
      simp only [one_mul] at hh ⊢
      exact hd.trans hh
    · have hp0 : p.2 < 0 := by nlinarith
      have hh : (Φ p).2 < (Φ (p.1, 0)).2 := hmono p.1 hp0
      rw [hbase] at hh
      simp only [neg_one_mul] at hh ⊢
      linarith
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hp⟩
    have hp0 : (Φ q).2 = 0 := hp.2
    rcases hq with hq | hq
    · by_cases hqU : q ∈ ball (0 : E) R ×ˢ Ioo (-ε) ε
      · have hh := hpositive ⟨hq, hqU⟩
        rw [hp0, mul_zero] at hh
        exact hh.false.elim
      · exact ⟨(hfix hqU).symm ▸ hq, hp⟩
    · have hh := hK q hq
      rw [hp0, mul_zero] at hh
      exact hh.false.elim
  · rintro ⟨hpA, hp⟩
    have hp0 : p.2 = 0 := hp.2
    have hpU : p ∉ ball (0 : E) R ×ˢ Ioo (-ε) ε := by
      intro hpU
      have hh := (hA p ⟨hpA, hpU⟩).2
      rw [hp0, mul_zero] at hh
      exact hh.false
    exact ⟨⟨p, Or.inl hpA, hfix hpU⟩, hp⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem exists_isotopy_cylinderCap_translation
    {S : Set (E × ℝ)} {R ε a d σ : ℝ}
    (hR : 1 < R) (ha : 0 ≤ a) (had : a < d) (hdε : d < ε)
    (hσ : σ = 1 ∨ σ = -1)
    (hS : S ∩ (ball (0 : E) R ×ˢ Ioo (-ε) ε) = sphere (0 : E) 1 ×ˢ Ioo (-ε) ε) :
    ∃ H : ℝ → ((E × ℝ) ≃ₘ[ℝ] (E × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × (E × ℝ) => (H z.1).symm z.2) ∧
      H 0 = Diffeomorph.refl 𝓘(ℝ, E × ℝ) (E × ℝ) ∞ ∧
      (∀ t z, (H t z).1 = z.1) ∧ (∀ t, H t '' S = S) ∧
      (∀ x ∈ closedBall (0 : E) 1,
        0 < σ * (H 1 (EuclideanGeometry.cylinderCap (σ * a) x)).2) ∧
      (∀ A : Set (E × ℝ), A ⊆ S →
        (∀ p ∈ A ∩ (ball (0 : E) R ×ˢ Ioo (-ε) ε), 0 < σ * p.2) →
        H 1 '' (A ∪ EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : E) 1) ∩
          (univ ×ˢ ({0} : Set ℝ)) = A ∩ (univ ×ˢ ({0} : Set ℝ))) ∧
      ∃ U : Set (E × ℝ), IsOpen U ∧
        EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : E) 1 ⊆ U ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, H t p = (p.1, p.2 + t * (σ * d))) ∧
      ∃ J : Set (E × ℝ), IsCompact J ∧ J ⊆ ball (0 : E) R ×ˢ Ioo (-ε) ε ∧
        ∀ t : ℝ, EqOn (H t) id Jᶜ ∧ EqOn (H t).symm id Jᶜ := by
  let r := (R + 1) / 2
  let δ := (ε - d) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdδ : d + δ < ε := by dsimp [δ]; linarith
  have haδ : a + δ < ε := by linarith
  have hr : 1 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r]; linarith
  let K : Set (E × ℝ) := closedBall 0 r ×ˢ {z : ℝ | -a - δ ≤ σ * z ∧ σ * z ≤ δ}
  let U : Set (E × ℝ) := ball 0 r ×ˢ {z : ℝ | -a - δ < σ * z ∧ σ * z < δ}
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : E) r).prod
    rcases hσ with rfl | rfl
    · simp only [one_mul]
      change IsCompact (Icc (-a - δ) δ)
      exact isCompact_Icc
    · have heq : {z : ℝ | -a - δ ≤ -1 * z ∧ -1 * z ≤ δ} = Icc (-δ) (a + δ) := by
        ext z
        simp only [mem_ofPred_eq, mem_Icc, neg_one_mul]
        constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
      rw [heq]
      exact isCompact_Icc
  have hU : IsOpen U := isOpen_ball.prod
    ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter
      (isOpen_lt (continuous_const.mul continuous_id) continuous_const))
  have hUK : U ⊆ K := prod_mono ball_subset_closedBall (fun _ h => ⟨h.1.le, h.2.le⟩)
  have hcapU : EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : E) 1 ⊆ U := by
    rintro p ⟨x, hx, rfl⟩
    refine ⟨mem_ball_zero_iff.mpr
      ((EuclideanGeometry.norm_cylinderCap_fst_le_one (σ * a) x).trans_lt hr), ?_⟩
    have hcap := EuclideanGeometry.cylinderCap_snd_mem_Icc ha
      (mem_closedBall_zero_iff.mp hx)
    change -a - δ < σ * (EuclideanGeometry.cylinderCap (σ * a) x).2 ∧
      σ * (EuclideanGeometry.cylinderCap (σ * a) x).2 < δ
    rw [EuclideanGeometry.cylinderCap_snd] at hcap ⊢
    rcases hσ with rfl | rfl <;> constructor <;> nlinarith [hcap.1, hcap.2]
  have hSc : S ∩ (ball (0 : E) R ×ˢ Ioo (-ε) ε) =
      (sphere (0 : E) 1 ∩ ball (0 : E) R) ×ˢ Ioo (-ε) ε := by
    rw [inter_eq_left.mpr (sphere_subset_ball hR)]
    exact hS
  have htrace : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ K,
      (p.1, p.2 + t * (σ * d)) ∈ ball (0 : E) R ×ˢ Ioo (-ε) ε := by
    intro t ht p hp
    refine ⟨mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hp.1).trans_lt hrR), ?_⟩
    have hz : -a - δ ≤ σ * p.2 ∧ σ * p.2 ≤ δ := hp.2
    rcases hσ with rfl | rfl <;> constructor <;>
      nlinarith [hz.1, hz.2, mul_nonneg ht.1 (ha.trans had.le),
        mul_le_mul_of_nonneg_right ht.2 (ha.trans had.le)]
  obtain ⟨H, hH, hHi, hH0, hmove, hfst, hHS, J, hJ, hJU, hfix⟩ :=
    exists_isotopy_vertical_translation_of_local_product hK hSc
      (isOpen_ball.prod isOpen_Ioo) (subset_refl _) (σ * d) htrace
  have hpositive (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      0 < σ * (H 1 (EuclideanGeometry.cylinderCap (σ * a) x)).2 := by
    rw [hmove 1 ⟨zero_le_one, le_rfl⟩ _ (hUK (hcapU ⟨x, hx, rfl⟩))]
    simp only [EuclideanGeometry.cylinderCap_snd, one_mul]
    rcases hσ with rfl | rfl <;>
      nlinarith [mul_nonneg ha (sq_nonneg ‖x‖)]
  refine ⟨H, hH, hHi, hH0, hfst, hHS, hpositive, ?_, U, hU, hcapU,
    fun t ht p hp => hmove t ht p (hUK hp), J, hJ, hJU, hfix⟩
  intro A hAS hA
  apply image_union_inter_zero_of_vertical_motion hσ (ha.trans_lt had)
    (H 1).toHomeomorph (hfst 1) (fun p hp => (hfix 1).1 (fun h => hp (hJU h)))
  · intro x hx
    have heq := EuclideanGeometry.cylinderCap_of_norm_eq_one (σ * a)
      (mem_sphere_zero_iff_norm.mp hx)
    have hxU := hUK (hcapU ⟨x, sphere_subset_closedBall hx, rfl⟩)
    rw [heq] at hxU
    change H 1 (x, 0) = (x, σ * d)
    simpa only [one_mul, zero_add] using hmove 1 ⟨zero_le_one, le_rfl⟩ (x, 0) hxU
  · intro p hp
    exact ⟨mem_sphere_zero_iff_norm.mp ((hS.subset ⟨hAS hp.1, hp.2⟩).1), hA p hp⟩
  · rintro p ⟨x, hx, rfl⟩
    exact hpositive x hx

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem exists_isotopy_cylinderCap_translation_in_chart
    (Ψ : (E × ℝ) ≃ₘ[ℝ] F) {S : Set F} {R ε a d σ c : ℝ}
    (hR : 1 < R) (ha : 0 ≤ a) (had : a < d) (hdε : d < ε)
    (hσ : σ = 1 ∨ σ = -1) (h : F → ℝ) (hheight : ∀ p, h (Ψ p) = c + p.2)
    (hS : Ψ ⁻¹' S ∩ (ball (0 : E) R ×ˢ Ioo (-ε) ε) =
      sphere (0 : E) 1 ×ˢ Ioo (-ε) ε) :
    ∃ H : ℝ → (F ≃ₘ[ℝ] F),
      ContDiff ℝ ∞ (fun z : ℝ × F => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × F => (H z.1).symm z.2) ∧
      H 0 = Diffeomorph.refl 𝓘(ℝ, F) F ∞ ∧
      (∀ t, H t '' S = S) ∧
      (∀ x ∈ closedBall (0 : E) 1,
        0 < σ * (h (H 1 (Ψ (EuclideanGeometry.cylinderCap (σ * a) x))) - c)) ∧
      (∀ A : Set F, A ⊆ S →
        (∀ p ∈ ball (0 : E) R ×ˢ Ioo (-ε) ε, Ψ p ∈ A → 0 < σ * p.2) →
        H 1 '' (A ∪ Ψ '' (EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : E) 1)) ∩
          {z | h z = c} = A ∩ {z | h z = c}) ∧
      ∃ U : Set (E × ℝ), IsOpen U ∧
        EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : E) 1 ⊆ U ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, H t (Ψ p) = Ψ (p.1, p.2 + t * (σ * d))) ∧
      ∃ J : Set F, IsCompact J ∧ J ⊆ Ψ '' (ball (0 : E) R ×ˢ Ioo (-ε) ε) ∧
        ∀ t : ℝ, EqOn (H t) id Jᶜ ∧ EqOn (H t).symm id Jᶜ := by
  obtain ⟨G, hG, hGi, hG0, _, hGS, hpositive, hlevel, U, hU, hcapU, hmove,
    J, hJ, hJU, hfix⟩ := exists_isotopy_cylinderCap_translation hR ha had hdε hσ hS
  let H := fun t => Ψ.symm.trans ((G t).trans Ψ)
  have hconj (t : ℝ) : H t ∘ Ψ = Ψ ∘ G t := by
    funext p
    change Ψ (G t (Ψ.symm (Ψ p))) = Ψ (G t p)
    rw [Ψ.symm_apply_apply]
  have hΨinj : Function.Injective (Ψ : E × ℝ → F) := Ψ.injective
  have hSimage : Ψ '' (Ψ ⁻¹' S) = S := Ψ.surjective.image_preimage S
  have hzero : Ψ '' (univ ×ˢ ({0} : Set ℝ)) = {z | h z = c} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change h (Ψ p) = c
      rw [hheight, show p.2 = 0 from hp.2, add_zero]
    · intro hz
      refine ⟨Ψ.symm z, ⟨mem_univ _, ?_⟩, Ψ.apply_symm_apply z⟩
      have hh := hheight (Ψ.symm z)
      rw [Ψ.apply_symm_apply] at hh
      change (Ψ.symm z).2 = 0
      change h z = c at hz
      linarith
  refine ⟨H, ?_, ?_, ?_, ?_, ?_, ?_, U, hU, hcapU, ?_,
    Ψ '' J, hJ.image Ψ.contMDiff.continuous, image_mono hJU, ?_⟩
  · exact Ψ.contMDiff.contDiff.comp
      (hG.comp (contDiff_fst.prodMk (Ψ.symm.contMDiff.contDiff.comp contDiff_snd)))
  · exact Ψ.contMDiff.contDiff.comp
      (hGi.comp (contDiff_fst.prodMk (Ψ.symm.contMDiff.contDiff.comp contDiff_snd)))
  · apply Diffeomorph.ext
    intro z
    change Ψ (G 0 (Ψ.symm z)) = z
    rw [hG0]
    exact Ψ.apply_symm_apply z
  · intro t
    rw [← hSimage, ← image_comp, hconj, image_comp, hGS]
  · intro x hx
    have hpoint := congrFun (hconj 1) (EuclideanGeometry.cylinderCap (σ * a) x)
    change H 1 (Ψ (EuclideanGeometry.cylinderCap (σ * a) x)) =
      Ψ (G 1 (EuclideanGeometry.cylinderCap (σ * a) x)) at hpoint
    rw [hpoint, hheight, add_sub_cancel_left]
    exact hpositive x hx
  · intro A hAS hA
    have hAimage : Ψ '' (Ψ ⁻¹' A) = A := Ψ.surjective.image_preimage A
    have hzeroA := hlevel (Ψ ⁻¹' A) (preimage_mono hAS)
      (fun p hp => hA p hp.2 hp.1)
    rw [← hAimage, ← image_union, ← image_comp, hconj, image_comp,
      ← hzero, ← image_inter hΨinj, hzeroA, image_inter hΨinj, hAimage]
  · intro t ht p hp
    exact (congrFun (hconj t) p).trans (congrArg Ψ (hmove t ht p hp))
  · intro t
    constructor
    · intro z hz
      have hinv : Ψ.symm z ∉ J := fun hh => hz ⟨Ψ.symm z, hh, Ψ.apply_symm_apply z⟩
      change Ψ (G t (Ψ.symm z)) = z
      rw [(hfix t).1 hinv]
      exact Ψ.apply_symm_apply z
    · intro z hz
      have hinv : Ψ.symm z ∉ J := fun hh => hz ⟨Ψ.symm z, hh, Ψ.apply_symm_apply z⟩
      change Ψ ((G t).symm (Ψ.symm z)) = z
      rw [(hfix t).2 hinv]
      exact Ψ.apply_symm_apply z


end Diffeomorph
end
-- ====== end DifferentialGeometry/Topology/Diffeomorph/CylinderCapTranslation.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/CylinderCapTransport.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold

namespace DifferentialGeometry.Topology.SphereSeparation

theorem exists_isotopy_displacing_cylinderCap
    {e f : SphereTwo → EuclideanThree} (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree) {R ε a d σ c : ℝ}
    (hR : 1 < R) (ha : 0 ≤ a) (had : a < d) (hdε : d < ε)
    (hσ : σ = 1 ∨ σ = -1) (hheight : ∀ p, Ψ p 2 = c + p.2)
    (hS : Ψ ⁻¹' range e ∩ (closedBall (0 : Schoenflies.Plane) R ×ˢ Icc (-ε) ε) =
      sphere (0 : Schoenflies.Plane) 1 ×ˢ Icc (-ε) ε)
    {D : Set SphereTwo} (χ : Schoenflies.Plane → SphereTwo)
    (hχD : χ '' closedBall (0 : Schoenflies.Plane) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : Schoenflies.Plane) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap (σ * a) x))
    (hfix : EqOn f e Dᶜ)
    (hside : ∀ p ∈ ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε,
      Ψ p ∈ e '' Dᶜ → 0 < σ * p.2) :
    ∃ H : ℝ → (EuclideanThree ≃ₘ[ℝ] EuclideanThree),
      ContDiff ℝ ∞ (fun z : ℝ × EuclideanThree => H z.1 z.2) ∧
      ContDiff ℝ ∞ (fun z : ℝ × EuclideanThree => (H z.1).symm z.2) ∧
      H 0 = Diffeomorph.refl (𝓡 3) EuclideanThree ∞ ∧
      (∀ t, H t '' range e = range e) ∧
      (∀ t, IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (H t ∘ f)) ∧
      range (H 1 ∘ f) ∩ {z | z 2 = c} = e '' Dᶜ ∩ {z | z 2 = c} ∧
      (∀ x ∈ closedBall (0 : Schoenflies.Plane) 1, 0 < σ * (H 1 (f (χ x)) 2 - c)) ∧
      ∃ U : Set (Schoenflies.Plane × ℝ), IsOpen U ∧
        EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : Schoenflies.Plane) 1 ⊆ U ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, H t (Ψ p) = Ψ (p.1, p.2 + t * (σ * d))) ∧
      ∃ J : Set EuclideanThree, IsCompact J ∧
        J ⊆ Ψ '' (ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε) ∧
        ∀ t : ℝ, EqOn (H t) id Jᶜ ∧ EqOn (H t).symm id Jᶜ := by
  have hSopen : Ψ ⁻¹' range e ∩ (ball (0 : Schoenflies.Plane) R ×ˢ Ioo (-ε) ε) =
      sphere (0 : Schoenflies.Plane) 1 ×ˢ Ioo (-ε) ε := by
    ext p
    constructor
    · rintro ⟨hpS, hp⟩
      have hh := hS.subset ⟨hpS, ball_subset_closedBall hp.1, Ioo_subset_Icc_self hp.2⟩
      exact ⟨hh.1, hp.2⟩
    · rintro ⟨hp, ht⟩
      exact ⟨(hS.symm.subset ⟨hp, Ioo_subset_Icc_self ht⟩).1,
        sphere_subset_ball hR hp, ht⟩
  have hrange : range f = e '' Dᶜ ∪
      Ψ '' (EuclideanGeometry.cylinderCap (σ * a) '' closedBall (0 : Schoenflies.Plane) 1) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ D
      · obtain ⟨y, hy, rfl⟩ := hχD.symm.subset hx
        exact Or.inr ⟨EuclideanGeometry.cylinderCap (σ * a) y, ⟨y, hy, rfl⟩, (hcap y hy).symm⟩
      · exact Or.inl ⟨x, hx, (hfix hx).symm⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨p, ⟨x, hx, rfl⟩, rfl⟩)
      · exact ⟨x, hfix hx⟩
      · exact ⟨χ x, hcap x hx⟩
  obtain ⟨H, hH, hHi, hH0, hHS, hpositive, hlevel, U, hU, hcapU, hmove,
    J, hJ, hJU, hsupport⟩ := Diffeomorph.exists_isotopy_cylinderCap_translation_in_chart
      Ψ hR ha had hdε hσ (fun z : EuclideanThree => z 2) hheight hSopen
  refine ⟨H, hH, hHi, hH0, hHS, fun t => hf.diffeomorph_comp (H t), ?_,
    fun x hx => ?_, U, hU, hcapU, hmove, J, hJ, hJU, hsupport⟩
  · rw [range_comp, hrange]
    exact hlevel (e '' Dᶜ) (image_subset_range _ _) hside
  · rw [hcap x hx]
    exact hpositive x hx

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/CylinderCapTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/CylinderCapMorseTransport.lean ======
section


open Set Metric Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse

namespace DifferentialGeometry.Topology.SphereSeparation

theorem criticalPoints_cylinderCap_displacement
    {e f : SphereTwo → EuclideanThree}
    (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hf : Continuous f) (Φ : EuclideanThree ≃ₘ[ℝ] EuclideanThree)
    (Ψ : (Schoenflies.Plane × ℝ) ≃ₘ[ℝ] EuclideanThree) {a δ c ε : ℝ}
    (hheight : ∀ p, Ψ p 2 = c + p.2)
    {D : Set SphereTwo} (hD : IsClosed D) (χ : Schoenflies.Plane → SphereTwo)
    (hχD : χ '' closedBall (0 : Schoenflies.Plane) 1 = D)
    (hcap : ∀ x ∈ closedBall (0 : Schoenflies.Plane) 1,
      f (χ x) = Ψ (EuclideanGeometry.cylinderCap a x))
    (hfix : EqOn f e Dᶜ) (himage : Φ '' range e = range e)
    {U : Set (Schoenflies.Plane × ℝ)} (hU : IsOpen U)
    (hcapU : EuclideanGeometry.cylinderCap a '' closedBall (0 : Schoenflies.Plane) 1 ⊆ U)
    (hmove : ∀ p ∈ U, Φ (Ψ p) = Ψ (p.1, p.2 + δ))
    {J : Set EuclideanThree} (hJ : IsClosed J)
    (hJheight : ∀ z ∈ J, z 2 ∈ Icc (c - ε) (c + ε))
    (hsupport : EqOn Φ id Jᶜ)
    (hregular : ∀ x, e x 2 ∈ Icc (c - ε) (c + ε) →
      ¬ IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) :
    criticalPoints (𝓡 2) (fun y => Φ (f y) 2) =
      criticalPoints (𝓡 2) (fun y => f y 2) ∧
    (∀ x, IsCriticalPointAt (𝓡 2) (fun y => f y 2) x →
      chartHessianAt (fun y => Φ (f ((extChartAt (𝓡 2) x).symm y)) 2)
        (extChartAt (𝓡 2) x x) =
      chartHessianAt (fun y => f ((extChartAt (𝓡 2) x).symm y) 2)
        (extChartAt (𝓡 2) x x)) ∧
    (∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → x ∉ D → Φ (f x) = f x) ∧
    Φ (f (χ 0)) 2 = c - a + δ := by
  have hzero : (0 : Schoenflies.Plane) ∈ closedBall 0 1 := mem_closedBall_self zero_le_one
  have hΦnear (x : SphereTwo) (hx : IsCriticalPointAt (𝓡 2) (fun y => e y 2) x) :
      (Φ ∘ e) =ᶠ[𝓝 x] e := by
    have hxJ : e x ∉ J := fun hh => hregular x (hJheight _ hh) hx
    filter_upwards [he.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hJ.isOpen_compl.mem_nhds hxJ)] with y hy
    exact hsupport hy
  have hshift (x : SphereTwo) (hx : x ∈ D) :
      (fun y => Φ (f y) 2) =ᶠ[𝓝 x] (fun y => f y 2 + δ) := by
    obtain ⟨v, hv, hvx⟩ := hχD.symm.subset hx
    have hxU : Ψ.symm (f x) ∈ U := by
      rw [← hvx, hcap v hv, Ψ.symm_apply_apply]
      exact hcapU ⟨v, hv, rfl⟩
    filter_upwards [(Ψ.symm.contMDiff.continuous.comp hf).continuousAt.preimage_mem_nhds
      (hU.mem_nhds hxU)] with y hy
    have hh := hmove (Ψ.symm (f y)) hy
    rw [Ψ.apply_symm_apply] at hh
    rw [hh, hheight]
    have hh' := hheight (Ψ.symm (f y))
    rw [Ψ.apply_symm_apply] at hh'
    linarith
  have hshift' (x : SphereTwo) (hx : x ∈ D) : ∃ a' : ℝ,
      ((fun z : EuclideanThree => z 2) ∘ Φ ∘ f) =ᶠ[𝓝 x]
        (fun y => f y 2 + a') := ⟨δ, hshift x hx⟩
  refine ⟨criticalPoints_comp_diffeomorph_replacement_eq
    (h := fun z : EuclideanThree => z 2) he Φ hD hfix himage
    (fun x hx => (hΦnear x hx).self_of_nhds) hshift', ?_, ?_, ?_⟩
  · intro x hx
    exact chartHessianAt_comp_diffeomorph_replacement_eq Φ hD hfix hΦnear hshift' hx
  · intro x hx hxD
    rw [hfix hxD]
    exact (hΦnear x hx).self_of_nhds
  · rw [hcap 0 hzero, hmove _ (hcapU ⟨0, hzero, rfl⟩), hheight,
      EuclideanGeometry.cylinderCap_zero]
    ring

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/CylinderCapMorseTransport.lean ======
