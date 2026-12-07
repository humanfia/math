-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/ProperMap/CompactSupport.lean, DifferentialGeometry/Topology/Homeomorph/SupportedLocalEmbedding.lean, DifferentialGeometry/Topology/Manifold/SectorRounding.lean, DifferentialGeometry/Topology/Manifold/SectorRoundingComparison.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import Submission.DG.Analysis.Calculus.SmoothTransition
import Submission.DG.Topology.Manifold.LocalDiffeomorph.Fiberwise
import Submission.DG.Topology.Embedding.Graph
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Submission.DG.Topology.Manifold.PartialDiffeomorph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/ProperMap/CompactSupport.lean ======
section


open Set Filter
open scoped Topology

theorem IsProperMap.of_eventuallyEq_cocompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f g : X → Y} (hf : IsProperMap f) (hg : Continuous g)
    (heq : g =ᶠ[cocompact X] f) : IsProperMap g := by
  obtain ⟨K, hK, hKeq⟩ := mem_cocompact.mp heq
  rw [isProperMap_iff_ultrafilter_of_t2]
  refine ⟨hg, ?_⟩
  intro U y hy
  by_cases hUK : K ∈ U
  · obtain ⟨x, _, hx⟩ := hK.ultrafilter_le_nhds' U hUK
    exact ⟨x, hx⟩
  · have hUKc : Kᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hUK
    have heqU : g =ᶠ[U] f := by
      filter_upwards [hUKc] with x hx
      exact hKeq hx
    obtain ⟨x, _, hx⟩ := hf.ultrafilter_le_nhds_of_tendsto (hy.congr' heqU)
    exact ⟨x, hx⟩
end
-- ====== end DifferentialGeometry/Topology/ProperMap/CompactSupport.lean ======

-- ====== begin DifferentialGeometry/Topology/Homeomorph/SupportedLocalEmbedding.lean ======
section


open Set Filter
open scoped Topology

namespace Homeomorph

theorem exists_piecewise_of_isClosed {X : Type*} [TopologicalSpace X] [T2Space X]
    {A U K : Set X} {f : X → X} (hA : IsClosed A) (hU : IsOpen U)
    (hf : ContinuousOn f (A ∩ U)) (hinj : InjOn f (A ∩ U))
    (hmap : MapsTo f (A ∩ U) U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hfixed : EqOn f id ((A ∩ U) \ K)) :
    ∃ H : A ≃ₜ ↥((A \ U) ∪ f '' (A ∩ U)),
      (∀ x : A, x.val ∈ U → (H x).val = f x.val) ∧
      ∀ x : A, x.val ∉ K → (H x).val = x.val := by
  classical
  let F : X → X := U.piecewise f id
  have hFfix (x : X) (hx : x ∈ A) (hxK : x ∉ K) : F x = x := by
    by_cases hxU : x ∈ U
    · exact (piecewise_eq_of_mem U f id hxU).trans (hfixed ⟨⟨hx, hxU⟩, hxK⟩)
    · exact piecewise_eq_of_notMem U f id hxU
  have hF : ContinuousOn F A := by
    intro x hx
    by_cases hxU : x ∈ U
    · have hc : ContinuousWithinAt f A x :=
        (continuousWithinAt_inter (hU.mem_nhds hxU)).mp (hf x ⟨hx, hxU⟩)
      apply hc.congr_of_eventuallyEq_of_mem _ hx
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hxU)] with y hy
      exact piecewise_eq_of_mem U f id hy
    · have hxK : x ∉ K := fun h => hxU (hKU h)
      apply continuousWithinAt_id.congr_of_eventuallyEq_of_mem _ hx
      filter_upwards
        [eventually_nhdsWithin_of_eventually_nhds (hK.isClosed.isOpen_compl.mem_nhds hxK),
          self_mem_nhdsWithin] with y hyK hyA
      exact hFfix y hyA hyK
  have hFinj : InjOn F A := by
    intro x hx y hy heq
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · apply hinj ⟨hx, hxU⟩ ⟨hy, hyU⟩
      simpa only [F, piecewise_eq_of_mem U f id hxU, piecewise_eq_of_mem U f id hyU] using heq
    · have hfx := hmap ⟨hx, hxU⟩
      have he : f x = y := by simpa only [F, piecewise_eq_of_mem U f id hxU,
        piecewise_eq_of_notMem U f id hyU, id_eq] using heq
      exact False.elim (hyU (he ▸ hfx))
    · have hfy := hmap ⟨hy, hyU⟩
      have he : x = f y := by
        simpa only [F, piecewise_eq_of_notMem U f id hxU,
          piecewise_eq_of_mem U f id hyU, id_eq] using heq
      exact False.elim (hxU (he.symm ▸ hfy))
    · simpa only [F, piecewise_eq_of_notMem U f id hxU,
        piecewise_eq_of_notMem U f id hyU, id_eq] using heq
  have hc : Continuous (fun x : A => F x.val) := continuousOn_iff_continuous_domRestrict.mp hF
  have hi : Function.Injective (fun x : A => F x.val) := by
    intro x y heq
    exact Subtype.ext (hFinj x.property y.property heq)
  have hrange : range (fun x : A => F x.val) = (A \ U) ∪ f '' (A ∩ U) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hxU : x.val ∈ U
      · right
        exact ⟨x.val, ⟨x.property, hxU⟩, (piecewise_eq_of_mem U f id hxU).symm⟩
      · left
        change F x.val ∈ A \ U
        rw [show F x.val = x.val from piecewise_eq_of_notMem U f id hxU]
        exact ⟨x.property, hxU⟩
    · rintro (hy | ⟨x, hx, rfl⟩)
      · exact ⟨⟨y, hy.1⟩, piecewise_eq_of_notMem U f id hy.2⟩
      · exact ⟨⟨x, hx.1⟩, piecewise_eq_of_mem U f id hx.2⟩
  have hproper : IsProperMap (fun x : A => F x.val) :=
    hA.isClosedEmbedding_subtypeVal.isProperMap.of_eventuallyEq_cocompact hc (by
      filter_upwards [(hA.isClosedEmbedding_subtypeVal.isCompact_preimage hK).compl_mem_cocompact]
        with x hx
      exact hFfix x.val x.property hx)
  have hemb : Topology.IsClosedEmbedding (fun x : A => F x.val) :=
    .of_continuous_injective_isClosedMap hc hi hproper.isClosedMap
  let H := hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨H, ?_, ?_⟩
  · intro x hxU
    exact piecewise_eq_of_mem U f id hxU
  · intro x hxK
    exact hFfix x.val x.property hxK

theorem exists_piecewise_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {A U K : Set X} {f : X → X} (hA : IsCompact A) (hU : IsOpen U)
    (hf : ContinuousOn f (A ∩ U)) (hinj : InjOn f (A ∩ U))
    (hmap : MapsTo f (A ∩ U) U) (hK : IsClosed K) (hKU : K ⊆ U)
    (hfixed : EqOn f id ((A ∩ U) \ K)) :
    ∃ H : A ≃ₜ ↥((A \ U) ∪ f '' (A ∩ U)),
      (∀ x : A, x.val ∈ U → (H x).val = f x.val) ∧
      ∀ x : A, x.val ∉ K → (H x).val = x.val := by
  obtain ⟨H, hH, hHfix⟩ := exists_piecewise_of_isClosed hA.isClosed hU hf hinj hmap
    (hA.inter_right hK) (inter_subset_right.trans hKU)
    (by
      rintro x ⟨hx, hxK⟩
      exact hfixed ⟨hx, fun h => hxK ⟨hx.1, h⟩⟩)
  exact ⟨H, hH, fun x hx => hHfix x (fun h => hx h.2)⟩

end Homeomorph

namespace OpenPartialHomeomorph

theorem exists_homeomorph_eqOn_of_isClosed {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (e : OpenPartialHomeomorph X Y) {A : Set X} (hA : IsClosed A)
    {f : Y → Y} (hf : ContinuousOn f (e '' (A ∩ e.source)))
    (hinj : InjOn f (e '' (A ∩ e.source)))
    (hmap : MapsTo f (e '' (A ∩ e.source)) e.target)
    {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hfixed : EqOn f id ((e '' (A ∩ e.source)) \ K)) :
    ∃ H : A ≃ₜ ↥((A \ e.source) ∪ e.symm '' (f '' (e '' (A ∩ e.source)))),
      (∀ x : A, x.val ∈ e.source → (H x).val = e.symm (f (e x.val))) ∧
      ∀ x : A, x.val ∉ e.symm '' K → (H x).val = x.val := by
  have he : ContinuousOn e (A ∩ e.source) := e.continuousOn.mono inter_subset_right
  have hfe : ContinuousOn (fun x => f (e x)) (A ∩ e.source) :=
    hf.comp he (fun x hx => mem_image_of_mem e hx)
  have htarget (x : X) (hx : x ∈ A ∩ e.source) : f (e x) ∈ e.target :=
    hmap (mem_image_of_mem e hx)
  have hcont : ContinuousOn (fun x => e.symm (f (e x))) (A ∩ e.source) :=
    e.continuousOn_symm.comp hfe htarget
  have hfi : InjOn (fun x => e.symm (f (e x))) (A ∩ e.source) := by
    intro x hx y hy heq
    apply e.injOn hx.2 hy.2
    apply hinj (mem_image_of_mem e hx) (mem_image_of_mem e hy)
    exact e.symm.injOn (htarget x hx) (htarget y hy) heq
  have hL : IsCompact (e.symm '' K) := hK.image_of_continuousOn (e.continuousOn_symm.mono hKt)
  obtain ⟨H, hH, hHfix⟩ := Homeomorph.exists_piecewise_of_isClosed hA e.open_source
    hcont hfi (fun x hx => e.map_target (htarget x hx)) hL
    (by rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hKt hy))
    (by
      rintro x ⟨hx, hxK⟩
      have heK : e x ∉ K := fun h => hxK ⟨e x, h, e.left_inv hx.2⟩
      change e.symm (f (e x)) = x
      rw [hfixed ⟨mem_image_of_mem e hx, heK⟩, id_eq, e.left_inv hx.2])
  have heq : (A \ e.source) ∪ (fun x => e.symm (f (e x))) '' (A ∩ e.source) =
      (A \ e.source) ∪ e.symm '' (f '' (e '' (A ∩ e.source))) := by
    rw [image_image, image_image]
  exact ⟨H.trans (Homeomorph.setCongr heq), hH, hHfix⟩

theorem exists_homeomorph_eqOn_of_isCompact {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (e : OpenPartialHomeomorph X Y) {A : Set X} (hA : IsCompact A)
    {f : Y → Y} (hf : ContinuousOn f (e '' (A ∩ e.source)))
    (hinj : InjOn f (e '' (A ∩ e.source)))
    (hmap : MapsTo f (e '' (A ∩ e.source)) e.target)
    {K : Set Y} (hK : IsCompact K) (hKt : K ⊆ e.target)
    (hfixed : EqOn f id ((e '' (A ∩ e.source)) \ K)) :
    ∃ H : A ≃ₜ ↥((A \ e.source) ∪ e.symm '' (f '' (e '' (A ∩ e.source)))),
      (∀ x : A, x.val ∈ e.source → (H x).val = e.symm (f (e x.val))) ∧
      ∀ x : A, x.val ∉ e.symm '' K → (H x).val = x.val := by
  exact e.exists_homeomorph_eqOn_of_isClosed hA.isClosed hf hinj hmap hK hKt hfixed

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/Homeomorph/SupportedLocalEmbedding.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SectorRounding.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Real.smoothAbs

noncomputable def homeomorphIci {ε : ℝ} (hε : 0 < ε) :
    Ici (0 : ℝ) ≃ₜ Ici (Real.smoothAbs ε 0) :=
  ((StrictMonoOn.orderIso (Real.smoothAbs ε) (Ici 0) (strictMonoOn_Ici hε)).trans
    (Set.orderIsoOfEq _ _ (image_Ici hε))).toHomeomorph

@[simp] theorem homeomorphIci_apply {ε : ℝ} (hε : 0 < ε) (x : Ici (0 : ℝ)) :
    (homeomorphIci hε x).val = Real.smoothAbs ε x.val := rfl

end Real.smoothAbs

namespace Homeomorph

noncomputable def smoothAbsEpigraph {ε : ℝ} (hε : 0 < ε) :
    {p : ℝ × ℝ | |p.1| ≤ p.2} ≃ₜ {p : ℝ × ℝ | Real.smoothAbs ε p.1 ≤ p.2} := by
  let η := Real.smoothAbs.homeomorphIci hε
  have hη (x : Ici (0 : ℝ)) : (η x).val = Real.smoothAbs ε x.val := rfl
  have hinv (q : {p : ℝ × ℝ | Real.smoothAbs ε p.1 ≤ p.2}) :
      Real.smoothAbs ε 0 ≤ q.val.2 :=
    (Real.smoothAbs.apply_zero_le hε q.val.1).trans q.property
  let inv (q : {p : ℝ × ℝ | Real.smoothAbs ε p.1 ≤ p.2}) : ℝ :=
    (η.symm ⟨q.val.2, hinv q⟩).val
  have hinvval (q : {p : ℝ × ℝ | Real.smoothAbs ε p.1 ≤ p.2}) :
      Real.smoothAbs ε (inv q) = q.val.2 :=
    congrArg Subtype.val (η.apply_symm_apply ⟨q.val.2, hinv q⟩)
  have hinvpos (q : {p : ℝ × ℝ | Real.smoothAbs ε p.1 ≤ p.2}) : 0 ≤ inv q :=
    (η.symm ⟨q.val.2, hinv q⟩).property
  refine
    { toFun := fun p => ⟨(p.val.1, Real.smoothAbs ε p.val.2), ?_⟩
      invFun := fun q => ⟨(q.val.1, inv q), ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change Real.smoothAbs ε p.val.1 ≤ Real.smoothAbs ε p.val.2
    rw [← Real.smoothAbs.abs hε.ne' p.val.1]
    exact (Real.smoothAbs.strictMonoOn_Ici hε).monotoneOn (abs_nonneg p.val.1)
      ((abs_nonneg p.val.1).trans p.property) p.property
  · apply (Real.smoothAbs.strictMonoOn_Ici hε).le_iff_le
      (show |q.val.1| ∈ Ici 0 by exact abs_nonneg q.val.1) (show inv q ∈ Ici 0 from hinvpos q) |>.mp
    rw [Real.smoothAbs.abs hε.ne', hinvval]
    exact q.property
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply (Real.smoothAbs.strictMonoOn_Ici hε).injOn (hinvpos _)
        ((abs_nonneg p.val.1).trans p.property)
      exact hinvval _
  · intro q
    apply Subtype.ext
    exact Prod.ext rfl (hinvval q)
  · exact (continuous_subtype_val.fst.prodMk
      ((Real.smoothAbs.contDiff ε).continuous.comp continuous_subtype_val.snd)).subtype_mk _
  · have hc : Continuous inv :=
      (η.symm.continuous.comp (continuous_subtype_val.snd.subtype_mk hinv)).subtype_val
    exact (continuous_subtype_val.fst.prodMk hc).subtype_mk _

@[simp] theorem smoothAbsEpigraph_apply {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | |p.1| ≤ p.2}) :
    (smoothAbsEpigraph hε p).val = (p.val.1, Real.smoothAbs ε p.val.2) := rfl

theorem smoothAbsEpigraph_apply_eq_self {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | |p.1| ≤ p.2}) (hp : ε ≤ p.val.2) :
    (smoothAbsEpigraph hε p).val = p.val := by
  rw [smoothAbsEpigraph_apply, Real.smoothAbs.eq_self_of_le hε hp]

theorem smoothAbsEpigraph_snd_le {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | |p.1| ≤ p.2}) (hp : p.val.2 ≤ ε) :
    (smoothAbsEpigraph hε p).val.2 ≤ ε := by
  change Real.smoothAbs ε p.val.2 ≤ ε
  calc
    Real.smoothAbs ε p.val.2 ≤ Real.smoothAbs ε ε :=
      (Real.smoothAbs.strictMonoOn_Ici hε).monotoneOn
        ((abs_nonneg p.val.1).trans p.property) hε.le hp
    _ = ε := Real.smoothAbs.eq_self_of_le hε le_rfl

theorem smoothAbsEpigraph_image_boundary {ε : ℝ} (hε : 0 < ε) :
    smoothAbsEpigraph hε '' {p | p.val.2 = |p.val.1|} =
      {p | p.val.2 = Real.smoothAbs ε p.val.1} := by
  let R := smoothAbsEpigraph hε
  have hR (p : {p : ℝ × ℝ | |p.1| ≤ p.2}) :
      (R p).val = (p.val.1, Real.smoothAbs ε p.val.2) := rfl
  have hiff (p : {p : ℝ × ℝ | |p.1| ≤ p.2}) :
      (R p).val.2 = Real.smoothAbs ε (R p).val.1 ↔ p.val.2 = |p.val.1| := by
    rw [hR]
    change Real.smoothAbs ε p.val.2 = Real.smoothAbs ε p.val.1 ↔ _
    rw [← Real.smoothAbs.abs hε.ne' p.val.1]
    exact (Real.smoothAbs.strictMonoOn_Ici hε).injOn.eq_iff
      ((abs_nonneg p.val.1).trans p.property) (abs_nonneg p.val.1)
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hiff q).mpr hq
  · intro hp
    refine ⟨R.symm p, (hiff _).mp ?_, R.apply_symm_apply p⟩
    rwa [R.apply_symm_apply]

end Homeomorph


namespace DifferentialGeometry.Topology.Manifold

theorem isLocalDiffeomorphAt_prod_smoothAbs {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {ε : ℝ} (hε : 0 < ε) {p : P × ℝ} (hp : 0 < p.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × ℝ) 𝓘(ℝ, P × ℝ) ∞
      (fun z : P × ℝ => (z.1, Real.smoothAbs ε z.2)) p := by
  apply isLocalDiffeomorphAt_prod_of_injective_fderiv isOpen_univ
    ((Real.smoothAbs.contDiff ε).comp contDiff_snd).contDiffOn (mem_univ p)
  intro x y hxy
  simp only [fderiv_eq_smul_deriv, smul_eq_mul] at hxy
  exact mul_right_cancel₀ (Real.smoothAbs.deriv_pos hε hp).ne' hxy

theorem isSmoothEmbedding_smoothAbs_graph (ε : ℝ) :
    _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun r : ℝ => (r, Real.smoothAbs ε r)) :=
  _root_.Manifold.IsSmoothEmbedding.id.graph (Real.smoothAbs.contDiff ε)

theorem isSmoothEmbedding_neg_smoothAbs_graph (ε : ℝ) :
    _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun r : ℝ => (-r, Real.smoothAbs ε r)) := by
  have h := (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.isSmoothEmbedding.graph
    ((Real.smoothAbs.contDiff ε).comp contDiff_neg)
  simpa only [ContinuousLinearEquiv.coe_toDiffeomorph, ContinuousLinearEquiv.neg_apply, Function.comp_def, neg_neg] using h

end DifferentialGeometry.Topology.Manifold

namespace Homeomorph

private noncomputable def cornerCoordinates : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun p := ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
  map_add' := by intro p q; ext <;> dsimp <;> ring
  map_smul' := by intro c p; ext <;> dsimp <;> ring
  left_inv := by intro p; ext <;> dsimp <;> ring
  right_inv := by intro p; ext <;> dsimp <;> ring
  continuous_toFun := (continuous_fst.sub continuous_snd).prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := ((continuous_fst.add continuous_snd).div_const 2).prodMk
    ((continuous_snd.sub continuous_fst).div_const 2)

private noncomputable def quadrantCoordinates : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ≃ₜ
    {p : ℝ × ℝ | |p.1| ≤ p.2} :=
  cornerCoordinates.toHomeomorph.subtype (by
    intro p
    change (0 ≤ p.1 ∧ 0 ≤ p.2) ↔ |p.1 - p.2| ≤ p.1 + p.2
    rw [abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2])

private noncomputable def roundedQuadrantCoordinates (ε : ℝ) :
    {p : ℝ × ℝ | Real.smoothAbs ε (p.1 - p.2) ≤ p.1 + p.2} ≃ₜ
      {p : ℝ × ℝ | Real.smoothAbs ε p.1 ≤ p.2} :=
  cornerCoordinates.toHomeomorph.subtype (fun _ => Iff.rfl)

noncomputable def smoothAbsQuadrant {ε : ℝ} (hε : 0 < ε) :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} ≃ₜ
      {p : ℝ × ℝ | Real.smoothAbs ε (p.1 - p.2) ≤ p.1 + p.2} :=
  (quadrantCoordinates.trans (smoothAbsEpigraph hε)).trans (roundedQuadrantCoordinates ε).symm

@[simp] theorem smoothAbsQuadrant_apply {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
    (smoothAbsQuadrant hε p).val =
      ((p.val.1 - p.val.2 + Real.smoothAbs ε (p.val.1 + p.val.2)) / 2,
        (Real.smoothAbs ε (p.val.1 + p.val.2) - (p.val.1 - p.val.2)) / 2) := rfl

theorem smoothAbsQuadrant_apply_eq_self {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) (hp : ε ≤ p.val.1 + p.val.2) :
    (smoothAbsQuadrant hε p).val = p.val := by
  rw [smoothAbsQuadrant_apply, Real.smoothAbs.eq_self_of_le hε hp]
  ext <;> dsimp <;> ring

theorem smoothAbsQuadrant_sum_le {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) (hp : p.val.1 + p.val.2 ≤ ε) :
    (smoothAbsQuadrant hε p).val.1 + (smoothAbsQuadrant hε p).val.2 ≤ ε := by
  rw [smoothAbsQuadrant_apply]
  have h := (Real.smoothAbs.strictMonoOn_Ici hε).monotoneOn
    (show p.val.1 + p.val.2 ∈ Ici 0 from add_nonneg p.property.1 p.property.2) hε.le hp
  rw [Real.smoothAbs.eq_self_of_le hε le_rfl] at h
  dsimp
  linarith

theorem smoothAbsQuadrant_nonneg {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
    0 ≤ (smoothAbsQuadrant hε p).val.1 ∧ 0 ≤ (smoothAbsQuadrant hε p).val.2 := by
  let q := (smoothAbsQuadrant hε p).val
  have hs : Real.smoothAbs ε (q.1 - q.2) ≤ q.1 + q.2 := (smoothAbsQuadrant hε p).property
  have ha := (Real.smoothAbs.sub_abs_mem_Icc hε (q.1 - q.2)).1
  have hl := neg_abs_le (q.1 - q.2)
  have hr := le_abs_self (q.1 - q.2)
  constructor <;> linarith

end Homeomorph

namespace OpenPartialHomeomorph

theorem exists_homeomorph_smoothAbs_quadrant_of_isClosed {X P : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace P] [CompactSpace P]
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    {A : Set X} (hA : IsClosed A) {ε : ℝ} (hε : 0 < ε)
    (hraw : ∀ p ∈ e.target, e.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e.target) :
    ∃ H : A ≃ₜ ↥((A \ e.source) ∪ e.symm ''
      (e.target ∩ {p | Real.smoothAbs ε (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2})),
      (∀ x : A, x.val ∈ e.source → (H x).val = e.symm
        ((e x.val).1,
          (((e x.val).2.1 - (e x.val).2.2 +
            Real.smoothAbs ε ((e x.val).2.1 + (e x.val).2.2)) / 2,
          (Real.smoothAbs ε ((e x.val).2.1 + (e x.val).2.2) -
            ((e x.val).2.1 - (e x.val).2.2)) / 2))) ∧
      ∀ x : A, x.val ∉ e.symm ''
        {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} →
        (H x).val = x.val := by
  let Q : Set (P × (ℝ × ℝ)) := {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2}
  let K : Set (P × (ℝ × ℝ)) := {p | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε}
  let F : P × (ℝ × ℝ) → P × (ℝ × ℝ) := fun p =>
    (p.1, ((p.2.1 - p.2.2 + Real.smoothAbs ε (p.2.1 + p.2.2)) / 2,
      (Real.smoothAbs ε (p.2.1 + p.2.2) - (p.2.1 - p.2.2)) / 2))
  let R := Homeomorph.smoothAbsQuadrant hε
  have hF (p : P × (ℝ × ℝ)) (hp : p ∈ Q) : F p = (p.1, (R ⟨p.2, hp⟩).val) := rfl
  have hFid (p : P × (ℝ × ℝ)) (hp : p ∈ Q) (hεp : ε ≤ p.2.1 + p.2.2) : F p = p := by
    rw [hF p hp, Homeomorph.smoothAbsQuadrant_apply_eq_self hε _ hεp]
  have hFK (p : P × (ℝ × ℝ)) (hp : p ∈ K) : F p ∈ K := by
    have hn := Homeomorph.smoothAbsQuadrant_nonneg hε ⟨p.2, hp.1, hp.2.1⟩
    have hs := Homeomorph.smoothAbsQuadrant_sum_le hε ⟨p.2, hp.1, hp.2.1⟩ hp.2.2
    exact ⟨hn.1, hn.2, hs⟩
  have hK : IsCompact K := by
    have hc := (isCompact_univ (X := P)).prod ((isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := ε)))
    have hclosed : IsClosed K := (isClosed_le continuous_const continuous_snd.fst).inter
      ((isClosed_le continuous_const continuous_snd.snd).inter
        (isClosed_le (continuous_snd.fst.add continuous_snd.snd) continuous_const))
    apply hc.of_isClosed_subset hclosed
    intro p hp
    exact ⟨mem_univ _, ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩,
      ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  have hsource : e '' (A ∩ e.source) = e.target ∩ Q := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨e.map_source hx.2, (hraw _ (e.map_source hx.2)).mp ?_⟩
      rw [e.left_inv hx.2]
      exact hx.1
    · intro hp
      exact ⟨e.symm p, ⟨(hraw p hp.1).mpr hp.2, e.map_target hp.1⟩, e.right_inv hp.1⟩
  have hcont : Continuous F := by
    have hf := (Real.smoothAbs.contDiff ε).continuous.comp
      (continuous_snd.fst.add continuous_snd.snd : Continuous (fun p : P × (ℝ × ℝ) => p.2.1 + p.2.2))
    exact continuous_fst.prodMk
      (((continuous_snd.fst.sub continuous_snd.snd).add hf).div_const 2 |>.prodMk
        ((hf.sub (continuous_snd.fst.sub continuous_snd.snd)).div_const 2))
  have hinj : InjOn F Q := by
    intro p hp q hq heq
    have heq1 := congrArg Prod.fst heq
    have heq2 : R ⟨p.2, hp⟩ = R ⟨q.2, hq⟩ := Subtype.ext (congrArg Prod.snd heq)
    exact Prod.ext heq1 (congrArg Subtype.val (R.injective heq2))
  have hmap : MapsTo F (e.target ∩ Q) e.target := by
    intro p hp
    by_cases hεp : ε ≤ p.2.1 + p.2.2
    · rw [hFid p hp.2 hεp]
      exact hp.1
    · exact hstrip (hFK p ⟨hp.2.1, hp.2.2, (lt_of_not_ge hεp).le⟩)
  have hfixed : EqOn F id ((e.target ∩ Q) \ K) := by
    intro p hp
    apply hFid p hp.1.2
    by_contra h
    exact hp.2 ⟨hp.1.2.1, hp.1.2.2, (lt_of_not_ge h).le⟩
  have himage : F '' (e.target ∩ Q) =
      e.target ∩ {p | Real.smoothAbs ε (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hmap hq, (R ⟨q.2, hq.2⟩).property⟩
    · intro hp
      let q : P × (ℝ × ℝ) := (p.1, (R.symm ⟨p.2, hp.2⟩).val)
      have hq : q ∈ Q := (R.symm ⟨p.2, hp.2⟩).property
      have hFq : F q = p := by
        rw [hF q hq]
        have hr : R ⟨q.2, hq⟩ = ⟨p.2, hp.2⟩ := R.apply_symm_apply ⟨p.2, hp.2⟩
        rw [hr]
      have hqt : q ∈ e.target := by
        by_cases hεq : ε ≤ q.2.1 + q.2.2
        · have hqp : q = p := (hFid q hq hεq).symm.trans hFq
          rw [hqp]
          exact hp.1
        · exact hstrip ⟨hq.1, hq.2, (lt_of_not_ge hεq).le⟩
      exact ⟨q, ⟨hqt, hq⟩, hFq⟩
  obtain ⟨H, hH, hHfix⟩ := e.exists_homeomorph_eqOn_of_isClosed hA hcont.continuousOn
    (by rw [hsource]; exact hinj.mono inter_subset_right)
    (by rw [hsource]; exact hmap) hK hstrip (by rwa [hsource])
  have heq : (A \ e.source) ∪ e.symm '' (F '' (e '' (A ∩ e.source))) =
      (A \ e.source) ∪ e.symm ''
        (e.target ∩ {p | Real.smoothAbs ε (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2}) := by
    rw [hsource, himage]
  exact ⟨H.trans (Homeomorph.setCongr heq), hH, hHfix⟩

theorem exists_homeomorph_smoothAbs_quadrant {X P : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace P] [CompactSpace P]
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    {A : Set X} (hA : IsCompact A) {ε : ℝ} (hε : 0 < ε)
    (hraw : ∀ p ∈ e.target, e.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e.target) :
    ∃ H : A ≃ₜ ↥((A \ e.source) ∪ e.symm ''
      (e.target ∩ {p | Real.smoothAbs ε (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2})),
      (∀ x : A, x.val ∈ e.source → (H x).val = e.symm
        ((e x.val).1,
          (((e x.val).2.1 - (e x.val).2.2 +
            Real.smoothAbs ε ((e x.val).2.1 + (e x.val).2.2)) / 2,
          (Real.smoothAbs ε ((e x.val).2.1 + (e x.val).2.2) -
            ((e x.val).2.1 - (e x.val).2.2)) / 2))) ∧
      ∀ x : A, x.val ∉ e.symm ''
        {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} →
        (H x).val = x.val := by
  exact e.exists_homeomorph_smoothAbs_quadrant_of_isClosed hA.isClosed hε hraw hstrip

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology.Manifold

theorem isLocalDiffeomorphAt_smoothAbs_quadrant {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {ε : ℝ} (hε : 0 < ε) {p : P × (ℝ × ℝ)} (hp : 0 < p.2.1 + p.2.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, P × (ℝ × ℝ)) 𝓘(ℝ, P × (ℝ × ℝ)) ∞
      (fun z : P × (ℝ × ℝ) => (z.1,
        ((z.2.1 - z.2.2 + Real.smoothAbs ε (z.2.1 + z.2.2)) / 2,
        (Real.smoothAbs ε (z.2.1 + z.2.2) - (z.2.1 - z.2.2)) / 2))) p := by
  let c : (P × (ℝ × ℝ)) ≃L[ℝ] ((P × ℝ) × ℝ) :=
    ((ContinuousLinearEquiv.refl ℝ P).prodCongr Homeomorph.cornerCoordinates).trans
      (ContinuousLinearEquiv.prodAssoc ℝ P ℝ ℝ).symm
  have h := (c.toDiffeomorph.isLocalDiffeomorph p).comp
    𝓘(ℝ, (P × ℝ) × ℝ) ((P × ℝ) × ℝ)
    (isLocalDiffeomorphAt_prod_smoothAbs hε (p := c p) hp)
  have h' := h.comp 𝓘(ℝ, P × (ℝ × ℝ)) (P × (ℝ × ℝ))
    (c.symm.toDiffeomorph.isLocalDiffeomorph _)
  exact h'

theorem isSmoothEmbedding_smoothAbs_quadrant_boundary (ε : ℝ) :
    _root_.Manifold.IsSmoothEmbedding 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun r : ℝ => ((r + Real.smoothAbs ε r) / 2, (Real.smoothAbs ε r - r) / 2)) :=
  (isSmoothEmbedding_smoothAbs_graph ε).diffeomorph_comp
    Homeomorph.cornerCoordinates.symm.toDiffeomorph

end DifferentialGeometry.Topology.Manifold

namespace Homeomorph

theorem smoothAbsQuadrant_sub {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
    (smoothAbsQuadrant hε p).val.1 - (smoothAbsQuadrant hε p).val.2 = p.val.1 - p.val.2 := by
  rw [smoothAbsQuadrant_apply]
  dsimp
  ring

theorem smoothAbsQuadrant_sum {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
    (smoothAbsQuadrant hε p).val.1 + (smoothAbsQuadrant hε p).val.2 =
      Real.smoothAbs ε (p.val.1 + p.val.2) := by
  rw [smoothAbsQuadrant_apply]
  dsimp
  ring

theorem smoothAbsQuadrant_image_horizontal_axis {ε : ℝ} (hε : 0 < ε) :
    smoothAbsQuadrant hε '' {p | p.val.2 = 0} =
      {p | p.val.1 + p.val.2 = Real.smoothAbs ε (p.val.1 - p.val.2) ∧
        0 ≤ p.val.1 - p.val.2} := by
  let R := smoothAbsQuadrant hε
  have hiff (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
      (R p).val.1 + (R p).val.2 = Real.smoothAbs ε ((R p).val.1 - (R p).val.2) ∧
        0 ≤ (R p).val.1 - (R p).val.2 ↔ p.val.2 = 0 := by
    rw [smoothAbsQuadrant_sub hε p, smoothAbsQuadrant_sum hε p]
    constructor
    · intro h
      have he := (Real.smoothAbs.strictMonoOn_Ici hε).injOn
        (add_nonneg p.property.1 p.property.2) h.2 h.1
      linarith
    · intro hp
      simp only [hp, add_zero, sub_zero, true_and]
      exact p.property.1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hiff q).mpr hq
  · intro hp
    refine ⟨R.symm p, (hiff _).mp ?_, R.apply_symm_apply p⟩
    rwa [R.apply_symm_apply]

theorem smoothAbsQuadrant_image_vertical_axis {ε : ℝ} (hε : 0 < ε) :
    smoothAbsQuadrant hε '' {p | p.val.1 = 0} =
      {p | p.val.1 + p.val.2 = Real.smoothAbs ε (p.val.1 - p.val.2) ∧
        p.val.1 - p.val.2 ≤ 0} := by
  let R := smoothAbsQuadrant hε
  have hiff (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
      (R p).val.1 + (R p).val.2 = Real.smoothAbs ε ((R p).val.1 - (R p).val.2) ∧
        (R p).val.1 - (R p).val.2 ≤ 0 ↔ p.val.1 = 0 := by
    rw [smoothAbsQuadrant_sub hε p, smoothAbsQuadrant_sum hε p, ← Real.smoothAbs.neg hε.ne' (p.val.1 - p.val.2)]
    constructor
    · intro h
      have he := (Real.smoothAbs.strictMonoOn_Ici hε).injOn
        (add_nonneg p.property.1 p.property.2) (neg_nonneg.mpr h.2) h.1
      linarith
    · intro hp
      rw [hp]
      simp only [zero_add, zero_sub, neg_neg]
      exact ⟨trivial, neg_nonpos.mpr p.property.2⟩
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (hiff q).mpr hq
  · intro hp
    refine ⟨R.symm p, (hiff _).mp ?_, R.apply_symm_apply p⟩
    rwa [R.apply_symm_apply]

end Homeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SectorRounding.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/SectorRoundingComparison.lean ======
section


open Set
open scoped ContDiff Manifold

namespace Real.smoothAbs

noncomputable def quadrantMap (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - p.2 + Real.smoothAbs ε (p.1 + p.2)) / 2,
    (Real.smoothAbs ε (p.1 + p.2) - (p.1 - p.2)) / 2)

@[simp] theorem quadrantMap_eq_smoothAbsQuadrant {ε : ℝ} (hε : 0 < ε)
    (p : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2}) :
    quadrantMap ε p.val = (Homeomorph.smoothAbsQuadrant hε p).val := rfl

theorem quadrantMap_eq_self {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : ε ≤ p.1 + p.2) : quadrantMap ε p = p := by
  simp only [quadrantMap, Real.smoothAbs.eq_self_of_le hε hp]
  ext <;> dsimp <;> ring

theorem quadrantMap_mem_strip {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (hp : 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ ε) :
    0 ≤ (quadrantMap ε p).1 ∧ 0 ≤ (quadrantMap ε p).2 ∧
      (quadrantMap ε p).1 + (quadrantMap ε p).2 ≤ ε := by
  let q : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2} := ⟨p, hp.1, hp.2.1⟩
  exact ⟨(Homeomorph.smoothAbsQuadrant_nonneg hε q).1,
    (Homeomorph.smoothAbsQuadrant_nonneg hε q).2,
    Homeomorph.smoothAbsQuadrant_sum_le hε q hp.2.2⟩

end Real.smoothAbs

namespace OpenPartialHomeomorph

variable {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]

noncomputable def smoothAbsQuadrantMap
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) (ε : ℝ) (x : X) : X :=
  e.symm ((e x).1, Real.smoothAbs.quadrantMap ε (e x).2)

def smoothAbsQuadrantSet
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) (A : Set X) (ε : ℝ) : Set X :=
  (A \ e.source) ∪ e.symm ''
    (e.target ∩ {p | Real.smoothAbs ε (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2})

theorem mem_smoothAbsQuadrantSet_iff
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) (A : Set X) (ε : ℝ)
    {x : X} (hx : x ∈ e.source) :
    x ∈ e.smoothAbsQuadrantSet A ε ↔
      Real.smoothAbs ε ((e x).2.1 - (e x).2.2) ≤ (e x).2.1 + (e x).2.2 := by
  constructor
  · rintro (h | ⟨p, hp, he⟩)
    · exact False.elim (h.2 hx)
    · have he' : e x = p := by rw [← he, e.right_inv hp.1]
      rw [he']
      exact hp.2
  · intro h
    exact Or.inr ⟨e x, ⟨e.map_source hx, h⟩, e.left_inv hx⟩

theorem isImage_smoothAbsQuadrantSet
    (e₀ : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (e₁ : OpenPartialHomeomorph Y (P × (ℝ × ℝ))) (A₀ : Set X) (A₁ : Set Y) (ε : ℝ) :
    (e₀.trans e₁.symm).IsImage (e₀.smoothAbsQuadrantSet A₀ ε)
      (e₁.smoothAbsQuadrantSet A₁ ε) := by
  intro x hx
  symm
  have hx₀ : x ∈ e₀.source := hx.1
  have hx₁ : e₀ x ∈ e₁.target := hx.2
  change x ∈ e₀.smoothAbsQuadrantSet A₀ ε ↔
    e₁.symm (e₀ x) ∈ e₁.smoothAbsQuadrantSet A₁ ε
  rw [e₀.mem_smoothAbsQuadrantSet_iff A₀ ε hx₀,
    e₁.mem_smoothAbsQuadrantSet_iff A₁ ε (e₁.map_target hx₁), e₁.right_inv hx₁]

theorem isImage_of_quadrant_charts
    (e₀ : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (e₁ : OpenPartialHomeomorph Y (P × (ℝ × ℝ)))
    {A₀ : Set X} {A₁ : Set Y}
    (h₀ : ∀ p ∈ e₀.target, e₀.symm p ∈ A₀ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (h₁ : ∀ p ∈ e₁.target, e₁.symm p ∈ A₁ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    (e₀.trans e₁.symm).IsImage A₀ A₁ := by
  intro x hx
  symm
  have hx₀ : x ∈ e₀.source := hx.1
  have hx₁ : e₀ x ∈ e₁.target := hx.2
  change x ∈ A₀ ↔ e₁.symm (e₀ x) ∈ A₁
  rw [h₁ _ hx₁, ← h₀ _ (e₀.map_source hx₀), e₀.left_inv hx₀]

theorem smoothAbsQuadrantMap_coordinate_mem_target
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e.target) {p : P × (ℝ × ℝ)} (hp : p ∈ e.target)
    (hq : 0 ≤ p.2.1 ∧ 0 ≤ p.2.2) :
    (p.1, Real.smoothAbs.quadrantMap ε p.2) ∈ e.target := by
  by_cases h : ε ≤ p.2.1 + p.2.2
  · rw [Real.smoothAbs.quadrantMap_eq_self hε h]
    exact hp
  · exact hstrip (Real.smoothAbs.quadrantMap_mem_strip hε
      ⟨hq.1, hq.2, (lt_of_not_ge h).le⟩)

theorem smoothAbsQuadrantMap_trans
    (e₀ : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (e₁ : OpenPartialHomeomorph Y (P × (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε)
    (hstrip₀ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₀.target) {x : X} (hx : x ∈ (e₀.trans e₁.symm).source)
    (hq : 0 ≤ (e₀ x).2.1 ∧ 0 ≤ (e₀ x).2.2) :
    e₁.smoothAbsQuadrantMap ε ((e₀.trans e₁.symm) x) =
      (e₀.trans e₁.symm) (e₀.smoothAbsQuadrantMap ε x) := by
  have ht := e₀.smoothAbsQuadrantMap_coordinate_mem_target hε hstrip₀ (e₀.map_source hx.1) hq
  change e₁.symm ((e₁ (e₁.symm (e₀ x))).1,
    Real.smoothAbs.quadrantMap ε (e₁ (e₁.symm (e₀ x))).2) =
      e₁.symm (e₀ (e₀.symm ((e₀ x).1, Real.smoothAbs.quadrantMap ε (e₀ x).2)))
  have hx₁ : e₀ x ∈ e₁.target := hx.2
  rw [e₁.right_inv hx₁, e₀.right_inv ht]

theorem smoothAbsQuadrantMap_mem_trans_source
    (e₀ : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (e₁ : OpenPartialHomeomorph Y (P × (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε)
    (hstrip₀ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₀.target)
    (hstrip₁ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₁.target) {x : X} (hx : x ∈ (e₀.trans e₁.symm).source)
    (hq : 0 ≤ (e₀ x).2.1 ∧ 0 ≤ (e₀ x).2.2) :
    e₀.smoothAbsQuadrantMap ε x ∈ (e₀.trans e₁.symm).source := by
  have ht₀ := e₀.smoothAbsQuadrantMap_coordinate_mem_target hε hstrip₀ (e₀.map_source hx.1) hq
  have ht₁ := e₁.smoothAbsQuadrantMap_coordinate_mem_target hε hstrip₁ hx.2 hq
  refine ⟨e₀.map_target ht₀, ?_⟩
  change e₀ (e₀.symm ((e₀ x).1, Real.smoothAbs.quadrantMap ε (e₀ x).2)) ∈ e₁.target
  rwa [e₀.right_inv ht₀]


theorem eqOn_unrounding_of_quadrant_charts
    (e₀ : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (e₁ : OpenPartialHomeomorph Y (P × (ℝ × ℝ)))
    {A₀ : Set X} {A₁ : Set Y} {ε : ℝ} (hε : 0 < ε)
    (hraw₀ : ∀ p ∈ e₀.target, e₀.symm p ∈ A₀ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hraw₁ : ∀ p ∈ e₁.target, e₁.symm p ∈ A₁ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip₀ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₀.target)
    (R₀ : A₀ ≃ₜ e₀.smoothAbsQuadrantSet A₀ ε)
    (R₁ : A₁ ≃ₜ e₁.smoothAbsQuadrantSet A₁ ε)
    (hR₀ : ∀ x : A₀, x.val ∈ e₀.source → (R₀ x).val = e₀.smoothAbsQuadrantMap ε x.val)
    (hR₁ : ∀ y : A₁, y.val ∈ e₁.source → (R₁ y).val = e₁.smoothAbsQuadrantMap ε y.val)
    (Q : e₀.smoothAbsQuadrantSet A₀ ε → e₁.smoothAbsQuadrantSet A₁ ε)
    {W : Set X} (hQ : ∀ z, z.val ∈ W → (Q z).val = (e₀.trans e₁.symm) z.val) :
    EqOn (fun x : A₀ => (R₁.symm (Q (R₀ x))).val)
      (fun x => (e₀.trans e₁.symm) x.val)
      {x | x.val ∈ (e₀.trans e₁.symm).source ∧ (R₀ x).val ∈ W} := by
  intro x hx
  have hx₀ : x.val ∈ e₀.source := hx.1.1
  have hx₁ : e₀ x.val ∈ e₁.target := hx.1.2
  have hq : 0 ≤ (e₀ x.val).2.1 ∧ 0 ≤ (e₀ x.val).2.2 := by
    apply (hraw₀ _ (e₀.map_source hx₀)).mp
    rw [e₀.left_inv hx₀]
    exact x.property
  have hy : (e₀.trans e₁.symm) x.val ∈ A₁ :=
    (e₀.isImage_of_quadrant_charts e₁ hraw₀ hraw₁ hx.1).mpr x.property
  let y : A₁ := ⟨(e₀.trans e₁.symm) x.val, hy⟩
  have hRy : R₁ y = Q (R₀ x) := by
    apply Subtype.ext
    rw [hR₁ y (e₁.map_target hx₁), hQ _ hx.2, hR₀ x hx₀]
    exact e₀.smoothAbsQuadrantMap_trans e₁ hε hstrip₀ hx.1 hq
  change (R₁.symm (Q (R₀ x))).val = (e₀.trans e₁.symm) x.val
  rw [← hRy, R₁.symm_apply_apply]

theorem exists_homeomorph_smoothAbs_quadrant_comparison [T2Space X] [T2Space Y] [CompactSpace P]
    (e₀ : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (e₁ : OpenPartialHomeomorph Y (P × (ℝ × ℝ)))
    {A₀ : Set X} {A₁ : Set Y} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    {ε : ℝ} (hε : 0 < ε)
    (hraw₀ : ∀ p ∈ e₀.target, e₀.symm p ∈ A₀ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hraw₁ : ∀ p ∈ e₁.target, e₁.symm p ∈ A₁ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip₀ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₀.target)
    (hstrip₁ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₁.target) :
    ∃ (R₀ : A₀ ≃ₜ e₀.smoothAbsQuadrantSet A₀ ε)
      (R₁ : A₁ ≃ₜ e₁.smoothAbsQuadrantSet A₁ ε),
      (∀ x : A₀, x.val ∈ e₀.source → (R₀ x).val = e₀.smoothAbsQuadrantMap ε x.val) ∧
      (∀ y : A₁, y.val ∈ e₁.source → (R₁ y).val = e₁.smoothAbsQuadrantMap ε y.val) ∧
      ∀ (Q : e₀.smoothAbsQuadrantSet A₀ ε → e₁.smoothAbsQuadrantSet A₁ ε)
        (W : Set X), IsOpen W →
        (∀ z, z.val ∈ W → (Q z).val = (e₀.trans e₁.symm) z.val) →
        ∃ U : Set X, IsOpen U ∧ U ⊆ (e₀.trans e₁.symm).source ∧
          (∀ x : A₀, x.val ∈ U ↔ x.val ∈ (e₀.trans e₁.symm).source ∧ (R₀ x).val ∈ W) ∧
          ∀ x : A₀, x.val ∈ U →
            (R₁.symm (Q (R₀ x))).val = (e₀.trans e₁.symm) x.val := by
  obtain ⟨R₀, hR₀, _⟩ := e₀.exists_homeomorph_smoothAbs_quadrant hA₀ hε hraw₀ hstrip₀
  obtain ⟨R₁, hR₁, _⟩ := e₁.exists_homeomorph_smoothAbs_quadrant hA₁ hε hraw₁ hstrip₁
  refine ⟨R₀, R₁, hR₀, hR₁, ?_⟩
  intro Q W hW hQ
  let V : Set A₀ := {x | x.val ∈ (e₀.trans e₁.symm).source ∧ (R₀ x).val ∈ W}
  have hV : IsOpen V :=
    ((e₀.trans e₁.symm).open_source.preimage continuous_subtype_val).inter
      (hW.preimage (continuous_subtype_val.comp R₀.continuous))
  obtain ⟨U, hU, hUV⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hV
  refine ⟨U ∩ (e₀.trans e₁.symm).source, hU.inter (e₀.trans e₁.symm).open_source,
    inter_subset_right, ?_, ?_⟩
  · intro x
    have hmem : x.val ∈ U ↔ x ∈ V := by
      change x ∈ Subtype.val ⁻¹' U ↔ x ∈ V
      rw [hUV]
    change (x.val ∈ U ∧ x.val ∈ (e₀.trans e₁.symm).source) ↔ _
    rw [hmem]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  · intro x hx
    apply e₀.eqOn_unrounding_of_quadrant_charts e₁ hε hraw₀ hraw₁ hstrip₀ R₀ R₁ hR₀ hR₁ Q hQ
    change x ∈ V
    rw [← hUV]
    exact hx.1

theorem mem_smoothAbsQuadrantSet_iff_of_notMem_source
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) (A : Set X) (ε : ℝ)
    {x : X} (hx : x ∉ e.source) : x ∈ e.smoothAbsQuadrantSet A ε ↔ x ∈ A := by
  constructor
  · rintro (h | ⟨p, hp, he⟩)
    · exact h.1
    · exact False.elim (hx (he ▸ e.map_target hp.1))
  · intro h
    exact Or.inl ⟨h, hx⟩

theorem IsImage.smoothAbsQuadrantSet
    {c : OpenPartialHomeomorph X Y} {A : Set X} {B : Set Y}
    (hc : c.IsImage A B) (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) (ε : ℝ) :
    c.IsImage (e.smoothAbsQuadrantSet A ε)
      ((c.symm.trans e).smoothAbsQuadrantSet B ε) := by
  intro x hx
  let f := c.symm.trans e
  have heq : f (c x) = e x := by
    change e (c.symm (c x)) = e x
    rw [c.left_inv hx]
  have hs : c x ∈ f.source ↔ x ∈ e.source := by
    change (c x ∈ c.target ∧ c.symm (c x) ∈ e.source) ↔ _
    rw [c.left_inv hx]
    exact and_iff_right (c.map_source hx)
  by_cases hxe : x ∈ e.source
  · rw [f.mem_smoothAbsQuadrantSet_iff B ε (hs.mpr hxe),
      e.mem_smoothAbsQuadrantSet_iff A ε hxe, heq]
  · rw [f.mem_smoothAbsQuadrantSet_iff_of_notMem_source B ε (fun h => hxe (hs.mp h)),
      e.mem_smoothAbsQuadrantSet_iff_of_notMem_source A ε hxe]
    exact hc hx


theorem smoothAbsQuadrantMap_symm_trans
    (c : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (ε : ℝ) {x : X} (hx : x ∈ c.source) :
    (c.symm.trans e).smoothAbsQuadrantMap ε (c x) = c (e.smoothAbsQuadrantMap ε x) := by
  change c (e.symm ((e (c.symm (c x))).1,
    Real.smoothAbs.quadrantMap ε (e (c.symm (c x))).2)) = _
  rw [c.left_inv hx]
  rfl

theorem exists_homeomorph_smoothAbs_quadrant_collar [T2Space X] [T2Space Y] [CompactSpace P]
    (c : OpenPartialHomeomorph X Y) (e : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    {A : Set X} {B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    (hc : c.IsImage A B) {ε : ℝ} (hε : 0 < ε)
    (hraw : ∀ p ∈ e.target, e.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      (c.symm.trans e).target) :
    ∃ (R₀ : A ≃ₜ e.smoothAbsQuadrantSet A ε)
      (R₁ : B ≃ₜ (c.symm.trans e).smoothAbsQuadrantSet B ε),
      (∀ x : A, x.val ∈ e.source → (R₀ x).val = e.smoothAbsQuadrantMap ε x.val) ∧
      (∀ x : A, x.val ∉ e.source → (R₀ x).val = x.val) ∧
      (∀ y : B, y.val ∈ (c.symm.trans e).source →
        (R₁ y).val = (c.symm.trans e).smoothAbsQuadrantMap ε y.val) ∧
      (∀ y : B, y.val ∉ (c.symm.trans e).source → (R₁ y).val = y.val) ∧
      (∀ x : A, x.val ∈ c.source → (R₀ x).val ∈ c.source) ∧
      (∀ (x : A) (y : B), x.val ∈ c.source → y.val = c x.val → (R₁ y).val = c (R₀ x).val) ∧
      ∀ (Q : e.smoothAbsQuadrantSet A ε → (c.symm.trans e).smoothAbsQuadrantSet B ε)
        (W : Set X), IsOpen W → (∀ z, z.val ∈ W → (Q z).val = c z.val) →
        ∃ U : Set X, IsOpen U ∧ U ⊆ c.source ∧
          (∀ x : A, x.val ∈ U ↔ x.val ∈ c.source ∧ (R₀ x).val ∈ W) ∧
          ∀ x : A, x.val ∈ U → (R₁.symm (Q (R₀ x))).val = c x.val := by
  let f := c.symm.trans e
  have hstripe : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e.target := fun p hp => (hstrip hp).1
  have hrawf : ∀ p ∈ f.target, f.symm p ∈ B ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 := by
    intro p hp
    have hp' : e.symm p ∈ c.source := hp.2
    change c (e.symm p) ∈ B ↔ _
    rw [hc hp', hraw p hp.1]
  obtain ⟨R₀, hR₀, hR₀fix⟩ := e.exists_homeomorph_smoothAbs_quadrant hA hε hraw hstripe
  obtain ⟨R₁, hR₁, hR₁fix⟩ := f.exists_homeomorph_smoothAbs_quadrant hB hε hrawf hstrip
  have hfix₀ (x : A) (hx : x.val ∉ e.source) : (R₀ x).val = x.val := by
    apply hR₀fix
    rintro ⟨p, hp, he⟩
    exact hx (he ▸ e.map_target (hstripe hp))
  have hfix₁ (y : B) (hy : y.val ∉ f.source) : (R₁ y).val = y.val := by
    apply hR₁fix
    rintro ⟨p, hp, he⟩
    exact hy (he ▸ f.map_target (hstrip hp))
  have hsource (x : A) (hx : x.val ∈ c.source) : c x.val ∈ f.source ↔ x.val ∈ e.source := by
    change (c x.val ∈ c.target ∧ c.symm (c x.val) ∈ e.source) ↔ _
    rw [c.left_inv hx]
    exact and_iff_right (c.map_source hx)
  have hmap (x : A) (hx : x.val ∈ c.source) : (R₀ x).val ∈ c.source := by
    by_cases hxe : x.val ∈ e.source
    · have hp : e x.val ∈ f.target := by
        refine ⟨e.map_source hxe, ?_⟩
        change e.symm (e x.val) ∈ c.source
        rwa [e.left_inv hxe]
      have hq : 0 ≤ (e x.val).2.1 ∧ 0 ≤ (e x.val).2.2 := by
        apply (hraw _ (e.map_source hxe)).mp
        rw [e.left_inv hxe]
        exact x.property
      have ht := f.smoothAbsQuadrantMap_coordinate_mem_target hε hstrip hp hq
      rw [hR₀ x hxe]
      exact ht.2
    · rwa [hfix₀ x hxe]
  have hcomm (x : A) (y : B) (hx : x.val ∈ c.source) (hy : y.val = c x.val) :
      (R₁ y).val = c (R₀ x).val := by
    by_cases hxe : x.val ∈ e.source
    · have hyf : y.val ∈ f.source := hy ▸ (hsource x hx).mpr hxe
      rw [hR₁ y hyf, hR₀ x hxe]
      change f.smoothAbsQuadrantMap ε y.val = c (e.smoothAbsQuadrantMap ε x.val)
      rw [hy]
      exact c.smoothAbsQuadrantMap_symm_trans e ε hx
    · have hyf : y.val ∉ f.source := by
        rw [hy]
        exact fun h => hxe ((hsource x hx).mp h)
      rw [hfix₁ y hyf, hfix₀ x hxe]
      exact hy
  refine ⟨R₀, R₁, hR₀, hfix₀, hR₁, hfix₁, hmap, hcomm, ?_⟩
  intro Q W hW hQ
  let V : Set A := {x | x.val ∈ c.source ∧ (R₀ x).val ∈ W}
  have hV : IsOpen V := (c.open_source.preimage continuous_subtype_val).inter
    (hW.preimage (continuous_subtype_val.comp R₀.continuous))
  obtain ⟨U, hU, hUV⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hV
  refine ⟨U ∩ c.source, hU.inter c.open_source, inter_subset_right, ?_, ?_⟩
  · intro x
    have hmem : x.val ∈ U ↔ x ∈ V := by
      change x ∈ Subtype.val ⁻¹' U ↔ x ∈ V
      rw [hUV]
    change (x.val ∈ U ∧ x.val ∈ c.source) ↔ _
    rw [hmem]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  · intro x hx
    have hxV : x ∈ V := by
      rw [← hUV]
      exact hx.1
    let y : B := ⟨c x.val, (hc hx.2).mpr x.property⟩
    have hRy : R₁ y = Q (R₀ x) := by
      apply Subtype.ext
      rw [hQ _ hxV.2]
      exact hcomm x y hx.2 rfl
    exact (congrArg (fun z => (R₁.symm z).val) hRy.symm).trans
      (congrArg Subtype.val (R₁.symm_apply_apply y))


theorem exists_pos_lt_quadrant_strip_subset_target [CompactSpace P]
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ)))
    (hcorner : ∀ p : P, (p, 0, 0) ∈ e.target) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε < η ∧
      {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆ e.target := by
  obtain ⟨u, v, _, hv, hu, hzero, huv⟩ :=
    generalized_tube_lemma (isCompact_univ (X := P))
      (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ)))) e.open_target
      (by
        rintro ⟨p, q⟩ ⟨_, hq⟩
        have hq' : q = (0, 0) := hq
        subst q
        exact hcorner p)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.mp hv (0, 0) (hzero (mem_singleton (0, 0)))
  let ε := min δ η / 2
  have hε : 0 < ε := half_pos (lt_min hδ hη)
  have hεδ : ε < δ := (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
  have hεη : ε < η := (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
  refine ⟨ε, hε, hεη, ?_⟩
  intro p hp
  apply huv
  refine ⟨hu (mem_univ p.1), hδv ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
    sub_zero, sub_zero, abs_of_nonneg hp.1, abs_of_nonneg hp.2.1]
  constructor <;> linarith [hp.1, hp.2.1, hp.2.2]


end OpenPartialHomeomorph

namespace PartialDiffeomorph

variable {E₀ E₁ E₂ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₀ H₁ H₂ : Type*} [TopologicalSpace H₀] [TopologicalSpace H₁] [TopologicalSpace H₂]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
  {I₂ : ModelWithCorners ℝ E₂ H₂}
  {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]
  [ChartedSpace H₀ X] [ChartedSpace H₁ Y] [ChartedSpace H₂ (P × (ℝ × ℝ))]
  [T2Space X] [T2Space Y] [CompactSpace P]

theorem exists_partialDiffeomorph_unrounding_of_quadrant_charts
    (e₀ : PartialDiffeomorph I₀ I₂ X (P × (ℝ × ℝ)) ∞)
    (e₁ : PartialDiffeomorph I₁ I₂ Y (P × (ℝ × ℝ)) ∞)
    {A₀ : Set X} {A₁ : Set Y} (hA₀ : IsCompact A₀) (hA₁ : IsCompact A₁)
    {ε : ℝ} (hε : 0 < ε)
    (hraw₀ : ∀ p ∈ e₀.target, e₀.symm p ∈ A₀ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hraw₁ : ∀ p ∈ e₁.target, e₁.symm p ∈ A₁ ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip₀ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₀.target)
    (hstrip₁ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₁.target) :
    ∃ (R₀ : A₀ ≃ₜ e₀.toOpenPartialHomeomorph.smoothAbsQuadrantSet A₀ ε)
      (R₁ : A₁ ≃ₜ e₁.toOpenPartialHomeomorph.smoothAbsQuadrantSet A₁ ε),
      (∀ x : A₀, x.val ∈ e₀.source →
        (R₀ x).val = e₀.toOpenPartialHomeomorph.smoothAbsQuadrantMap ε x.val) ∧
      (∀ y : A₁, y.val ∈ e₁.source →
        (R₁ y).val = e₁.toOpenPartialHomeomorph.smoothAbsQuadrantMap ε y.val) ∧
      ∀ (Q : e₀.toOpenPartialHomeomorph.smoothAbsQuadrantSet A₀ ε →
          e₁.toOpenPartialHomeomorph.smoothAbsQuadrantSet A₁ ε)
        (W : Set X), IsOpen W →
        (∀ z, z.val ∈ W → (Q z).val = (e₀.trans e₁.symm) z.val) →
        ∃ F : PartialDiffeomorph I₀ I₁ X Y ∞,
          (∀ x : A₀, x.val ∈ F.source ↔
            x.val ∈ (e₀.trans e₁.symm).source ∧ (R₀ x).val ∈ W) ∧
          ∀ x : A₀, x.val ∈ F.source → F x.val = (R₁.symm (Q (R₀ x))).val := by
  obtain ⟨R₀, R₁, hR₀, hR₁, hR⟩ :=
    e₀.toOpenPartialHomeomorph.exists_homeomorph_smoothAbs_quadrant_comparison
      e₁.toOpenPartialHomeomorph hA₀ hA₁ hε hraw₀ hraw₁ hstrip₀ hstrip₁
  refine ⟨R₀, R₁, hR₀, hR₁, ?_⟩
  intro Q W hW hQ
  obtain ⟨U, hU, hUs, hmem, heq⟩ := hR Q W hW hQ
  let F := DifferentialGeometry.Topology.PartialDiffeomorph.restrict (e₀.trans e₁.symm) U hU
  have hFs : F.source = U := by
    change (e₀.trans e₁.symm).source ∩ U = U
    exact inter_eq_right.mpr hUs
  refine ⟨F, ?_, ?_⟩
  · intro x
    rw [hFs]
    exact hmem x
  · intro x hx
    exact (heq x (hFs ▸ hx)).symm


theorem exists_partialDiffeomorph_unrounding_of_corner_collar
    (c : PartialDiffeomorph I₀ I₁ X Y ∞)
    (e : PartialDiffeomorph I₀ I₂ X (P × (ℝ × ℝ)) ∞)
    {A : Set X} {B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    (hc : c.toOpenPartialHomeomorph.IsImage A B) {ε : ℝ} (hε : 0 < ε)
    (hraw : ∀ p ∈ e.target, e.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      (c.symm.trans e).target) :
    ∃ (R₀ : A ≃ₜ e.toOpenPartialHomeomorph.smoothAbsQuadrantSet A ε)
      (R₁ : B ≃ₜ (c.symm.trans e).toOpenPartialHomeomorph.smoothAbsQuadrantSet B ε),
      (∀ x : A, x.val ∈ e.source →
        (R₀ x).val = e.toOpenPartialHomeomorph.smoothAbsQuadrantMap ε x.val) ∧
      (∀ x : A, x.val ∉ e.source → (R₀ x).val = x.val) ∧
      (∀ y : B, y.val ∈ (c.symm.trans e).source →
        (R₁ y).val = (c.symm.trans e).toOpenPartialHomeomorph.smoothAbsQuadrantMap ε y.val) ∧
      (∀ y : B, y.val ∉ (c.symm.trans e).source → (R₁ y).val = y.val) ∧
      ∀ (Q : e.toOpenPartialHomeomorph.smoothAbsQuadrantSet A ε →
          (c.symm.trans e).toOpenPartialHomeomorph.smoothAbsQuadrantSet B ε)
        (W : Set X), IsOpen W → (∀ z, z.val ∈ W → (Q z).val = c z.val) →
        ∃ F : PartialDiffeomorph I₀ I₁ X Y ∞,
          (∀ x : A, x.val ∈ F.source ↔ x.val ∈ c.source ∧ (R₀ x).val ∈ W) ∧
          ∀ x : A, x.val ∈ F.source → F x.val = (R₁.symm (Q (R₀ x))).val := by
  obtain ⟨R₀, R₁, hR₀, hfix₀, hR₁, hfix₁, _, _, hR⟩ :=
    c.toOpenPartialHomeomorph.exists_homeomorph_smoothAbs_quadrant_collar
      e.toOpenPartialHomeomorph hA hB hc hε hraw hstrip
  refine ⟨R₀, R₁, hR₀, hfix₀, hR₁, hfix₁, ?_⟩
  intro Q W hW hQ
  obtain ⟨U, hU, hUs, hmem, heq⟩ := hR Q W hW hQ
  let F := DifferentialGeometry.Topology.PartialDiffeomorph.restrict c U hU
  have hFs : F.source = U := by
    change c.source ∩ U = U
    exact inter_eq_right.mpr hUs
  refine ⟨F, ?_, ?_⟩
  · intro x
    rw [hFs]
    exact hmem x
  · intro x hx
    exact (heq x (hFs ▸ hx)).symm

end PartialDiffeomorph

namespace OpenPartialHomeomorph

private theorem mem_smoothAbsQuadrantSet_iff_on_strip
    {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (e : OpenPartialHomeomorph X (P × (ℝ × ℝ))) {A : Set X} {ε : ℝ} (hε : 0 < ε)
    (hraw : ∀ p ∈ e.target, e.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e.target) (x : X) :
    x ∈ e.smoothAbsQuadrantSet A ε ↔ x ∈ A ∧
      ∀ p : P × (ℝ × ℝ), 0 ≤ p.2.1 → 0 ≤ p.2.2 → p.2.1 + p.2.2 ≤ ε → e.symm p = x →
        Real.smoothAbs ε (p.2.1 - p.2.2) ≤ p.2.1 + p.2.2 := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · by_cases hxs : x ∈ e.source
      · have hh := (e.mem_smoothAbsQuadrantSet_iff A ε hxs).mp hx
        have hl := (Real.smoothAbs.sub_abs_mem_Icc hε ((e x).2.1 - (e x).2.2)).1
        have hn := neg_abs_le ((e x).2.1 - (e x).2.2)
        have hp := le_abs_self ((e x).2.1 - (e x).2.2)
        have hq : 0 ≤ (e x).2.1 ∧ 0 ≤ (e x).2.2 := by constructor <;> linarith
        have ha := (hraw (e x) (e.map_source hxs)).mpr hq
        rwa [e.left_inv hxs] at ha
      · exact (e.mem_smoothAbsQuadrantSet_iff_of_notMem_source A ε hxs).mp hx
    · intro p hu hv hs heq
      have hpt := hstrip ⟨hu, hv, hs⟩
      have hxs : x ∈ e.source := heq ▸ e.map_target hpt
      have he : e x = p := by rw [← heq, e.right_inv hpt]
      simpa only [he] using (e.mem_smoothAbsQuadrantSet_iff A ε hxs).mp hx
  · rintro ⟨hx, hsupport⟩
    by_cases hxs : x ∈ e.source
    · apply (e.mem_smoothAbsQuadrantSet_iff A ε hxs).mpr
      have hq : 0 ≤ (e x).2.1 ∧ 0 ≤ (e x).2.2 := by
        apply (hraw (e x) (e.map_source hxs)).mp
        rwa [e.left_inv hxs]
      by_cases hs : (e x).2.1 + (e x).2.2 ≤ ε
      · exact hsupport (e x) hq.1 hq.2 hs (e.left_inv hxs)
      · calc
          Real.smoothAbs ε ((e x).2.1 - (e x).2.2) =
              Real.smoothAbs ε |(e x).2.1 - (e x).2.2| := (Real.smoothAbs.abs hε.ne' _).symm
          _ ≤ Real.smoothAbs ε ((e x).2.1 + (e x).2.2) := by
            apply (Real.smoothAbs.strictMonoOn_Ici hε).monotoneOn
              (show |(e x).2.1 - (e x).2.2| ∈ Ici 0 from abs_nonneg ((e x).2.1 - (e x).2.2))
              (show (e x).2.1 + (e x).2.2 ∈ Ici 0 from add_nonneg hq.1 hq.2)
            rw [abs_le]
            constructor <;> linarith [hq.1, hq.2]
          _ = (e x).2.1 + (e x).2.2 := Real.smoothAbs.eq_self_of_le hε (le_of_not_ge hs)
    · exact (e.mem_smoothAbsQuadrantSet_iff_of_notMem_source A ε hxs).mpr hx

theorem smoothAbsQuadrantSet_eq_of_eqOn_symm
    {X P : Type*} [TopologicalSpace X] [TopologicalSpace P]
    (e₀ e₁ : OpenPartialHomeomorph X (P × (ℝ × ℝ))) {A : Set X} {ε : ℝ} (hε : 0 < ε)
    (hraw₀ : ∀ p ∈ e₀.target, e₀.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hraw₁ : ∀ p ∈ e₁.target, e₁.symm p ∈ A ↔ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2)
    (hstrip₀ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₀.target)
    (hstrip₁ : {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε} ⊆
      e₁.target)
    (hinv : EqOn e₀.symm e₁.symm
      {p : P × (ℝ × ℝ) | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 ≤ ε}) :
    e₀.smoothAbsQuadrantSet A ε = e₁.smoothAbsQuadrantSet A ε := by
  ext x
  rw [mem_smoothAbsQuadrantSet_iff_on_strip e₀ hε hraw₀ hstrip₀ x,
    mem_smoothAbsQuadrantSet_iff_on_strip e₁ hε hraw₁ hstrip₁ x]
  apply and_congr_right
  intro _
  constructor
  · intro h p hu hv hs hp
    exact h p hu hv hs ((hinv ⟨hu, hv, hs⟩).trans hp)
  · intro h p hu hv hs hp
    exact h p hu hv hs ((hinv ⟨hu, hv, hs⟩).symm.trans hp)

end OpenPartialHomeomorph
end
-- ====== end DifferentialGeometry/Topology/Manifold/SectorRoundingComparison.lean ======
