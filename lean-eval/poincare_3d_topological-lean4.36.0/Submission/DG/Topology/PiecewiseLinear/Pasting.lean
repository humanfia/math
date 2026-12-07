-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Pasting.lean, DifferentialGeometry/Topology/PiecewiseLinear/PLMap.lean, DifferentialGeometry/Topology/PiecewiseLinear/Pasting.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.SeparatedMap
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Piecewise
import Submission.DG.Topology.PiecewiseLinear.Manifold
import Submission.DG.Topology.PiecewiseLinear.PLImage
import Submission.DG.Topology.PiecewiseLinear.PLPiece

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Pasting.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

variable {X Y : Type*}

theorem mapsTo_of_preimage_singleton_eq_off {f g : X → Y} {S : Set X} {P U : Set Y}
    (hf : MapsTo f S P) (hUP : U ⊆ P)
    (hgfiber : ∀ y ∉ U, g ⁻¹' {y} = f ⁻¹' {y}) : MapsTo g S P := by
  intro x hx
  by_cases hgx : g x ∈ U
  · exact hUP hgx
  · have hfx : f x = g x := by
      have hxg : x ∈ g ⁻¹' {g x} := rfl
      rwa [hgfiber (g x) hgx] at hxg
    exact hfx ▸ hf hx

open Classical in
theorem piecewise_postcomp_preimage_singleton_of_eqOn_compl
    (P : Set X) (f : X → Y) {h : Y → Y} (hh : Function.Injective h)
    {U : Set Y} (hfix : EqOn h id Uᶜ) {y : Y} (hy : y ∉ U) :
    (P.piecewise (h ∘ f) f) ⁻¹' {y} = f ⁻¹' {y} := by
  ext x
  by_cases hx : x ∈ P
  · simp only [mem_preimage, mem_singleton_iff, piecewise_eq_of_mem P (h ∘ f) f hx,
      Function.comp_apply]
    constructor
    · intro hxy
      exact hh (hxy.trans (hfix hy).symm)
    · intro hxy
      rw [hxy]
      exact hfix hy
  · simp only [mem_preimage, piecewise_eq_of_notMem P (h ∘ f) f hx]

open Classical in
theorem encard_fiber_piecewise_postcomp_le
    (f : X → Y) (S P : Set X) {h : Y → Y} (hh : Function.Injective h)
    {U : Set Y} (hfix : EqOn h id Uᶜ) (hP : InjOn f (S ∩ P)) {n : ℕ∞}
    (hcard : ∀ y, (S ∩ f ⁻¹' {y}).encard ≤ n + 1)
    (hrest : ∀ y ∈ U, ((S \ P) ∩ f ⁻¹' {y}).encard ≤ n) :
    ∀ y, (S ∩ (P.piecewise (h ∘ f) f) ⁻¹' {y}).encard ≤ n + 1 := by
  intro y
  by_cases hy : y ∈ U
  · let A := (S ∩ P) ∩ (h ∘ f) ⁻¹' {y}
    let B := (S \ P) ∩ f ⁻¹' {y}
    have hA : A.encard ≤ 1 := by
      apply encard_le_one_iff_subsingleton.mpr
      intro x hx z hz
      exact hP hx.1 hz.1 (hh (hx.2.trans hz.2.symm))
    have hsub : S ∩ (P.piecewise (h ∘ f) f) ⁻¹' {y} ⊆ A ∪ B := by
      intro x hx
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨⟨hx.1, hxP⟩, by
          simpa only [mem_preimage, piecewise_eq_of_mem P (h ∘ f) f hxP] using hx.2⟩
      · exact Or.inr ⟨⟨hx.1, hxP⟩, by
          simpa only [mem_preimage, piecewise_eq_of_notMem P (h ∘ f) f hxP] using hx.2⟩
    exact (encard_mono hsub).trans ((encard_union_le A B).trans
      (by simpa only [add_comm 1 n] using add_le_add hA (hrest y hy)))
  · rw [piecewise_postcomp_preimage_singleton_of_eqOn_compl P f hh hfix hy]
    exact hcard y

open Classical in
theorem IsLocallyInjective.piecewise_postcomp_of_isClosed
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {h : Y → Y} {P Q : Set X}
    (hf : IsLocallyInjective ((P ∪ Q).domRestrict f)) (hcont : ContinuousOn f (P ∪ Q))
    (hP : IsClosed P) (hQ : IsClosed Q) (hh : Function.Injective h)
    (hfix : ∀ x ∈ P ∩ Q, ∀ᶠ y in 𝓝 (f x), h y = y) :
    IsLocallyInjective ((P ∪ Q).domRestrict (P.piecewise (h ∘ f) f)) := by
  rw [isLocallyInjective_iff_nhds] at hf ⊢
  intro x
  obtain ⟨W, hW, hinj⟩ := hf x
  by_cases hxP : (x : X) ∈ P
  · by_cases hxQ : (x : X) ∈ Q
    · have hc := (continuousOn_iff_continuous_domRestrict.mp hcont).continuousAt (x := x)
      have heq : {z : ↥(P ∪ Q) | h (f z) = f z} ∈ 𝓝 x := hc.eventually (hfix x ⟨hxP, hxQ⟩)
      refine ⟨W ∩ {z : ↥(P ∪ Q) | h (f z) = f z}, Filter.inter_mem hW heq, ?_⟩
      have hagree : ∀ z : ↥(P ∪ Q), h (f z) = f z → P.piecewise (h ∘ f) f z = f z := by
        intro z hz
        by_cases hzP : (z : X) ∈ P
        · rw [piecewise_eq_of_mem P (h ∘ f) f hzP]
          exact hz
        · exact piecewise_eq_of_notMem P (h ∘ f) f hzP
      intro y hy z hz hyz
      apply hinj hy.1 hz.1
      change P.piecewise (h ∘ f) f y = P.piecewise (h ∘ f) f z at hyz
      rwa [hagree y hy.2, hagree z hz.2] at hyz
    · have hN : {z : ↥(P ∪ Q) | (z : X) ∉ Q} ∈ 𝓝 x :=
        (hQ.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxQ
      refine ⟨W ∩ {z : ↥(P ∪ Q) | (z : X) ∉ Q}, Filter.inter_mem hW hN, ?_⟩
      intro y hy z hz hyz
      have hyP : (y : X) ∈ P := y.property.resolve_right hy.2
      have hzP : (z : X) ∈ P := z.property.resolve_right hz.2
      apply hinj hy.1 hz.1
      apply hh
      change P.piecewise (h ∘ f) f y = P.piecewise (h ∘ f) f z at hyz
      rwa [piecewise_eq_of_mem P (h ∘ f) f hyP, piecewise_eq_of_mem P (h ∘ f) f hzP] at hyz
  · have hN : {z : ↥(P ∪ Q) | (z : X) ∉ P} ∈ 𝓝 x :=
      (hP.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxP
    refine ⟨W ∩ {z : ↥(P ∪ Q) | (z : X) ∉ P}, Filter.inter_mem hW hN, ?_⟩
    intro y hy z hz hyz
    apply hinj hy.1 hz.1
    change P.piecewise (h ∘ f) f y = P.piecewise (h ∘ f) f z at hyz
    rwa [piecewise_eq_of_notMem P (h ∘ f) f hy.2,
      piecewise_eq_of_notMem P (h ∘ f) f hz.2] at hyz

open Classical in
theorem exists_isOpen_piecewise_postcomp_eqOn_of_finite
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {P Q : Set X} (hf : ContinuousOn f (P ∪ Q)) (hP : IsClosed P) (hQ : IsClosed Q)
    {ι : Type*} [Finite ι] (C : ι → Set X) (hC : ∀ i, IsCompact (C i))
    (hCS : ∀ i, C i ⊆ P ∪ Q) (hinj : ∀ i, InjOn f (C i))
    {y : Y} (hy : y ∉ f '' (P ∩ Q)) {V : Set Y} (hV : V ∈ 𝓝 y) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ V ∧
      ∀ h : Y → Y, EqOn h id Uᶜ → ∀ i,
        EqOn (P.piecewise (h ∘ f) f) (h ∘ f) (C i) ∨ EqOn (P.piecewise (h ∘ f) f) f (C i) := by
  let A := fun i => f '' (C i ∩ P)
  let B := fun i => f '' (C i ∩ Q)
  have hAclosed : ∀ i, IsClosed (A i) := fun i =>
    (((hC i).inter_right hP).image_of_continuousOn (hf.mono (inter_subset_left.trans (hCS
        i)))).isClosed
  have hBclosed : ∀ i, IsClosed (B i) := fun i =>
    (((hC i).inter_right hQ).image_of_continuousOn (hf.mono (inter_subset_left.trans (hCS
        i)))).isClosed
  let W := fun i => if y ∈ A i then (B i)ᶜ else (A i)ᶜ
  have hW : ∀ i, IsOpen (W i) := by
    intro i
    dsimp only [W]
    split_ifs
    · exact (hBclosed i).isOpen_compl
    · exact (hAclosed i).isOpen_compl
  have hyW : ∀ i, y ∈ W i := by
    intro i
    dsimp only [W]
    split_ifs with hyA
    · obtain ⟨a, ha, hfa⟩ := hyA
      rintro ⟨b, hb, hfb⟩
      have hab : a = b := hinj i ha.1 hb.1 (hfa.trans hfb.symm)
      exact hy ⟨a, ⟨ha.2, by rw [hab]; exact hb.2⟩, hfa⟩
    · exact hyA
  let U := interior V ∩ ⋂ i, W i
  have hU : IsOpen U := isOpen_interior.inter (isOpen_iInter_of_finite hW)
  have hUW : ∀ i, U ⊆ W i := fun i => inter_subset_right.trans (iInter_subset W i)
  refine ⟨U, hU, ⟨mem_interior_iff_mem_nhds.mpr hV, mem_iInter.mpr hyW⟩,
    inter_subset_left.trans interior_subset, fun h hfix i => ?_⟩
  by_cases hyA : y ∈ A i
  · refine Or.inl ?_
    intro x hx
    by_cases hxP : x ∈ P
    · exact piecewise_eq_of_mem P (h ∘ f) f hxP
    · have hxQ : x ∈ Q := (hCS i hx).resolve_left hxP
      have hfxU : f x ∉ U := by
        intro hfx
        have hnot := hUW i hfx
        rw [show W i = (B i)ᶜ from ite_eq_left hyA] at hnot
        exact hnot ⟨x, ⟨hx, hxQ⟩, rfl⟩
      rw [piecewise_eq_of_notMem P (h ∘ f) f hxP]
      exact (hfix hfxU).symm
  · refine Or.inr ?_
    intro x hx
    by_cases hxP : x ∈ P
    · have hfxU : f x ∉ U := by
        intro hfx
        have hnot := hUW i hfx
        rw [show W i = (A i)ᶜ from ite_eq_right hyA] at hnot
        exact hnot ⟨x, ⟨hx, hxP⟩, rfl⟩
      rw [piecewise_eq_of_mem P (h ∘ f) f hxP]
      exact hfix hfxU
    · exact piecewise_eq_of_notMem P (h ∘ f) f hxP
theorem mem_nhdsWithin_of_eventually_preimage_subset_union
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {P A B : Set X} {a : X}
    (hf : ContinuousWithinAt f P a) (ha : a ∈ A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hcover : ∀ᶠ z in 𝓝 (f a), P ∩ f ⁻¹' {z} ⊆ A ∪ B) : A ∈ 𝓝[P] a := by
  have haB : a ∉ B := fun haB => Set.disjoint_left.mp hAB ha haB
  filter_upwards [hf.eventually hcover, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds haB)] with x hx hxP hxB
  exact (hx ⟨hxP, rfl⟩).resolve_right hxB

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Pasting.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/PLMap.lean ======
section


open Set Topology
open scoped Manifold

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {n m p : ℕ} {M N P : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin p)) P]

theorem IsPLAt.comp_isPLWithinAt {f : M → N} {g : N → P} {s : Set M} {x : M}
    (hg : IsPLAt m p g (f x)) (hf : IsPLWithinAt n m f s x) :
    IsPLWithinAt n p (g ∘ f) s x := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  let e' := chartAt (EuclideanSpace ℝ (Fin m)) (f x)
  let e'' := chartAt (EuclideanSpace ℝ (Fin p)) (g (f x))
  have hx : x ∈ e.source := mem_chart_source _ _
  have hfx : f x ∈ e'.source := mem_chart_source _ _
  have hgc : ContinuousAt g (f x) := by
    have hc := hg.continuousWithinAt
    rw [continuousWithinAt_univ] at hc
    exact hc
  refine ⟨hgc.comp_continuousWithinAt hf.continuousWithinAt, ?_⟩
  have hgcoord : IsPiecewiseAffineWithinAt (e'' ∘ g ∘ e'.symm) univ (e' (f x)) := by
    have hc := hg.prop
    simp only [preimage_univ] at hc
    exact hc
  have hpoint : (e' ∘ f ∘ e.symm) (e x) = e' (f x) := by
    change e' (f (e.symm (e x))) = e' (f x)
    rw [e.left_inv hx]
  rw [← hpoint] at hgcoord
  have hcomp := hgcoord.comp hf.prop
  rw [preimage_univ, inter_univ] at hcomp
  have hfc : ContinuousWithinAt f s (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact hf.continuousWithinAt
  have hc : ContinuousWithinAt (f ∘ e.symm) (e.symm ⁻¹' s) (e x) :=
    hfc.comp (e.continuousAt_symm (e.map_source hx)).continuousWithinAt (fun _ hz => hz)
  have hneigh : e'.source ∈ 𝓝 (f (e.symm (e x))) := by
    rw [e.left_inv hx]
    exact e'.open_source.mem_nhds hfx
  have hevent : ∀ᶠ z in 𝓝[e.symm ⁻¹' s] (e x), f (e.symm z) ∈ e'.source :=
    hc.preimage_mem_nhdsWithin hneigh
  refine piecewiseAffineProperty_localInvariantProp.congr_nhdsWithin ?_ ?_ hcomp
  · filter_upwards [hevent] with z hz
    change e'' (g (e'.symm (e' (f (e.symm z))))) = e'' (g (f (e.symm z)))
    rw [e'.left_inv hz]
  · change e'' (g (e'.symm (e' (f (e.symm (e x)))))) = e'' (g (f (e.symm (e x))))
    rw [e.left_inv hx, e'.left_inv hfx]

theorem IsPL.comp_isPLOn {f : M → N} {g : N → P} {s : Set M}
    (hg : IsPL m p g) (hf : IsPLOn n m f s) : IsPLOn n p (g ∘ f) s :=
  fun x hx => IsPLAt.comp_isPLWithinAt (hg (f x)) (hf x hx)

theorem IsPL.comp {f : M → N} {g : N → P} (hg : IsPL m p g) (hf : IsPL n m f) :
    IsPL n p (g ∘ f) := fun x => IsPLAt.comp_isPLWithinAt (hg (f x)) (hf x)

open Classical in
theorem IsPLOn.piecewise_postcomp_of_isClosed {f : M → N} {h : N → N} {A B : Set M}
    (hf : IsPLOn n m f (A ∪ B)) (hh : IsPL m m h) (hA : IsClosed A) (hB : IsClosed B)
    (hfix : ∀ x ∈ A ∩ B, ∀ᶠ y in 𝓝 (f x), h y = y) :
    IsPLOn n m (A.piecewise (h ∘ f) f) (A ∪ B) := by
  intro x hx
  by_cases hxA : x ∈ A
  · by_cases hxB : x ∈ B
    · have hevent : ∀ᶠ z in 𝓝[A ∪ B] x, h (f z) = f z :=
        (hf x hx).continuousWithinAt.eventually (hfix x ⟨hxA, hxB⟩)
      apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        (hf x hx) _ hx
      filter_upwards [hevent] with z hz
      by_cases hzA : z ∈ A
      · rw [piecewise_eq_of_mem A (h ∘ f) f hzA]
        exact hz
      · exact piecewise_eq_of_notMem A (h ∘ f) f hzA
    · apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
        ((hh.comp_isPLOn hf) x hx) _ hx
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds
          hxB)]
        with z hz hzB
      exact piecewise_eq_of_mem A (h ∘ f) f (hz.resolve_right hzB)
  · apply piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_eventuallyEq_of_mem
      (hf x hx) _ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hA.isOpen_compl.mem_nhds hxA)] with z hz
    exact piecewise_eq_of_notMem A (h ∘ f) f hz

theorem IsPLWithinAt.mono_of_isPolyhedron {f : EuclideanSpace ℝ (Fin n) → N}
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hf : IsPLWithinAt n m f s x) (ht : IsPolyhedron t) (hts : t ⊆ s) : IsPLWithinAt n m f t x := by
  refine ⟨hf.continuousWithinAt.mono hts, ?_⟩
  have hcoord := hf.prop
  change IsPiecewiseAffineWithinAt ((chartAt (EuclideanSpace ℝ (Fin m)) (f x)) ∘ f) s x at hcoord
  exact hcoord.mono_of_isPolyhedron ht hts

theorem IsPLOn.mono_of_isPolyhedron {f : EuclideanSpace ℝ (Fin n) → N}
    {s t : Set (EuclideanSpace ℝ (Fin n))} (hf : IsPLOn n m f s)
    (ht : IsPolyhedron t) (hts : t ⊆ s) : IsPLOn n m f t :=
  fun x hx => IsPLWithinAt.mono_of_isPolyhedron (hf x (hts hx)) ht hts

theorem isPLOn_iff_isPiecewiseAffineOn_comp_chart
    {f : EuclideanSpace ℝ (Fin n) → N} {s : Set (EuclideanSpace ℝ (Fin n))}
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m)))
    (he : e ∈ (plGroupoid m).maximalAtlas N) (hmap : MapsTo f s e.source) :
    IsPLOn n m f s ↔ IsPiecewiseAffineOn (e ∘ f) s := by
  constructor
  · intro hf x hx
    have hc := (isPLWithinAt_iff_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n) x) (mem_chart_source _ x)
      he (hmap hx)).mp (hf x hx)
    exact hc.2
  · intro hf
    have hcont : ContinuousOn f s :=
      (e.continuousOn_symm.comp hf.continuousOn (fun x hx => e.map_source (hmap hx))).congr
        (fun x hx => (e.left_inv (hmap hx)).symm)
    intro x hx
    apply (isPLWithinAt_iff_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas (plGroupoid n) x) (mem_chart_source _ x)
      he (hmap hx)).mpr
    exact ⟨hcont x hx, hf x hx⟩

theorem IsPLOn.exists_isPLHomeomorphOn_chart_image
    {f : EuclideanSpace ℝ (Fin n) → N} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsPLOn n m f s) (hs : IsPolyhedron s) (hinj : InjOn f s)
    (e : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m)))
    (he : e ∈ (plGroupoid m).maximalAtlas N) (hmap : MapsTo f s e.source) :
    ∃ L : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin m)),
      L.faces.Finite ∧ L.space = (e ∘ f) '' s ∧ IsPLHomeomorphOn (e ∘ f) s L.space ∧
        L.space ⊆ e.target := by
  obtain ⟨K, hKfinite, hKs⟩ := hs.exists_simplicialComplex
  have : Finite K.faces := hKfinite.to_subtype
  have hcoord : IsPiecewiseAffineOn (e ∘ f) K.space := by
    rw [hKs]
    exact (isPLOn_iff_isPiecewiseAffineOn_comp_chart e he hmap).mp hf
  have hinjcoord : InjOn (e ∘ f) K.space := by
    rw [hKs]
    exact e.injOn.comp hinj hmap
  obtain ⟨L, hLfinite, hLspace, hL⟩ := exists_isPLHomeomorphOn_image K hcoord hinjcoord
  rw [hKs] at hLspace hL
  refine ⟨L, hLfinite, hLspace, hL, ?_⟩
  rw [hLspace]
  rintro z ⟨x, hx, rfl⟩
  exact e.map_source (hmap hx)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/PLMap.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/Pasting.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Classical in
theorem IsPiecewiseAffineOn.piecewise_of_isClosed [FiniteDimensional ℝ E]
    {f g : E → F} {P Q : Set E} (hf : IsPiecewiseAffineOn f P) (hg : IsPiecewiseAffineOn g Q)
    (hP : IsClosed P) (hQ : IsClosed Q) (hfg : EqOn f g (P ∩ Q)) :
    IsPiecewiseAffineOn (P.piecewise f g) (P ∪ Q) := by
  have hleft : EqOn (P.piecewise f g) f P := fun x hx => piecewise_eq_of_mem P f g hx
  have hright : EqOn (P.piecewise f g) g Q := by
    intro x hx
    by_cases hxP : x ∈ P
    · rw [piecewise_eq_of_mem P f g hxP]
      exact hfg ⟨hxP, hx⟩
    · exact piecewise_eq_of_notMem P f g hxP
  exact (hf.congr hleft).union_of_isClosed (hg.congr hright) hP hQ

open Classical in
theorem IsPLOn.piecewise_of_isClosed
    {n m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
    {f g : EuclideanSpace ℝ (Fin n) → M}
    {P Q : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsPLOn n m f P) (hg : IsPLOn n m g Q)
    (hP : IsClosed P) (hQ : IsClosed Q) (hfg : EqOn f g (P ∩ Q)) :
    IsPLOn n m (P.piecewise f g) (P ∪ Q) := by
  let h := P.piecewise f g
  have hPf : EqOn h f P := P.piecewise_eqOn f g
  have hQg : EqOn h g Q := by
    intro x hx
    by_cases hxP : x ∈ P
    · change P.piecewise f g x = g x
      rw [P.piecewise_eq_of_mem f g hxP, hfg ⟨hxP, hx⟩]
    · change P.piecewise f g x = g x
      exact P.piecewise_eq_of_notMem f g hxP
  intro x hx
  by_cases hxP : x ∈ P
  · have hhP : IsPLWithinAt n m h P x :=
      piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
        (hf x hxP) hPf hxP
    by_cases hxQ : x ∈ Q
    · have hhQ : IsPLWithinAt n m h Q x :=
        piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
          (hg x hxQ) hQg hxQ
      have hhP' :=
        (StructureGroupoid.liftPropWithinAt_self_source).mp hhP
      have hhQ' :=
        (StructureGroupoid.liftPropWithinAt_self_source).mp hhQ
      apply (StructureGroupoid.liftPropWithinAt_self_source).mpr
      exact ⟨hhP'.1.union hhQ'.1, hhP'.2.union hhQ'.2⟩
    · have hset : (fun y => y ∈ P) =ᶠ[𝓝 x] (fun y => y ∈ P ∪ Q) := by
        filter_upwards [hQ.isOpen_compl.mem_nhds hxQ] with y hy
        apply propext
        exact ⟨Or.inl, fun h => h.resolve_right hy⟩
      exact (piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_set (Filter.eventuallyEqSet_iff'.mpr hset)).mp hhP
  · have hxQ : x ∈ Q := hx.resolve_left hxP
    have hhQ : IsPLWithinAt n m h Q x :=
      piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_of_mem
        (hg x hxQ) hQg hxQ
    have hset : (fun y => y ∈ Q) =ᶠ[𝓝 x] (fun y => y ∈ P ∪ Q) := by
      filter_upwards [hP.isOpen_compl.mem_nhds hxP] with y hy
      apply propext
      exact ⟨Or.inr, fun h => h.resolve_left hy⟩
    exact (piecewiseAffineProperty_localInvariantProp.liftPropWithinAt_congr_set (Filter.eventuallyEqSet_iff'.mpr hset)).mp hhQ

open Classical in
theorem exists_piecewiseAffineOn_postcomp_on_polyhedron [FiniteDimensional ℝ E]
    {f : E → F} {P Q : Set E} (hf : IsPiecewiseAffineOn f (P ∪ Q)) (hP : IsPolyhedron P)
    (hQ : IsPolyhedron Q) {h : F → F} (hh : IsPiecewiseAffineOn h univ)
    (hfix : EqOn h id (f '' (P ∩ Q))) :
    ∃ g : E → F, IsPiecewiseAffineOn g (P ∪ Q) ∧ EqOn g (h ∘ f) P ∧ EqOn g f Q ∧ EqOn g f Pᶜ := by
  let g := P.piecewise (h ∘ f) f
  have hfP := hf.mono_of_isPolyhedron hP subset_union_left
  have hfQ := hf.mono_of_isPolyhedron hQ subset_union_right
  have hhf : IsPiecewiseAffineOn (h ∘ f) P := by
    have hpl := hh.comp hfP
    rwa [preimage_univ, inter_univ] at hpl
  have hcommon : EqOn (h ∘ f) f (P ∩ Q) := fun x hx => hfix ⟨x, hx, rfl⟩
  refine ⟨g, hhf.piecewise_of_isClosed hfQ hP.isClosed hQ.isClosed hcommon,
    fun x hx => piecewise_eq_of_mem P (h ∘ f) f hx, ?_, fun x hx => piecewise_eq_of_notMem P (h ∘ f)
        f hx⟩
  intro x hx
  by_cases hxP : x ∈ P
  · rw [show g x = h (f x) from piecewise_eq_of_mem P (h ∘ f) f hxP]
    exact hfix ⟨x, ⟨hxP, hx⟩, rfl⟩
  · exact piecewise_eq_of_notMem P (h ∘ f) f hxP

open Classical in
theorem exists_piecewiseAffineOn_postcomp_on_polyhedron_of_locallyInjective
    [FiniteDimensional ℝ E] {f : E → F} {P Q : Set E}
    (hf : IsPiecewiseAffineOn f (P ∪ Q)) (hP : IsPolyhedron P) (hQ : IsPolyhedron Q)
    (hloc : IsLocallyInjective ((P ∪ Q).domRestrict f))
    (hcard : ∀ y, ((P ∪ Q) ∩ f ⁻¹' {y}).encard ≤ 2) (hinjP : InjOn f P)
    {h : F → F} (hh : IsPiecewiseAffineOn h univ) (hhinj : Function.Injective h) {U : Set F}
    (hfix : EqOn h id Uᶜ) (hseam : ∀ x ∈ P ∩ Q, f x ∉ closure U)
    (hinjQ : InjOn f (Q ∩ f ⁻¹' U)) :
    ∃ g : E → F, IsPiecewiseAffineOn g (P ∪ Q) ∧
      IsLocallyInjective ((P ∪ Q).domRestrict g) ∧
      (∀ y, ((P ∪ Q) ∩ g ⁻¹' {y}).encard ≤ 2) ∧
      EqOn g (h ∘ f) P ∧ EqOn g f Q ∧ EqOn g f Pᶜ ∧
      ∀ y ∉ U, g ⁻¹' {y} = f ⁻¹' {y} := by
  let g := P.piecewise (h ∘ f) f
  have hcommon : EqOn h id (f '' (P ∩ Q)) := by
    rintro y ⟨x, hx, rfl⟩
    exact hfix (fun hfx => hseam x hx (subset_closure hfx))
  have hhf : IsPiecewiseAffineOn (h ∘ f) P := by
    have hc := hh.comp (hf.mono_of_isPolyhedron hP subset_union_left)
    rwa [preimage_univ, inter_univ] at hc
  have hg : IsPiecewiseAffineOn g (P ∪ Q) :=
    hhf.piecewise_of_isClosed (hf.mono_of_isPolyhedron hQ subset_union_right) hP.isClosed
        hQ.isClosed
      (fun x hx => hcommon ⟨x, hx, rfl⟩)
  have hlocg : IsLocallyInjective ((P ∪ Q).domRestrict g) := by
    apply IsLocallyInjective.piecewise_postcomp_of_isClosed hloc hf.continuousOn
      hP.isClosed hQ.isClosed hhinj
    intro x hx
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hseam x hx)] with y hy
    exact hfix (fun hyU => hy (subset_closure hyU))
  have hcardg : ∀ y, ((P ∪ Q) ∩ g ⁻¹' {y}).encard ≤ 2 := by
    apply encard_fiber_piecewise_postcomp_le f (P ∪ Q) P hhinj hfix
      (hinjP.mono inter_subset_right) (n := 1)
    · simpa only [one_add_one_eq_two] using hcard
    · intro y hy
      apply encard_le_one_iff_subsingleton.mpr
      intro x hx z hz
      have hxQ : x ∈ Q := hx.1.1.resolve_left hx.1.2
      have hzQ : z ∈ Q := hz.1.1.resolve_left hz.1.2
      have hfx : f x = y := hx.2
      have hfz : f z = y := hz.2
      exact hinjQ ⟨hxQ, by change f x ∈ U; rwa [hfx]⟩ ⟨hzQ, by change f z ∈ U; rwa [hfz]⟩ (hfx.trans
          hfz.symm)
  refine ⟨g, hg, hlocg, hcardg, fun x hx => piecewise_eq_of_mem P (h ∘ f) f hx,
    ?_, fun x hx => piecewise_eq_of_notMem P (h ∘ f) f hx, ?_⟩
  · intro x hx
    by_cases hxP : x ∈ P
    · rw [show g x = h (f x) from piecewise_eq_of_mem P (h ∘ f) f hxP]
      exact hcommon ⟨x, ⟨hxP, hx⟩, rfl⟩
    · exact piecewise_eq_of_notMem P (h ∘ f) f hxP
  · exact fun y hy => piecewise_postcomp_preimage_singleton_of_eqOn_compl P f hhinj hfix hy

open Classical in
theorem exists_isPLOn_postcomp_on_polyhedron_of_locallyInjective
    {n m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
    {f : EuclideanSpace ℝ (Fin n) → X} {P Q : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IsPLOn n m f (P ∪ Q)) (hP : IsPolyhedron P) (hQ : IsPolyhedron Q)
    (hloc : IsLocallyInjective ((P ∪ Q).domRestrict f))
    (hcard : ∀ y, ((P ∪ Q) ∩ f ⁻¹' {y}).encard ≤ 2) (hinjP : InjOn f P)
    {h : X → X} (hh : IsPL m m h) (hhinj : Function.Injective h) {U : Set X}
    (hfix : EqOn h id Uᶜ) (hseam : ∀ x ∈ P ∩ Q, f x ∉ closure U)
    (hinjQ : InjOn f (Q ∩ f ⁻¹' U)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → X, IsPLOn n m g (P ∪ Q) ∧
      IsLocallyInjective ((P ∪ Q).domRestrict g) ∧
      (∀ y, ((P ∪ Q) ∩ g ⁻¹' {y}).encard ≤ 2) ∧
      EqOn g (h ∘ f) P ∧ EqOn g f Q ∧ EqOn g f Pᶜ ∧
      ∀ y ∉ U, g ⁻¹' {y} = f ⁻¹' {y} := by
  let g := P.piecewise (h ∘ f) f
  have hcont : ContinuousOn f (P ∪ Q) := fun x hx => (hf x hx).continuousWithinAt
  have hsevent : ∀ x ∈ P ∩ Q, ∀ᶠ z in 𝓝 (f x), h z = z := by
    intro x hx
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hseam x hx)] with z hz
    exact hfix (fun hzU => hz (subset_closure hzU))
  have hg : IsPLOn n m g (P ∪ Q) :=
    IsPLOn.piecewise_postcomp_of_isClosed hf hh hP.isClosed hQ.isClosed hsevent
  have hgloc : IsLocallyInjective ((P ∪ Q).domRestrict g) :=
    IsLocallyInjective.piecewise_postcomp_of_isClosed hloc hcont hP.isClosed hQ.isClosed hhinj
        hsevent
  have hgcard : ∀ y, ((P ∪ Q) ∩ g ⁻¹' {y}).encard ≤ 2 := by
    apply encard_fiber_piecewise_postcomp_le f (P ∪ Q) P hhinj hfix
      (hinjP.mono inter_subset_right) (n := 1)
    · simpa only [one_add_one_eq_two] using hcard
    · intro y hy
      apply encard_le_one_iff_subsingleton.mpr
      intro a ha b hb
      have haQ : a ∈ Q := ha.1.1.resolve_left ha.1.2
      have hbQ : b ∈ Q := hb.1.1.resolve_left hb.1.2
      have hfa : f a = y := ha.2
      have hfb : f b = y := hb.2
      apply hinjQ ⟨haQ, ?_⟩ ⟨hbQ, ?_⟩ (hfa.trans hfb.symm)
      · change f a ∈ U
        rwa [hfa]
      · change f b ∈ U
        rwa [hfb]
  refine ⟨g, hg, hgloc, hgcard, fun x hx => piecewise_eq_of_mem P (h ∘ f) f hx,
    ?_, fun x hx => piecewise_eq_of_notMem P (h ∘ f) f hx,
    fun y hy => piecewise_postcomp_preimage_singleton_of_eqOn_compl P f hhinj hfix hy⟩
  intro x hx
  by_cases hxP : x ∈ P
  · rw [show g x = h (f x) from piecewise_eq_of_mem P (h ∘ f) f hxP]
    exact hfix (fun hfx => hseam x ⟨hxP, hx⟩ (subset_closure hfx))
  · exact piecewise_eq_of_notMem P (h ∘ f) f hxP

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/Pasting.lean ======
