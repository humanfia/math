-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Order/IntervalPush.lean, DifferentialGeometry/Topology/Maps/CompactModification.lean, DifferentialGeometry/Topology/Collar/Rescaling.lean, DifferentialGeometry/Topology/Attachment/MappingCylinder.lean, DifferentialGeometry/Topology/Attachment/MappingCylinderGluing.lean, DifferentialGeometry/Topology/Collar/AttachmentRescaling.lean, DifferentialGeometry/Topology/Collar/Attachment.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval
import Submission.DG.Topology.Attachment.Basic
import Mathlib.Tactic.FieldSimp

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Order/IntervalPush.lean ======
section


open Set Function
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology


def intervalPush {ε : ℝ} (a : ℝ) (haε : 2 * a ≤ ε) : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε) where
  toFun t := ⟨max t.val (a + t.val / 2), t.property.1.trans (le_max_left _ _),
    max_le t.property.2 (by linarith [t.property.2])⟩
  continuous_toFun := by fun_prop

@[simp] theorem intervalPush_coe {ε : ℝ} (a : ℝ) (haε : 2 * a ≤ ε) (t : Icc (0 : ℝ) ε) :
    (intervalPush a haε t : ℝ) = max t.val (a + t.val / 2) := rfl


theorem strictMono_intervalPush {ε : ℝ} (a : ℝ) (haε : 2 * a ≤ ε) :
    StrictMono (intervalPush a haε) := by
  intro s t hst
  change max s.val (a + s.val / 2) < max t.val (a + t.val / 2)
  exact max_lt_max hst (by change s.val < t.val at hst; linarith)


theorem intervalPush_fixed {ε : ℝ} (a : ℝ) (haε : 2 * a ≤ ε)
    (t : Icc (0 : ℝ) ε) (ht : 2 * a ≤ t.val) : intervalPush a haε t = t := by
  apply Subtype.ext
  exact max_eq_left (by linarith)


theorem range_intervalPush {a ε : ℝ} (haε : 2 * a ≤ ε) :
    range (intervalPush a haε) = {t : Icc (0 : ℝ) ε | a ≤ t.val} := by
  ext t
  constructor
  · rintro ⟨s, rfl⟩
    change a ≤ max s.val (a + s.val / 2)
    exact (by linarith [s.property.1] : a ≤ a + s.val / 2).trans (le_max_right _ _)
  · intro ht
    change a ≤ t.val at ht
    by_cases hta : t.val ≤ 2 * a
    · let s : Icc (0 : ℝ) ε := ⟨2 * (t.val - a), by constructor <;> linarith⟩
      refine ⟨s, Subtype.ext ?_⟩
      change max (2 * (t.val - a)) (a + 2 * (t.val - a) / 2) = t.val
      have hh : a + 2 * (t.val - a) / 2 = t.val := by ring
      rw [hh, max_eq_right (by linarith)]
    · exact ⟨t, intervalPush_fixed a haε t (le_of_lt (lt_of_not_ge hta))⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Order/IntervalPush.lean ======

-- ====== begin DifferentialGeometry/Topology/Maps/CompactModification.lean ======
section


open Set Function Topology
set_option autoImplicit false
namespace DifferentialGeometry.Topology

theorem isClosedMap_of_compact_modification
    {X : Type*} [TopologicalSpace X] [T2Space X] {f : X → X}
    (hf : Continuous f) {K : Set X} (hK : IsCompact K) (hfix : EqOn f id Kᶜ) :
    IsClosedMap f := by
  have hfixed : IsClosed {x | f x = x} := isClosed_eq hf continuous_id
  have hfix' : EqOn f id (closure Kᶜ) := closure_minimal hfix hfixed
  intro S hS
  have heq : f '' S = f '' (S ∩ K) ∪ (S ∩ closure Kᶜ) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ K
      · exact Or.inl ⟨x, ⟨hx, hxK⟩, rfl⟩
      · have hh := hfix hxK
        change f x = x at hh
        rw [hh]
        exact Or.inr ⟨hx, subset_closure hxK⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨hy, hyK⟩)
      · exact ⟨x, hx.1, rfl⟩
      · exact ⟨y, hy, hfix' hyK⟩
  rw [heq]
  exact ((hK.inter_left hS).image hf).isClosed.union (hS.inter isClosed_closure)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Maps/CompactModification.lean ======

-- ====== begin DifferentialGeometry/Topology/Collar/Rescaling.lean ======
section


open Set Function Topology Filter
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.Collar

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X] {ε : ℝ}

def rescale (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) (x : X) : X := by
  classical
  exact if hx : x ∈ range c then
    let q := hc.toHomeomorph.symm ⟨x, hx⟩
    c (q.1, σ q.2)
  else x


theorem rescale_apply (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) (q : B × Icc (0 : ℝ) ε) :
    rescale c hc σ (c q) = c (q.1, σ q.2) := by
  simp only [rescale, dite_eq_left (mem_range_self q), hc.toHomeomorph_symm_apply]


theorem rescale_of_not_mem (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) {x : X} (hx : x ∉ range c) :
    rescale c hc σ x = x := dite_eq_right hx

private theorem continuousOn_rescale_range (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) :
    ContinuousOn (rescale c hc σ) (range c) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hh := hc.toHomeomorph.symm.continuous
  have h := hc.continuous.comp (hh.fst.prodMk (σ.continuous.comp hh.snd))
  exact h.congr (fun x => by
    simp only [Set.domRestrict, rescale, dite_eq_left x.property, Function.comp_apply])

private theorem rescale_eq_self_off_core (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) {k : ℝ}
    (hσ : ∀ t : Icc (0 : ℝ) ε, k ≤ t.val → σ t = t)
    {x : X} (hx : x ∉ c '' {q | (q.2 : ℝ) ≤ k}) : rescale c hc σ x = x := by
  by_cases hxc : x ∈ range c
  · obtain ⟨q, rfl⟩ := hxc
    have ht : k ≤ q.2.val := le_of_lt (lt_of_not_ge (fun ht => hx ⟨q, ht, rfl⟩))
    rw [rescale_apply, hσ q.2 ht]
  · exact rescale_of_not_mem c hc σ hxc

theorem continuous_rescale [CompactSpace B] [T2Space X]
    (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) {k δ : ℝ}
    (hkδ : k < δ) (hopen : IsOpen (c '' {q | (q.2 : ℝ) < δ}))
    (hσ : ∀ t : Icc (0 : ℝ) ε, k ≤ t.val → σ t = t) :
    Continuous (rescale c hc σ) := by
  let K := c '' {q | (q.2 : ℝ) ≤ k}
  have hK : IsCompact K :=
    ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact).image
      hc.continuous
  have hKsub : K ⊆ c '' {q | (q.2 : ℝ) < δ} := image_mono (fun _ hq => hq.trans_lt hkδ)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ c '' {q | (q.2 : ℝ) < δ}
  · exact (continuousOn_rescale_range c hc σ).continuousAt
      (mem_of_superset (hopen.mem_nhds hx) (image_subset_range _ _))
  · have hxK : x ∉ K := fun h => hx (hKsub h)
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy
    exact rescale_eq_self_off_core c hc σ hσ hy


theorem isClosedMap_rescale [CompactSpace B] [T2Space X]
    (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) {k δ : ℝ}
    (hkδ : k < δ) (hopen : IsOpen (c '' {q | (q.2 : ℝ) < δ}))
    (hσ : ∀ t : Icc (0 : ℝ) ε, k ≤ t.val → σ t = t) :
    IsClosedMap (rescale c hc σ) := by
  have hK : IsCompact (c '' {q | (q.2 : ℝ) ≤ k}) :=
    ((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).isCompact).image
      hc.continuous
  exact DifferentialGeometry.Topology.isClosedMap_of_compact_modification
    (continuous_rescale c hc σ hkδ hopen hσ) hK
    (fun _ hx => rescale_eq_self_off_core c hc σ hσ hx)


theorem injective_rescale (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) (hσ : Injective σ) :
    Injective (rescale c hc σ) := by
  intro x y h
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    rw [rescale_apply] at h
    by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      rw [rescale_apply] at h
      have hh := hc.injective h
      have hf := congrArg (fun r : B × Icc (0 : ℝ) ε => r.1) hh
      have ht := congrArg (fun r : B × Icc (0 : ℝ) ε => r.2) hh
      exact congrArg c (Prod.ext hf (hσ ht))
    · rw [rescale_of_not_mem c hc σ hy] at h
      exact False.elim (hy ⟨(p.1, σ p.2), h⟩)
  · rw [rescale_of_not_mem c hc σ hx] at h
    by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      rw [rescale_apply] at h
      exact False.elim (hx ⟨(q.1, σ q.2), h.symm⟩)
    · rwa [rescale_of_not_mem c hc σ hy] at h


theorem range_rescale (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) {a : ℝ}
    (hσ : range σ = {t : Icc (0 : ℝ) ε | a ≤ t.val}) :
    range (rescale c hc σ) = (range c)ᶜ ∪ c '' {q | a ≤ (q.2 : ℝ)} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [rescale_apply]
      have ht : σ q.2 ∈ range σ := mem_range_self q.2
      rw [hσ] at ht
      exact Or.inr ⟨(q.1, σ q.2), ht, rfl⟩
    · rw [rescale_of_not_mem c hc σ hx]
      exact Or.inl hx
  · rintro (hy | ⟨q, hq, rfl⟩)
    · exact ⟨y, rescale_of_not_mem c hc σ hy⟩
    · have ht : q.2 ∈ range σ := by rw [hσ]; exact hq
      obtain ⟨t, ht⟩ := ht
      refine ⟨c (q.1, t), ?_⟩
      rw [rescale_apply, ht]

theorem isClosedEmbedding_rescale [CompactSpace B] [T2Space X]
    (c : B × Icc (0 : ℝ) ε → X) (hc : IsEmbedding c)
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) (hσinj : Injective σ) {k δ : ℝ}
    (hkδ : k < δ) (hopen : IsOpen (c '' {q | (q.2 : ℝ) < δ}))
    (hσ : ∀ t : Icc (0 : ℝ) ε, k ≤ t.val → σ t = t) :
    IsClosedEmbedding (rescale c hc σ) :=
  Topology.IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨continuous_rescale c hc σ hkδ hopen hσ, injective_rescale c hc σ hσinj,
      isClosedMap_rescale c hc σ hkδ hopen hσ⟩

end DifferentialGeometry.Topology.Collar
end
end
-- ====== end DifferentialGeometry/Topology/Collar/Rescaling.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/MappingCylinder.lean ======
section


open Set Function Topology
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]


abbrev MappingCylinder (f : C(A, X)) :=
  DifferentialGeometry.Topology.AdjunctionSpace
    (fun a : A => (a, (0 : Icc (0 : ℝ) 1))) f


def mappingCylinderOriginal (f : C(A, X)) : C(X, MappingCylinder f) :=
  ⟨DifferentialGeometry.Topology.adjunctionLower f,
    DifferentialGeometry.Topology.continuous_adjunctionLower _ _⟩


def mappingCylinderProduct (f : C(A, X)) : C(A × Icc (0 : ℝ) 1, MappingCylinder f) :=
  ⟨DifferentialGeometry.Topology.adjunctionCell _ f,
    DifferentialGeometry.Topology.continuous_adjunctionCell _ _⟩


theorem mappingCylinder_seam (f : C(A, X)) (a : A) :
    mappingCylinderProduct f (a, 0) = mappingCylinderOriginal f (f a) :=
  DifferentialGeometry.Topology.adjunction_coherence _ _ a


def mappingCylinderRetract (f : C(A, X)) : C(MappingCylinder f, X) := by
  let r : (A × Icc (0 : ℝ) 1) ⊕ X → X := Sum.elim (fun p => f p.1) id
  have hr : ∀ a b, DifferentialGeometry.Topology.adjunctionRel
      (fun a : A => (a, (0 : Icc (0 : ℝ) 1))) f a b → r a = r b := by
    rintro a b ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl
  exact ⟨Quot.lift r hr, DifferentialGeometry.Topology.continuous_adjunction_lift _ _ hr
    (Continuous.sumElim (f.continuous.comp continuous_fst) continuous_id)⟩

def mappingCylinderHeight (f : C(A, X)) : C(MappingCylinder f, Icc (0 : ℝ) 1) := by
  let r : (A × Icc (0 : ℝ) 1) ⊕ X → Icc (0 : ℝ) 1 := Sum.elim Prod.snd (fun _ => 0)
  have hr : ∀ a b, DifferentialGeometry.Topology.adjunctionRel
      (fun a : A => (a, (0 : Icc (0 : ℝ) 1))) f a b → r a = r b := by
    rintro a b ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> rfl
  exact ⟨Quot.lift r hr, DifferentialGeometry.Topology.continuous_adjunction_lift _ _ hr
    (Continuous.sumElim continuous_snd continuous_const)⟩

@[simp] theorem mappingCylinderRetract_original (f : C(A, X)) (x : X) :
    mappingCylinderRetract f (mappingCylinderOriginal f x) = x := rfl

@[simp] theorem mappingCylinderRetract_product (f : C(A, X)) (p : A × Icc (0 : ℝ) 1) :
    mappingCylinderRetract f (mappingCylinderProduct f p) = f p.1 := rfl

@[simp] theorem mappingCylinderHeight_original (f : C(A, X)) (x : X) :
    mappingCylinderHeight f (mappingCylinderOriginal f x) = 0 := rfl

@[simp] theorem mappingCylinderHeight_product (f : C(A, X)) (p : A × Icc (0 : ℝ) 1) :
    mappingCylinderHeight f (mappingCylinderProduct f p) = p.2 := rfl


theorem isEmbedding_mappingCylinderOriginal (f : C(A, X)) :
    IsEmbedding (mappingCylinderOriginal f) :=
  (show LeftInverse (mappingCylinderRetract f) (mappingCylinderOriginal f) from
    mappingCylinderRetract_original f).isEmbedding
      (mappingCylinderRetract f).continuous (mappingCylinderOriginal f).continuous

theorem mappingCylinder_product_eq_original_iff (f : C(A, X))
    (p : A × Icc (0 : ℝ) 1) (x : X) :
    mappingCylinderProduct f p = mappingCylinderOriginal f x ↔ p.2 = 0 ∧ f p.1 = x := by
  constructor
  · intro h
    exact ⟨congrArg (mappingCylinderHeight f) h, congrArg (mappingCylinderRetract f) h⟩
  · rintro ⟨ht, rfl⟩
    rcases p with ⟨a, t⟩
    dsimp at ht
    subst t
    exact mappingCylinder_seam f a


theorem range_mappingCylinderOriginal (f : C(A, X)) :
    range (mappingCylinderOriginal f) = (mappingCylinderHeight f) ⁻¹' {0} := by
  ext z
  refine Quot.inductionOn z ?_
  intro q
  cases q with
  | inl p =>
      change (∃ x, mappingCylinderOriginal f x = mappingCylinderProduct f p) ↔ p.2 = 0
      constructor
      · rintro ⟨x, hx⟩
        exact ((mappingCylinder_product_eq_original_iff f p x).mp hx.symm).1
      · intro ht
        exact ⟨f p.1, ((mappingCylinder_product_eq_original_iff f p (f p.1)).mpr ⟨ht, rfl⟩).symm⟩
  | inr x =>
      exact iff_of_true ⟨x, rfl⟩ (mem_singleton 0)


theorem isClosedEmbedding_mappingCylinderOriginal (f : C(A, X)) :
    IsClosedEmbedding (mappingCylinderOriginal f) :=
  ⟨isEmbedding_mappingCylinderOriginal f, by
    rw [range_mappingCylinderOriginal]
    exact isClosed_singleton.preimage (mappingCylinderHeight f).continuous⟩


theorem isEmbedding_mappingCylinderProduct (f : C(A, X)) (hf : IsEmbedding f) :
    IsEmbedding (mappingCylinderProduct f) := by
  apply IsEmbedding.of_comp (mappingCylinderProduct f).continuous
    ((mappingCylinderRetract f).continuous.prodMk (mappingCylinderHeight f).continuous)
  exact hf.prodMap IsEmbedding.id

theorem range_mappingCylinderProduct (f : C(A, X)) :
    range (mappingCylinderProduct f) = (mappingCylinderRetract f) ⁻¹' range f := by
  ext z
  refine Quot.inductionOn z ?_
  intro q
  cases q with
  | inl p => exact iff_of_true ⟨p, rfl⟩ ⟨p.1, rfl⟩
  | inr x =>
      change (∃ p, mappingCylinderProduct f p = mappingCylinderOriginal f x) ↔ ∃ a, f a = x
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p.1, ((mappingCylinder_product_eq_original_iff f p x).mp hp).2⟩
      · rintro ⟨a, rfl⟩
        exact ⟨(a, 0), mappingCylinder_seam f a⟩


theorem isClosedEmbedding_mappingCylinderProduct (f : C(A, X)) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (mappingCylinderProduct f) :=
  ⟨isEmbedding_mappingCylinderProduct f hf.isEmbedding, by
    rw [range_mappingCylinderProduct]
    exact hf.isClosed_range.preimage (mappingCylinderRetract f).continuous⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Attachment/MappingCylinder.lean ======

-- ====== begin DifferentialGeometry/Topology/Attachment/MappingCylinderGluing.lean ======
section


open Set Function Topology
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology

variable {A X Y : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]


def mappingCylinderDesc (f : C(A, X)) (g : C(A × Icc (0 : ℝ) 1, Y)) (j : C(X, Y))
    (hseam : ∀ a, g (a, 0) = j (f a)) : C(MappingCylinder f, Y) := by
  let r : (A × Icc (0 : ℝ) 1) ⊕ X → Y := Sum.elim g j
  have hr : ∀ a b, DifferentialGeometry.Topology.adjunctionRel
      (fun a : A => (a, (0 : Icc (0 : ℝ) 1))) f a b → r a = r b := by
    rintro a b ⟨p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact hseam p
    · exact (hseam p).symm
  exact ⟨Quot.lift r hr, DifferentialGeometry.Topology.continuous_adjunction_lift _ _ hr
    (Continuous.sumElim g.continuous j.continuous)⟩

@[simp] theorem mappingCylinderDesc_original (f : C(A, X))
    (g : C(A × Icc (0 : ℝ) 1, Y)) (j : C(X, Y)) (hseam : ∀ a, g (a, 0) = j (f a)) (x : X) :
    mappingCylinderDesc f g j hseam (mappingCylinderOriginal f x) = j x := rfl

@[simp] theorem mappingCylinderDesc_product (f : C(A, X))
    (g : C(A × Icc (0 : ℝ) 1, Y)) (j : C(X, Y)) (hseam : ∀ a, g (a, 0) = j (f a))
    (p : A × Icc (0 : ℝ) 1) :
    mappingCylinderDesc f g j hseam (mappingCylinderProduct f p) = g p := rfl

theorem isClosedMap_mappingCylinderDesc (f : C(A, X))
    (g : C(A × Icc (0 : ℝ) 1, Y)) (j : C(X, Y)) (hseam : ∀ a, g (a, 0) = j (f a))
    (hg : IsClosedMap g) (hj : IsClosedMap j) :
    IsClosedMap (mappingCylinderDesc f g j hseam) := by
  intro S hS
  have heq : mappingCylinderDesc f g j hseam '' S =
      g '' ((mappingCylinderProduct f) ⁻¹' S) ∪ j '' ((mappingCylinderOriginal f) ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨q, rfl⟩ := Quot.exists_rep z
      cases q with
      | inl p => exact Or.inl ⟨p, hz, rfl⟩
      | inr x => exact Or.inr ⟨x, hz, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨mappingCylinderProduct f p, hp, rfl⟩
      · exact ⟨mappingCylinderOriginal f x, hx, rfl⟩
  rw [heq]
  exact (hg _ (hS.preimage (mappingCylinderProduct f).continuous)).union
    (hj _ (hS.preimage (mappingCylinderOriginal f).continuous))

def mappingCylinderHomeomorphOfClosedCover (f : C(A, X))
    (g : C(A × Icc (0 : ℝ) 1, Y)) (j : C(X, Y)) (hseam : ∀ a, g (a, 0) = j (f a))
    (hg : IsClosedEmbedding g) (hj : IsClosedEmbedding j)
    (hcross : ∀ p x, g p = j x → p.2 = 0 ∧ f p.1 = x)
    (hcover : range g ∪ range j = univ) : MappingCylinder f ≃ₜ Y := by
  let d := mappingCylinderDesc f g j hseam
  have hdinj : Injective d := by
    intro z z' h
    obtain ⟨q, rfl⟩ := Quot.exists_rep z
    obtain ⟨q', rfl⟩ := Quot.exists_rep z'
    cases q with
    | inl p =>
      cases q' with
      | inl p' => exact congrArg (mappingCylinderProduct f) (hg.injective h)
      | inr x => exact (mappingCylinder_product_eq_original_iff f p x).mpr (hcross p x h)
    | inr x =>
      cases q' with
      | inl p => exact ((mappingCylinder_product_eq_original_iff f p x).mpr (hcross p x h.symm)).symm
      | inr x' => exact congrArg (mappingCylinderOriginal f) (hj.injective h)
  have hdsurj : Surjective d := by
    intro y
    have hy : y ∈ range g ∪ range j := hcover ▸ mem_univ y
    rcases hy with ⟨p, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨mappingCylinderProduct f p, rfl⟩
    · exact ⟨mappingCylinderOriginal f x, rfl⟩
  exact (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨d.continuous, isClosedMap_mappingCylinderDesc f g j hseam hg.isClosedMap hj.isClosedMap,
      hdinj, hdsurj⟩).homeomorph

@[simp] theorem mappingCylinderHomeomorphOfClosedCover_original (f : C(A, X))
    (g : C(A × Icc (0 : ℝ) 1, Y)) (j : C(X, Y)) (hseam : ∀ a, g (a, 0) = j (f a))
    (hg : IsClosedEmbedding g) (hj : IsClosedEmbedding j)
    (hcross : ∀ p x, g p = j x → p.2 = 0 ∧ f p.1 = x)
    (hcover : range g ∪ range j = univ) (x : X) :
    mappingCylinderHomeomorphOfClosedCover f g j hseam hg hj hcross hcover
      (mappingCylinderOriginal f x) = j x := rfl

@[simp] theorem mappingCylinderHomeomorphOfClosedCover_product (f : C(A, X))
    (g : C(A × Icc (0 : ℝ) 1, Y)) (j : C(X, Y)) (hseam : ∀ a, g (a, 0) = j (f a))
    (hg : IsClosedEmbedding g) (hj : IsClosedEmbedding j)
    (hcross : ∀ p x, g p = j x → p.2 = 0 ∧ f p.1 = x)
    (hcover : range g ∪ range j = univ) (p : A × Icc (0 : ℝ) 1) :
    mappingCylinderHomeomorphOfClosedCover f g j hseam hg hj hcross hcover
      (mappingCylinderProduct f p) = g p := rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Attachment/MappingCylinderGluing.lean ======

-- ====== begin DifferentialGeometry/Topology/Collar/AttachmentRescaling.lean ======
section


open Set Function Topology
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.Collar

variable {B X : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [T2Space X]

theorem exists_attachment_homeomorph_of_rescaling
    (f : C(B, X)) {ε δ k : ℝ} {a : Icc (0 : ℝ) ε} (ha : 0 < a.val)
    (hkδ : k < δ)
    (c : C(B × Icc (0 : ℝ) ε, X)) (hc : IsEmbedding c)
    (hzero : ∀ p, c (p, ⟨0, ⟨le_rfl, ha.le.trans a.property.2⟩⟩) = f p)
    (hopen : IsOpen (c '' {q | (q.2 : ℝ) < δ}))
    (σ : C(Icc (0 : ℝ) ε, Icc (0 : ℝ) ε)) (hσinj : Injective σ)
    (hσzero : σ ⟨0, ⟨le_rfl, ha.le.trans a.property.2⟩⟩ = a)
    (hσrange : range σ = {t : Icc (0 : ℝ) ε | a.val ≤ t.val})
    (hσfix : ∀ t : Icc (0 : ℝ) ε, k ≤ t.val → σ t = t) :
    ∃ h : MappingCylinder f ≃ₜ X,
      (∀ x, h (mappingCylinderOriginal f x) = rescale c hc σ x) ∧
      ∀ q : B × Icc (0 : ℝ) 1, h (mappingCylinderProduct f q) =
        c (q.1, ⟨a.val * (1 - q.2.val),
          ⟨mul_nonneg ha.le (sub_nonneg.mpr q.2.property.2), by
            have ht := q.2.property.1
            nlinarith [a.property.2]⟩⟩) := by
  let j : C(X, X) := ⟨rescale c hc σ,
    continuous_rescale c hc σ hkδ hopen hσfix⟩
  have hj : IsClosedEmbedding j := isClosedEmbedding_rescale c hc σ
    hσinj hkδ hopen hσfix
  let ρ : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) ε) :=
    ⟨fun t => ⟨a.val * (1 - t.val), mul_nonneg ha.le (sub_nonneg.mpr t.property.2), by
      have ht := t.property.1
      nlinarith [a.property.2]⟩, by fun_prop⟩
  let g : C(B × Icc (0 : ℝ) 1, X) := c.comp ((ContinuousMap.id B).prodMap ρ)
  have hginj : Injective g := by
    intro p q hpq
    have hh : (p.1, ρ p.2) = (q.1, ρ q.2) := hc.injective hpq
    have hfst := congrArg (fun r : B × Icc (0 : ℝ) ε => r.1) hh
    have ht := congrArg (fun r : B × Icc (0 : ℝ) ε => r.2.val) hh
    change a.val * (1 - p.2.val) = a.val * (1 - q.2.val) at ht
    exact Prod.ext hfst (Subtype.ext (by nlinarith))
  have hg : IsClosedEmbedding g := g.continuous.isClosedEmbedding hginj
  have hseam (p : B) : g (p, 0) = j (f p) := by
    rw [← hzero p]
    change c (p, ρ 0) = rescale c hc σ (c (p, _))
    rw [rescale_apply]
    congr 1
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      simpa [ρ] using congrArg Subtype.val hσzero.symm
  have hjrange : range j = (range c)ᶜ ∪ c '' {q | a.val ≤ (q.2 : ℝ)} :=
    range_rescale c hc σ hσrange
  have hgrange : range g = c '' {q | (q.2 : ℝ) ≤ a.val} := by
    ext y
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨(q.1, ρ q.2), ?_, rfl⟩
      change a.val * (1 - q.2.val) ≤ a.val
      nlinarith [q.2.property.1]
    · rintro ⟨q, hq, rfl⟩
      have ht : 1 - q.2.val / a.val ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact sub_nonneg.mpr ((div_le_one ha).mpr hq)
        · exact sub_le_self _ (div_nonneg q.2.property.1 ha.le)
      refine ⟨(q.1, ⟨1 - q.2.val / a.val, ht⟩), ?_⟩
      change c (q.1, ρ _) = c q
      congr 1
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        change a.val * (1 - (1 - q.2.val / a.val)) = q.2.val
        field_simp [ha.ne']
        ring
  have hcross (p : B × Icc (0 : ℝ) 1) (x : X) (h : g p = j x) : p.2 = 0 ∧ f p.1 = x := by
    have hm : g p ∈ range j := ⟨x, h.symm⟩
    rw [hjrange] at hm
    rcases hm with hm | ⟨q, hq, heq⟩
    · exact False.elim (hm ⟨(p.1, ρ p.2), rfl⟩)
    · have he : q = (p.1, ρ p.2) := hc.injective heq
      have ht : a.val ≤ a.val * (1 - p.2.val) := by
        rw [he] at hq
        exact hq
      have hp0 : p.2 = 0 := Subtype.ext (by change p.2.val = 0; nlinarith [p.2.property.1])
      refine ⟨hp0, hj.injective ?_⟩
      rw [← h, ← hseam]
      exact congrArg g (Prod.ext rfl hp0.symm)
  have hcover : range g ∪ range j = univ := by
    apply eq_univ_of_forall
    intro y
    by_cases hy : y ∈ range c
    · obtain ⟨q, rfl⟩ := hy
      by_cases hqa : q.2.val ≤ a.val
      · exact Or.inl (hgrange.symm ▸ ⟨q, hqa, rfl⟩)
      · apply Or.inr
        rw [hjrange]
        exact Or.inr ⟨q, le_of_lt (lt_of_not_ge hqa), rfl⟩
    · apply Or.inr
      rw [hjrange]
      exact Or.inl hy
  exact ⟨mappingCylinderHomeomorphOfClosedCover f g j hseam hg hj hcross hcover,
    fun _ => rfl, fun _ => rfl⟩

end DifferentialGeometry.Topology.Collar
end
end
-- ====== end DifferentialGeometry/Topology/Collar/AttachmentRescaling.lean ======

-- ====== begin DifferentialGeometry/Topology/Collar/Attachment.lean ======
section


open Set Function Topology
set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.Topology.Collar

variable {B X : Type*} [TopologicalSpace B] [CompactSpace B]
  [TopologicalSpace X] [T2Space X]

theorem exists_attachment_homeomorph
    (f : C(B, X)) {ε δ a : ℝ} (ha : 0 < a) (haδ : 2 * a < δ) (hδε : δ ≤ ε)
    (c : C(B × Icc (0 : ℝ) ε, X)) (hc : IsEmbedding c)
    (hzero : ∀ p, c (p, ⟨0, ⟨le_rfl, (by linarith : 0 ≤ ε)⟩⟩) = f p)
    (hopen : IsOpen (c '' {q | (q.2 : ℝ) < δ})) :
    ∃ h : MappingCylinder f ≃ₜ X,
      (∀ x, h (mappingCylinderOriginal f x) =
        rescale c hc (intervalPush a (haδ.le.trans hδε)) x) ∧
      ∀ q : B × Icc (0 : ℝ) 1, h (mappingCylinderProduct f q) =
        c (q.1, ⟨a * (1 - q.2.val),
          ⟨mul_nonneg ha.le (sub_nonneg.mpr q.2.property.2), by
            have ht := q.2.property.1
            nlinarith⟩⟩) := by
  let cut : Icc (0 : ℝ) ε := ⟨a, ha.le, by linarith⟩
  apply exists_attachment_homeomorph_of_rescaling (a := cut) f ha haδ c hc hzero hopen
    (intervalPush a (haδ.le.trans hδε)) (strictMono_intervalPush a _).injective
  · apply Subtype.ext
    simp [cut, intervalPush, max_eq_right ha.le]
  · exact range_intervalPush _
  · exact intervalPush_fixed a _

end DifferentialGeometry.Topology.Collar
end
end
-- ====== end DifferentialGeometry/Topology/Collar/Attachment.lean ======
