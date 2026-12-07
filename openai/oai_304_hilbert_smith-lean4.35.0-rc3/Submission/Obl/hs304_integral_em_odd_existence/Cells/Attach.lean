import Mathlib
import Submission.Lib.HS304LocalInterfaces

/-!
# Attaching balls along sphere maps

For a space `X`, an index type `A` and maps `φ a : Sphere k → X`, the space
`Attach φ = X ∪_φ ⨆_{a : A} Ball k` is the quotient of `X ⊕ Σ a, Ball k` that glues the
boundary sphere of the `a`-th ball to `X` along `φ a`. Here `Ball k` and `Sphere k` are the
closed unit ball and the unit sphere of `EuclideanSpace ℝ (Fin (k + 1))`.

We prove the basic point-set facts: the normal form of points, injectivity and closedness of
the inclusion `ι : X → Attach φ`, the T1 property, path connectedness, and the construction of
maps (and homotopies) out of `Attach φ`.
-/

namespace Submission.Obl.hs304_integral_em_odd_existence

open scoped unitInterval Topology
open Submission.Lib.HS304LocalInterfaces

noncomputable section

/-- The closed unit ball of `EuclideanSpace ℝ (Fin (k + 1))`. -/
abbrev Ball (k : ℕ) :=
  ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)

/-- The boundary sphere inside the closed ball. -/
def sphereToBall (k : ℕ) : C(Sphere k, Ball k) :=
  ⟨fun z => ⟨z.1, le_of_eq z.2⟩, by fun_prop⟩

theorem sphereToBall_coe (k : ℕ) (z : Sphere k) :
    ((sphereToBall k z : Ball k) : EuclideanSpace ℝ (Fin (k + 1))) = z := rfl

theorem sphereToBall_injective (k : ℕ) : Function.Injective (sphereToBall k) := by
  intro z w h
  exact Subtype.ext (congrArg (fun b : Ball k => (b : EuclideanSpace ℝ (Fin (k + 1)))) h)

theorem isClosedEmbedding_sphereToBall (k : ℕ) :
    Topology.IsClosedEmbedding (sphereToBall k) := by
  -- the sphere is compact, the ball is Hausdorff
  exact (sphereToBall k).continuous.isClosedEmbedding (sphereToBall_injective k)

/-- Points of the ball with norm one come from the sphere. -/
def ballToSphere {k : ℕ} (b : Ball k) (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) :
    Sphere k :=
  ⟨b, by simpa using hb⟩

theorem sphereToBall_ballToSphere {k : ℕ} (b : Ball k)
    (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) :
    sphereToBall k (ballToSphere b hb) = b := rfl

attribute [local simp] sphereToBall_coe sphereToBall_ballToSphere

theorem norm_sphereToBall (k : ℕ) (z : Sphere k) :
    ‖((sphereToBall k z : Ball k) : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
  simp [sphereToBall_coe]

/-- The disjoint union of `X` and the balls indexed by `A`. -/
abbrev AttachSrc (X : Type*) (A : Type*) (k : ℕ) := X ⊕ (Σ _ : A, Ball k)

variable {X : Type*} [TopologicalSpace X] {A : Type*} {k : ℕ}

/-- The gluing relation: a boundary point of the `a`-th ball is identified with its image
under `φ a`. -/
inductive AttachRel (φ : A → C(Sphere k, X)) : AttachSrc X A k → AttachSrc X A k → Prop
  | glue (a : A) (z : Sphere k) :
      AttachRel φ (Sum.inr ⟨a, sphereToBall k z⟩) (Sum.inl (φ a z))

/-- `X` with balls attached along the maps `φ a`. -/
def Attach (φ : A → C(Sphere k, X)) : Type _ :=
  Quot (AttachRel φ)

scoped instance (φ : A → C(Sphere k, X)) : TopologicalSpace (Attach φ) :=
  inferInstanceAs (TopologicalSpace (Quot (AttachRel φ)))

namespace Attach

variable (φ : A → C(Sphere k, X))

/-- The quotient map from the disjoint union. -/
def mk : C(AttachSrc X A k, Attach φ) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem isQuotientMap_mk : Topology.IsQuotientMap (mk φ) :=
  isQuotientMap_quot_mk

theorem mk_surjective : Function.Surjective (mk φ) :=
  (isQuotientMap_mk φ).surjective

/-- The inclusion of `X`. -/
def ι : C(X, Attach φ) :=
  (mk φ).comp ⟨Sum.inl, continuous_inl⟩

/-- The characteristic map of the `a`-th cell. -/
def cell (a : A) : C(Ball k, Attach φ) :=
  (mk φ).comp ⟨fun b => Sum.inr ⟨a, b⟩, continuous_inr.comp continuous_sigmaMk⟩

theorem mk_inl (x : X) : mk φ (Sum.inl x) = ι φ x := rfl

theorem mk_inr (a : A) (b : Ball k) : mk φ (Sum.inr ⟨a, b⟩) = cell φ a b := rfl

attribute [local simp] mk_inl mk_inr

theorem cell_sphere (a : A) (z : Sphere k) : cell φ a (sphereToBall k z) = ι φ (φ a z) :=
  Quot.sound (AttachRel.glue a z)

theorem cell_of_norm_eq_one (a : A) (b : Ball k)
    (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) :
    cell φ a b = ι φ (φ a (ballToSphere b hb)) := by
  rw [← cell_sphere]; rfl

/-! ### Normal form -/

open Classical in
/-- The normal form of a point of the disjoint union: boundary points of cells are replaced by
their images in `X`. -/
def nf : AttachSrc X A k → AttachSrc X A k
  | Sum.inl x => Sum.inl x
  | Sum.inr ⟨a, b⟩ =>
      if hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 then Sum.inl (φ a (ballToSphere b hb))
      else Sum.inr ⟨a, b⟩

theorem nf_inl (x : X) : nf φ (Sum.inl x) = Sum.inl x := rfl

theorem nf_inr_of_norm_eq_one (a : A) (b : Ball k)
    (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) :
    nf φ (Sum.inr ⟨a, b⟩) = Sum.inl (φ a (ballToSphere b hb)) := by
  simp [nf, hb]

theorem nf_inr_of_norm_ne_one (a : A) (b : Ball k)
    (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ ≠ 1) :
    nf φ (Sum.inr ⟨a, b⟩) = Sum.inr ⟨a, b⟩ := by
  simp [nf, hb]

theorem nf_respects {p q : AttachSrc X A k} (h : AttachRel φ p q) : nf φ p = nf φ q := by
  cases h with
  | glue a z =>
    rw [nf_inr_of_norm_eq_one φ a _ (norm_sphereToBall k z), nf_inl]
    rfl

theorem mk_nf (p : AttachSrc X A k) : mk φ (nf φ p) = mk φ p := by
  rcases p with x | ⟨a, b⟩
  · rfl
  · by_cases hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    · rw [nf_inr_of_norm_eq_one φ a b hb, mk_inl, mk_inr, cell_of_norm_eq_one φ a b hb]
    · rw [nf_inr_of_norm_ne_one φ a b hb]

theorem mk_eq_mk_iff (p q : AttachSrc X A k) : mk φ p = mk φ q ↔ nf φ p = nf φ q := by
  constructor
  · intro h
    have h' : Relation.EqvGen (AttachRel φ) p q := Quot.eqvGen_exact h
    clear h
    induction h' with
    | rel _ _ hr => exact nf_respects φ hr
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    rw [← mk_nf φ p, ← mk_nf φ q, h]

theorem ι_injective : Function.Injective (ι φ) := by
  intro x y h
  have := (mk_eq_mk_iff φ (Sum.inl x) (Sum.inl y)).mp h
  simpa [nf_inl] using this

theorem cell_injOn (a : A) :
    Set.InjOn (cell φ a) {b | ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1} := by
  intro b hb c hc h
  have := (mk_eq_mk_iff φ (Sum.inr ⟨a, b⟩) (Sum.inr ⟨a, c⟩)).mp h
  rw [nf_inr_of_norm_ne_one φ a b (ne_of_lt hb), nf_inr_of_norm_ne_one φ a c (ne_of_lt hc)] at this
  simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
  exact this

theorem cell_ne_ι (a : A) (b : Ball k) (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1)
    (x : X) : cell φ a b ≠ ι φ x := by
  intro h
  have := (mk_eq_mk_iff φ (Sum.inr ⟨a, b⟩) (Sum.inl x)).mp h
  rw [nf_inr_of_norm_ne_one φ a b (ne_of_lt hb), nf_inl] at this
  exact Sum.inr_ne_inl this

theorem cell_eq_cell_of_lt (a a' : A) (b b' : Ball k)
    (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1)
    (h : cell φ a b = cell φ a' b') : a = a' ∧ b = b' := by
  have := (mk_eq_mk_iff φ (Sum.inr ⟨a, b⟩) (Sum.inr ⟨a', b'⟩)).mp h
  rw [nf_inr_of_norm_ne_one φ a b (ne_of_lt hb)] at this
  by_cases hb' : ‖(b' : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
  · rw [nf_inr_of_norm_eq_one φ a' b' hb'] at this
    exact absurd this Sum.inr_ne_inl
  · rw [nf_inr_of_norm_ne_one φ a' b' hb'] at this
    simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at this
    obtain ⟨rfl, h2⟩ := this
    exact ⟨rfl, eq_of_heq h2⟩

/-- Every point is in `X` or in the interior of a cell. -/
theorem point_cases (q : Attach φ) :
    (∃ x, q = ι φ x) ∨ ∃ a, ∃ b : Ball k, ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 ∧
      q = cell φ a b := by
  obtain ⟨p, rfl⟩ := mk_surjective φ q
  rcases p with x | ⟨a, b⟩
  · exact Or.inl ⟨x, rfl⟩
  · by_cases hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
    · exact Or.inl ⟨_, cell_of_norm_eq_one φ a b hb⟩
    · have hb' : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 := by
        have := b.2
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact lt_of_le_of_ne this hb
      exact Or.inr ⟨a, b, hb', rfl⟩

/-! ### Closedness of `X` -/

theorem mk_preimage_image_ι (C : Set X) :
    mk φ ⁻¹' (ι φ '' C) = Sum.inl '' C ∪
      Sum.inr '' {p : Σ _ : A, Ball k | ∃ h : ‖(p.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1,
        φ p.1 (ballToSphere p.2 h) ∈ C} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_image, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hpx⟩
    have hnf := (mk_eq_mk_iff φ (Sum.inl x) p).mp hpx
    rcases p with y | ⟨a, b⟩
    · left; simp only [nf_inl, Sum.inl.injEq] at hnf; exact ⟨x, hx, by rw [hnf]⟩
    · right
      by_cases hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
      · rw [nf_inl, nf_inr_of_norm_eq_one φ a b hb, Sum.inl.injEq] at hnf
        exact ⟨⟨a, b⟩, ⟨hb, hnf ▸ hx⟩, rfl⟩
      · rw [nf_inl, nf_inr_of_norm_ne_one φ a b hb] at hnf
        exact absurd hnf Sum.inl_ne_inr
  · rintro (⟨x, hx, rfl⟩ | ⟨⟨a, b⟩, ⟨hb, hC⟩, rfl⟩)
    · exact ⟨x, hx, rfl⟩
    · exact ⟨_, hC, (cell_of_norm_eq_one φ a b hb).symm⟩

theorem isClosed_image_ι {C : Set X} (hC : IsClosed C) : IsClosed (ι φ '' C) := by
  rw [← (isQuotientMap_mk φ).isClosed_preimage, mk_preimage_image_ι, isClosed_sum_iff]
  constructor
  · rw [Set.preimage_union, Set.preimage_image_eq _ Sum.inl_injective]
    rw [Set.preimage_inl_image_inr, Set.union_empty]
    exact hC
  · rw [Set.preimage_union, Set.preimage_image_eq _ Sum.inr_injective]
    rw [Set.preimage_inr_image_inl, Set.empty_union, isClosed_sigma_iff]
    intro a
    have : (Sigma.mk a ⁻¹' {p : Σ _ : A, Ball k | ∃ h : ‖(p.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1,
        φ p.1 (ballToSphere p.2 h) ∈ C}) = sphereToBall k '' (φ a ⁻¹' C) := by
      ext b
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨hb, hC⟩
        exact ⟨ballToSphere b hb, hC, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨norm_sphereToBall k z, hz⟩
    rw [this]
    exact (isClosedEmbedding_sphereToBall k).isClosedMap _ (hC.preimage (φ a).continuous)

theorem isClosedEmbedding_ι : Topology.IsClosedEmbedding (ι φ) :=
  .of_continuous_injective_isClosedMap (ι φ).continuous (ι_injective φ)
    (fun _ hC => isClosed_image_ι φ hC)

theorem isClosed_range_ι : IsClosed (Set.range (ι φ)) :=
  (isClosedEmbedding_ι φ).isClosed_range

/-! ### The T1 property -/

theorem mk_preimage_singleton_cell (a : A) (b : Ball k)
    (hb : ‖(b : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1) :
    mk φ ⁻¹' {cell φ a b} = {Sum.inr ⟨a, b⟩} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' := (mk_eq_mk_iff φ p (Sum.inr ⟨a, b⟩)).mp h
    rw [nf_inr_of_norm_ne_one φ a b (ne_of_lt hb)] at h'
    rcases p with x | ⟨a', b'⟩
    · exact absurd h' Sum.inl_ne_inr
    · by_cases hb' : ‖(b' : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
      · rw [nf_inr_of_norm_eq_one φ a' b' hb'] at h'
        exact absurd h' Sum.inl_ne_inr
      · rw [nf_inr_of_norm_ne_one φ a' b' hb'] at h'
        exact h'
  · rintro rfl; rfl

theorem t1Space [T1Space X] : T1Space (Attach φ) := by
  refine ⟨fun q => ?_⟩
  rcases point_cases φ q with ⟨x, rfl⟩ | ⟨a, b, hb, rfl⟩
  · rw [← Set.image_singleton]
    exact isClosed_image_ι φ isClosed_singleton
  · rw [← (isQuotientMap_mk φ).isClosed_preimage, mk_preimage_singleton_cell φ a b hb,
      isClosed_sum_iff]
    constructor
    · have : (Sum.inl : X → AttachSrc X A k) ⁻¹' {Sum.inr ⟨a, b⟩} = ∅ := by
        ext x; simp
      rw [this]; exact isClosed_empty
    · rw [isClosed_sigma_iff]
      intro a'
      by_cases ha : a' = a
      · subst ha
        have : (Sigma.mk a' ⁻¹' ((Sum.inr : (Σ _ : A, Ball k) → AttachSrc X A k) ⁻¹'
            {Sum.inr ⟨a', b⟩})) = {b} := by
          ext c; simp
        rw [this]; exact isClosed_singleton
      · have : (Sigma.mk a' ⁻¹' ((Sum.inr : (Σ _ : A, Ball k) → AttachSrc X A k) ⁻¹'
            {Sum.inr ⟨a, b⟩})) = ∅ := by
          ext c; simp [ha]
        rw [this]; exact isClosed_empty

/-! ### Maps out of `Attach φ` -/

section Desc

variable {Y : Type*} [TopologicalSpace Y]

/-- A map out of `Attach φ` from compatible maps on `X` and on the balls. -/
def desc (f : C(X, Y)) (g : A → C(Ball k, Y))
    (h : ∀ a z, g a (sphereToBall k z) = f (φ a z)) : C(Attach φ, Y) where
  toFun := Quot.lift (Sum.elim f (fun p => g p.1 p.2)) (by
    intro p q hpq
    cases hpq with
    | glue a z => exact h a z)
  continuous_toFun := by
    apply continuous_quot_lift
    refine Continuous.sumElim f.continuous ?_
    exact continuous_sigma fun a => (g a).continuous

theorem desc_ι (f : C(X, Y)) (g : A → C(Ball k, Y))
    (h : ∀ a z, g a (sphereToBall k z) = f (φ a z)) (x : X) :
    desc φ f g h (ι φ x) = f x := rfl

theorem desc_cell (f : C(X, Y)) (g : A → C(Ball k, Y))
    (h : ∀ a z, g a (sphereToBall k z) = f (φ a z)) (a : A) (b : Ball k) :
    desc φ f g h (cell φ a b) = g a b := rfl

/-- A homotopy out of `Attach φ` from compatible homotopies on `X` and on the balls. -/
def descI (f : C(I × X, Y)) (g : A → C(I × Ball k, Y))
    (h : ∀ a t z, g a (t, sphereToBall k z) = f (t, φ a z)) : C(I × Attach φ, Y) :=
  ((desc φ ((f.comp ContinuousMap.prodSwap).curry)
      (fun a => ((g a).comp ContinuousMap.prodSwap).curry)
      (fun a z => by ext t; exact h a t z)).uncurry).comp ContinuousMap.prodSwap

theorem descI_ι (f : C(I × X, Y)) (g : A → C(I × Ball k, Y))
    (h : ∀ a t z, g a (t, sphereToBall k z) = f (t, φ a z)) (t : I) (x : X) :
    descI φ f g h (t, ι φ x) = f (t, x) := rfl

theorem descI_cell (f : C(I × X, Y)) (g : A → C(I × Ball k, Y))
    (h : ∀ a t z, g a (t, sphereToBall k z) = f (t, φ a z)) (t : I) (a : A) (b : Ball k) :
    descI φ f g h (t, cell φ a b) = g a (t, b) := rfl

end Desc

/-! ### Path connectedness -/

theorem sphere_nonempty (k : ℕ) : Nonempty (Sphere k) := by
  refine ⟨⟨EuclideanSpace.single 0 1, ?_⟩⟩
  simp

theorem joined_cell_ι (a : A) (b : Ball k) (z : Sphere k) :
    Joined (cell φ a b) (ι φ (φ a z)) := by
  rw [← cell_sphere]
  have : PathConnectedSpace (Ball k) := by
    have h := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1).isPathConnected
      ⟨0, by simp⟩
    exact isPathConnected_iff_pathConnectedSpace.mp h
  exact (PathConnectedSpace.joined b (sphereToBall k z)).map (cell φ a).continuous

theorem pathConnectedSpace [PathConnectedSpace X] : PathConnectedSpace (Attach φ) := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  obtain ⟨z₀⟩ := sphere_nonempty k
  have hX : ∀ x : X, Joined (ι φ x₀) (ι φ x) := fun x =>
    (PathConnectedSpace.joined x₀ x).map (ι φ).continuous
  have hall : ∀ q : Attach φ, Joined (ι φ x₀) q := by
    intro q
    rcases point_cases φ q with ⟨x, rfl⟩ | ⟨a, b, -, rfl⟩
    · exact hX x
    · exact (hX _).trans (joined_cell_ι φ a b z₀).symm
  exact ⟨⟨ι φ x₀⟩, fun q r => (hall q).symm.trans (hall r)⟩

end Attach

end

end Submission.Obl.hs304_integral_em_odd_existence
