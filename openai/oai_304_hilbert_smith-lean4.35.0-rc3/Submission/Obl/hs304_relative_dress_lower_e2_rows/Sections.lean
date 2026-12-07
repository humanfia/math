/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/Sections.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.FiberTransport

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

noncomputable section

variable {A E B X : Type} [TopologicalSpace A] [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace X]

/-- The space of lifts of `σ`, with the compact-open subspace topology. -/
abbrev SectionSpace (p : C(E, B)) (σ : C(A, B)) :=
  Fiber (postcompMap p) σ

/-- Evaluation of a lift lands in the literal strict fiber. -/
def sectionEval (p : C(E, B)) (σ : C(A, B)) (a₀ : A) :
    C(SectionSpace p σ, Fiber p (σ a₀)) where
  toFun s := ⟨s.val a₀, congrArg (fun f : C(A, B) => f a₀) s.property⟩
  continuous_toFun := ((continuous_eval_const a₀).comp continuous_subtype_val).subtype_mk _

/-- The elementary contraction of a compact-open mapping space. -/
def mapSpaceContraction [LocallyCompactSpace A] (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) :
    (ContinuousMap.id C(A, X)).Homotopy
      (ContinuousMap.const'.comp ⟨fun f => f a₀, continuous_eval_const a₀⟩) where
  toFun tf := tf.2.comp (h.curry tf.1)
  continuous_toFun := continuous_snd.compCM (h.curry.continuous.comp continuous_fst)
  map_zero_left f := by ext a; simp
  map_one_left f := by ext a; simp

/-- Mapping out of a contractible locally compact space is homotopy
equivalent to evaluation at its contraction point. -/
def mapSpaceHomotopyEquiv [LocallyCompactSpace A] (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) : C(A, X) ≃ₕ X where
  toFun := ⟨fun f => f a₀, continuous_eval_const a₀⟩
  invFun := ContinuousMap.const'
  left_inv := ⟨(mapSpaceContraction a₀ h).symm⟩
  right_inv := by
    convert Homotopic.refl (ContinuousMap.id X)
    ext
    rfl

/-- A lift of a constant base map is exactly a continuous map into its
strict fiber. This is a homeomorphism for the compact-open topologies. -/
def constantSectionHomeomorph [LocallyCompactSpace A] (p : C(E, B)) (b : B) :
    SectionSpace p (ContinuousMap.const A b) ≃ₜ C(A, Fiber p b) where
  toFun s :=
    ⟨fun a => ⟨s.val a, congrArg (fun f : C(A, B) => f a) s.property⟩,
      s.val.continuous.subtype_mk _⟩
  invFun f :=
    ⟨⟨fun a => (f a).val, continuous_subtype_val.comp f.continuous⟩, by
      ext a
      exact (f a).property⟩
  left_inv s := by apply Subtype.ext; ext a; rfl
  right_inv f := by ext a; rfl
  continuous_toFun := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ContinuousMap.continuous_postcomp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fiber p b, E))

/-- Contracting the source simplex gives a path from its base map to the
constant map at the selected vertex. -/
def contractedBasePath [LocallyCompactSpace A] (σ : C(A, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) :
    Path σ (ContinuousMap.const A (σ a₀)) where
  toFun t := σ.comp (h.curry t)
  continuous_toFun := continuous_const.compCM h.curry.continuous
  source' := by ext a; exact congrArg σ (h.apply_zero a)
  target' := by ext a; exact congrArg σ (h.apply_one a)

/-- Section-space comparison obtained by lifting the source contraction
and then evaluating a map into the constant strict fiber. -/
def sectionFiberHomotopyEquiv [LocallyCompactSpace A] {p : C(E, B)}
    (hp : HasFullHLP p) (σ : C(A, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀)) :
    SectionSpace p σ ≃ₕ Fiber p (σ a₀) :=
  ((((hp.postcomp A).pathLifting.fiberHomotopyEquiv
    (contractedBasePath σ a₀ h)).trans
      (constantSectionHomeomorph p (σ a₀)).toHomotopyEquiv).trans
        (mapSpaceHomotopyEquiv a₀ h))

/-- If the contraction fixes its vertex, the comparison above is homotopic
to the actual evaluation map on the section space. -/
def sectionComparisonHomotopy [LocallyCompactSpace A] {p : C(E, B)}
    (hp : HasFullHLP p) (σ : C(A, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀))
    (hfix : ∀ t, h (t, a₀) = a₀) :
    (sectionEval p σ a₀).Homotopy (sectionFiberHomotopyEquiv hp σ a₀ h).toFun where
  toFun ts :=
    ⟨((hp.postcomp A).pathLifting.lift
        (ts.1, PathLifting.pathLiftData (contractedBasePath σ a₀ h) ts.2)) a₀,
      (congrArg (fun f : C(A, B) => f a₀)
        ((hp.postcomp A).pathLifting.projects ts.1
          (PathLifting.pathLiftData (contractedBasePath σ a₀ h) ts.2))).trans
            (congrArg σ (hfix ts.1))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (((hp.postcomp A).pathLifting.lift.continuous.comp
      (continuous_fst.prodMk
        ((PathLifting.pathLiftData (p := postcompMap p)
          (contractedBasePath σ a₀ h)).continuous.comp continuous_snd))).eval continuous_const)
  map_zero_left s := by
    apply Subtype.ext
    exact congrArg (fun f : C(A, E) => f a₀)
      ((hp.postcomp A).pathLifting.initial _)
  map_one_left _ := rfl

/-- Evaluation from a lift space over a pointed contractible source is a
homotopy equivalence onto the actual strict fiber. -/
def sectionEvalHomotopyEquiv [LocallyCompactSpace A] {p : C(E, B)}
    (hp : HasFullHLP p) (σ : C(A, B)) (a₀ : A)
    (h : (ContinuousMap.id A).Homotopy (ContinuousMap.const A a₀))
    (hfix : ∀ t, h (t, a₀) = a₀) : SectionSpace p σ ≃ₕ Fiber p (σ a₀) where
  toFun := sectionEval p σ a₀
  invFun := (sectionFiberHomotopyEquiv hp σ a₀ h).invFun
  left_inv := .trans
    (.comp (.refl _) ⟨sectionComparisonHomotopy hp σ a₀ h hfix⟩)
    (sectionFiberHomotopyEquiv hp σ a₀ h).left_inv
  right_inv := .trans
    (.comp ⟨sectionComparisonHomotopy hp σ a₀ h hfix⟩ (.refl _))
    (sectionFiberHomotopyEquiv hp σ a₀ h).right_inv

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
