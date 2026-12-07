/- Adapted from this LOT tree, obligation o094, session x0425,
commit cdba01f93eacaa382271890191555ff68638bc42, Submission/Obl/hs304_relative_dress_fiber_model/SectionTransport.lean.
This helper was shared before gate acceptance and is checked as part of o152.
The original file and its provenance comments are retained below. -/

import Submission.Obl.hs304_relative_dress_lower_e2_rows.Sections
import Submission.Obl.hs304_relative_dress_lower_e2_rows.EndpointComparison
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace Submission.Obl.hs304_relative_dress_lower_e2_rows

open ContinuousMap

noncomputable section

variable {A A' E B : Type} [TopologicalSpace A] [TopologicalSpace A']
  [TopologicalSpace E] [TopologicalSpace B]

/-- Restriction of sections along a continuous map of the source. -/
def sectionPrecomp (p : C(E, B)) (σ : C(A, B)) (f : C(A', A)) :
    C(SectionSpace p σ, SectionSpace p (σ.comp f)) where
  toFun s := ⟨s.val.comp f, congrArg (fun g : C(A, B) => g.comp f) s.property⟩
  continuous_toFun := ((ContinuousMap.continuous_precomp f).comp
    continuous_subtype_val).subtype_mk _

/-- Evaluation commutes literally with restriction. -/
theorem sectionEval_precomp (p : C(E, B)) (σ : C(A, B)) (f : C(A', A)) (a₀' : A') :
    (sectionEval p (σ.comp f) a₀').comp (sectionPrecomp p σ f) =
      sectionEval p σ (f a₀') := rfl

namespace PathLifting

variable {p : C(E, B)} (P : PathLifting p)

/-- A lifted simplex evaluated along a path is a lift of the corresponding
base path. Endpoint comparison therefore identifies the two vertex maps
with fiber transport. -/
def sectionEvalPathHomotopy [LocallyCompactSpace A] (σ : C(A, B))
    {a₀ a₁ : A} (γ : Path a₀ a₁) :
    ((P.fiberTransport (γ.map σ.continuous)).comp (sectionEval p σ a₀)).Homotopy
      (sectionEval p σ a₁) := by
  let L : C(unitInterval × SectionSpace p σ, E) :=
    ⟨fun ts => ts.2.val (γ ts.1),
      (continuous_subtype_val.comp continuous_snd).eval (γ.continuous.comp continuous_fst)⟩
  apply P.endpointComparisonHomotopy (γ.map σ.continuous) _ _ L
  · intro s
    change s.val (γ 0) = s.val a₀
    rw [γ.source]
  · intro s
    change s.val (γ 1) = s.val a₁
    rw [γ.target]
  · intro t s
    exact congrArg (fun f : C(A, B) => f (γ t)) s.property

/-- Send the homology of a section space toward one fixed base fiber using
evaluation followed by transport. -/
def normalizedSectionMap (σ : C(A, B)) (a₀ : A) {b : B} (α : Path (σ a₀) b) :
    C(SectionSpace p σ, Fiber p b) :=
  (P.fiberTransport α).comp (sectionEval p σ a₀)

/-- Over a simply connected base, normalizing section evaluation does not
depend on the chosen vertex or the chosen path to the fixed base fiber. -/
def sectionNormalizationHomotopy [LocallyCompactSpace A] [SimplyConnectedSpace B]
    (σ : C(A, B)) {a₀ a₁ : A} (γ : Path a₀ a₁) {b : B}
    (α : Path (σ a₀) b) (β : Path (σ a₁) b) :
    (P.normalizedSectionMap σ a₀ α).Homotopy (P.normalizedSectionMap σ a₁ β) := by
  let J := (SimplyConnectedSpace.paths_homotopic α ((γ.map σ.continuous).trans β)).some
  exact ((P.fiberTransportHomotopy J).comp (Homotopy.refl (sectionEval p σ a₀))).trans
    (((P.fiberTransportTransHomotopy (γ.map σ.continuous) β).comp
      (Homotopy.refl (sectionEval p σ a₀))).trans
        ((Homotopy.refl (P.fiberTransport β)).comp (P.sectionEvalPathHomotopy σ γ)))

/-- The normalized comparisons commute with every source restriction up
to homotopy. After singular homology this becomes strict naturality of
the constant fiber coefficient system. -/
def sectionPrecompNormalizationHomotopy [LocallyCompactSpace A] [PathConnectedSpace A]
    [SimplyConnectedSpace B] (σ : C(A, B)) (f : C(A', A)) (a₀' : A') (a₀ : A)
    {b : B} (α : Path ((σ.comp f) a₀') b) (β : Path (σ a₀) b) :
    ((P.normalizedSectionMap (σ.comp f) a₀' α).comp (sectionPrecomp p σ f)).Homotopy
      (P.normalizedSectionMap σ a₀ β) :=
  P.sectionNormalizationHomotopy σ (PathConnectedSpace.somePath (f a₀') a₀) α β

end PathLifting

end

end Submission.Obl.hs304_relative_dress_lower_e2_rows
