-- Adapted from: here:o030
import Submission.Lib.RibbonBoundary.Unused
import Submission.Lib.RibbonSurface
import Submission.Lib.PolygonRounding.RoundFamily

/-! Oriented period-one boundary components of a planar ribbon and of a braid with
adjoined split strands. Both may be compared with any indexed family of loops. -/

namespace Submission.Lib.RibbonBoundary

open LeanEval.KnotTheory Function
open Submission.Lib.BraidLee Submission.Lib.BraidBands Submission.Lib.RibbonSurface
open Submission.Lib.OrientedBraidClosure
open Submission.Lib.PolygonRounding

/-- An ambient isotopy carries one family of oriented loops onto the other. Repeated
indices are allowed, as in a braid closure indexed by all of its strands. -/
def LinkIsotopic {ι κ : Type*} (u : ι → ℝ → R3) (v : κ → ℝ → R3) : Prop :=
  ∃ H : TopAmbientIsotopy,
    (∀ i, ∃ j, Carries (H.H 1) (u i) (v j)) ∧ (∀ j, ∃ i, Carries (H.H 1) (u i) (v j))

theorem carries_id (u : ℝ → R3) : Carries id u u :=
  ⟨OrderIso.refl ℝ, fun _ => rfl, fun _ => rfl⟩

theorem carries_translate {u v : ℝ → R3} (c : ℝ) (h : ∀ t, u t = v (t+c)) :
    Carries id u v := by
  exact ⟨OrderIso.addRight c, fun x => by change (x+1)+c = (x+c)+1; ring, h⟩

theorem carries_comp {f g : R3 → R3} {u v w : ℝ → R3}
    (h : Carries f u v) (k : Carries g v w) : Carries (g ∘ f) u w := by
  obtain ⟨s, ps, hs⟩ := h
  obtain ⟨t, pt, ht⟩ := k
  exact ⟨s.trans t, fun x => by change t (s _) = _; rw [ps, pt]; rfl,
    fun x => (congrArg g (hs x)).trans (ht _)⟩

theorem LinkIsotopic.refl {ι : Type*} (u : ι → ℝ → R3) : LinkIsotopic u u :=
  ⟨identityIsotopy, fun i => ⟨i, carries_id _⟩, fun i => ⟨i, carries_id _⟩⟩

theorem LinkIsotopic.symm {ι κ : Type*} {u : ι → ℝ → R3} {v : κ → ℝ → R3}
    (h : LinkIsotopic u v) : LinkIsotopic v u := by
  obtain ⟨H, hu, hv⟩ := h
  have inv {u v : ℝ → R3} (h : Carries (H.H 1) u v) : Carries (H.Hinv 1) v u := by
    obtain ⟨s, ps, hs⟩ := h
    refine ⟨s.symm, fun t => s.injective ?_, fun t => ?_⟩
    · simp [ps]
    · rw [← s.apply_symm_apply t, ← hs, H.inv_left, s.symm_apply_apply]
  exact ⟨inverseIsotopy H, fun j => (hv j).imp (fun _ hij => inv hij),
    fun i => (hu i).imp (fun _ hij => inv hij)⟩

theorem LinkIsotopic.trans {ι κ ν : Type*} {u : ι → ℝ → R3} {v : κ → ℝ → R3} {w : ν → ℝ → R3}
    (h : LinkIsotopic u v) (k : LinkIsotopic v w) : LinkIsotopic u w := by
  obtain ⟨H, hu, hv⟩ := h
  obtain ⟨G, hv', hw⟩ := k
  refine ⟨composeIsotopies H G, fun i => ?_, fun j => ?_⟩
  · obtain ⟨s, hs⟩ := hu i
    obtain ⟨t, ht⟩ := hv' s
    exact ⟨t, carries_comp (f := H.H 1) (g := G.H 1) hs ht⟩
  · obtain ⟨t, ht⟩ := hw j
    obtain ⟨s, hs⟩ := hv t
    exact ⟨s, carries_comp (f := H.H 1) (g := G.H 1) hs ht⟩

noncomputable def unitCircle (t : ℝ) : Plane :=
  (Real.cos (2*Real.pi*t), Real.sin (2*Real.pi*t))

/-- Period-one boundary loops with the orientation induced by the parameter plane,
or its simultaneous reverse. Inner boundary circles run opposite to the outer one. -/
noncomputable def rims (d : ℕ) (f : Plane → R3) (reverse : Bool) :
    Option (Fin d) → ℝ → R3
  | none, t => f (unitCircle (if reverse then -t else t))
  | some i, t => f (hole i (unitCircle (if reverse then t else -t)))

/-- One copy of the original knot and one polygonal rectangle per unused strand. -/
noncomputable def splitLink (b : KnotBraid) (d : ℕ) : Option (Fin d) → ℝ → R3
  | none, t => plCurve b.toPL.vertices (t*b.toPL.vertices.length)
  | some i, t =>
    let v := rectangleVertices (b.strands+i.val+1) b.word.length
    plCurve v (t*v.length)

theorem closure_splitLink (b : KnotBraid) (d : ℕ) :
    LinkIsotopic (component (withUnknots (.braid b) d)) (splitLink b d) := by
  have h₁ (i : Fin b.strands) :
      Carries id (component (withUnknots (.braid b) d) (Fin.castAdd d i)) (splitLink b d none) := by
    obtain ⟨c, hc⟩ := original_component b d i
    exact carries_translate c hc
  have h₂ (i : Fin d) :
      Carries id (component (withUnknots (.braid b) d) (Fin.natAdd b.strands i))
        (splitLink b d (some i)) := by
    delta component
    rw [unused_vertices]
    exact carries_id _
  refine ⟨identityIsotopy, Fin.addCases (fun i => ⟨none, h₁ i⟩) (fun i => ⟨some i, h₂ i⟩), ?_⟩
  intro j
  cases j with
  | none => exact ⟨Fin.castAdd d ⟨0, strands_pos b⟩, h₁ _⟩
  | some i => exact ⟨Fin.natAdd b.strands i, h₂ i⟩

end Submission.Lib.RibbonBoundary
