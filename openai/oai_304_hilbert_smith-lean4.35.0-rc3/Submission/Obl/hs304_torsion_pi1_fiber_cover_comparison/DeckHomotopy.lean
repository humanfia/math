import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Deck

/-!
# Deck maps from evaluation loops

If every based loop of a space is the trace of a self-homotopy of the identity,
then every deck map of a path-connected covering space is homotopic to the
identity. This reduces the deck-homotopy argument to an evaluation-loop statement
on the base, without any homology or finiteness input.
-/

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison

open scoped unitInterval

universe u v

variable {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]

/-- Evaluation of a concatenated homotopy is concatenation of the evaluated paths. -/
theorem homotopy_evalAt_trans {f g h : C(E, X)}
    (H : f.Homotopy g) (K : g.Homotopy h) (e : E) :
    (H.trans K).evalAt e = (H.evalAt e).trans (K.evalAt e) := by
  ext t
  simp only [ContinuousMap.Homotopy.evalAt_apply, ContinuousMap.Homotopy.trans_apply,
    Path.trans_apply, one_div]

/-- Evaluation commutes with reversing a homotopy. -/
theorem homotopy_evalAt_symm {f g : C(E, X)} (H : f.Homotopy g) (e : E) :
    H.symm.evalAt e = (H.evalAt e).symm := by
  ext t
  rfl

/-- Surjectivity of evaluation loops is invariant under changing the reference map
by a homotopy. The traces are conjugated by the path followed by the basepoint. -/
theorem evaluation_loops_of_homotopy {f g : C(E, X)} (U : f.Homotopy g) (e : E)
    (hf : ∀ γ : Path (f e) (f e), ∃ H : f.Homotopy f, (H.evalAt e).Homotopic γ) :
    ∀ γ : Path (g e) (g e), ∃ H : g.Homotopy g, (H.evalAt e).Homotopic γ := by
  intro γ
  let p := U.evalAt e
  obtain ⟨H, hH⟩ := hf ((p.trans γ).trans p.symm)
  refine ⟨(U.symm.trans H).trans U, ?_⟩
  apply Path.Homotopic.Quotient.exact
  rw [homotopy_evalAt_trans, homotopy_evalAt_trans, homotopy_evalAt_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [show Path.Homotopic.Quotient.mk (H.evalAt e) =
    Path.Homotopic.Quotient.mk ((p.trans γ).trans p.symm) from Quotient.sound hH]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- A deck map is homotopic to the identity when the evaluation map on loops is onto. -/
theorem deckMap_homotopic_id_of_evaluation [PathConnectedSpace E]
    (p : C(E, X)) (hp : IsCoveringMap p) (e : E)
    (heval : ∀ γ : Path (p e) (p e),
      ∃ H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X),
        (H.evalAt (p e)).Homotopic γ)
    (d : C(E, E)) (hd : p.comp d = p) :
    d.Homotopic (ContinuousMap.id E) := by
  let β := PathConnectedSpace.somePath e (d e)
  have hde : p (d e) = p e := ContinuousMap.congr_fun hd e
  let γ : Path (p e) (p e) := (β.map p.continuous).cast rfl hde.symm
  obtain ⟨H, hH⟩ := heval γ
  let B : C(I × E, X) :=
    H.toContinuousMap.comp ((ContinuousMap.id I).prodMap p)
  have h₀ (w : E) : B (0, w) = p w := H.apply_zero (p w)
  let L := hp.liftHomotopy B (ContinuousMap.id E) h₀
  have hL (t : I) (w : E) : p (L (t, w)) = H (t, p w) :=
    congrFun (hp.liftHomotopy_lifts B (ContinuousMap.id E) h₀) (t, w)
  have he₀ : (H.evalAt (p e)).toContinuousMap 0 = p e := H.apply_zero (p e)
  have he₁ : γ.toContinuousMap 0 = p e := γ.source
  have hpathH : (fun t : I => L (t, e)) =
      hp.liftPath (H.evalAt (p e)).toContinuousMap e he₀ := by
    apply (hp.eq_liftPath_iff _).mpr
    refine ⟨L.continuous.comp (by fun_prop), ?_, ?_⟩
    · funext t
      exact hL t e
    · exact hp.liftHomotopy_zero B (ContinuousMap.id E) h₀ e
  have hpathγ : (β : I → E) = hp.liftPath γ.toContinuousMap e he₁ := by
    apply (hp.eq_liftPath_iff _).mpr
    exact ⟨β.continuous, rfl, β.source⟩
  have hende : L (1, e) = d e := by
    calc
      L (1, e) = hp.liftPath (H.evalAt (p e)).toContinuousMap e he₀ 1 := congrFun hpathH 1
      _ = hp.liftPath γ.toContinuousMap e he₁ 1 :=
        hp.liftPath_apply_one_eq_of_homotopicRel hH e he₀ he₁
      _ = β 1 := (congrFun hpathγ 1).symm
      _ = d e := β.target
  have hend : ∀ w : E, L (1, w) = d w := by
    have eq : (fun w => L (1, w)) = d := by
      apply hp.eq_of_comp_eq (L.continuous.comp (by fun_prop)) d.continuous ?_ e hende
      funext w
      exact (hL 1 w).trans ((H.apply_one (p w)).trans (ContinuousMap.congr_fun hd w).symm)
    exact congrFun eq
  let HL : (ContinuousMap.id E).Homotopy d := {
    toContinuousMap := L
    map_zero_left := hp.liftHomotopy_zero B (ContinuousMap.id E) h₀
    map_one_left := hend }
  exact ⟨HL.symm⟩

/-- The preceding statement specialized to the deck transformation group. -/
theorem deck_homotopic_id_of_evaluation [PathConnectedSpace E]
    (p : C(E, X)) (hp : IsCoveringMap p) (e : E)
    (heval : ∀ γ : Path (p e) (p e),
      ∃ H : (ContinuousMap.id X).Homotopy (ContinuousMap.id X),
        (H.evalAt (p e)).Homotopic γ)
    (d : deck p) :
    (d.val : C(E, E)).Homotopic (ContinuousMap.id E) := by
  exact deckMap_homotopic_id_of_evaluation p hp e heval (d.val : C(E, E))
    (ContinuousMap.ext (congrFun d.property))

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison
