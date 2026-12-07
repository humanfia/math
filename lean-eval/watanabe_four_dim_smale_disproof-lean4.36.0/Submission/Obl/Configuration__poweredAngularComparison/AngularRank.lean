import Submission.Obl.Configuration__poweredAngularComparison.GeneralEdges
import Submission.Obl.Configuration__poweredAngularComparison.Graph
import Submission.Obl.Configuration__poweredAngularComparison.ClusterCases

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Set Topology NormedSpace
open Submission.Lib TetrahedronIntegral AngularPairBoundary DiskGraphCalculus CubicalGraphStokes
open Submission.Obl.Configuration__existsClutchingPropagator
open scoped ContDiff

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Four moving positions and the common angular time supply only seventeen directions. -/
theorem angular_chords_zero (K : ThreeForm (ℝ × E)) {t : X → ℝ} {V : Fin 4 → X → E} {x : X}
    (ht : ContDiffAt ℝ ∞ t x) (hV : ∀ i, ContDiffAt ℝ ∞ (V i) x)
    (hn : ∀ e, V (edgeRight e) x ≠ V (edgeLeft e) x) :
    numberedEdgeWedge finProdFinEquiv
      (fun e ↦ angular K t (fun y ↦ V (edgeRight e) y - V (edgeLeft e) y) x) = 0 := by
  let Q := ℝ × (Fin 4 → E)
  let f : X → Q := fun y ↦ (t y,fun i ↦ V i y)
  let chord (e : Fin 6) (y : Q) := y.2 (edgeRight e) - y.2 (edgeLeft e)
  let a (e : Fin 6) := angular K Prod.fst (chord e) (f x)
  have hf : DifferentiableAt ℝ f x := (ht.prodMk (contDiffAt_pi.mpr hV)).differentiableAt (by simp)
  have h (e : Fin 6) : angular K t (fun y ↦ V (edgeRight e) y - V (edgeLeft e) y) x =
      (a e).compContinuousLinearMap (fderiv ℝ f x) :=
    (pull_movingAngle K hf contDiffAt_fst
      (by dsimp [chord,Q]; fun_prop : ContDiffAt ℝ ∞ (chord e) (f x)) (sub_ne_zero.mpr (hn e))).symm
  rw [funext h,numbered_comp]
  have hd : Module.finrank ℝ Q < Fintype.card (Fin 18) := by
    norm_num [Q,Module.finrank_prod,Module.finrank_pi_fintype,finrank_euclideanSpace,TetrahedronIntegral.E]
  exact DiskGraphForms.pullback_through_lower_dimension (f := id) hf differentiableAt_id hd _

private theorem edge_exists (a b : Fin 4) (hne : a ≠ b) :
    ∃ e : Fin 6, (edgeLeft e = a ∧ edgeRight e = b) ∨ (edgeLeft e = b ∧ edgeRight e = a) := by
  have h : ∀ a b : Fin 4, a ≠ b → ∃ e : Fin 6, (edgeLeft e = a ∧ edgeRight e = b) ∨
      (edgeLeft e = b ∧ edgeRight e = a) := by decide
  exact h a b hne

/-- Two distinct edges from a collapsed pair to a third vertex carry the same three-form. -/
theorem repeated_outer_zero (O : Order) (k : Fin 16) (η : Fin 6 → X [⋀^Fin 3]→L[ℝ] ℝ)
    (R : Fin 4 → Fin 4 → X [⋀^Fin 3]→L[ℝ] ℝ) {i j l : Fin 4} (hij : i ≠ j)
    (hs : small O k i.succ j.succ) (ho : ¬small O k i.succ l.succ)
    (hout : ∀ e, ¬small O k (edgeLeft e).succ (edgeRight e).succ → η e = R (edgeLeft e) (edgeRight e))
    (hsym : ∀ a b : Fin 4, ¬small O k a.succ b.succ → R b a = R a b) (hR : R i l = R j l) :
    numberedEdgeWedge finProdFinEquiv η = 0 := by
  have hjl : ¬small O k j.succ l.succ := fun h ↦ ho (small_trans O hs h)
  have hne {a b : Fin 4} (h : ¬small O k a.succ b.succ) : a ≠ b := by
    rintro rfl
    exact h (small_refl O k a.succ)
  have eval {a b : Fin 4} (h : ¬small O k a.succ b.succ) {e : Fin 6}
      (he : (edgeLeft e = a ∧ edgeRight e = b) ∨ (edgeLeft e = b ∧ edgeRight e = a)) : η e = R a b := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hout _ h
    · exact (hout _ (fun hh ↦ h ((small_comm O k _ _).mp hh))).trans (hsym _ _ h)
  obtain ⟨e,he⟩ := edge_exists i l (hne ho)
  obtain ⟨f,hf⟩ := edge_exists j l (hne hjl)
  have hef : e ≠ f := by
    rintro rfl
    rcases he with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hf with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;> grind
  have h := DiskGraphForms.edgeWedge_zero_of_repeat hef ((eval ho he).trans (hR.trans (eval hjl hf).symm))
  simp only [numberedEdgeWedge,h,map_zero]

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
