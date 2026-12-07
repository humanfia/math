-- Adapted from: here:o080
import Submission.Lib.GridMoveCalculus.EndExchange

namespace Submission.Lib.GridMoveCalculus

open Submission.Lib.RectangularDiagrams Filter Topology

/-- A total ranking may resolve equal scores arbitrarily. -/
def Refines {A : Type*} {n : ℕ} (score : A → ℝ) (r : A ≃ Fin n) : Prop :=
  ∀ a b, score a < score b → r a < r b

theorem exists_refinement {A : Type*} {n : ℕ} (base : A ≃ Fin n) (score : A → ℝ) :
    ∃ r : A ≃ Fin n, Refines score r := by
  classical
  let key (a : A) : ℝ ×ₗ Fin n := toLex (score a, base a)
  have inj : Function.Injective key := fun _ _ e =>
    base.injective (congrArg (fun k => (ofLex k).2) e)
  let : LinearOrder A := LinearOrder.lift' key inj
  let : Fintype A := Fintype.ofEquiv _ base.symm
  let rank := (Fintype.orderIsoFinOfCardEq A (Fintype.card_congr base |>.trans (Fintype.card_fin n))).symm
  exact ⟨rank.toEquiv, fun a b h => rank.strictMono (Prod.Lex.left _ _ h)⟩

private theorem tie_of_inversion {A : Type*} {n : ℕ} {score : A → ℝ} {p q : A ≃ Fin n}
    (hp : Refines score p) (hq : Refines score q) {a b : A} (hab : p a < p b)
    (hba : q b < q a) : score a = score b := by
  exact le_antisymm (le_of_not_gt (fun h => hab.not_ge (hp _ _ h).le))
    (le_of_not_gt (fun h => hba.not_ge (hq _ _ h).le))

/-- All strict comparisons at a point persist on a single neighborhood. -/
theorem eventually_preserves_order {T A : Type*} [TopologicalSpace T] [Finite A]
    (f : T → A → ℝ) (hf : ∀ a, Continuous (fun t => f t a)) (t : T) :
    ∀ᶠ u in 𝓝 t, ∀ a b, f t a < f t b → f u a < f u b := by
  apply Filter.eventually_all.mpr
  intro a
  apply Filter.eventually_all.mpr
  intro b
  by_cases h : f t a < f t b
  · exact ((hf a).continuousAt.eventually_lt (hf b).continuousAt h).mono (fun _ hu _ => hu)
  · exact .of_forall (fun _ e => (h e).elim)

namespace Incidence

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

/-- At a collision of two column scores every resolution of the opposite scores
gives disjoint or nested row intervals, or the two columns share an endpoint. -/
def legalTies (col : C → ℝ) (row : R → ℝ) : Prop :=
  ∀ a b, a ≠ b → col a = col b → ∀ r : R ≃ Fin n.val, Refines row r → D.weakCompatible r a b

theorem moves_of_common_scores (col : C → ℝ) (row : R → ℝ)
    (hc : D.legalTies (n := n) col row) (hr : D.transpose.legalTies (n := n) row col)
    {c₀ c₁ : C ≃ Fin n.val} {r₀ r₁ : R ≃ Fin n.val}
    (cp : Refines col c₀) (cq : Refines col c₁)
    (rp : Refines row r₀) (rq : Refines row r₁) :
    Relation.EqvGen Move (D.grid c₀ r₀) (D.grid c₁ r₁) := by
  apply Relation.EqvGen.trans _ (D.grid c₁ r₀) _
  · exact D.reorder_columns_with_ends _ _ _ fun a b h k =>
      hc a b (fun e => h.ne (congrArg c₀ e)) (tie_of_inversion cp cq h k) r₀ rp
  · exact D.reorder_rows_with_ends _ _ _ fun a b h k =>
      hr a b (fun e => h.ne (congrArg r₀ e)) (tie_of_inversion rp rq h k) c₁ cq

/-- Rankings of a continuous movie are related by grid moves when each pair
tying in one coordinate can commute in the opposite coordinate. This allows
simultaneous ties and does not require isolated event times. -/
theorem moves_of_continuous_scores {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (col : T → C → ℝ) (row : T → R → ℝ)
    (cc : ∀ a, Continuous (fun t => col t a)) (rc : ∀ a, Continuous (fun t => row t a))
    (hc : ∀ t, D.legalTies (n := n) (col t) (row t))
    (hr : ∀ t, D.transpose.legalTies (n := n) (row t) (col t))
    {s t : T} {c₀ c₁ : C ≃ Fin n.val} {r₀ r₁ : R ≃ Fin n.val}
    (cp : Refines (col s) c₀) (cq : Refines (col t) c₁)
    (rp : Refines (row s) r₀) (rq : Refines (row t) r₁) :
    Relation.EqvGen Move (D.grid c₀ r₀) (D.grid c₁ r₁) := by
  classical
  let := Fintype.ofEquiv _ c₀.symm
  let := Fintype.ofEquiv _ r₀.symm
  choose c kc using fun u => exists_refinement c₀ (col u)
  choose r kr using fun u => exists_refinement r₀ (row u)
  let value (u : T) : Quot Move := Quot.mk Move (D.grid (c u) (r u))
  have hloc : IsLocallyConstant value := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    filter_upwards [eventually_preserves_order col cc u, eventually_preserves_order row rc u]
      with v cv rv
    apply Quot.eqvGen_sound
    exact D.moves_of_common_scores _ _ (hc u) (hr u)
      (fun a b h => kc v a b (cv a b h)) (kc u)
      (fun a b h => kr v a b (rv a b h)) (kr u)
  apply Relation.EqvGen.trans _ _ _ (D.moves_of_common_scores _ _ (hc s) (hr s) cp (kc s) rp (kr s))
  apply Relation.EqvGen.trans _ _ _ (Quot.eqvGen_exact (hloc.apply_eq_of_preconnectedSpace s t))
  exact D.moves_of_common_scores _ _ (hc t) (hr t) (kc t) cq (kr t) rq

end Incidence

end Submission.Lib.GridMoveCalculus
