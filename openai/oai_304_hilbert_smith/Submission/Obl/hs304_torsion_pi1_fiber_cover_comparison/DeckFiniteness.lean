-- Adapted from this LOT tree, o137, session x0491/x0496, branch x0496 at 7b60c42,
-- file Submission/Obl/hs304_torsion_fiber_singular_cover_evaluation/CoverDeck.lean.
-- Only the namespace has changed. This helper imports no pending obligation.
import Mathlib

/-!
# Deck groups of simply connected covering spaces

Projection of paths from a point to its deck translates embeds the deck group
in the fundamental group of the base. The inverse compensates for Mathlib's
convention for multiplication in the fundamental group.
-/

namespace Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.DeckFiniteness

open scoped Topology unitInterval

noncomputable section

universe u v

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]
  [SimplyConnectedSpace E] (p : C(E, B)) (e : E)

/-- A path from the chosen point to its image under a deck transformation. -/
def deckPath (g : deck (p : E → B)) : Path e ((g : E ≃ₜ E) e) :=
  PathConnectedSpace.somePath e ((g : E ≃ₜ E) e)

/-- The projection of `deckPath` is a based loop. -/
def deckLoop (g : deck (p : E → B)) : Path (p e) (p e) :=
  ((deckPath p e g).map p.continuous).cast rfl (deck.proj_smul g e).symm

theorem deckLoop_mul (g h : deck (p : E → B)) :
    (deckLoop p e (g * h)).Homotopic ((deckLoop p e g).trans (deckLoop p e h)) := by
  let q : Path e (((g * h : deck (p : E → B)) : E ≃ₜ E) e) :=
    (deckPath p e g).trans ((deckPath p e h).map (g : E ≃ₜ E).continuous)
  have H := (SimplyConnectedSpace.paths_homotopic (deckPath p e (g * h)) q).map
    p
  have hq : (q.map p.continuous).cast rfl (deck.proj_smul (g * h) e).symm =
      (deckLoop p e g).trans (deckLoop p e h) := by
    ext t
    change p (((deckPath p e g).trans
      ((deckPath p e h).map (g : E ≃ₜ E).continuous)) t) = _
    simp only [Path.trans_apply]
    split_ifs
    · rfl
    · exact deck.proj_smul g _
  rw [← hq]
  exact H.pathCast rfl (deck.proj_smul (g * h) e).symm

/-- The fundamental-group class of a projected deck path. -/
def deckLoopClass (g : deck (p : E → B)) : FundamentalGroup B (p e) :=
  ⟦deckLoop p e g⟧

/-- The deck group of a simply connected cover maps to the base fundamental group. -/
def deckToFundamentalGroup : deck (p : E → B) →* FundamentalGroup B (p e) where
  toFun g := (deckLoopClass p e g)⁻¹
  map_one' := by
    have H := (SimplyConnectedSpace.paths_homotopic (deckPath p e 1) (Path.refl e)).map
      p
    have h : deckLoopClass p e 1 = 1 := by
      change (⟦deckLoop p e 1⟧ : Path.Homotopic.Quotient (p e) (p e)) = ⟦Path.refl (p e)⟧
      apply Quotient.sound
      exact H.pathCast rfl (deck.proj_smul 1 e).symm
    rw [h, inv_one]
  map_mul' g h := by
    have H : deckLoopClass p e (g * h) = deckLoopClass p e h * deckLoopClass p e g := by
      change (⟦deckLoop p e (g * h)⟧ : Path.Homotopic.Quotient (p e) (p e)) =
        ⟦(deckLoop p e g).trans (deckLoop p e h)⟧
      exact Quotient.sound (deckLoop_mul p e g h)
    change (deckLoopClass p e (g * h))⁻¹ = _
    rw [H, mul_inv_rev]

theorem deckToFundamentalGroup_injective (hp : IsCoveringMap (p : E → B)) :
    Function.Injective (deckToFundamentalGroup p e) := by
  intro g h hgh
  have hq : (⟦deckLoop p e g⟧ : FundamentalGroup B (p e)) = ⟦deckLoop p e h⟧ :=
    @inv_injective (FundamentalGroup B (p e)) _ _ _ hgh
  have hg : hp.monodromy (⟦deckLoop p e g⟧) ⟨e, rfl⟩ =
      ⟨(g : E ≃ₜ E) e, deck.proj_smul g e⟩ := by
    simpa only [deckLoop, ← Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map] using
      hp.monodromy_eq_of_map_eq (⟦deckPath p e g⟧) (by
        simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
        rfl)
  have hh : hp.monodromy (⟦deckLoop p e h⟧) ⟨e, rfl⟩ =
      ⟨(h : E ≃ₜ E) e, deck.proj_smul h e⟩ := by
    simpa only [deckLoop, ← Path.Homotopic.Quotient.mk_cast,
      Path.Homotopic.Quotient.mk_map] using
      hp.monodromy_eq_of_map_eq (⟦deckPath p e h⟧) (by
        simp only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]
        rfl)
  have he : (g : E ≃ₜ E) e = (h : E ≃ₜ E) e := by
    exact congrArg Subtype.val (hg.symm.trans ((congrArg (fun a => hp.monodromy a
      ⟨e, rfl⟩) hq).trans hh))
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (hp.eq_of_comp_eq (g : E ≃ₜ E).continuous (h : E ≃ₜ E).continuous
    (g.property.trans h.property.symm) e he)

/-- A torsion abelian fundamental group forces local finiteness of the deck group. -/
theorem deck_closure_finite (hp : IsCoveringMap (p : E → B))
    (hcomm : ∀ a b : FundamentalGroup B (p e), a * b = b * a)
    (htors : IsMulTorsion (FundamentalGroup B (p e)))
    (s : Finset (deck (p : E → B))) :
    Finite (Subgroup.closure (s : Set (deck (p : E → B)))) := by
  letI : CommGroup (FundamentalGroup B (p e)) := { mul_comm := hcomm }
  letI : CommGroup (deck (p : E → B)) :=
    MonoidHom.commGroupOfInjective (deckToFundamentalGroup p e)
      (deckToFundamentalGroup_injective p e hp)
  apply CommGroup.finite_of_fg_isMulTorsion
  intro g
  apply (Subgroup.subtype_injective _).isOfFinOrder_iff.mp
  exact (deckToFundamentalGroup_injective p e hp).isOfFinOrder_iff.mp (htors _)

end

end Submission.Obl.hs304_torsion_pi1_fiber_cover_comparison.DeckFiniteness
