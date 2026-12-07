import Mathlib
import ChallengeDeps
import Submission.Lib.HS304HomotopyMaps
import Submission.Obl.hs304_high_homotopy_killing_attachment_step
import Submission.Obl.hs304_sequential_colimit_homotopy_stabilization
import Submission.Obl.hs304_cw_first_postnikov_stage.BasepointVanishing
set_option linter.unusedVariables false

/-!
# `Submission.hs304_cw_first_postnikov_stage`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_cw_first_postnikov_stage`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_cw_first_postnikov_stage/`
belong to this obligation.
-/

theorem Submission.hs304_cw_first_postnikov_stage : ∀ (Z : TopCat.{0}) (z : Z) (r : ℕ), T2Space Z → Nonempty (Topology.CWComplex (Set.univ : Set Z)) → SimplyConnectedSpace Z → (∀ (w : Z) (i : ℕ), i < r → Subsingleton (HomotopyGroup.Pi (i + 2) (Z) (w))) → ∃ (B : TopCat.{0}) (f : C(Z, B)), SimplyConnectedSpace B ∧ (∀ (w : B) (i : ℕ), i ≠ r → Subsingleton (HomotopyGroup.Pi (i + 2) (B) (w))) ∧ Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom (r + 1) z f) := by
  classical
  intro Z z r hT2 hCW hZ hlow
  let : T2Space Z := hT2
  let Spaces := {X : TopCat.{0} // T1Space X ∧ SimplyConnectedSpace X}
  have hstep : ∀ A : Spaces, ∃ (B : Spaces) (f : C(A.val, B.val)),
      Topology.IsClosedEmbedding f ∧
      (∀ (x : A.val) (i : ℕ), i ≤ r → Function.Bijective
        (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x f)) ∧
      (∀ (x : A.val) (i : ℕ), r < i → ∀ a : HomotopyGroup.Pi (i + 2) A.val x,
        Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x f a = 1) := by
    intro A
    obtain ⟨Y, f, hT1Y, hclosed, hY, hlo, hhi⟩ :=
      Submission.hs304_high_homotopy_killing_attachment_step A.val A.property.1 A.property.2 r
    exact ⟨⟨Y, hT1Y, hY⟩, f, hclosed, hlo, hhi⟩
  choose next stepMap stepClosed stepLow stepHigh using hstep
  let A0 : Spaces := ⟨Z, inferInstance, hZ⟩
  let A : ℕ → Spaces := Nat.rec A0 (fun _ B => next B)
  let X : ℕ → TopCat.{0} := fun k => (A k).val
  let u (k : ℕ) : C(X k, X (k + 1)) := stepMap (A k)
  let D := CategoryTheory.Functor.ofSequence (fun k : ℕ => TopCat.ofHom (u k))
  have htransition (k : ℕ) :
      D.map (CategoryTheory.homOfLE (Nat.le_succ k)) = TopCat.ofHom (u k) :=
    CategoryTheory.Functor.ofSequence_map_homOfLE_succ _ k
  have hclosed : ∀ k : ℕ, Topology.IsClosedEmbedding
      (D.map (CategoryTheory.homOfLE (Nat.le_succ k))).hom := by
    intro k
    rw [htransition]
    exact stepClosed (A k)
  have hpreserve : ∀ (k : ℕ) (x : D.obj k) (i : ℕ), i ≤ r → Function.Bijective
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x
        (D.map (CategoryTheory.homOfLE (Nat.le_succ k))).hom) := by
    intro k x i hi
    rw [htransition]
    exact stepLow (A k) x i hi
  have hkill : ∀ (k : ℕ) (x : D.obj k) (i : ℕ), r < i →
      ∀ a : HomotopyGroup.Pi (i + 2) (D.obj k) x,
        Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x
          (D.map (CategoryTheory.homOfLE (Nat.le_succ k))).hom a = 1 := by
    intro k x i hi a
    rw [htransition]
    exact stepHigh (A k) x i hi a
  obtain ⟨hB, hpi, hhigh⟩ := Submission.hs304_sequential_colimit_homotopy_stabilization
    D r (fun k => (A k).property.1) hclosed (fun k => (A k).property.2) hpreserve hkill
  let B : TopCat.{0} := CategoryTheory.Limits.colimit D
  let f : C(Z, B) := (CategoryTheory.Limits.colimit.ι D 0).hom
  let : SimplyConnectedSpace B := hB
  have hbelow : ∀ i : ℕ, i < r →
      Subsingleton (HomotopyGroup.Pi (i + 2) B (f z)) := by
    intro i hi
    let : Subsingleton (HomotopyGroup.Pi (i + 2) Z z) := hlow z i hi
    have hsurj : Function.Surjective
        (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) z f) :=
      (hpi z i (by omega)).2
    exact hsurj.subsingleton
  have hbelow_all := Submission.Obl.hs304_cw_first_postnikov_stage.lower_vanishing_at_every_point
    B (f z) r hbelow
  refine ⟨B, f, hB, ?_, hpi z r le_rfl⟩
  intro w i hne
  rcases lt_or_gt_of_ne hne with hi | hi
  · exact hbelow_all w i hi
  · exact hhigh w i hi
