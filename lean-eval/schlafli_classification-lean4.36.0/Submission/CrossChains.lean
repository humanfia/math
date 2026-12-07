import Submission.CrossFaces
import Submission.FlagChains

noncomputable section

namespace Submission.CrossChains

open LeanEval.Geometry.SchlafliClassification
open Submission.CrossModels
open Submission.CrossFaces
open Submission.FlagChains

/-- Coordinate indices occurring among the signed vertices of a flag
face. -/
noncomputable def flagCoordinates {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) : Finset (Fin (n + 1)) :=
  (faceSignedIndices (F.face k)).image Prod.fst

theorem mem_flagCoordinates {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) (i : Fin (n + 1)) :
    i ∈ flagCoordinates F k ↔
      ∃ b : Bool, signedBasisVertex (i, b) ∈ F.face k := by
  classical
  simp [flagCoordinates, mem_faceSignedIndices]

@[simp]
theorem flagCoordinates_card {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) :
    (flagCoordinates F k).card = k.val + 1 := by
  classical
  let s := faceSignedIndices (F.face k)
  have hsNo : HasNoOpposites s :=
    flagFaceSignedIndices_hasNoOpposites
      (Nat.succ_pos n) F k
  have hinj :
      Set.InjOn Prod.fst
        (s : Set (Fin (n + 1) × Bool)) := by
    intro p hp q hq hpq
    have hsub :
        (⟨p, hp⟩ : s) = ⟨q, hq⟩ :=
      coordinate_injective_of_noOpposites hsNo hpq
    exact congrArg Subtype.val hsub
  calc
    (flagCoordinates F k).card =
        s.card := by
      rw [flagCoordinates]
      exact (Finset.card_image_iff.mpr hinj)
    _ = k.val + 1 :=
      flagFaceSignedIndices_card (Nat.succ_pos n) F k

theorem flagCoordinates_mono {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    flagCoordinates F i ⊆ flagCoordinates F j := by
  classical
  apply Finset.image_mono
  exact flagFaceSignedIndices_mono
    (Nat.succ_pos n) F hij

theorem flagCoordinates_last {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag) :
    flagCoordinates F (Fin.last n) = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le
    (fun _ _ => Finset.mem_univ _)
  rw [flagCoordinates_card,
    Finset.card_univ, Fintype.card_fin]
  simp

/-- The maximal chain of coordinate sets underlying a cross-polytope
flag, with the final facet supplied by `FullChain.extended`. -/
noncomputable def flagCoordinateChain {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag) :
    FullChain n where
  sets := fun k => flagCoordinates F k.castSucc
  card_sets := fun k => flagCoordinates_card F k.castSucc
  mono_sets := fun {_ _} h =>
    flagCoordinates_mono F h

theorem flagCoordinateChain_extended {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) :
    (flagCoordinateChain F).extended k =
      flagCoordinates F k := by
  rw [FullChain.extended]
  split_ifs with hk
  · rfl
  · have hkval : k.val = n := by omega
    have hkLast : k = Fin.last n := by
      apply Fin.ext
      exact hkval
    subst k
    exact (flagCoordinates_last F).symm

/-- The coordinate permutation carrying the coordinate chain of one
cross-polytope flag to another. -/
noncomputable def flagCoordinateEquiv {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag) :
    Fin (n + 1) ≃ Fin (n + 1) :=
  FullChain.chainEquiv
    (flagCoordinateChain F) (flagCoordinateChain G)

theorem image_flagCoordinates_flagCoordinateEquiv {n : ℕ}
    (F G : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) :
    (flagCoordinates F k).image
        (flagCoordinateEquiv F G) =
      flagCoordinates G k := by
  rw [← flagCoordinateChain_extended F k,
    ← flagCoordinateChain_extended G k]
  exact FullChain.image_extended_chainEquiv
    (flagCoordinateChain F) (flagCoordinateChain G) k

/-- The unique signed vertex in the final facet over a coordinate. -/
noncomputable def topLabel {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (i : Fin (n + 1)) : Fin (n + 1) × Bool :=
  (i, Classical.choose
    ((mem_flagCoordinates F (Fin.last n) i).1
      (by rw [flagCoordinates_last]; simp)))

@[simp]
theorem topLabel_fst {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (i : Fin (n + 1)) :
    (topLabel F i).1 = i := rfl

theorem topLabel_mem_last {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (i : Fin (n + 1)) :
    signedBasisVertex (topLabel F i) ∈
      F.face (Fin.last n) :=
  Classical.choose_spec
    ((mem_flagCoordinates F (Fin.last n) i).1
      (by rw [flagCoordinates_last]; simp))

/-- A signed vertex in the final facet is its coordinate's chosen top
label. -/
theorem topLabel_eq_of_mem_last {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (p : Fin (n + 1) × Bool)
    (hp : signedBasisVertex p ∈ F.face (Fin.last n)) :
    topLabel F p.1 = p := by
  let s := faceSignedIndices (F.face (Fin.last n))
  have hs :
      HasNoOpposites s :=
    flagFaceSignedIndices_hasNoOpposites
      (Nat.succ_pos n) F (Fin.last n)
  let a : s :=
    ⟨topLabel F p.1,
      (mem_faceSignedIndices _ _).2 (topLabel_mem_last F p.1)⟩
  let b : s :=
    ⟨p, (mem_faceSignedIndices _ _).2 hp⟩
  have hab :
      a = b :=
    coordinate_injective_of_noOpposites hs (by rfl)
  exact congrArg Subtype.val hab

/-- Membership of a chosen top label in a flag face is exactly membership
of its coordinate in that face's coordinate set. -/
theorem topLabel_mem_face_iff {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) (i : Fin (n + 1)) :
    signedBasisVertex (topLabel F i) ∈ F.face k ↔
      i ∈ flagCoordinates F k := by
  constructor
  · intro h
    apply (mem_flagCoordinates F k i).2
    refine ⟨(topLabel F i).2, ?_⟩
    have hpair :
        (i, (topLabel F i).2) = topLabel F i :=
      Prod.ext (topLabel_fst F i).symm rfl
    rw [hpair]
    exact h
  · intro hi
    rcases (mem_flagCoordinates F k i).1 hi with
      ⟨b, hb⟩
    have hsubset :
        F.face k ⊆ F.face (Fin.last n) := by
      by_cases hk : k = Fin.last n
      · subst k
        exact Set.Subset.rfl
      · exact
          (F.strict_mono k (Fin.last n)
            (Fin.mk_lt_mk.mpr (by
              have hkval : k.val ≠ n := by
                intro hval
                apply hk
                apply Fin.ext
                exact hval
              omega))).1
    have hbTop :
        signedBasisVertex (i, b) ∈
          F.face (Fin.last n) :=
      hsubset hb
    have hlabel :
        topLabel F i = (i, b) :=
      topLabel_eq_of_mem_last F (i, b) hbTop
    simpa [hlabel] using hb

/-- Every signed vertex in a flag face is the chosen top label over its
coordinate. -/
theorem topLabel_eq_of_mem_face {n : ℕ}
    (F : (crossPolytope (n + 1) (Nat.succ_pos n)).Flag)
    (k : Fin (n + 1)) (p : Fin (n + 1) × Bool)
    (hp : signedBasisVertex p ∈ F.face k) :
    topLabel F p.1 = p := by
  have hpCoord :
      p.1 ∈ flagCoordinates F k :=
    (mem_flagCoordinates F k p.1).2 ⟨p.2, hp⟩
  have htop :
      signedBasisVertex p ∈ F.face (Fin.last n) := by
    by_cases hk : k = Fin.last n
    · simpa [hk] using hp
    · exact
        (F.strict_mono k (Fin.last n)
          (Fin.mk_lt_mk.mpr (by
            have hkval : k.val ≠ n := by
              intro hval
              apply hk
              apply Fin.ext
              exact hval
            omega))).1 hp
  exact topLabel_eq_of_mem_last F p htop

end Submission.CrossChains
