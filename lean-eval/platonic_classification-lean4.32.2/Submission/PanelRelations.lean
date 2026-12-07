import Submission.FlagPanels

namespace Submission.PanelRelations

open LeanEval.Geometry.PlatonicClassification
open Submission.FlagInvariants
open Submission.FlagPanels

/-- If two distinct flags belong to the same panel, then their faces at
the panel rank are distinct. -/
theorem face_ne_of_ne_samePanelAt {d : ℕ} {P : ConvexPolytope d}
    {F G : P.Flag} {i : Fin d} (hGF : G ≠ F)
    (hpanel : SamePanelAt F G i) :
    G.face i ≠ F.face i := by
  intro hface
  apply hGF
  apply flag_eq_of_faces P
  intro k
  by_cases hki : k = i
  · subst k
    exact hface
  · exact (hpanel k hki).symm

/-- Crossing a diamond panel changes the face at the panel rank. -/
theorem adjacentFlag_face_ne {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    (adjacentFlag P hdiamond F i).face i ≠ F.face i :=
  face_ne_of_ne_samePanelAt
    (adjacentFlag_ne P hdiamond F i)
    (adjacentFlag_samePanelAt P hdiamond F i)

/-- Panel changes at ranks separated by at least one intervening rank
commute.  The proof constructs the flag containing both changed faces;
its chain conditions are local, and the diamond property identifies it
with either order of panel crossing. -/
theorem adjacentFlag_comm_of_succ_lt {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F j) i =
      adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F i) j := by
  let A := adjacentFlag P hdiamond F i
  let B := adjacentFlag P hdiamond F j
  have hij_ne : i ≠ j := by
    omega
  have hji_ne : j ≠ i := hij_ne.symm
  have hFA : SamePanelAt F A i := by
    exact adjacentFlag_samePanelAt P hdiamond F i
  have hFB : SamePanelAt F B j := by
    exact adjacentFlag_samePanelAt P hdiamond F j
  let H : P.Flag :=
    { face := fun k => if k = j then B.face j else A.face k
      isFace := by
        intro k
        by_cases hkj : k = j
        · subst k
          simp only [if_pos]
          exact B.isFace j
        · simp only [if_neg hkj]
          exact A.isFace k
      dim_eq := by
        intro k
        by_cases hkj : k = j
        · subst k
          simp only [if_pos]
          exact B.dim_eq j
        · simp only [if_neg hkj]
          exact A.dim_eq k
      strict_mono := by
        intro k l hkl
        by_cases hkj : k = j
        · subst k
          have hlj : l ≠ j := by omega
          have hli : l ≠ i := by omega
          simp only [if_pos, if_neg hlj]
          calc
            B.face j ⊂ B.face l := B.strict_mono j l hkl
            _ = F.face l := (hFB l hlj).symm
            _ = A.face l := hFA l hli
        · by_cases hlj : l = j
          · subst l
            simp only [if_neg hkj, if_pos]
            by_cases hki : k = i
            · subst k
              let m : Fin d :=
                ⟨i.val + 1, lt_trans hij j.isLt⟩
              have him : i < m := by
                change i.val < i.val + 1
                omega
              have hmj : m < j := by
                exact hij
              have hmi : m ≠ i := by
                omega
              have hmj_ne : m ≠ j := by
                omega
              calc
                A.face i ⊂ A.face m :=
                  A.strict_mono i m him
                _ = F.face m := (hFA m hmi).symm
                _ = B.face m := hFB m hmj_ne
                _ ⊂ B.face j :=
                  B.strict_mono m j hmj
            · calc
                A.face k = F.face k := (hFA k hki).symm
                _ = B.face k := hFB k hkj
                _ ⊂ B.face j := B.strict_mono k j hkl
          · simp only [if_neg hkj, if_neg hlj]
            exact A.strict_mono k l hkl }
  have hAH : SamePanelAt A H j := by
    intro k hkj
    simp only [H, if_neg hkj]
  have hBH : SamePanelAt B H i := by
    intro k hki
    by_cases hkj : k = j
    · subst k
      simp only [H, if_pos]
    · simp only [H, if_neg hkj]
      calc
        B.face k = F.face k := (hFB k hkj).symm
        _ = A.face k := hFA k hki
  have hH_ne_A : H ≠ A := by
    intro hHA
    apply adjacentFlag_face_ne P hdiamond F j
    calc
      B.face j = H.face j := by simp [H]
      _ = A.face j := congrArg (fun G : P.Flag => G.face j) hHA
      _ = F.face j := (hFA j hji_ne).symm
  have hH_ne_B : H ≠ B := by
    intro hHB
    apply adjacentFlag_face_ne P hdiamond F i
    calc
      A.face i = H.face i := by simp [H, hij_ne]
      _ = B.face i := congrArg (fun G : P.Flag => G.face i) hHB
      _ = F.face i := (hFB i hij_ne).symm
  have hH_eq_jA :
      H = adjacentFlag P hdiamond A j :=
    adjacentFlag_unique P hdiamond A H j hH_ne_A hAH
  have hH_eq_iB :
      H = adjacentFlag P hdiamond B i :=
    adjacentFlag_unique P hdiamond B H i hH_ne_B hBH
  exact hH_eq_iB.symm.trans hH_eq_jA

/-- The usual nonadjacent Coxeter relation for abstract panel
involutions. -/
theorem adjacentFlag_comm_of_nonadjacent {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d)
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F j) i =
      adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F i) j := by
  rcases hij with hij | hji
  · exact adjacentFlag_comm_of_succ_lt P hdiamond F i j hij
  · exact
      (adjacentFlag_comm_of_succ_lt
        P hdiamond F j i hji).symm

/-- The two paths around a nonadjacent panel square induce the same
canonical symmetry. -/
theorem adjacentTransport_square {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d)
    (hij : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    (adjacentTransport P hP hdiamond F j).trans
        (adjacentTransport P hP hdiamond
          (adjacentFlag P hdiamond F j) i) =
      (adjacentTransport P hP hdiamond F i).trans
        (adjacentTransport P hP hdiamond
          (adjacentFlag P hdiamond F i) j) := by
  rw [adjacentTransport, adjacentTransport,
    adjacentTransport, adjacentTransport]
  rw [flagTransport_trans, flagTransport_trans]
  congr 1
  exact adjacentFlag_comm_of_nonadjacent
    P hdiamond F i j hij

end Submission.PanelRelations
