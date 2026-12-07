import Submission.FaceLattice
import Submission.PanelCoxeter

noncomputable section

namespace Submission.AdjacentPanels

open LeanEval.Geometry.SchlafliClassification
open Submission.CoxeterRelations
open Submission.FaceLattice
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.PanelCoxeter
open Submission.SymmetryInvariants

/-- Generators belonging to consecutive ranks cannot commute.  If they
did, the two old and new lower faces would both lie in the intersection
of the two old and new upper faces.  Strict face-dimension monotonicity
would then identify the two lower faces, contradicting the panel move. -/
theorem panelGenerator_not_commute_of_adjacent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i j : Fin d}
    (hij : i.val + 1 = j.val) :
    panelGenerator P hP hdiamond F i *
        panelGenerator P hP hdiamond F j ≠
      panelGenerator P hP hdiamond F j *
        panelGenerator P hP hdiamond F i := by
  let si := panelGenerator P hP hdiamond F i
  let sj := panelGenerator P hP hdiamond F j
  let A := adjacentFlag P hdiamond F i
  let B := adjacentFlag P hdiamond F j
  have hijlt : i < j := by
    omega
  have hji : j ≠ i := ne_of_gt hijlt
  have hijne : i ≠ j := hji.symm
  intro hcomm
  have hflags :
      symmetryToFlag P B si =
        symmetryToFlag P A sj := by
    calc
      symmetryToFlag P B si =
          symmetryToFlag P F (si * sj) := by
        rw [symmetryToFlag_mul]
        simp [si, sj, B]
      _ = symmetryToFlag P F (sj * si) := by
        rw [hcomm]
      _ = symmetryToFlag P A sj := by
        rw [symmetryToFlag_mul]
        simp [si, sj, A]
  have hjflags :=
    congrArg (fun H : P.Flag => H.face j) hflags
  have hfixB :
      (si.1 : E d → E d) '' B.face j =
        B.face j := by
    change
      (si.1 : E d → E d) '' B.face j =
        (sj.1 : E d → E d) '' A.face j
      at hjflags
    have hAj : A.face j = F.face j := by
      exact
        (adjacentFlag_samePanelAt
          P hdiamond F i j hji).symm
    have hsj :
        (sj.1 : E d → E d) '' F.face j =
          B.face j := by
      simpa [sj, B, panelGenerator] using
        adjacentTransport_faces
          P hP hdiamond F j j
    calc
      (si.1 : E d → E d) '' B.face j =
          (sj.1 : E d → E d) '' A.face j :=
        hjflags
      _ = (sj.1 : E d → E d) '' F.face j := by
        rw [hAj]
      _ = B.face j := hsj
  have hBi : B.face i = F.face i := by
    exact
      (adjacentFlag_samePanelAt
        P hdiamond F j i hijne).symm
  have hFiBj : F.face i ⊆ B.face j := by
    rw [← hBi]
    exact (B.strict_mono i j hijlt).1
  have hAiFj : A.face i ⊆ F.face j := by
    have hAj : A.face j = F.face j := by
      exact
        (adjacentFlag_samePanelAt
          P hdiamond F i j hji).symm
    rw [← hAj]
    exact (A.strict_mono i j hijlt).1
  have hAiBj : A.face i ⊆ B.face j := by
    have hsi :
        (si.1 : E d → E d) '' F.face i =
          A.face i := by
      simpa [si, A, panelGenerator] using
        adjacentTransport_faces
          P hP hdiamond F i i
    rw [← hsi, ← hfixB]
    exact Set.image_mono hFiBj
  let K : Set (E d) := F.face j ∩ B.face j
  have hFiK : F.face i ⊆ K := by
    intro x hx
    exact
      ⟨(F.strict_mono i j hijlt).1 hx,
        hFiBj hx⟩
  have hAiK : A.face i ⊆ K := by
    intro x hx
    exact ⟨hAiFj hx, hAiBj hx⟩
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := (F.isFace i).2
    exact ⟨x, hFiK hx⟩
  have hK : P.IsFace K :=
    isFace_inter P (F.isFace j) (B.isFace j) hKne
  have hKFj : K ⊂ F.face j := by
    have hsubset : K ⊆ F.face j :=
      Set.inter_subset_left
    refine ⟨hsubset, ?_⟩
    intro hreverse
    have hFjBj : F.face j ⊆ B.face j :=
      fun x hx => (hreverse hx).2
    have heq : F.face j = B.face j := by
      apply face_eq_of_subset_of_faceDim_eq
        P (F.isFace j) (B.isFace j) hFjBj
      rw [F.dim_eq j, B.dim_eq j]
    exact
      (adjacentFlag_face_ne P hdiamond F j)
        heq.symm
  have hdimLower :
      ConvexPolytope.faceDim (F.face i) ≤
        ConvexPolytope.faceDim K :=
    Submission.FaceFiniteness.faceDim_mono hFiK
  have hdimUpper :
      ConvexPolytope.faceDim K <
        ConvexPolytope.faceDim (F.face j) :=
    faceDim_lt_of_ssubset P hK (F.isFace j) hKFj
  have hdimK :
      ConvexPolytope.faceDim K = i.val := by
    rw [F.dim_eq i] at hdimLower
    rw [F.dim_eq j] at hdimUpper
    omega
  have hFiEq : F.face i = K := by
    apply face_eq_of_subset_of_faceDim_eq
      P (F.isFace i) hK hFiK
    rw [F.dim_eq i, hdimK]
  have hAiEq : A.face i = K := by
    apply face_eq_of_subset_of_faceDim_eq
      P (A.isFace i) hK hAiK
    rw [A.dim_eq i, hdimK]
  exact
    (adjacentFlag_face_ne P hdiamond F i)
      (hAiEq.trans hFiEq.symm)

/-- A product of consecutive panel generators cannot have order two. -/
theorem panelProductOrder_ne_two_of_adjacent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i j : Fin d}
    (hij : i.val + 1 = j.val) :
    panelProductOrder P hP hdiamond F i j ≠ 2 := by
  let si := panelGenerator P hP hdiamond F i
  let sj := panelGenerator P hP hdiamond F j
  intro horder
  change orderOf (si * sj) = 2 at horder
  have hprodInv :
      (si * sj)⁻¹ = si * sj :=
    inv_eq_self_of_orderOf_eq_two horder
  have hsiInv : si⁻¹ = si :=
    inv_eq_self_of_orderOf_eq_two
      (panelGenerator_orderOf P hP hdiamond F i)
  have hsjInv : sj⁻¹ = sj :=
    inv_eq_self_of_orderOf_eq_two
      (panelGenerator_orderOf P hP hdiamond F j)
  apply panelGenerator_not_commute_of_adjacent
    P hP hdiamond F hij
  simpa [hsiInv, hsjInv] using hprodInv.symm

/-- Every consecutive Schläfli entry is at least three. -/
theorem three_le_panelProductOrder_of_adjacent {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i j : Fin d}
    (hij : i.val + 1 = j.val) :
    3 ≤ panelProductOrder P hP hdiamond F i j := by
  have hijne : i ≠ j := by
    intro h
    subst j
    omega
  have htwo :=
    two_le_panelProductOrder_of_ne
      P hP hdiamond F hijne
  have hne :=
    panelProductOrder_ne_two_of_adjacent
      P hP hdiamond F hij
  omega

end Submission.AdjacentPanels
