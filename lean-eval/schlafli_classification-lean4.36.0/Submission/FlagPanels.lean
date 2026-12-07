import Submission.FlagInvariants
import Submission.FaceSections

noncomputable section

namespace Submission.FlagPanels

open LeanEval.Geometry.SchlafliClassification
open Submission.FlagInvariants
open Submission.SymmetryInvariants

/-- Two flags lie in the same rank-`i` panel when all of their faces
away from rank `i` agree. -/
def SamePanelAt {d : ℕ} {P : ConvexPolytope d}
    (F G : P.Flag) (i : Fin d) : Prop :=
  ∀ k, k ≠ i → F.face k = G.face k

theorem samePanelAt_refl {d : ℕ} {P : ConvexPolytope d}
    (F : P.Flag) (i : Fin d) :
    SamePanelAt F F i := by
  intro k _hki
  rfl

theorem SamePanelAt.symm {d : ℕ} {P : ConvexPolytope d}
    {F G : P.Flag} {i : Fin d}
    (hFG : SamePanelAt F G i) :
    SamePanelAt G F i := by
  intro k hki
  exact (hFG k hki).symm

theorem SamePanelAt.trans {d : ℕ} {P : ConvexPolytope d}
    {F G H : P.Flag} {i : Fin d}
    (hFG : SamePanelAt F G i)
    (hGH : SamePanelAt G H i) :
    SamePanelAt F H i := by
  intro k hki
  exact (hFG k hki).trans (hGH k hki)

/-- The diamond property says that every flag has a unique distinct
partner in each panel. -/
def HasDiamondPanels {d : ℕ} (P : ConvexPolytope d) : Prop :=
  ∀ (F : P.Flag) (i : Fin d),
    ∃! G : P.Flag, G ≠ F ∧ SamePanelAt F G i

/-- The unique flag across the rank-`i` panel. -/
noncomputable def adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    P.Flag :=
  Classical.choose (hdiamond F i)

theorem adjacentFlag_ne {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    adjacentFlag P hdiamond F i ≠ F :=
  (Classical.choose_spec (hdiamond F i)).1.1

theorem adjacentFlag_samePanelAt {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    SamePanelAt F (adjacentFlag P hdiamond F i) i :=
  (Classical.choose_spec (hdiamond F i)).1.2

theorem adjacentFlag_unique {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F G : P.Flag) (i : Fin d)
    (hGF : G ≠ F) (hpanel : SamePanelAt F G i) :
    G = adjacentFlag P hdiamond F i :=
  (Classical.choose_spec (hdiamond F i)).2 G
    ⟨hGF, hpanel⟩

/-- The flag encoded by the image faces of a symmetry is the target
flag whenever those image faces agree rank by rank. -/
theorem mapFlag_eq_of_faces {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (F G : P.Flag)
    (hfaces : ∀ k,
      (φ : E d → E d) '' F.face k = G.face k) :
    mapFlag P φ hφ F = G := by
  apply flag_eq_of_faces P
  exact hfaces

theorem flagTransport_mapFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (F G : P.Flag) :
    mapFlag P (flagTransport P hP F G)
        (flagTransport_isSymmetry P hP F G) F =
      G :=
  mapFlag_eq_of_faces P _ _ F G
    (flagTransport_faces P hP F G)

/-- The canonical symmetry transporting a flag across one panel. -/
noncomputable def adjacentTransport {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    ConvexPolytope.Isom d :=
  flagTransport P hP F (adjacentFlag P hdiamond F i)

theorem adjacentTransport_isSymmetry {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    P.isSymmetry (adjacentTransport P hP hdiamond F i) :=
  flagTransport_isSymmetry P hP F
    (adjacentFlag P hdiamond F i)

theorem adjacentTransport_faces {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i k : Fin d) :
    (adjacentTransport P hP hdiamond F i : E d → E d) ''
        F.face k =
      (adjacentFlag P hdiamond F i).face k :=
  flagTransport_faces P hP F
    (adjacentFlag P hdiamond F i) k

theorem adjacentTransport_mapFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    mapFlag P (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i) F =
      adjacentFlag P hdiamond F i :=
  flagTransport_mapFlag P hP F
    (adjacentFlag P hdiamond F i)

/-- Panel transport fixes every face of the base flag away from its
changed rank. -/
theorem adjacentTransport_fixed_face {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i k : Fin d) (hki : k ≠ i) :
    (adjacentTransport P hP hdiamond F i : E d → E d) ''
        F.face k =
      F.face k := by
  rw [adjacentTransport_faces P hP hdiamond F i k]
  exact (adjacentFlag_samePanelAt P hdiamond F i k hki).symm

/-- Crossing a panel twice returns to the original flag. -/
theorem adjacentTransport_map_adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    mapFlag P (adjacentTransport P hP hdiamond F i)
        (adjacentTransport_isSymmetry P hP hdiamond F i)
        (adjacentFlag P hdiamond F i) =
      F := by
  let G := adjacentFlag P hdiamond F i
  let φ := adjacentTransport P hP hdiamond F i
  let hφ : P.isSymmetry φ :=
    adjacentTransport_isSymmetry P hP hdiamond F i
  let H := mapFlag P φ hφ G
  have hFG : SamePanelAt F G i :=
    adjacentFlag_samePanelAt P hdiamond F i
  have hHpanel : SamePanelAt F H i := by
    intro k hki
    change F.face k = (φ : E d → E d) '' G.face k
    rw [← hFG k hki]
    exact
      (adjacentTransport_fixed_face
        P hP hdiamond F i k hki).symm
  have hHF : H = F := by
    by_contra hne
    have hHG : H = G :=
      adjacentFlag_unique P hdiamond F H i hne hHpanel
    have hφId :
        φ = AffineIsometryEquiv.refl ℝ (E d) := by
      apply symmetry_eq_of_flag_faces P hP G G
      · exact hφ
      · simp [ConvexPolytope.isSymmetry]
      · intro k
        change H.face k = G.face k
        rw [hHG]
      · intro k
        simp
    have hGF : G = F := by
      change adjacentFlag P hdiamond F i = F
      rw [← adjacentTransport_mapFlag P hP hdiamond F i]
      apply flag_eq_of_faces P
      intro k
      change (φ : E d → E d) '' F.face k = F.face k
      rw [hφId]
      simp
    exact (adjacentFlag_ne P hdiamond F i) hGF
  change H = F
  exact hHF

/-- The symmetry crossing a diamond panel is an involution. -/
theorem adjacentTransport_trans_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    (adjacentTransport P hP hdiamond F i).trans
        (adjacentTransport P hP hdiamond F i) =
      AffineIsometryEquiv.refl ℝ (E d) := by
  let φ := adjacentTransport P hP hdiamond F i
  let hφ : P.isSymmetry φ :=
    adjacentTransport_isSymmetry P hP hdiamond F i
  have hcomp : P.isSymmetry (φ.trans φ) := by
    rw [ConvexPolytope.isSymmetry, AffineIsometryEquiv.coe_trans]
    calc
      ((φ : E d → E d) ∘ (φ : E d → E d)) '' P.toSet =
          (φ : E d → E d) ''
            ((φ : E d → E d) '' P.toSet) := by
        rw [Set.image_image]
        rfl
      _ = P.toSet := by rw [hφ, hφ]
  apply symmetry_eq_of_flag_faces P hP F F
  · exact hcomp
  · simp [ConvexPolytope.isSymmetry]
  · intro k
    rw [AffineIsometryEquiv.coe_trans]
    calc
      ((φ : E d → E d) ∘ (φ : E d → E d)) '' F.face k =
          (φ : E d → E d) ''
            ((φ : E d → E d) '' F.face k) := by
        rw [Set.image_image]
        rfl
      _ = F.face k := by
        rw [adjacentTransport_faces P hP hdiamond F i k]
        change
          (mapFlag P φ hφ
              (adjacentFlag P hdiamond F i)).face k =
            F.face k
        rw [adjacentTransport_map_adjacentFlag
          P hP hdiamond F i]
  · intro k
    simp

end Submission.FlagPanels
