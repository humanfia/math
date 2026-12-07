import Submission.FlagPanels

noncomputable section

namespace Submission.CoxeterRelations

open LeanEval.Geometry.SchlafliClassification
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.SymmetryInvariants

/-- The face changed by a panel move is genuinely different. -/
theorem adjacentFlag_face_ne {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    (adjacentFlag P hdiamond F i).face i ≠ F.face i := by
  intro hface
  apply adjacentFlag_ne P hdiamond F i
  apply flag_eq_of_faces P
  intro k
  by_cases hki : k = i
  · subst k
    exact hface
  · exact
      (adjacentFlag_samePanelAt
        P hdiamond F i k hki).symm

/-- If two ranks have a rank strictly between them, combine the two
independent panel choices into a single flag. -/
noncomputable def panelCorner {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    P.Flag := by
  classical
  let A := adjacentFlag P hdiamond F i
  let B := adjacentFlag P hdiamond F j
  let faces : Fin d → Set (E d) :=
    fun k =>
      if k = i then A.face i
      else if k = j then B.face j
      else F.face k
  refine
    { face := faces
      isFace := ?_
      dim_eq := ?_
      strict_mono := ?_ }
  · intro k
    by_cases hki : k = i
    · subst k
      simpa [faces] using A.isFace i
    · by_cases hkj : k = j
      · subst k
        simpa [faces, hki] using B.isFace j
      · simpa [faces, hki, hkj] using F.isFace k
  · intro k
    by_cases hki : k = i
    · subst k
      simpa [faces] using A.dim_eq i
    · by_cases hkj : k = j
      · subst k
        simpa [faces, hki] using B.dim_eq j
      · simpa [faces, hki, hkj] using F.dim_eq k
  · intro k l hkl
    have hi_ne_j : i ≠ j := by
      intro h
      subst j
      omega
    have hj_ne_i : j ≠ i := hi_ne_j.symm
    have hA (r : Fin d) (hri : r ≠ i) :
        A.face r = F.face r :=
      (adjacentFlag_samePanelAt
        P hdiamond F i r hri).symm
    have hB (r : Fin d) (hrj : r ≠ j) :
        B.face r = F.face r :=
      (adjacentFlag_samePanelAt
        P hdiamond F j r hrj).symm
    by_cases hki : k = i
    · subst k
      by_cases hlj : l = j
      · subst l
        let m : Fin d :=
          ⟨i.val + 1, lt_trans hij j.isLt⟩
        have him : i < m := by
          change i.val < i.val + 1
          omega
        have hmj : m < j := by
          exact hij
        have hmi : m ≠ i := ne_of_gt him
        have hmj' : m ≠ j := ne_of_lt hmj
        have hleft : A.face i ⊂ F.face m := by
          simpa only [hA m hmi] using
            A.strict_mono i m him
        have hright : F.face m ⊂ B.face j := by
          simpa only [hB m hmj'] using
            B.strict_mono m j hmj
        simpa [faces, hi_ne_j, hj_ne_i] using hleft.trans hright
      · have hli : l ≠ i := ne_of_gt hkl
        have hstrict := A.strict_mono i l hkl
        simpa [faces, hli, hlj, hA l hli] using hstrict
    · by_cases hkj : k = j
      · subst k
        have hli : l ≠ i := by
          intro h
          subst l
          omega
        have hlj : l ≠ j := ne_of_gt hkl
        have hstrict := B.strict_mono j l hkl
        simpa [faces, hj_ne_i, hli, hlj, hB l hlj] using hstrict
      · by_cases hli : l = i
        · subst l
          have hstrict := A.strict_mono k i hkl
          simpa [faces, hki, hkj, hA k hki] using hstrict
        · by_cases hlj : l = j
          · subst l
            have hstrict := B.strict_mono k j hkl
            simpa [faces, hki, hkj, hj_ne_i, hB k hkj] using hstrict
          · simpa [faces, hki, hkj, hli, hlj] using
              F.strict_mono k l hkl

@[simp]
theorem panelCorner_face_left {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    (panelCorner P hdiamond F i j hij).face i =
      (adjacentFlag P hdiamond F i).face i := by
  simp [panelCorner]

@[simp]
theorem panelCorner_face_right {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    (panelCorner P hdiamond F i j hij).face j =
      (adjacentFlag P hdiamond F j).face j := by
  have hji : j ≠ i := by
    intro h
    subst j
    omega
  simp [panelCorner, hji]

theorem panelCorner_face_of_ne {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j k : Fin d) (hij : i.val + 1 < j.val)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (panelCorner P hdiamond F i j hij).face k = F.face k := by
  simp [panelCorner, hki, hkj]

/-- The combined corner is the panel neighbor obtained by first crossing
rank `i` and then rank `j`. -/
theorem panelCorner_eq_adjacent_left_right {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    panelCorner P hdiamond F i j hij =
      adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F i) j := by
  let A := adjacentFlag P hdiamond F i
  let B := adjacentFlag P hdiamond F j
  let H := panelCorner P hdiamond F i j hij
  have hi_ne_j : i ≠ j := by
    intro h
    subst j
    omega
  have hj_ne_i : j ≠ i := hi_ne_j.symm
  have hHA : H ≠ A := by
    intro h
    have hjface := congrArg (fun G : P.Flag => G.face j) h
    have hAj : A.face j = F.face j :=
      (adjacentFlag_samePanelAt
        P hdiamond F i j hj_ne_i).symm
    have hBj :
        B.face j ≠ F.face j :=
      adjacentFlag_face_ne P hdiamond F j
    apply hBj
    calc
      B.face j = H.face j := by
        symm
        exact panelCorner_face_right P hdiamond F i j hij
      _ = A.face j := hjface
      _ = F.face j := hAj
  have hpanel : SamePanelAt A H j := by
    intro k hkj
    by_cases hki : k = i
    · subst k
      exact
        (panelCorner_face_left
          P hdiamond F i j hij).symm
    · calc
        A.face k = F.face k :=
          (adjacentFlag_samePanelAt
            P hdiamond F i k hki).symm
        _ = H.face k :=
          (panelCorner_face_of_ne
            P hdiamond F i j k hij hki hkj).symm
  exact
    (adjacentFlag_unique
      P hdiamond A H j hHA hpanel)

/-- The same corner is obtained by crossing rank `j` first and then
rank `i`. -/
theorem panelCorner_eq_adjacent_right_left {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    panelCorner P hdiamond F i j hij =
      adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F j) i := by
  let A := adjacentFlag P hdiamond F i
  let B := adjacentFlag P hdiamond F j
  let H := panelCorner P hdiamond F i j hij
  have hi_ne_j : i ≠ j := by
    intro h
    subst j
    omega
  have hj_ne_i : j ≠ i := hi_ne_j.symm
  have hHB : H ≠ B := by
    intro h
    have hiface := congrArg (fun G : P.Flag => G.face i) h
    have hBi : B.face i = F.face i :=
      (adjacentFlag_samePanelAt
        P hdiamond F j i hi_ne_j).symm
    have hAi :
        A.face i ≠ F.face i :=
      adjacentFlag_face_ne P hdiamond F i
    apply hAi
    calc
      A.face i = H.face i := by
        symm
        exact panelCorner_face_left P hdiamond F i j hij
      _ = B.face i := hiface
      _ = F.face i := hBi
  have hpanel : SamePanelAt B H i := by
    intro k hki
    by_cases hkj : k = j
    · subst k
      exact
        (panelCorner_face_right
          P hdiamond F i j hij).symm
    · calc
        B.face k = F.face k :=
          (adjacentFlag_samePanelAt
            P hdiamond F j k hkj).symm
        _ = H.face k :=
          (panelCorner_face_of_ne
            P hdiamond F i j k hij hki hkj).symm
  exact
    (adjacentFlag_unique
      P hdiamond B H i hHB hpanel)

/-- Panel adjacency operators commute at nonconsecutive ranks. -/
theorem adjacentFlag_comm_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F i) j =
      adjacentFlag P hdiamond
        (adjacentFlag P hdiamond F j) i := by
  rw [← panelCorner_eq_adjacent_left_right
    P hdiamond F i j hij]
  exact panelCorner_eq_adjacent_right_left
    P hdiamond F i j hij

/-- Mapping flags by a fixed symmetry is injective. -/
theorem mapFlag_injective {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) :
    Function.Injective (mapFlag P φ hφ) := by
  intro F G hFG
  apply flag_eq_of_faces P
  intro k
  have hk :=
    congrArg (fun H : P.Flag => H.face k) hFG
  change
    (φ : E d → E d) '' F.face k =
      (φ : E d → E d) '' G.face k at hk
  exact φ.injective.image_injective hk

/-- A symmetry preserves the panel relation. -/
theorem mapFlag_samePanelAt {d : ℕ}
    (P : ConvexPolytope d) (φ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) {F G : P.Flag} {i : Fin d}
    (hFG : SamePanelAt F G i) :
    SamePanelAt (mapFlag P φ hφ F)
      (mapFlag P φ hφ G) i := by
  intro k hki
  change
    (φ : E d → E d) '' F.face k =
      (φ : E d → E d) '' G.face k
  rw [hFG k hki]

/-- Panel adjacency is equivariant under every symmetry. -/
theorem mapFlag_adjacentFlag {d : ℕ}
    (P : ConvexPolytope d) (hdiamond : HasDiamondPanels P)
    (φ : ConvexPolytope.Isom d) (hφ : P.isSymmetry φ)
    (F : P.Flag) (i : Fin d) :
    mapFlag P φ hφ (adjacentFlag P hdiamond F i) =
      adjacentFlag P hdiamond (mapFlag P φ hφ F) i := by
  apply adjacentFlag_unique
    P hdiamond (mapFlag P φ hφ F)
  · intro h
    exact
      (adjacentFlag_ne P hdiamond F i)
        (mapFlag_injective P φ hφ h)
  · exact mapFlag_samePanelAt P φ hφ
      (adjacentFlag_samePanelAt P hdiamond F i)

/-- Mapping a flag by a composite symmetry is successive flag mapping. -/
theorem mapFlag_trans {d : ℕ}
    (P : ConvexPolytope d)
    (φ ψ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (hψ : P.isSymmetry ψ)
    (htrans : P.isSymmetry (φ.trans ψ))
    (F : P.Flag) :
    mapFlag P (φ.trans ψ) htrans F =
      mapFlag P ψ hψ (mapFlag P φ hφ F) := by
  apply flag_eq_of_faces P
  intro k
  change
    ((ψ : E d → E d) ∘ (φ : E d → E d)) ''
        F.face k =
      (ψ : E d → E d) ''
        ((φ : E d → E d) '' F.face k)
  change
    (fun x : E d => ψ (φ x)) '' F.face k =
      (ψ : E d → E d) '' ((φ : E d → E d) '' F.face k)
  exact (Set.image_image _ _ _).symm

/-- The canonical symmetry crossing one panel, as an element of the
finite symmetry group. -/
noncomputable def panelGenerator {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    Symmetry P :=
  ⟨adjacentTransport P hP hdiamond F i,
    adjacentTransport_isSymmetry P hP hdiamond F i⟩

@[simp]
theorem panelGenerator_val {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    (panelGenerator P hP hdiamond F i).1 =
      adjacentTransport P hP hdiamond F i :=
  rfl

/-- Each distinguished panel generator is an involution. -/
theorem panelGenerator_mul_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    panelGenerator P hP hdiamond F i *
        panelGenerator P hP hdiamond F i =
      1 := by
  apply Subtype.ext
  change
    (adjacentTransport P hP hdiamond F i).trans
        (adjacentTransport P hP hdiamond F i) =
      AffineIsometryEquiv.refl ℝ (E d)
  exact adjacentTransport_trans_self P hP hdiamond F i

theorem panelGenerator_ne_one {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    panelGenerator P hP hdiamond F i ≠ 1 := by
  intro hgen
  have hval := congrArg Subtype.val hgen
  change
    adjacentTransport P hP hdiamond F i =
      AffineIsometryEquiv.refl ℝ (E d) at hval
  have hface :=
    adjacentTransport_faces P hP hdiamond F i i
  rw [hval] at hface
  simp only [AffineIsometryEquiv.coe_refl,
    Set.image_id] at hface
  exact
    (adjacentFlag_face_ne P hdiamond F i)
      hface.symm

/-- Distinct panel ranks give distinct distinguished generators. -/
theorem panelGenerator_ne_of_ne {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) {i j : Fin d} (hij : i ≠ j) :
    panelGenerator P hP hdiamond F i ≠
      panelGenerator P hP hdiamond F j := by
  intro hgen
  have hval :
      adjacentTransport P hP hdiamond F i =
        adjacentTransport P hP hdiamond F j :=
    congrArg Subtype.val hgen
  have hchanged :=
    adjacentTransport_faces P hP hdiamond F i i
  have hfixed :=
    adjacentTransport_fixed_face
      P hP hdiamond F j i hij
  apply adjacentFlag_face_ne P hdiamond F i
  calc
    (adjacentFlag P hdiamond F i).face i =
        (adjacentTransport P hP hdiamond F i :
          E d → E d) '' F.face i :=
      hchanged.symm
    _ = (adjacentTransport P hP hdiamond F j :
          E d → E d) '' F.face i := by rw [hval]
    _ = F.face i := hfixed

/-- Panel generators at nonconsecutive ranks commute. -/
theorem panelGenerator_comm_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    panelGenerator P hP hdiamond F i *
        panelGenerator P hP hdiamond F j =
      panelGenerator P hP hdiamond F j *
        panelGenerator P hP hdiamond F i := by
  let si := adjacentTransport P hP hdiamond F i
  let sj := adjacentTransport P hP hdiamond F j
  let hsi : P.isSymmetry si :=
    adjacentTransport_isSymmetry P hP hdiamond F i
  let hsj : P.isSymmetry sj :=
    adjacentTransport_isSymmetry P hP hdiamond F j
  have hsijsym :
      P.isSymmetry (si.trans sj) := by
    rw [ConvexPolytope.isSymmetry,
      AffineIsometryEquiv.coe_trans]
    calc
      ((sj : E d → E d) ∘ (si : E d → E d)) '' P.toSet =
          (sj : E d → E d) '' ((si : E d → E d) '' P.toSet) := by
        change
          (fun x : E d => sj (si x)) '' P.toSet =
            (sj : E d → E d) '' ((si : E d → E d) '' P.toSet)
        exact (Set.image_image _ _ _).symm
      _ = P.toSet := by rw [hsi, hsj]
  have hsjisym :
      P.isSymmetry (sj.trans si) := by
    rw [ConvexPolytope.isSymmetry,
      AffineIsometryEquiv.coe_trans]
    calc
      ((si : E d → E d) ∘ (sj : E d → E d)) '' P.toSet =
          (si : E d → E d) '' ((sj : E d → E d) '' P.toSet) := by
        change
          (fun x : E d => si (sj x)) '' P.toSet =
            (si : E d → E d) '' ((sj : E d → E d) '' P.toSet)
        exact (Set.image_image _ _ _).symm
      _ = P.toSet := by rw [hsj, hsi]
  have hmapi :
      mapFlag P si hsi F =
        adjacentFlag P hdiamond F i :=
    adjacentTransport_mapFlag P hP hdiamond F i
  have hmapj :
      mapFlag P sj hsj F =
        adjacentFlag P hdiamond F j :=
    adjacentTransport_mapFlag P hP hdiamond F j
  have hmap :
      mapFlag P (si.trans sj) hsijsym F =
        mapFlag P (sj.trans si) hsjisym F := by
    rw [mapFlag_trans P si sj hsi hsj hsijsym F,
      mapFlag_trans P sj si hsj hsi hsjisym F,
      hmapi, hmapj,
      mapFlag_adjacentFlag P hdiamond sj hsj F i,
      mapFlag_adjacentFlag P hdiamond si hsi F j,
      hmapj, hmapi]
    exact
      (adjacentFlag_comm_of_separated
        P hdiamond F i j hij).symm
  have htrans : si.trans sj = sj.trans si := by
    let a : Symmetry P := ⟨si.trans sj, hsijsym⟩
    let b : Symmetry P := ⟨sj.trans si, hsjisym⟩
    have hab : a = b := by
      apply symmetryToFlag_injective P hP F
      exact hmap
    exact congrArg Subtype.val hab
  apply Subtype.ext
  change sj.trans si = si.trans sj
  exact htrans.symm

/-- The product of separated panel generators is nontrivial. -/
theorem panelGenerator_mul_ne_one_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    panelGenerator P hP hdiamond F i *
        panelGenerator P hP hdiamond F j ≠
      1 := by
  let a := panelGenerator P hP hdiamond F i
  let b := panelGenerator P hP hdiamond F j
  have habne : a ≠ b := by
    apply panelGenerator_ne_of_ne P hP hdiamond F
    intro h
    subst j
    omega
  intro hab
  apply habne
  calc
    a = a * 1 := (mul_one a).symm
    _ = a * (b * b) := by
      rw [panelGenerator_mul_self P hP hdiamond F j]
    _ = (a * b) * b := by rw [mul_assoc]
    _ = 1 * b := by rw [hab]
    _ = b := one_mul b

/-- Products of nonconsecutive panel generators have order two. -/
theorem panelGenerator_mul_orderOf_of_separated {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) (hij : i.val + 1 < j.val) :
    orderOf
        (panelGenerator P hP hdiamond F i *
          panelGenerator P hP hdiamond F j) =
      2 := by
  let a := panelGenerator P hP hdiamond F i
  let b := panelGenerator P hP hdiamond F j
  have haa : a * a = 1 :=
    panelGenerator_mul_self P hP hdiamond F i
  have hbb : b * b = 1 :=
    panelGenerator_mul_self P hP hdiamond F j
  have hab : a * b = b * a :=
    panelGenerator_comm_of_separated
      P hP hdiamond F i j hij
  have hsquare : (a * b) ^ 2 = 1 := by
    rw [pow_two]
    calc
      (a * b) * (a * b) = a * (b * a) * b := by
        simp only [mul_assoc]
      _ = a * (a * b) * b := by rw [← hab]
      _ = (a * a) * (b * b) := by
        simp only [mul_assoc]
      _ = 1 := by rw [haa, hbb, one_mul]
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply orderOf_eq_prime
  · exact hsquare
  · exact panelGenerator_mul_ne_one_of_separated
      P hP hdiamond F i j hij

/-- Each panel generator has order exactly two. -/
theorem panelGenerator_orderOf {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i : Fin d) :
    orderOf (panelGenerator P hP hdiamond F i) = 2 := by
  letI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  apply orderOf_eq_prime
  · simpa [pow_two] using
      panelGenerator_mul_self P hP hdiamond F i
  · exact panelGenerator_ne_one P hP hdiamond F i

/-- The order of the product of two panel generators. Consecutive
instances are the entries of the Schläfli symbol. -/
noncomputable def panelProductOrder {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) : ℕ :=
  orderOf
    (panelGenerator P hP hdiamond F i *
      panelGenerator P hP hdiamond F j)

theorem panelProductOrder_pos {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P)
    (F : P.Flag) (i j : Fin d) :
    0 < panelProductOrder P hP hdiamond F i j := by
  letI : Finite (Symmetry P) :=
    finite_symmetry P hP.1
  exact orderOf_pos _

end Submission.CoxeterRelations
