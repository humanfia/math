import Submission.TerminalMatchingSquare
import Submission.TerminalPlaquette

open scoped BigOperators symmDiff

namespace Submission.TerminalPlaquetteGlobal

open ExteriorAlgebra
open LeanEval.Analysis.IsingPhaseTransition
open Submission.ExteriorCenter Submission.ExteriorPfaffian
open Submission.ExteriorWord Submission.Helpers
open Submission.TerminalCanonicalExterior
open Submission.TerminalFaceCheck Submission.TerminalMatchingExterior
open Submission.TerminalMatrix Submission.TerminalPlaquette

variable {L : ℕ} [NeZero L]

def faceSiteSet (p : IsingSite L) : Finset (IsingSite L) :=
  {p, rightNeighbour p, upNeighbour p,
    upNeighbour (rightNeighbour p)}

noncomputable def faceMatchingFactor
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    CentralExterior (Terminal L) :=
  (∏ c : Corner, localComplementFactor A (faceCorner p c)) *
    ∏ e : Fin 4,
      if faceLatticeBond p e ∈ A then
        centralEdgeWedge
          (terminalBondStart (faceLatticeBond p e))
          (terminalBondEnd (faceLatticeBond p e))
      else 1

noncomputable def outsideMatchingFactor
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    CentralExterior (Terminal L) :=
  (∏ q ∈ (Finset.univ : Finset (IsingSite L)) \ faceSiteSet p,
      localComplementFactor A q) *
    ∏ e ∈ A \ faceBondSet p,
      centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)

@[simp]
theorem zmod_add_one_ne_self
    (hL : 2 ≤ L) (x : ZMod L) :
    x + 1 ≠ x := by
  intro h
  have hone : (1 : ZMod L) ≠ 0 := by
    intro hz
    have : L = 1 := ZMod.one_eq_zero_iff.mp hz
    omega
  apply hone
  calc
    (1 : ZMod L) = (x + 1) - x := by ring
    _ = 0 := by rw [h]; ring

@[simp]
theorem zmod_self_ne_add_one
    (hL : 2 ≤ L) (x : ZMod L) :
    x ≠ x + 1 :=
  (zmod_add_one_ne_self hL x).symm

@[simp]
theorem rightNeighbour_ne_self
    (hL : 2 ≤ L) (p : IsingSite L) : rightNeighbour p ≠ p := by
  intro h
  exact zmod_add_one_ne_self hL p.1 (congrArg Prod.fst h)

@[simp]
theorem self_ne_rightNeighbour
    (hL : 2 ≤ L) (p : IsingSite L) : p ≠ rightNeighbour p :=
  (rightNeighbour_ne_self hL p).symm

@[simp]
theorem upNeighbour_ne_self
    (hL : 2 ≤ L) (p : IsingSite L) : upNeighbour p ≠ p := by
  intro h
  exact zmod_add_one_ne_self hL p.2 (congrArg Prod.snd h)

@[simp]
theorem self_ne_upNeighbour
    (hL : 2 ≤ L) (p : IsingSite L) : p ≠ upNeighbour p :=
  (upNeighbour_ne_self hL p).symm

@[simp]
theorem up_right_ne_self
    (hL : 2 ≤ L) (p : IsingSite L) :
    upNeighbour (rightNeighbour p) ≠ p := by
  intro h
  exact zmod_add_one_ne_self hL p.1 (congrArg Prod.fst h)

@[simp]
theorem self_ne_up_right
    (hL : 2 ≤ L) (p : IsingSite L) :
    p ≠ upNeighbour (rightNeighbour p) :=
  (up_right_ne_self hL p).symm

theorem faceCorner_injective
    (p : IsingSite L) (hL : 3 ≤ L) :
    Function.Injective (faceCorner p) := by
  intro c d h
  fin_cases c <;> fin_cases d <;>
    simp [faceCorner, rightNeighbour, upNeighbour,
      zmod_add_one_ne_self (by omega : 2 ≤ L),
      zmod_self_ne_add_one (by omega : 2 ≤ L),
      rightNeighbour_ne_self (by omega : 2 ≤ L),
      self_ne_rightNeighbour (by omega : 2 ≤ L),
      upNeighbour_ne_self (by omega : 2 ≤ L),
      self_ne_upNeighbour (by omega : 2 ≤ L),
      up_right_ne_self (by omega : 2 ≤ L),
      self_ne_up_right (by omega : 2 ≤ L)] at h ⊢
  all_goals first
    | exact zmod_self_ne_add_one (by omega : 2 ≤ L) _
        (congrArg Prod.fst h)
    | exact zmod_self_ne_add_one (by omega : 2 ≤ L) _
        (congrArg Prod.snd h)
    | exact zmod_add_one_ne_self (by omega : 2 ≤ L) _
        (congrArg Prod.fst h)
    | exact zmod_add_one_ne_self (by omega : 2 ≤ L) _
        (congrArg Prod.snd h)

theorem faceLatticeBond_injective
    (p : IsingSite L) (hL : 3 ≤ L) :
    Function.Injective (faceLatticeBond p) := by
  intro e f h
  fin_cases e <;> fin_cases f <;>
    simp [faceLatticeBond, rightNeighbour, upNeighbour,
      zmod_add_one_ne_self (by omega : 2 ≤ L),
      zmod_self_ne_add_one (by omega : 2 ≤ L),
      rightNeighbour_ne_self (by omega : 2 ≤ L),
      self_ne_rightNeighbour (by omega : 2 ≤ L),
      upNeighbour_ne_self (by omega : 2 ≤ L),
      self_ne_upNeighbour (by omega : 2 ≤ L)] at h ⊢
  all_goals first
    | exact zmod_self_ne_add_one (by omega : 2 ≤ L) _
        (congrArg Prod.fst h)
    | exact zmod_self_ne_add_one (by omega : 2 ≤ L) _
        (congrArg Prod.snd h)
    | exact zmod_add_one_ne_self (by omega : 2 ≤ L) _
        (congrArg Prod.fst h)
    | exact zmod_add_one_ne_self (by omega : 2 ≤ L) _
        (congrArg Prod.snd h)

theorem faceSiteSet_eq_image
    (p : IsingSite L) :
    faceSiteSet p =
      (Finset.univ : Finset Corner).image (faceCorner p) := by
  ext q
  constructor
  · intro hq
    simp only [faceSiteSet, Finset.mem_insert,
      Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
  · rw [Finset.mem_image]
    rintro ⟨c, _, rfl⟩
    fin_cases c <;>
      simp [faceSiteSet, faceCorner]

theorem faceBondSet_eq_image
    (p : IsingSite L) :
    faceBondSet p =
      (Finset.univ : Finset (Fin 4)).image (faceLatticeBond p) := by
  ext e
  constructor
  · intro he
    simp only [faceBondSet, Finset.mem_insert,
      Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
  · rw [Finset.mem_image]
    rintro ⟨k, _, rfl⟩
    fin_cases k <;>
      simp [faceBondSet, faceLatticeBond]

theorem directionBond_mem_faceBondSet_imp_mem_faceSiteSet
    (p q : IsingSite L) (d : Fin 4)
    (h : directionBond q d ∈ faceBondSet p) :
    q ∈ faceSiteSet p := by
  fin_cases d <;>
    simp [directionBond, faceBondSet, faceSiteSet,
      faceLatticeBond, rightNeighbour, upNeighbour] at h ⊢
  all_goals aesop

theorem directionSelected_symmDiff_face_of_not_mem
    (A : Finset (IsingBond L)) (p q : IsingSite L)
    (hq : q ∉ faceSiteSet p) (d : Fin 4) :
    directionSelected (A ∆ faceBondSet p) q d =
      directionSelected A q d := by
  have hedge : directionBond q d ∉ faceBondSet p := by
    intro h
    exact hq (directionBond_mem_faceBondSet_imp_mem_faceSiteSet p q d h)
  simp [directionSelected, Finset.mem_symmDiff, hedge]

theorem localComplementFactor_symmDiff_face_of_not_mem
    (A : Finset (IsingBond L)) (p q : IsingSite L)
    (hq : q ∉ faceSiteSet p) :
    localComplementFactor (A ∆ faceBondSet p) q =
      localComplementFactor A q := by
  unfold localComplementFactor
  simp_rw [directionSelected_symmDiff_face_of_not_mem A p q hq]

theorem localFaceProduct_eq
    (A : Finset (IsingBond L)) (p : IsingSite L)
    (hL : 3 ≤ L) :
    (∏ q ∈ faceSiteSet p, localComplementFactor A q) =
      ∏ c : Corner, localComplementFactor A (faceCorner p c) := by
  rw [faceSiteSet_eq_image, Finset.prod_image]
  exact fun _ _ _ _ h => faceCorner_injective p hL h

theorem externalFaceProduct_eq
    (A : Finset (IsingBond L)) (p : IsingSite L)
    (hL : 3 ≤ L) :
    (∏ e ∈ A ∩ faceBondSet p,
        centralEdgeWedge (terminalBondStart e) (terminalBondEnd e)) =
      ∏ k : Fin 4,
        if faceLatticeBond p k ∈ A then
          centralEdgeWedge
            (terminalBondStart (faceLatticeBond p k))
            (terminalBondEnd (faceLatticeBond p k))
        else 1 := by
  let K : Finset (Fin 4) :=
    (Finset.univ : Finset (Fin 4)).filter fun k =>
      faceLatticeBond p k ∈ A
  have hK (k : Fin 4) :
      k ∈ K ↔ faceLatticeBond p k ∈ A := by simp [K]
  simp_rw [← hK]
  rw [Fintype.prod_ite_mem]
  rw [faceBondSet_eq_image]
  symm
  apply Finset.prod_bij
      (fun k _ => faceLatticeBond p k)
  · intro k hk
    simp only [K, Finset.mem_filter, Finset.mem_univ,
      true_and] at hk
    simp only [Finset.mem_inter]
    exact ⟨hk, Finset.mem_image.mpr
      ⟨k, Finset.mem_univ _, rfl⟩⟩
  · intro k₁ hk₁ k₂ hk₂ h
    exact faceLatticeBond_injective p hL h
  · intro e he
    simp only [Finset.mem_inter] at he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he.2
    exact ⟨k, by simp [K, he.1], rfl⟩
  · intro k hk
    rfl

theorem wedgeWord_localWords
    (A : Finset (IsingBond L)) (p : IsingSite L)
    (heven : evenAtCorners (faceIncidence A p)) :
    wedgeWord (coordinateBasis ∘ faceTerminalMap p)
        (localWords (faceIncidence A p)) =
      ((∏ c : Corner,
          localComplementFactor A (faceCorner p c) :
            CentralExterior (Terminal L)) :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
  have hterm (c : Corner) :
      wedgeWord (coordinateBasis ∘ faceTerminalMap p)
          (localWord (faceIncidence A p) c) =
        (localComplementFactor A (faceCorner p c) :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
    calc
      wedgeWord (coordinateBasis ∘ faceTerminalMap p)
          (localWord (faceIncidence A p) c) =
        wedgeWord coordinateBasis
          ((localWord (faceIncidence A p) c).map
            (faceTerminalMap p)) :=
        (wedgeWord_map coordinateBasis (faceTerminalMap p) _).symm
      _ = wedgeWord coordinateBasis
          (siteMatchingWord A (faceCorner p c)) := by
        rw [map_localWord_faceIncidence A p c heven]
      _ = _ := (coe_localComplementFactor A
        (faceCorner p c)).symm
  rw [localWords, wedgeWord_flatten]
  change (List.ofFn (fun c : Corner =>
    wedgeWord (coordinateBasis ∘ faceTerminalMap p)
      (localWord (faceIncidence A p) c))).prod = _
  let valHom : CentralExterior (Terminal L) →ₐ[ℝ]
      ExteriorAlgebra ℝ (Coordinate (Terminal L)) :=
    (Subalgebra.center ℝ
      (ExteriorAlgebra ℝ (Coordinate (Terminal L)))).val
  calc
    (List.ofFn (fun c : Corner =>
        wedgeWord (coordinateBasis ∘ faceTerminalMap p)
          (localWord (faceIncidence A p) c))).prod =
        (List.ofFn (fun c : Corner =>
          (localComplementFactor A (faceCorner p c) :
            ExteriorAlgebra ℝ (Coordinate (Terminal L))))).prod := by
      apply congrArg List.prod
      apply List.ofFn_inj.mpr
      funext c
      exact hterm c
    _ = (List.ofFn (valHom ∘ fun c : Corner =>
        localComplementFactor A (faceCorner p c))).prod := by
      apply congrArg List.prod
      apply List.ofFn_inj.mpr
      funext c
      rfl
    _ = valHom ((List.ofFn (fun c : Corner =>
        localComplementFactor A (faceCorner p c))).prod) := by
      simpa only [List.map_ofFn] using
        (map_list_prod valHom (List.ofFn (fun c : Corner =>
          localComplementFactor A (faceCorner p c)))).symm
    _ = valHom (∏ c : Corner,
        localComplementFactor A (faceCorner p c)) := by
      rw [List.prod_ofFn]
    _ = _ := rfl

theorem wedgeWord_selectedFaceWords
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    wedgeWord (coordinateBasis ∘ faceTerminalMap p)
        (selectedFaceWords (faceIncidence A p)) =
      ((∏ e : Fin 4,
          if faceLatticeBond p e ∈ A then
            centralEdgeWedge
              (terminalBondStart (faceLatticeBond p e))
              (terminalBondEnd (faceLatticeBond p e))
          else 1 :
            CentralExterior (Terminal L)) :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
  have hterm (e : Fin 4) :
      wedgeWord (coordinateBasis ∘ faceTerminalMap p)
          (if faceIncidence A p (faceBond e).1 then
            [(faceBond e).1, (faceBond e).2]
          else []) =
        ((if faceLatticeBond p e ∈ A then
            centralEdgeWedge
              (terminalBondStart (faceLatticeBond p e))
              (terminalBondEnd (faceLatticeBond p e))
          else 1 : CentralExterior (Terminal L)) :
          ExteriorAlgebra ℝ (Coordinate (Terminal L))) := by
    have hincEq :
        faceIncidence A p (faceBond e).1 =
          decide (faceLatticeBond p e ∈ A) := by
      fin_cases e <;> rfl
    by_cases he : faceLatticeBond p e ∈ A
    · have hinc :
          faceIncidence A p (faceBond e).1 = true := by
        simp [hincEq, he]
      simp [he, hinc, wedgeWord, edgeWedge,
        faceTerminalMap_faceBond_start,
        faceTerminalMap_faceBond_end]
    · have hinc :
          faceIncidence A p (faceBond e).1 = false := by
        simp [hincEq, he]
      simp [he, hinc]
  rw [selectedFaceWords, wedgeWord_flatten]
  change (List.ofFn (fun e : Fin 4 =>
    wedgeWord (coordinateBasis ∘ faceTerminalMap p)
      (if faceIncidence A p (faceBond e).1 then
        [(faceBond e).1, (faceBond e).2] else []))).prod = _
  let valHom : CentralExterior (Terminal L) →ₐ[ℝ]
      ExteriorAlgebra ℝ (Coordinate (Terminal L)) :=
    (Subalgebra.center ℝ
      (ExteriorAlgebra ℝ (Coordinate (Terminal L)))).val
  let centralTerm (e : Fin 4) : CentralExterior (Terminal L) :=
    if faceLatticeBond p e ∈ A then
      centralEdgeWedge
        (terminalBondStart (faceLatticeBond p e))
        (terminalBondEnd (faceLatticeBond p e))
    else 1
  calc
    (List.ofFn (fun e : Fin 4 =>
        wedgeWord (coordinateBasis ∘ faceTerminalMap p)
          (if faceIncidence A p (faceBond e).1 then
            [(faceBond e).1, (faceBond e).2] else []))).prod =
        (List.ofFn (fun e : Fin 4 =>
          (centralTerm e :
            ExteriorAlgebra ℝ (Coordinate (Terminal L))))).prod := by
      apply congrArg List.prod
      apply List.ofFn_inj.mpr
      funext e
      exact hterm e
    _ = (List.ofFn (valHom ∘ centralTerm)).prod := by
      apply congrArg List.prod
      apply List.ofFn_inj.mpr
      funext e
      rfl
    _ = valHom ((List.ofFn centralTerm).prod) := by
      simpa only [List.map_ofFn] using
        (map_list_prod valHom (List.ofFn centralTerm)).symm
    _ = valHom (∏ e : Fin 4, centralTerm e) := by
      rw [List.prod_ofFn]
    _ = _ := rfl

theorem coe_faceMatchingFactor
    (A : Finset (IsingBond L)) (p : IsingSite L)
    (heven : evenAtCorners (faceIncidence A p)) :
    (faceMatchingFactor A p :
        ExteriorAlgebra ℝ (Coordinate (Terminal L))) =
      plaquetteMatchingExterior A p := by
  rw [faceMatchingFactor, plaquetteMatchingExterior,
    faceMatchingWord, wedgeWord_append,
    wedgeWord_localWords A p heven, wedgeWord_selectedFaceWords]
  rfl

theorem faceMatchingFactor_toggle
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (p : IsingSite L) (hL : 2 ≤ L) :
    faceMatchingFactor A p =
      faceMatchingFactor (A ∆ faceBondSet p) p := by
  have heven := faceIncidence_even A hA p
  have hevenToggle :
      evenAtCorners (faceIncidence (A ∆ faceBondSet p) p) := by
    rw [faceIncidence_symmDiff A p hL]
    exact evenAtCorners_toggleFace (faceIncidence A p)
      (faceIncidence_consistent A p) heven
  apply Subtype.ext
  rw [coe_faceMatchingFactor A p heven,
    coe_faceMatchingFactor (A ∆ faceBondSet p) p hevenToggle]
  exact plaquetteMatchingExterior_toggle A hA p hL

theorem outsideMatchingFactor_toggle
    (A : Finset (IsingBond L)) (p : IsingSite L) :
    outsideMatchingFactor (A ∆ faceBondSet p) p =
      outsideMatchingFactor A p := by
  rw [outsideMatchingFactor, outsideMatchingFactor]
  congr 1
  · apply Finset.prod_congr rfl
    intro q hq
    exact localComplementFactor_symmDiff_face_of_not_mem
      A p q (Finset.mem_sdiff.mp hq).2
  · congr 1
    ext e
    simp [Finset.mem_symmDiff]

theorem matchingExterior_eq_face_mul_outside
    (A : Finset (IsingBond L)) (p : IsingSite L)
    (hL : 3 ≤ L) :
    matchingExterior A =
      faceMatchingFactor A p * outsideMatchingFactor A p := by
  rw [matchingExterior, externalMatchingFactor,
    faceMatchingFactor, outsideMatchingFactor]
  have hsite := Finset.prod_sdiff
    (s₁ := faceSiteSet p)
    (s₂ := (Finset.univ : Finset (IsingSite L)))
    (f := localComplementFactor A)
    (by simp)
  have hedge := Finset.prod_inter_mul_prod_sdiff
    A (faceBondSet p)
    (fun e => centralEdgeWedge
      (terminalBondStart e) (terminalBondEnd e))
  rw [localFaceProduct_eq A p hL] at hsite
  rw [externalFaceProduct_eq A p hL] at hedge
  rw [← hsite, ← hedge]
  ac_rfl

theorem matchingExterior_toggle_face
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (p : IsingSite L) (hL : 3 ≤ L) :
    matchingExterior A =
      matchingExterior (A ∆ faceBondSet p) := by
  rw [matchingExterior_eq_face_mul_outside A p hL,
    matchingExterior_eq_face_mul_outside
      (A ∆ faceBondSet p) p hL,
    faceMatchingFactor_toggle A hA p (by omega),
    outsideMatchingFactor_toggle A p]

theorem matchingCoefficient_toggle_face
    (A : Finset (IsingBond L)) (hA : IsEvenSubgraph A)
    (p : IsingSite L) (hL : 3 ≤ L) :
    matchingCoefficient A =
      matchingCoefficient (A ∆ faceBondSet p) := by
  unfold matchingCoefficient
  rw [matchingExterior_toggle_face A hA p hL]

end Submission.TerminalPlaquetteGlobal
