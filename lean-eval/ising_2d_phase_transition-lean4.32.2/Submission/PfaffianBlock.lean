import Submission.PfaffianDet

open scoped BigOperators

namespace Submission.PfaffianBlock

open ExteriorAlgebra
open Submission.ExteriorPfaffian Submission.PfaffianDet

def tailIndex (m : ℕ) (i : Fin m) : Fin (m + 2) :=
  ⟨i.val + 2, by omega⟩

def headIndex (m : ℕ) (i : Fin 2) : Fin (m + 2) :=
  ⟨i.val, by omega⟩

def headOrderEmbedding (m : ℕ) : Fin 2 ↪o Fin (m + 2) :=
  OrderEmbedding.ofMapLEIff (headIndex m) (by
    intro i j
    change i.val ≤ j.val ↔ i.val ≤ j.val
    rfl)

def tailOrderEmbedding (m : ℕ) : Fin m ↪o Fin (m + 2) :=
  OrderEmbedding.ofMapLEIff (tailIndex m) (by
    intro i j
    change i.val + 2 ≤ j.val + 2 ↔ i.val ≤ j.val
    omega)

def finIdOrderEmbedding (m : ℕ) : Fin m ↪o Fin m :=
  OrderEmbedding.ofMapLEIff id (by simp)

noncomputable def tailCoordinate (m : ℕ) :
    Coordinate (Fin m) →ₗ[ℝ] Coordinate (Fin (m + 2)) where
  toFun v j := if h : 2 ≤ j.val then
      v ⟨j.val - 2, by omega⟩ else 0
  map_add' x y := by
    funext j
    by_cases h : 2 ≤ j.val <;> simp [h]
  map_smul' r x := by
    funext j
    by_cases h : 2 ≤ j.val <;> simp [h]

@[simp]
theorem tailCoordinate_basis (m : ℕ) (i : Fin m) :
    tailCoordinate m (coordinateBasis i) =
      coordinateBasis (tailIndex m i) := by
  classical
  ext j
  by_cases hji : j = tailIndex m i
  · subst j
    simp [tailCoordinate, coordinateBasis, tailIndex, Pi.basisFun_apply]
  · by_cases hj : 2 ≤ j.val
    · let k : Fin m := ⟨j.val - 2, by omega⟩
      have hji' : j ≠ (⟨i.val + 2, by omega⟩ : Fin (m + 2)) := by
        simpa only [tailIndex] using hji
      have hik : i ≠ k := by
        intro h
        apply hji
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [k, tailIndex, Fin.val_mk] at hv ⊢
        omega
      simp [tailCoordinate, coordinateBasis, tailIndex, Pi.basisFun_apply,
        hj, hji', k, hik]
    · have hji' : j ≠ (⟨i.val + 2, by omega⟩ : Fin (m + 2)) := by
        simpa only [tailIndex] using hji
      simp [tailCoordinate, coordinateBasis, tailIndex, Pi.basisFun_apply,
        hj, hji']

theorem exteriorMap_tail_edgeWedge (m : ℕ) (i j : Fin m) :
    ExteriorAlgebra.map (tailCoordinate m) (edgeWedge i j) =
      edgeWedge (tailIndex m i) (tailIndex m j) := by
  rw [edgeWedge, edgeWedge, map_mul, ExteriorAlgebra.map_apply_ι,
    ExteriorAlgebra.map_apply_ι, tailCoordinate_basis,
    tailCoordinate_basis]

def headSet (m : ℕ) : Finset (Fin (m + 2)) :=
  {headIndex m 0, headIndex m 1}

def tailSet (m : ℕ) : Finset (Fin (m + 2)) :=
  Finset.univ.image (tailIndex m)

theorem headSet_card (m : ℕ) : (headSet m).card = 2 := by
  simp [headSet, headIndex]

theorem tailIndex_injective (m : ℕ) : Function.Injective (tailIndex m) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simp only [tailIndex, Fin.val_mk] at hv
  omega

theorem tailSet_card (m : ℕ) : (tailSet m).card = m := by
  rw [tailSet, Finset.card_image_of_injective _ (tailIndex_injective m)]
  simp

theorem univ_card (m : ℕ) :
    (Finset.univ : Finset (Fin m)).card = m := by
  simp

theorem head_tail_disjoint (m : ℕ) :
    Disjoint (headSet m) (tailSet m) := by
  rw [Finset.disjoint_left]
  intro x hxhead hxtail
  simp only [headSet, Finset.mem_insert, Finset.mem_singleton] at hxhead
  simp only [tailSet, Finset.mem_image, Finset.mem_univ, true_and] at hxtail
  rcases hxhead with rfl | rfl <;> rcases hxtail with ⟨i, hi⟩ <;>
    have hv := congrArg Fin.val hi <;>
    simp [headIndex, tailIndex] at hv

theorem head_union_tail (m : ℕ) :
    headSet m ∪ tailSet m = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_cases hx0 : x.val = 0
  · left
    have hx : x = headIndex m 0 := by
      apply Fin.ext
      simp [headIndex, hx0]
    simp [headSet, hx]
  · by_cases hx1 : x.val = 1
    · left
      have hx : x = headIndex m 1 := by
        apply Fin.ext
        simp [headIndex, hx1]
      simp [headSet, hx]
    · right
      have hx2 : 2 ≤ x.val := by omega
      let i : Fin m := ⟨x.val - 2, by omega⟩
      have hxi : tailIndex m i = x := by
        apply Fin.ext
        simp [tailIndex, i]
        omega
      rw [tailSet, Finset.mem_image]
      exact ⟨i, Finset.mem_univ i, hxi⟩

noncomputable def headPower (m : ℕ) :
    Set.powersetCard (Fin (m + 2)) 2 :=
  ⟨headSet m, headSet_card m⟩

noncomputable def tailPower (m : ℕ) :
    Set.powersetCard (Fin (m + 2)) m :=
  ⟨tailSet m, tailSet_card m⟩

theorem headEnumeration (m : ℕ) (hcard : (headSet m).card = 2) :
    (headSet m).orderEmbOfFin hcard = headOrderEmbedding m := by
  exact (Finset.orderEmbOfFin_unique' (f := headOrderEmbedding m)
    hcard
    (fun i => by
      fin_cases i <;> simp [headSet, headOrderEmbedding, headIndex])).symm

theorem tailEnumeration (m : ℕ) (hcard : (tailSet m).card = m) :
    (tailSet m).orderEmbOfFin hcard = tailOrderEmbedding m := by
  exact (Finset.orderEmbOfFin_unique' (f := tailOrderEmbedding m)
    hcard (fun i => by simp [tailSet, tailOrderEmbedding])).symm

theorem univEnumeration (m : ℕ)
    (hcard : (Finset.univ : Finset (Fin m)).card = m) :
    (Finset.univ : Finset (Fin m)).orderEmbOfFin hcard =
      finIdOrderEmbedding m := by
  exact (Finset.orderEmbOfFin_unique' (f := finIdOrderEmbedding m)
    hcard (fun i => Finset.mem_univ _)).symm

theorem headPowerEnumeration (m : ℕ) (i : Fin 2) :
    Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (headSet_card m)) i = headIndex m i := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact DFunLike.congr_fun
    (headEnumeration m
      (Set.powersetCard.ofCard (headSet_card m)).property) i

theorem tailPowerEnumeration (m : ℕ) (i : Fin m) :
    Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (tailSet_card m)) i = tailIndex m i := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact DFunLike.congr_fun
    (tailEnumeration m
      (Set.powersetCard.ofCard (tailSet_card m)).property) i

theorem univPowerEnumeration (m : ℕ) (i : Fin m) :
    Set.powersetCard.ofFinEmbEquiv.symm
        (Set.powersetCard.ofCard (univ_card m)) i = i := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact DFunLike.congr_fun
    (univEnumeration m
      (Set.powersetCard.ofCard (univ_card m)).property) i

theorem edgeWedge_head_eq_basis (m : ℕ) :
    edgeWedge (headIndex m 0) (headIndex m 1) =
      (coordinateBasis (α := Fin (m + 2))).ExteriorAlgebra (headSet m) := by
  rw [edgeWedge_eq_ιMulti]
  rw [ExteriorAlgebra.basis_apply_ofCard
    (coordinateBasis (α := Fin (m + 2))) (headSet_card m)]
  simp only [ExteriorAlgebra.ιMulti_family]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [headPowerEnumeration m]
  fin_cases i <;> rfl

theorem exteriorMap_tail_wedgeBasis_univ (m : ℕ) :
    ExteriorAlgebra.map (tailCoordinate m)
        (wedgeBasis (α := Fin m) Finset.univ) =
      (coordinateBasis (α := Fin (m + 2))).ExteriorAlgebra (tailSet m) := by
  rw [wedgeBasis]
  rw [ExteriorAlgebra.basis_apply_ofCard
      (coordinateBasis (α := Fin m))
        (univ_card m),
    ExteriorAlgebra.basis_apply_ofCard
      (coordinateBasis (α := Fin (m + 2))) (tailSet_card m)]
  simp only [ExteriorAlgebra.ιMulti_family]
  rw [ExteriorAlgebra.map_apply_ιMulti]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [tailCoordinate_basis]
  rw [univPowerEnumeration m, tailPowerEnumeration m]

theorem sum_fin_add_two {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : Fin (m + 2) → M) :
    ∑ i, f i = f 0 + f 1 + ∑ i : Fin m, f (tailIndex m i) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
  congr 1

end Submission.PfaffianBlock
