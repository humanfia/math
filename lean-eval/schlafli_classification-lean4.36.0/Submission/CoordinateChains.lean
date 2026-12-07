import Submission.CubeFlags

noncomputable section

namespace Submission.CoordinateChains

open LeanEval.Geometry.SchlafliClassification
open Submission.CubeModels
open Submission.CubeFlags

/-- A maximal ranked chain of subsets of `Fin d`, including both the empty
set at rank zero and the full set at rank `d`. -/
structure CoordinateChain (d : ℕ) where
  sets : Fin (d + 1) → Finset (Fin d)
  card_sets : ∀ k, (sets k).card = k.val
  mono_sets : ∀ {i j}, i ≤ j → sets i ⊆ sets j

namespace CoordinateChain

/-- The rank immediately after coordinate `i` is introduced. -/
def succRank {d : ℕ} (i : Fin d) : Fin (d + 1) :=
  ⟨i.val + 1, by omega⟩

/-- The singleton layer introduced between consecutive ranks. -/
def layer {d : ℕ} (C : CoordinateChain d) (i : Fin d) :
    Finset (Fin d) :=
  C.sets (succRank i) \ C.sets i.castSucc

theorem lower_subset_upper {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) :
    C.sets i.castSucc ⊆ C.sets (succRank i) :=
  C.mono_sets (Fin.mk_le_mk.mpr (by omega))

@[simp]
theorem card_layer {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) :
    (C.layer i).card = 1 := by
  rw [layer, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (C.lower_subset_upper i),
    C.card_sets, C.card_sets]
  change (i.val + 1) - i.val = 1
  omega

theorem layer_nonempty {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) :
    (C.layer i).Nonempty :=
  Finset.card_pos.mp (by simp)

/-- The unique coordinate introduced at step `i`. -/
noncomputable def vertex {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) : Fin d :=
  (C.layer_nonempty i).choose

theorem vertex_mem_layer {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) :
    C.vertex i ∈ C.layer i :=
  (C.layer_nonempty i).choose_spec

theorem vertex_mem_succRank {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) :
    C.vertex i ∈ C.sets (succRank i) :=
  (Finset.mem_sdiff.mp (C.vertex_mem_layer i)).1

theorem vertex_not_mem_castSucc {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) :
    C.vertex i ∉ C.sets i.castSucc :=
  (Finset.mem_sdiff.mp (C.vertex_mem_layer i)).2

theorem vertex_ne_of_lt {d : ℕ}
    (C : CoordinateChain d) {i j : Fin d} (hij : i < j) :
    C.vertex i ≠ C.vertex j := by
  intro heq
  have hiLowerJ :
      C.vertex i ∈ C.sets j.castSucc := by
    apply C.mono_sets
      (i := succRank i) (j := j.castSucc)
      (Fin.mk_le_mk.mpr (by omega))
    exact C.vertex_mem_succRank i
  exact C.vertex_not_mem_castSucc j
    (heq ▸ hiLowerJ)

theorem vertex_injective {d : ℕ} (C : CoordinateChain d) :
    Function.Injective C.vertex := by
  intro i j hij
  apply Fin.ext
  by_contra hval
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · exact C.vertex_ne_of_lt hlt hij
  · exact C.vertex_ne_of_lt hgt hij.symm

/-- The coordinate ordering induced by the successive singleton layers. -/
noncomputable def orderEquiv {d : ℕ}
    (C : CoordinateChain d) : Fin d ≃ Fin d :=
  Equiv.ofBijective C.vertex
    ⟨C.vertex_injective,
      Finite.surjective_of_injective C.vertex_injective⟩

@[simp]
theorem orderEquiv_apply {d : ℕ}
    (C : CoordinateChain d) (i : Fin d) :
    C.orderEquiv i = C.vertex i :=
  rfl

/-- Coordinate indices introduced strictly before a given rank. -/
def before {d : ℕ} (k : Fin (d + 1)) :
    Finset (Fin d) :=
  if hk : k.val < d then
    Finset.Iio (⟨k.val, hk⟩ : Fin d)
  else
    Finset.univ

@[simp]
theorem card_before {d : ℕ} (k : Fin (d + 1)) :
    (before k).card = k.val := by
  rw [before]
  split_ifs with hk
  · exact Fin.card_Iio ⟨k.val, hk⟩
  · rw [Finset.card_univ, Fintype.card_fin]
    omega

theorem mem_before {d : ℕ}
    (k : Fin (d + 1)) (i : Fin d) :
    i ∈ before k ↔ i.val < k.val := by
  rw [before]
  split_ifs with hk
  · rw [Finset.mem_Iio]
    rfl
  · have hkTop : k.val = d := by omega
    simp [hkTop, i.isLt]

/-- A ranked chain member consists exactly of the coordinates introduced
before that rank. -/
theorem sets_eq_image_before {d : ℕ}
    (C : CoordinateChain d) (k : Fin (d + 1)) :
    C.sets k = (before k).image C.vertex := by
  have hsubset :
      (before k).image C.vertex ⊆ C.sets k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hik : i.val < k.val :=
      (mem_before k i).mp hi
    apply C.mono_sets
      (i := succRank i) (j := k)
      (Fin.mk_le_mk.mpr (by omega))
    exact C.vertex_mem_succRank i
  apply (Finset.eq_of_subset_of_card_le hsubset ?_).symm
  rw [C.card_sets,
    Finset.card_image_of_injective _ C.vertex_injective,
    card_before]

/-- The permutation carrying one ranked coordinate chain to another. -/
noncomputable def chainEquiv {d : ℕ}
    (C D : CoordinateChain d) : Fin d ≃ Fin d :=
  C.orderEquiv.symm.trans D.orderEquiv

@[simp]
theorem chainEquiv_vertex {d : ℕ}
    (C D : CoordinateChain d) (i : Fin d) :
    chainEquiv C D (C.vertex i) = D.vertex i := by
  change
    D.orderEquiv (C.orderEquiv.symm (C.orderEquiv i)) =
      D.orderEquiv i
  rw [Equiv.symm_apply_apply]

theorem image_sets_chainEquiv {d : ℕ}
    (C D : CoordinateChain d) (k : Fin (d + 1)) :
    (C.sets k).image (chainEquiv C D) = D.sets k := by
  rw [C.sets_eq_image_before, D.sets_eq_image_before,
    Finset.image_image]
  apply Finset.image_congr
  intro i _
  exact chainEquiv_vertex C D i

end CoordinateChain

/-- The ranked coordinate chain attached to a cube flag, extended by the
full coordinate set at rank `d`. -/
noncomputable def flagChain {d : ℕ}
    (F : (cube d).Flag) : CoordinateChain d where
  sets := fun k =>
    if hk : k.val < d then
      flagFree F ⟨k.val, hk⟩
    else
      Finset.univ
  card_sets := by
    intro k
    split_ifs with hk
    · exact flagFree_card F ⟨k.val, hk⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      omega
  mono_sets := by
    intro i j hij x hx
    by_cases hj : j.val < d
    · have hi : i.val < d :=
        lt_of_le_of_lt (Fin.mk_le_mk.mp hij) hj
      simp only [dif_pos hi] at hx
      simp only [dif_pos hj]
      by_cases heq : i = j
      · subst j
        exact hx
      · have hltVal : i.val < j.val :=
          lt_of_le_of_ne (Fin.mk_le_mk.mp hij)
            (fun h => heq (Fin.ext h))
        exact
          (flagFree_ssubset F
            (Fin.mk_lt_mk.mpr hltVal)).1 hx
    · simp only [dif_neg hj, Finset.mem_univ]

@[simp]
theorem flagChain_sets_castSucc {d : ℕ}
    (F : (cube d).Flag) (k : Fin d) :
    (flagChain F).sets k.castSucc = flagFree F k := by
  simp [flagChain, k.isLt]

/-- The coordinate permutation carrying the free-coordinate chain of one
cube flag to that of another. -/
noncomputable def flagCoordinateEquiv {d : ℕ}
    (F G : (cube d).Flag) : Fin d ≃ Fin d :=
  CoordinateChain.chainEquiv (flagChain F) (flagChain G)

theorem image_flagFree_flagCoordinateEquiv {d : ℕ}
    (F G : (cube d).Flag) (k : Fin d) :
    (flagFree F k).image (flagCoordinateEquiv F G) =
      flagFree G k := by
  simpa [flagCoordinateEquiv] using
    (CoordinateChain.image_sets_chainEquiv
      (flagChain F) (flagChain G) k.castSucc)

end Submission.CoordinateChains
