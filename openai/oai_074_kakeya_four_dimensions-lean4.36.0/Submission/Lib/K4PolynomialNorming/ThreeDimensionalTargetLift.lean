/-
Adapted from: here:root
Original proofs by session x0001.
-/
import Submission.Lib.K4PolynomialNorming.NormingCoordinates
import Submission.Lib.K4PolynomialNorming.SelectedEndpointCoordinates
import Submission.Lib.K4PolynomialNorming.FullEndpointCoordinates
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.NormNum

open Set MeasureTheory

namespace Submission.Lib.K4PolynomialNorming

theorem splitHeadCoordinates_symm_eq_splitFirstLinear (n : ℕ)
    (z : (Fin n → ℝ) × ℝ) :
    (splitHeadCoordinates n).symm z = (splitFirstLinearCoordinates n).symm z := by
  apply (splitFirstLinearCoordinates n).injective
  change splitHeadCoordinates n ((splitHeadCoordinates n).symm z) =
    splitFirstLinearCoordinates n ((splitFirstLinearCoordinates n).symm z)
  simp only [MeasurableEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]

noncomputable def finBlockMeasurableCoordinates (m n : ℕ) :
    (Fin (m + n) → ℝ) ≃ᵐ ((Fin m → ℝ) × (Fin n → ℝ)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + n) => ℝ)
    (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))).symm.trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))

theorem finBlockMeasurableCoordinates_measurePreserving (m n : ℕ) :
    MeasurePreserving (finBlockMeasurableCoordinates m n) := by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (m + n) => ℝ)
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))).symm _)

noncomputable def swapControlMeasurableCoordinates (n : ℕ) (j : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) (Equiv.swap 0 j)

theorem finBlockMeasurableCoordinates_apply (m n : ℕ) (x : Fin (m+n) → ℝ) :
    finBlockMeasurableCoordinates m n x =
      (fun i => x (Fin.castAdd n i),fun j => x (Fin.natAdd m j)) := rfl

theorem swapControlMeasurableCoordinates_apply (n : ℕ) (j i : Fin (n+1))
    (x : Fin (n+1) → ℝ) :
    swapControlMeasurableCoordinates n j x i = x (Equiv.swap 0 j i) := by
  simpa only [swapControlMeasurableCoordinates, Equiv.swap_apply_self] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n+1) => ℝ)
      (Equiv.swap 0 j) x (Equiv.swap 0 j i))

/-- Separate the physical three base coordinates and height from the two
unused controls in a selected endpoint target. -/
noncomputable def threeDimensionalTargetCoordinates (j : Fin 3) :
    ((Fin 5 → ℝ) × ℝ) ≃ᵐ (((Fin 3 → ℝ) × ℝ) × (Fin 2 → ℝ)) :=
  (splitHeadCoordinates 5).symm.trans
    ((swapControlMeasurableCoordinates 5 (Fin.natAdd 3 j)).trans
      ((finBlockMeasurableCoordinates 3 3).trans
        ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin 3 → ℝ))
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) j)).trans
            MeasurableEquiv.prodAssoc.symm)))

theorem threeDimensionalTargetCoordinates_measurePreserving (j : Fin 3) :
    MeasurePreserving (threeDimensionalTargetCoordinates j) := by
  have hhead := (splitHeadCoordinates_measurePreserving 5).symm (splitHeadCoordinates 5)
  have hswap := volume_measurePreserving_piCongrLeft (fun _ : Fin 6 => ℝ)
    (Equiv.swap 0 (Fin.natAdd 3 j))
  have hblocks := finBlockMeasurableCoordinates_measurePreserving 3 3
  have hprod := (MeasurePreserving.id (volume : Measure (Fin 3 → ℝ))).prod
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) j)
  have hassoc := (measurePreserving_prodAssoc (volume : Measure (Fin 3 → ℝ))
    (volume : Measure ℝ) (volume : Measure (Fin 2 → ℝ))).symm MeasurableEquiv.prodAssoc
  exact hassoc.comp (hprod.comp (hblocks.comp (hswap.comp hhead)))

theorem threeDimensionalTargetCoordinates_apply (j : Fin 3)
    (w : (Fin 5 → ℝ) × ℝ) :
    let q := swapControlMeasurableCoordinates 5 (Fin.natAdd 3 j) ((splitHeadCoordinates 5).symm w)
    threeDimensionalTargetCoordinates j w =
      (((fun a => q (Fin.castAdd 3 a)),q (Fin.natAdd 3 j)),
        fun k => q (Fin.natAdd 3 (j.succAbove k))) := rfl

theorem selected_target_control_recovery (n : ℕ)
    (G : (Fin (n+1) → ℝ) ≃L[ℝ] (Fin (n+1) → ℝ))
    (j : Fin (n+1)) (z : (Fin n → ℝ) × ℝ) (h : ℝ) :
    swapControlMeasurableCoordinates n j ((splitHeadCoordinates n).symm
      ((selectedEndpointCoordinates n G j z).1,h)) =
      Function.update (G ((splitFirstLinearCoordinates n).symm z)) j h := by
  classical
  let x := G ((splitFirstLinearCoordinates n).symm z)
  let e := Equiv.swap (0 : Fin (n+1)) j
  let q : Fin (n+1) → ℝ := fun i => x (e i)
  have hcons : Fin.cons h (Fin.tail q) = Function.update q 0 h := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [Fin.succ_ne_zero, Fin.tail]
  rw [splitHeadCoordinates_symm_apply]
  have hm (v : Fin (n+1) → ℝ) : swapControlMeasurableCoordinates n j v = v ∘ e := by
    ext i
    exact swapControlMeasurableCoordinates_apply n j i v
  rw [hm]
  change (fun i => (Fin.cons h (Fin.tail q)) (e i)) = Function.update x j h
  rw [hcons]
  change Function.update q 0 h ∘ e = _
  rw [Function.update_comp_equiv]
  have hq : q ∘ e = x := by ext i; simp [q,e]
  have he : e.symm 0 = j := e.symm_apply_eq.mpr (Equiv.swap_apply_right 0 j).symm
  rw [hq,he]

theorem threeDimensionalTargetCoordinates_selected_endpoint (j : Fin 3)
    (G : (Fin 6 → ℝ) ≃L[ℝ] (Fin 6 → ℝ)) (z : (Fin 5 → ℝ) × ℝ) (h : ℝ) :
    threeDimensionalTargetCoordinates j
        ((selectedEndpointCoordinates 5 G (Fin.natAdd 3 j) z).1,h) =
      (((fun a => G ((splitFirstLinearCoordinates 5).symm z) (Fin.castAdd 3 a)),h),
        fun k => G ((splitFirstLinearCoordinates 5).symm z) (Fin.natAdd 3 (j.succAbove k))) := by
  rw [threeDimensionalTargetCoordinates_apply]
  rw [selected_target_control_recovery]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext a
    change Function.update (G ((splitFirstLinearCoordinates 5).symm z)) (Fin.natAdd 3 j) h
      (Fin.castAdd 3 a) = G ((splitFirstLinearCoordinates 5).symm z) (Fin.castAdd 3 a)
    have hne : Fin.castAdd 3 a ≠ Fin.natAdd 3 j := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
    rw [Function.update_of_ne hne]
  · simp
  · funext k
    change Function.update (G ((splitFirstLinearCoordinates 5).symm z)) (Fin.natAdd 3 j) h
      (Fin.natAdd 3 (j.succAbove k)) = G ((splitFirstLinearCoordinates 5).symm z)
        (Fin.natAdd 3 (j.succAbove k))
    have hne : Fin.natAdd 3 (j.succAbove k) ≠ Fin.natAdd 3 j := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Nat.add_left_cancel_iff] at hv
      exact Fin.succAbove_ne j k (Fin.ext hv)
    rw [Function.update_of_ne hne]

noncomputable def threeDimensionalLiftedTarget (j : Fin 3)
    (U : Set ((Fin 3 → ℝ) × ℝ)) : Set ((Fin 5 → ℝ) × ℝ) :=
  (threeDimensionalTargetCoordinates j) ⁻¹' (U ×ˢ Set.Icc (-1 : Fin 2 → ℝ) 1)

theorem threeDimensionalLiftedTarget_measurable (j : Fin 3)
    (U : Set ((Fin 3 → ℝ) × ℝ)) (hU : MeasurableSet U) :
    MeasurableSet (threeDimensionalLiftedTarget j U) :=
  (threeDimensionalTargetCoordinates j).measurable (hU.prod measurableSet_Icc)

theorem threeDimensionalLiftedTarget_contains_selected_endpoint
    (A Ai B : Matrix (Fin 3) (Fin 3) ℝ) (hA : A * Ai = 1) (j : Fin 3)
    (z : (Fin 5 → ℝ) × ℝ) (h : ℝ) (U : Set ((Fin 3 → ℝ) × ℝ))
    (hphysical : ((fun a => fullLinearEndpointCoordinates A Ai B hA
        ((splitFirstLinearCoordinates 5).symm z) (Fin.castAdd 3 a)),h) ∈ U)
    (hbox : ∀ i, |(splitFirstLinearCoordinates 5).symm z i| ≤ 1) :
    ((selectedEndpointCoordinates 5 (fullLinearEndpointCoordinates A Ai B hA)
      (Fin.natAdd 3 j) z).1,h) ∈ threeDimensionalLiftedTarget j U := by
  change threeDimensionalTargetCoordinates j
    ((selectedEndpointCoordinates 5 (fullLinearEndpointCoordinates A Ai B hA)
      (Fin.natAdd 3 j) z).1,h) ∈ U ×ˢ Set.Icc (-1 : Fin 2 → ℝ) 1
  rw [threeDimensionalTargetCoordinates_selected_endpoint]
  refine ⟨hphysical, ?_⟩
  have hu (k : Fin 2) : |fullLinearEndpointCoordinates A Ai B hA
      ((splitFirstLinearCoordinates 5).symm z) (Fin.natAdd 3 (j.succAbove k))| ≤ 1 := by
    rw [fullLinearEndpointCoordinates_apply (m := 3) A Ai B hA,
      Fin.append_right]
    exact hbox _
  exact ⟨fun k => (abs_le.mp (hu k)).1,fun k => (abs_le.mp (hu k)).2⟩

/-- Lifting a physical four-dimensional target costs only the fixed
volume of the two unused unit controls. -/
theorem threeDimensionalTargetCoordinates_preimage_volume (j : Fin 3)
    (U : Set ((Fin 3 → ℝ) × ℝ)) (hU : MeasurableSet U) :
    volume ((threeDimensionalTargetCoordinates j) ⁻¹'
        (U ×ˢ Set.Icc (-1 : Fin 2 → ℝ) 1)) = 4 * volume U := by
  have hb : MeasurableSet (Set.Icc (-1 : Fin 2 → ℝ) 1) := measurableSet_Icc
  rw [(threeDimensionalTargetCoordinates_measurePreserving j).measure_preimage
    (hU.prod hb).nullMeasurableSet]
  change (volume.prod volume) (U ×ˢ Set.Icc (-1 : Fin 2 → ℝ) 1) = _
  rw [Measure.prod_prod]
  have hc : volume (Set.Icc (-1 : Fin 2 → ℝ) 1) = (4 : ENNReal) := by
    rw [Real.volume_Icc_pi]
    norm_num
  rw [hc, mul_comm]

theorem threeDimensionalLiftedTarget_volume (j : Fin 3)
    (U : Set ((Fin 3 → ℝ) × ℝ)) (hU : MeasurableSet U) :
    volume (threeDimensionalLiftedTarget j U) = 4 * volume U :=
  threeDimensionalTargetCoordinates_preimage_volume j U hU

end Submission.Lib.K4PolynomialNorming

