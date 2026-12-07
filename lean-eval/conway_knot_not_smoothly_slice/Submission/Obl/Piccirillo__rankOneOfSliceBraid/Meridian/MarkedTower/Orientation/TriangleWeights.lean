-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/TriangleWeights.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/TriangleWeights.lean.
-- Adapted from LOT o011, branch x0328, 712cc4e, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/TriangleWeights.lean.
import ChallengeDeps
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.OrthantSection

/-! Simultaneous barycentric coordinates on a pair of physical triangles. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function LeanEval.KnotTheory

noncomputable section
variable {A B I : Type*} [Fintype A] [Fintype B]

/-- Sum one sheet's coordinates. -/
def massRow (j : A → I) : (I → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj (j i)

/-- Evaluate one sheet at its physical vertices. -/
def positionRow (j : A → I) (p : A → R3) : (I → ℝ) →ₗ[ℝ] R3 :=
  ∑ i, (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) (j i)).smulRight (p i)

theorem massRow_apply (j : A → I) (w : I → ℝ) : massRow j w = ∑ i, w (j i) := by
  simp [massRow]

theorem positionRow_apply (j : A → I) (p : A → R3) (w : I → ℝ) :
    positionRow j p w = ∑ i, w (j i) • p i := by simp [positionRow]

/-- Two mass rows and the three physical coordinate equalities. -/
def meetingMap (p : A → R3) (q : B → R3) : ((A ⊕ B) → ℝ) →ₗ[ℝ] (ℝ × ℝ) × R3 :=
  ((massRow Sum.inl).prod (massRow Sum.inr)).prod (positionRow Sum.inl p - positionRow Sum.inr q)

abbrev meetingWeights (p : A → R3) (q : B → R3) : Set ((A ⊕ B) → ℝ) :=
  feasible (meetingMap p q) ((1,1),0)

theorem meeting_iff {p : A → R3} {q : B → R3} {w : (A ⊕ B) → ℝ} :
    w ∈ meetingWeights p q ↔ (∑ i, w (.inl i) = 1) ∧ (∑ j, w (.inr j) = 1) ∧
      positionRow Sum.inl p w = positionRow Sum.inr q w ∧ ∀ k, 0 ≤ w k := by
  change (((massRow Sum.inl w, massRow Sum.inr w),positionRow Sum.inl p w - positionRow Sum.inr q w) =
    ((1,1),0) ∧ _) ↔ _
  simp only [Prod.mk.injEq,sub_eq_zero,massRow_apply,and_assoc]

private theorem sum_on_support {V G : Type*} [Fintype V] [AddCommMonoid G]
    (S : Finset V) (f : V → G) (outside : ∀ k ∉ S, f k = 0) : ∑ k : S, f k.val = ∑ k, f k := by
  rw [Finset.sum_coe_sort]
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => outside i hi)

/-- Equal convex combinations with disjoint supports are incompatible with
affine independence of the union of their support vertices. -/
private theorem no_independent_balance {V : Type*} [Fintype V] (S : Finset V) (p : V → R3)
    (ind : AffineIndependent ℝ (fun k : S => p k.val)) (a b : V → ℝ)
    (sa : ∑ k, a k = 1) (sb : ∑ k, b k = 1) (sep : ∀ k, a k = 0 ∨ b k = 0)
    (off : ∀ k ∉ S, a k = 0 ∧ b k = 0)
    (meet : ∑ k, a k • p k = ∑ k, b k • p k) : False := by
  have wa := (sum_on_support S a (fun k h => (off k h).1)).trans sa
  have wb := (sum_on_support S b (fun k h => (off k h).2)).trans sb
  have eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp ind
    (fun k : S => a k.val) (fun k : S => b k.val) wa wb (by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ wa,
        Finset.affineCombination_eq_linear_combination _ _ _ wb]
      exact (sum_on_support S (fun k => a k • p k) (fun k h => by rw [(off k h).1,zero_smul])).trans
        (meet.trans (sum_on_support S (fun k => b k • p k) (fun k h => by rw [(off k h).2,zero_smul])).symm))
  have zero (k : S) : a k.val = 0 := (sep k.val).elim id (fun h => (congrFun eq k).trans h)
  simp [zero] at wa

theorem meeting_segment {p : A → R3} {q : B → R3} (ca : Fintype.card A = 3) (cb : Fintype.card B = 3)
    (gen : ∀ S : Finset (A ⊕ B), S.card ≤ 4 → AffineIndependent ℝ (fun k : S => Sum.elim p q k.val))
    (meets : (meetingWeights p q).Nonempty) :
    ∃ (x y : (A ⊕ B) → ℝ) (i j : A ⊕ B), x ≠ y ∧ i ≠ j ∧ meetingWeights p q = segment ℝ x y ∧
      (∀ k, x k = 0 ↔ k = i) ∧ (∀ k, y k = 0 ↔ k = j) ∧
      ∀ w ∈ openSegment ℝ x y, ∀ k, 0 < w k := by
  classical
  apply regular_section_segment _ _ meets
  · intro v hv
    have left := congrArg (fun k : (ℝ × ℝ) × R3 => k.1.1) hv
    have right := congrArg (fun k : (ℝ × ℝ) × R3 => k.1.2) hv
    change massRow Sum.inl v = 0 at left
    change massRow Sum.inr v = 0 at right
    rw [Fintype.sum_sum_type,← massRow_apply,← massRow_apply,left,right,zero_add]
  · by_contra! h
    have inj : Injective (meetingMap p q) := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr h)
    have dim := LinearMap.finrank_le_finrank_of_injective inj
    simp [Module.finrank_prod,ca,cb,R3] at dim
  · intro w hw i j zi zj
    by_contra diff
    let S := (Finset.univ.erase i).erase j
    have small : S.card ≤ 4 := by
      have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm diff,Finset.mem_univ _⟩
      dsimp only [S]
      rw [Finset.card_erase_of_mem hj,Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [ca,cb]
    let a : A ⊕ B → ℝ := Sum.elim (fun k => w (.inl k)) (fun _ => 0)
    let b : A ⊕ B → ℝ := Sum.elim (fun _ => 0) (fun k => w (.inr k))
    obtain ⟨sa,sb,eq,_⟩ := meeting_iff.mp hw
    apply no_independent_balance S (Sum.elim p q) (gen S small) a b
    · simpa [a,Fintype.sum_sum_type] using sa
    · simpa [b,Fintype.sum_sum_type] using sb
    · rintro (k|k) <;> simp [a,b]
    · intro k hk
      have either : k = i ∨ k = j := by
        by_contra! h
        exact hk (by simp [S,h.1,h.2])
      have zero : w k = 0 := either.elim (fun h => h ▸ zi) (fun h => h ▸ zj)
      cases k <;> simp_all [a,b]
    · simpa only [a,b,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,zero_smul,
        Finset.sum_const_zero,add_zero,zero_add,positionRow_apply] using eq

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets
