import Submission.Lib.K4RepresentativeAssembly.WitnessAssembly

/-!
Static tables of occupied anchor bins and their representatives. Only occupied bins
are retained, so the table has at most twice as many labels as the old source family.
The compatibility list of an old witness uses the fixed integer neighbors of its
at most two bins.
-/

namespace Submission.Obl.k4_matched_pair_representative_realization

open Submission.Lib.K4RepresentativeAssembly

variable {m J d : ℕ}

/-- Labels are frame/bin pairs supplied by an eligible original equation. -/
noncomputable def occupiedBins (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (eligible : Fin m → Prop) :
    Finset (Fin J × (Fin d → ℤ)) := by
  classical
  exact Finset.univ.biUnion fun s => if eligible s then (bins s).image (frame s, ·) else ∅

lemma mem_occupiedBins_iff (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (eligible : Fin m → Prop)
    (b : Fin J × (Fin d → ℤ)) :
    b ∈ occupiedBins frame bins eligible ↔
      ∃ s, eligible s ∧ frame s = b.1 ∧ b.2 ∈ bins s := by
  classical
  simp only [occupiedBins, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs⟩
    by_cases he : eligible s
    · rw [if_pos he] at hs
      obtain ⟨β, hβ, hb⟩ := Finset.mem_image.mp hs
      exact ⟨s, he, congrArg Prod.fst hb, by simpa only [← hb] using hβ⟩
    · simpa [he] using hs
  · rintro ⟨s, he, hf, hb⟩
    refine ⟨s, ?_⟩
    rw [if_pos he]
    exact Finset.mem_image.mpr ⟨b.2, hb, by ext <;> simp [hf]⟩

lemma card_occupiedBins_le (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (eligible : Fin m → Prop)
    (hbins : ∀ s, (bins s).card ≤ 2) :
    (occupiedBins frame bins eligible).card ≤ 2 * m := by
  classical
  calc _ ≤ ∑ s : Fin m, (if eligible s then (bins s).image (frame s, ·) else ∅).card :=
         Finset.card_biUnion_le
       _ ≤ ∑ _s : Fin m, 2 := by
         apply Finset.sum_le_sum
         intro s _
         split_ifs
         · exact Finset.card_image_le.trans (hbins s)
         · simp
       _ = 2 * m := by simp [mul_comm]

/-- Choose a representative from the original equations for each occupied bin. -/
noncomputable def binRepresentative (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (eligible : Fin m → Prop)
    (b : ↥(occupiedBins frame bins eligible)) : Fin m :=
  Classical.choose ((mem_occupiedBins_iff frame bins eligible b.val).mp b.property)

lemma binRepresentative_spec (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (eligible : Fin m → Prop)
    (b : ↥(occupiedBins frame bins eligible)) :
    eligible (binRepresentative frame bins eligible b) ∧
      frame (binRepresentative frame bins eligible b) = b.val.1 ∧
      b.val.2 ∈ bins (binRepresentative frame bins eligible b) :=
  Classical.choose_spec ((mem_occupiedBins_iff frame bins eligible b.val).mp b.property)

/-- The integer bins at coordinatewise distance at most one from an anchor bin. -/
noncomputable def neighboringBins (β : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Finset.Icc (β i - 1) (β i + 1)

lemma mem_neighboringBins_iff (β β' : Fin d → ℤ) :
    β' ∈ neighboringBins β ↔ ∀ i, |β' i - β i| ≤ 1 := by
  simp only [neighboringBins, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · intro h i
    have := h i
    rw [abs_le]
    omega
  · intro h i
    have := abs_le.mp (h i)
    omega

lemma card_neighboringBins (β : Fin d → ℤ) : (neighboringBins β).card = 3 ^ d := by
  have hc (i : Fin d) : (Finset.Icc (β i - 1) (β i + 1)).card = 3 := by
    rw [Int.card_Icc]
    omega
  simp only [neighboringBins, Fintype.card_piFinset, hc]
  simp

/-- The possible frame/bin labels compatible with an old witness equation. -/
noncomputable def witnessBins (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (s : Fin m) :
    Finset (Fin J × (Fin d → ℤ)) := by
  classical
  exact (bins s).biUnion fun β => (neighboringBins β).image (frame s, ·)

lemma mem_witnessBins_iff (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (s : Fin m) (b : Fin J × (Fin d → ℤ)) :
    b ∈ witnessBins frame bins s ↔
      frame s = b.1 ∧ ∃ β ∈ bins s, ∀ i, |b.2 i - β i| ≤ 1 := by
  classical
  simp only [witnessBins, Finset.mem_biUnion]
  constructor
  · rintro ⟨β, hβ, hb⟩
    obtain ⟨β', hβ', hb⟩ := Finset.mem_image.mp hb
    refine ⟨congrArg Prod.fst hb, β, hβ, ?_⟩
    have hval : β' = b.2 := congrArg Prod.snd hb
    exact (mem_neighboringBins_iff β b.2).mp (hval ▸ hβ')
  · rintro ⟨hf, β, hβ, hnear⟩
    refine ⟨β, hβ, Finset.mem_image.mpr ⟨b.2, (mem_neighboringBins_iff β b.2).mpr hnear, ?_⟩⟩
    exact Prod.ext hf rfl

lemma card_witnessBins_le (frame : Fin m → Fin J)
    (bins : Fin m → Finset (Fin d → ℤ)) (s : Fin m) :
    (witnessBins frame bins s).card ≤ (bins s).card * 3 ^ d := by
  classical
  calc _ ≤ ∑ β ∈ bins s, ((neighboringBins β).image (frame s, ·)).card :=
         Finset.card_biUnion_le
       _ ≤ ∑ _β ∈ bins s, 3 ^ d :=
         Finset.sum_le_sum fun β _ => Finset.card_image_le.trans_eq (card_neighboringBins β)
       _ = _ := by simp

/-- Restrict the witness's possible frame/bin pairs to the finite occupied table. -/
noncomputable def binCompatibility (labels : Finset (Fin J × (Fin d → ℤ)))
    (frame : Fin m → Fin J) (bins : Fin m → Finset (Fin d → ℤ)) (s : Fin m) :
    Finset ↥labels := by
  classical
  exact Finset.univ.filter fun b => b.val ∈ witnessBins frame bins s

lemma mem_binCompatibility_iff (labels : Finset (Fin J × (Fin d → ℤ)))
    (frame : Fin m → Fin J) (bins : Fin m → Finset (Fin d → ℤ))
    (s : Fin m) (b : ↥labels) :
    b ∈ binCompatibility labels frame bins s ↔
      frame s = b.val.1 ∧ ∃ β ∈ bins s, ∀ i, |b.val.2 i - β i| ≤ 1 := by
  classical
  simp only [binCompatibility, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_witnessBins_iff]

lemma card_binCompatibility_le (labels : Finset (Fin J × (Fin d → ℤ)))
    (frame : Fin m → Fin J) (bins : Fin m → Finset (Fin d → ℤ)) (s : Fin m) :
    (binCompatibility labels frame bins s).card ≤ (bins s).card * 3 ^ d := by
  classical
  let C := binCompatibility labels frame bins s
  have hs : C.image (fun b => b.val) ⊆ witnessBins frame bins s := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp ha).2
  calc C.card = (C.image (fun b => b.val)).card :=
         (Finset.card_image_of_injective C Subtype.val_injective).symm
       _ ≤ (witnessBins frame bins s).card := Finset.card_le_card hs
       _ ≤ _ := card_witnessBins_le frame bins s

/-- The observation list is the union of the fixed compatibility lists of the old
witnesses and has only a constant multiple of the old cardinality. -/
lemma card_composed_bin_list_le (labels : Finset (Fin J × (Fin d → ℤ)))
    (frame : Fin m → Fin J) (bins : Fin m → Finset (Fin d → ℤ))
    (hbins : ∀ s, (bins s).card ≤ 2) (L : Finset (Fin m)) {κ : ℝ}
    (hL : (L.card : ℝ) ≤ κ) :
    ((composedList L (binCompatibility labels frame bins)).card : ℝ) ≤
      (2 * (3 : ℝ) ^ d) * κ := by
  classical
  have hc (s : Fin m) : ((binCompatibility labels frame bins s).card : ℝ) ≤
      2 * (3 : ℝ) ^ d := by
    exact_mod_cast (card_binCompatibility_le labels frame bins s).trans
      (Nat.mul_le_mul_right (3 ^ d) (hbins s))
  calc _ ≤ (L.card : ℝ) * (2 * (3 : ℝ) ^ d) :=
         card_composedList_le L _ (fun s _ => hc s)
       _ ≤ κ * (2 * (3 : ℝ) ^ d) :=
         mul_le_mul_of_nonneg_right hL (by positivity)
       _ = _ := mul_comm _ _

end Submission.Obl.k4_matched_pair_representative_realization
