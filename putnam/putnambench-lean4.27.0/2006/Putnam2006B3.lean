import Mathlib

abbrev putnam_2006_b3_solution : ℕ → ℕ := fun n => (Nat.choose n 2) + 1

namespace Putnam2006B3

open Finset Set
open scoped BigOperators
noncomputable section

abbrev Pt := Fin 2 → ℝ

def lineHeight (m b : ℝ) (p : Pt) : ℝ := m * p 0 + b

def aboveLine (m b : ℝ) (p : Pt) : Prop := p 1 > lineHeight m b p

def belowLine (m b : ℝ) (p : Pt) : Prop := p 1 < lineHeight m b p

def lineLinear (m : ℝ) : Pt →ₗ[ℝ] ℝ where
  toFun p := p 1 - m * p 0
  map_add' p q := by
    simp [Pi.add_apply]
    ring
  map_smul' c p := by
    simp
    ring

lemma aboveLine_iff_lineLinear {m b : ℝ} {p : Pt} :
    aboveLine m b p ↔ b < lineLinear m p := by
  simp [aboveLine, lineHeight, lineLinear]
  constructor <;> intro h <;> linarith

lemma belowLine_iff_lineLinear {m b : ℝ} {p : Pt} :
    belowLine m b p ↔ lineLinear m p < b := by
  simp [belowLine, lineHeight, lineLinear]
  constructor <;> intro h <;> linarith

lemma not_belowLine_of_aboveLine {m b : ℝ} {p : Pt}
    (hp : aboveLine m b p) : ¬ belowLine m b p := by
  rw [aboveLine_iff_lineLinear] at hp
  rw [belowLine_iff_lineLinear]
  linarith

lemma not_aboveLine_of_belowLine {m b : ℝ} {p : Pt}
    (hp : belowLine m b p) : ¬ aboveLine m b p := by
  rw [belowLine_iff_lineLinear] at hp
  rw [aboveLine_iff_lineLinear]
  linarith

lemma convexHull_aboveLine_subset {m b : ℝ} {A : Set Pt}
    (hA : A ⊆ {p | aboveLine m b p}) :
    convexHull ℝ A ⊆ {p | aboveLine m b p} := by
  have hA' : A ⊆ {p : Pt | b < lineLinear m p} := by
    intro p hp
    exact aboveLine_iff_lineLinear.mp (hA hp)
  rw [show {p : Pt | aboveLine m b p} = {p | b < lineLinear m p} by
    ext p; exact aboveLine_iff_lineLinear]
  exact convexHull_min hA' ((convex_halfSpace_gt (LinearMap.isLinear (lineLinear m)) b))

lemma convexHull_belowLine_subset {m b : ℝ} {A : Set Pt}
    (hA : A ⊆ {p | belowLine m b p}) :
    convexHull ℝ A ⊆ {p | belowLine m b p} := by
  have hA' : A ⊆ {p : Pt | lineLinear m p < b} := by
    intro p hp
    exact belowLine_iff_lineLinear.mp (hA hp)
  rw [show {p : Pt | belowLine m b p} = {p | lineLinear m p < b} by
    ext p; exact belowLine_iff_lineLinear]
  exact convexHull_min hA' ((convex_halfSpace_lt (LinearMap.isLinear (lineLinear m)) b))

lemma convexHull_above_disjoint_below {m b : ℝ} {A B : Set Pt}
    (hA : A ⊆ {p | aboveLine m b p}) (hB : B ⊆ {p | belowLine m b p}) :
    ¬ (convexHull ℝ A ∩ convexHull ℝ B).Nonempty := by
  rintro ⟨p, hpA, hpB⟩
  have hpAbove := convexHull_aboveLine_subset hA hpA
  have hpBelow := convexHull_belowLine_subset hB hpB
  change aboveLine m b p at hpAbove
  change belowLine m b p at hpBelow
  rw [aboveLine_iff_lineLinear] at hpAbove
  rw [belowLine_iff_lineLinear] at hpBelow
  linarith

lemma convexHull_below_disjoint_above {m b : ℝ} {A B : Set Pt}
    (hA : A ⊆ {p | belowLine m b p}) (hB : B ⊆ {p | aboveLine m b p}) :
    ¬ (convexHull ℝ A ∩ convexHull ℝ B).Nonempty := by
  simpa [Set.inter_comm] using
    (convexHull_above_disjoint_below (m := m) (b := b) (A := B) (B := A) hB hA)

def lineAvoids (S : Finset Pt) (m b : ℝ) : Prop :=
  ∀ p ∈ S, aboveLine m b p ∨ belowLine m b p

noncomputable def sameSideSet (S : Finset Pt) (p0 : Pt) (m b : ℝ) : Finset (S.erase p0) := by
  classical
  exact Finset.univ.filter fun p : S.erase p0 =>
    (aboveLine m b p ∧ aboveLine m b p0) ∨
      (belowLine m b p ∧ belowLine m b p0)

lemma mem_sameSideSet {S : Finset Pt} {p0 : Pt} {m b : ℝ} {p : S.erase p0} :
    p ∈ sameSideSet S p0 m b ↔
      (aboveLine m b p ∧ aboveLine m b p0) ∨
        (belowLine m b p ∧ belowLine m b p0) := by
  simp [sameSideSet]

noncomputable def normalizedCutFamily (S : Finset Pt) (p0 : Pt) : Finset (Finset (S.erase p0)) := by
  classical
  exact Finset.univ.filter fun T =>
    ∃ m b : ℝ, lineAvoids S m b ∧ T = sameSideSet S p0 m b

noncomputable def partitionTrace (S : Finset Pt) (p0 : Pt) (AB : Finset (Finset Pt)) :
    Finset (S.erase p0) := by
  classical
  exact Finset.univ.filter fun p : S.erase p0 =>
    ∃ A ∈ AB, p0 ∈ A ∧ p.1 ∈ A

lemma mem_partitionTrace {S : Finset Pt} {p0 : Pt} {AB : Finset (Finset Pt)}
    {p : S.erase p0} :
    p ∈ partitionTrace S p0 AB ↔ ∃ A ∈ AB, p0 ∈ A ∧ p.1 ∈ A := by
  simp [partitionTrace]

noncomputable def partitionTracePoints (S : Finset Pt) (p0 : Pt)
    (AB : Finset (Finset Pt)) : Finset Pt :=
  (partitionTrace S p0 AB).image Subtype.val

lemma partition_pair_eq_of_card_two {AB : Finset (Finset Pt)} {A B : Finset Pt}
    (hcard : AB.card = 2) (hA : A ∈ AB) (hB : B ∈ AB) (hABne : A ≠ B) :
    AB = {A, B} := by
  have hpair_sub : ({A, B} : Finset (Finset Pt)) ⊆ AB := by
    intro C hC
    rw [Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact hA
    · exact hB
  exact (Finset.eq_of_subset_of_card_le hpair_sub (by simp [hcard, Finset.card_pair hABne])).symm

lemma side_complement_of_partition {S A B : Finset Pt}
    (hunion : A ∪ B = S) (hinter : A ∩ B = ∅) :
    B = S \ A := by
  ext p
  constructor
  · intro hpB
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · have : p ∈ A ∪ B := Finset.mem_union_right A hpB
      simpa [hunion] using this
    · intro hpA
      have : p ∈ A ∩ B := Finset.mem_inter.mpr ⟨hpA, hpB⟩
      simp [hinter] at this
  · intro hp
    have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
    have hpNotA : p ∉ A := (Finset.mem_sdiff.mp hp).2
    have hpUnion : p ∈ A ∪ B := by simpa [hunion] using hpS
    rcases Finset.mem_union.mp hpUnion with hpA | hpB
    · exact False.elim (hpNotA hpA)
    · exact hpB

lemma normalizedCutFamily_not_shatters_three (S : Finset Pt) {p0 : Pt} (hp0 : p0 ∈ S)
    {U : Finset (S.erase p0)} (hUcard : U.card = 3) :
    ¬ (normalizedCutFamily S p0).Shatters U := by
  classical
  intro hshatter
  let f : Option U → Pt
    | none => p0
    | some u => u.1.1
  have hcardOpt : Fintype.card (Option U) = 2 + 2 := by
    simp [hUcard]
  have hdep : ¬ AffineIndependent ℝ f := by
    rw [← finrank_vectorSpan_le_iff_not_affineIndependent ℝ f (n := 2) hcardOpt]
    simpa [Module.finrank_fin_fun] using
      (Submodule.finrank_le (vectorSpan ℝ (Set.range f)))
  obtain ⟨I, hradon⟩ := Convex.radon_partition (𝕜 := ℝ) (E := Pt) hdep
  let target : Finset (S.erase p0) :=
    U.filter fun u =>
      if hu : u ∈ U then
        if (none : Option U) ∈ I then (some (⟨u, hu⟩ : U) ∈ I)
        else (some (⟨u, hu⟩ : U) ∉ I)
      else False
  have htarget_sub : target ⊆ U := by
    intro u hu
    exact (Finset.mem_filter.mp hu).1
  obtain ⟨T, hTfam, hUT⟩ := hshatter htarget_sub
  rw [normalizedCutFamily] at hTfam
  rcases Finset.mem_filter.mp hTfam with ⟨-, m, b, havoid, hT_eq⟩
  have hUTmem (u : U) : (u : S.erase p0) ∈ T ↔ (u : S.erase p0) ∈ target := by
    have h := congrArg (fun X : Finset (S.erase p0) => (u : S.erase p0) ∈ X) hUT
    simpa [target, u.2] using h
  have htarget_mem_iff (u : U) :
      (u : S.erase p0) ∈ target ↔
        (if (none : Option U) ∈ I then (some u ∈ I) else (some u ∉ I)) := by
    simp [target, u.2]
  have above_of_mem_T_of_p0_above (h0 : aboveLine m b p0) (u : U)
      (huT : (u : S.erase p0) ∈ T) : aboveLine m b u.1.1 := by
    have hsame : (u : S.erase p0) ∈ sameSideSet S p0 m b := by simpa [hT_eq] using huT
    rcases mem_sameSideSet.mp hsame with h | h
    · exact h.1
    · exact False.elim ((not_belowLine_of_aboveLine h0) h.2)
  have below_of_not_mem_T_of_p0_above (h0 : aboveLine m b p0) (u : U)
      (huT : (u : S.erase p0) ∉ T) : belowLine m b u.1.1 := by
    have huS : u.1.1 ∈ S := (Finset.mem_erase.mp u.1.2).2
    rcases havoid u.1.1 huS with huAbove | huBelow
    · have hsame : (u : S.erase p0) ∈ sameSideSet S p0 m b :=
        mem_sameSideSet.mpr (Or.inl ⟨huAbove, h0⟩)
      have : (u : S.erase p0) ∈ T := by simpa [hT_eq] using hsame
      exact False.elim (huT this)
    · exact huBelow
  have below_of_mem_T_of_p0_below (h0 : belowLine m b p0) (u : U)
      (huT : (u : S.erase p0) ∈ T) : belowLine m b u.1.1 := by
    have hsame : (u : S.erase p0) ∈ sameSideSet S p0 m b := by simpa [hT_eq] using huT
    rcases mem_sameSideSet.mp hsame with h | h
    · exact False.elim ((not_aboveLine_of_belowLine h0) h.2)
    · exact h.1
  have above_of_not_mem_T_of_p0_below (h0 : belowLine m b p0) (u : U)
      (huT : (u : S.erase p0) ∉ T) : aboveLine m b u.1.1 := by
    have huS : u.1.1 ∈ S := (Finset.mem_erase.mp u.1.2).2
    rcases havoid u.1.1 huS with huAbove | huBelow
    · exact huAbove
    · have hsame : (u : S.erase p0) ∈ sameSideSet S p0 m b :=
        mem_sameSideSet.mpr (Or.inr ⟨huBelow, h0⟩)
      have : (u : S.erase p0) ∈ T := by simpa [hT_eq] using hsame
      exact False.elim (huT this)
  have h0side := havoid p0 hp0
  rcases h0side with h0Above | h0Below
  · by_cases hnone : (none : Option U) ∈ I
    · have hIabove : f '' I ⊆ {p | aboveLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact h0Above
        | some u =>
            have huTarget : (u : S.erase p0) ∈ target := by
              rw [htarget_mem_iff]
              simp [hnone, hidx]
            exact above_of_mem_T_of_p0_above h0Above u ((hUTmem u).mpr huTarget)
      have hIcbelow : f '' Iᶜ ⊆ {p | belowLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact False.elim (hidx hnone)
        | some u =>
            have huNotT : (u : S.erase p0) ∉ T := by
              intro huT
              have huTarget := (hUTmem u).mp huT
              have hsome : some u ∈ I := by
                have := (htarget_mem_iff u).mp huTarget
                simpa [hnone] using this
              exact hidx hsome
            exact below_of_not_mem_T_of_p0_above h0Above u huNotT
      exact (convexHull_above_disjoint_below hIabove hIcbelow) hradon
    · have hIbelow : f '' I ⊆ {p | belowLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact False.elim (hnone hidx)
        | some u =>
            have huNotT : (u : S.erase p0) ∉ T := by
              intro huT
              have huTarget := (hUTmem u).mp huT
              have hnotSome : some u ∉ I := by
                have := (htarget_mem_iff u).mp huTarget
                simpa [hnone] using this
              exact hnotSome hidx
            exact below_of_not_mem_T_of_p0_above h0Above u huNotT
      have hIcabove : f '' Iᶜ ⊆ {p | aboveLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact h0Above
        | some u =>
            have huTarget : (u : S.erase p0) ∈ target := by
              have hnot : some u ∉ I := by
                simpa using hidx
              rw [htarget_mem_iff]
              simp [hnone, hnot]
            exact above_of_mem_T_of_p0_above h0Above u ((hUTmem u).mpr huTarget)
      exact (convexHull_below_disjoint_above hIbelow hIcabove) hradon
  · by_cases hnone : (none : Option U) ∈ I
    · have hIbelow : f '' I ⊆ {p | belowLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact h0Below
        | some u =>
            have huTarget : (u : S.erase p0) ∈ target := by
              rw [htarget_mem_iff]
              simp [hnone, hidx]
            exact below_of_mem_T_of_p0_below h0Below u ((hUTmem u).mpr huTarget)
      have hIcabove : f '' Iᶜ ⊆ {p | aboveLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact False.elim (hidx hnone)
        | some u =>
            have huNotT : (u : S.erase p0) ∉ T := by
              intro huT
              have huTarget := (hUTmem u).mp huT
              have hsome : some u ∈ I := by
                have := (htarget_mem_iff u).mp huTarget
                simpa [hnone] using this
              exact hidx hsome
            exact above_of_not_mem_T_of_p0_below h0Below u huNotT
      exact (convexHull_below_disjoint_above hIbelow hIcabove) hradon
    · have hIabove : f '' I ⊆ {p | aboveLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact False.elim (hnone hidx)
        | some u =>
            have huNotT : (u : S.erase p0) ∉ T := by
              intro huT
              have huTarget := (hUTmem u).mp huT
              have hnotSome : some u ∉ I := by
                have := (htarget_mem_iff u).mp huTarget
                simpa [hnone] using this
              exact hnotSome hidx
            exact above_of_not_mem_T_of_p0_below h0Below u huNotT
      have hIcbelow : f '' Iᶜ ⊆ {p | belowLine m b p} := by
        rintro y ⟨idx, hidx, rfl⟩
        cases idx with
        | none => exact h0Below
        | some u =>
            have huTarget : (u : S.erase p0) ∈ target := by
              have hnot : some u ∉ I := by
                simpa using hidx
              rw [htarget_mem_iff]
              simp [hnone, hnot]
            exact below_of_mem_T_of_p0_below h0Below u ((hUTmem u).mpr huTarget)
      exact (convexHull_above_disjoint_below hIabove hIcbelow) hradon

lemma normalizedCutFamily_card_le (S : Finset Pt) {p0 : Pt} (hp0 : p0 ∈ S) :
    (normalizedCutFamily S p0).card ≤
      1 + (S.erase p0).card + Nat.choose (S.erase p0).card 2 := by
  classical
  let F := normalizedCutFamily S p0
  let U0 : Finset (Finset (S.erase p0)) :=
    Finset.powersetCard 0 (Finset.univ : Finset (S.erase p0))
  let U1 : Finset (Finset (S.erase p0)) :=
    Finset.powersetCard 1 (Finset.univ : Finset (S.erase p0))
  let U2 : Finset (Finset (S.erase p0)) :=
    Finset.powersetCard 2 (Finset.univ : Finset (S.erase p0))
  have hshatterer_sub : F.shatterer ⊆ U0 ∪ U1 ∪ U2 := by
    intro T hT
    have hshat : F.Shatters T := Finset.mem_shatterer.mp hT
    have hTcard_le : T.card ≤ 2 := by
      by_contra hnot
      have h3 : 3 ≤ T.card := by omega
      rcases Finset.exists_subset_card_eq h3 with ⟨V, hVsub, hVcard⟩
      exact (normalizedCutFamily_not_shatters_three S hp0 hVcard)
        (Finset.Shatters.mono_right hVsub hshat)
    have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
    have hsubuniv : T ⊆ (Finset.univ : Finset (S.erase p0)) := by
      intro x hx
      exact Finset.mem_univ x
    rcases hcases with h0 | h1 | h2
    · have hmem0 : T ∈ U0 := by
        change T ∈ Finset.powersetCard 0 (Finset.univ : Finset (S.erase p0))
        rw [Finset.mem_powersetCard]
        exact ⟨hsubuniv, h0⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hmem0)))
    · have hmem1 : T ∈ U1 := by
        change T ∈ Finset.powersetCard 1 (Finset.univ : Finset (S.erase p0))
        rw [Finset.mem_powersetCard]
        exact ⟨hsubuniv, h1⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hmem1)))
    · have hmem2 : T ∈ U2 := by
        change T ∈ Finset.powersetCard 2 (Finset.univ : Finset (S.erase p0))
        rw [Finset.mem_powersetCard]
        exact ⟨hsubuniv, h2⟩
      exact Finset.mem_union.mpr (Or.inr hmem2)
  have hcard_union :
      (U0 ∪ U1 ∪ U2).card ≤ U0.card + U1.card + U2.card := by
    calc
      (U0 ∪ U1 ∪ U2).card ≤ (U0 ∪ U1).card + U2.card := Finset.card_union_le _ _
      _ ≤ (U0.card + U1.card) + U2.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) U2.card
      _ = U0.card + U1.card + U2.card := rfl
  calc
    F.card ≤ F.shatterer.card := Finset.card_le_card_shatterer F
    _ ≤ (U0 ∪ U1 ∪ U2).card := Finset.card_le_card hshatterer_sub
    _ ≤ U0.card + U1.card + U2.card := hcard_union
    _ = 1 + (S.erase p0).card + Nat.choose (S.erase p0).card 2 := by
      simp [U0, U1, U2, Nat.choose_one_right, add_assoc]

lemma normalizedCutFamily_card_le_solution (S : Finset Pt) {p0 : Pt} (hp0 : p0 ∈ S) :
    (normalizedCutFamily S p0).card ≤ Nat.choose S.card 2 + 1 := by
  have h := normalizedCutFamily_card_le S hp0
  have hcard : (S.erase p0).card + 1 = S.card := Finset.card_erase_add_one hp0
  calc
    (normalizedCutFamily S p0).card ≤
        1 + (S.erase p0).card + Nat.choose (S.erase p0).card 2 := h
    _ = Nat.choose S.card 2 + 1 := by
      rw [← hcard]
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      change 1 + (S.erase p0).card + Nat.choose (S.erase p0).card 2 =
        ((S.erase p0).card + Nat.choose (S.erase p0).card 2) + 1
      omega

def parabolaPoint (k : ℕ) : Pt := fun i =>
  if i = 0 then (k : ℝ) else (k : ℝ) ^ 2

lemma parabolaPoint_apply_zero (k : ℕ) : parabolaPoint k 0 = (k : ℝ) := by
  simp [parabolaPoint]

lemma parabolaPoint_apply_one (k : ℕ) : parabolaPoint k 1 = (k : ℝ) ^ 2 := by
  simp [parabolaPoint]

lemma parabolaPoint_injective : Function.Injective parabolaPoint := by
  intro a b h
  have hcoord : (a : ℝ) = (b : ℝ) := by
    simpa [parabolaPoint_apply_zero] using congr_fun h 0
  exact Nat.cast_injective hcoord

def parabolaSet (n : ℕ) : Finset Pt := (Finset.range n).image parabolaPoint

lemma card_parabolaSet (n : ℕ) : (parabolaSet n).card = n := by
  rw [parabolaSet, Finset.card_image_of_injective _ parabolaPoint_injective, Finset.card_range]

lemma mem_parabolaSet {n k : ℕ} : parabolaPoint k ∈ parabolaSet n ↔ k < n := by
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨l, hl, hleq⟩
    have hkl : l = k := parabolaPoint_injective hleq
    simpa [hkl] using Finset.mem_range.mp hl
  · intro hk
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩

def intervalIndices (i j : ℕ) : Finset ℕ := (Finset.range j).filter fun k => i ≤ k

def parabolaInterval (n i j : ℕ) : Finset Pt :=
  ((intervalIndices i j).filter fun k => k < n).image parabolaPoint

lemma mem_intervalIndices {i j k : ℕ} : k ∈ intervalIndices i j ↔ i ≤ k ∧ k < j := by
  simp [intervalIndices, and_comm]

lemma mem_parabolaInterval {n i j k : ℕ} :
    parabolaPoint k ∈ parabolaInterval n i j ↔ k < n ∧ i ≤ k ∧ k < j := by
  constructor
  · intro hk
    rcases Finset.mem_image.mp hk with ⟨l, hl, hleq⟩
    have hlk : l = k := parabolaPoint_injective hleq
    simp [mem_intervalIndices, hlk] at hl
    exact ⟨hl.2, hl.1.1, hl.1.2⟩
  · rintro ⟨hkn, hik, hkj⟩
    refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
    simp [mem_intervalIndices, hik, hkj, hkn]

lemma parabolaInterval_subset_parabolaSet (n i j : ℕ) :
    parabolaInterval n i j ⊆ parabolaSet n := by
  intro p hp
  rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
  simp [mem_intervalIndices] at hk
  exact mem_parabolaSet.mpr hk.2

def partitionFromSubset (S B : Finset Pt) : Finset (Finset Pt) := {B, S \ B}

lemma partitionFromSubset_card {S B : Finset Pt} (hBne : B.Nonempty) :
    (partitionFromSubset S B).card = 2 := by
  rw [partitionFromSubset]
  refine Finset.card_pair ?_
  rcases hBne with ⟨p, hpB⟩
  intro h
  have hpDiff : p ∈ S \ B := by
    rw [h] at hpB
    exact hpB
  exact (Finset.mem_sdiff.mp hpDiff).2 hpB

lemma partitionFromSubset_union {S B : Finset Pt} (hBsub : B ⊆ S) :
    B ∪ (S \ B) = S := by
  ext p
  constructor
  · intro hp
    rcases Finset.mem_union.mp hp with hpB | hpD
    · exact hBsub hpB
    · exact (Finset.mem_sdiff.mp hpD).1
  · intro hpS
    by_cases hpB : p ∈ B
    · exact Finset.mem_union_left _ hpB
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hpS, hpB⟩)

lemma partitionFromSubset_inter (S B : Finset Pt) : B ∩ (S \ B) = ∅ := by
  ext p
  simp

lemma linearPartition_eq_partitionFromTrace
    (IsLinearPartition : Finset Pt → Finset (Finset Pt) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    {S : Finset Pt} {AB : Finset (Finset Pt)} {p0 : Pt} (hp0 : p0 ∈ S)
    (hAB : IsLinearPartition S AB) :
    AB = partitionFromSubset S (insert p0 (partitionTracePoints S p0 AB)) := by
  classical
  rw [IsLinearPartition_def] at hAB
  rcases hAB with ⟨hcard, A, hA, B, hB, hABne, hunion, hinter, _⟩
  have hABeq : AB = {A, B} := partition_pair_eq_of_card_two hcard hA hB hABne
  have hAsub : A ⊆ S := by
    intro p hpA
    have : p ∈ A ∪ B := Finset.mem_union_left B hpA
    simpa [hunion] using this
  have hBsub : B ⊆ S := by
    intro p hpB
    have : p ∈ A ∪ B := Finset.mem_union_right A hpB
    simpa [hunion] using this
  have hnot_both {p : Pt} (hpA : p ∈ A) (hpB : p ∈ B) : False := by
    have : p ∈ A ∩ B := Finset.mem_inter.mpr ⟨hpA, hpB⟩
    simp [hinter] at this
  have hp0_union : p0 ∈ A ∪ B := by simpa [hunion] using hp0
  rcases Finset.mem_union.mp hp0_union with hp0A | hp0B
  · have hside : insert p0 (partitionTracePoints S p0 AB) = A := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_insert.mp hp with rfl | hpTrace
        · exact hp0A
        · rcases Finset.mem_image.mp hpTrace with ⟨x, hxTrace, rfl⟩
          rcases mem_partitionTrace.mp hxTrace with ⟨C, hC, hp0C, hxC⟩
          have hCpair : C = A ∨ C = B := by
            have : C ∈ ({A, B} : Finset (Finset Pt)) := by simpa [hABeq] using hC
            simpa using this
          rcases hCpair with rfl | rfl
          · exact hxC
          · exact False.elim (hnot_both hp0A hp0C)
      · intro hpA
        by_cases hp_eq : p = p0
        · subst p
          exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert.mpr (Or.inr ?_)
          have hpErase : p ∈ S.erase p0 := Finset.mem_erase.mpr ⟨hp_eq, hAsub hpA⟩
          refine Finset.mem_image.mpr ⟨⟨p, hpErase⟩, ?_, rfl⟩
          exact mem_partitionTrace.mpr ⟨A, hA, hp0A, hpA⟩
    have hBcomp : B = S \ A := side_complement_of_partition hunion hinter
    rw [partitionFromSubset, hside, hABeq, hBcomp]
  · have hside : insert p0 (partitionTracePoints S p0 AB) = B := by
      ext p
      constructor
      · intro hp
        rcases Finset.mem_insert.mp hp with rfl | hpTrace
        · exact hp0B
        · rcases Finset.mem_image.mp hpTrace with ⟨x, hxTrace, rfl⟩
          rcases mem_partitionTrace.mp hxTrace with ⟨C, hC, hp0C, hxC⟩
          have hCpair : C = A ∨ C = B := by
            have : C ∈ ({A, B} : Finset (Finset Pt)) := by simpa [hABeq] using hC
            simpa using this
          rcases hCpair with rfl | rfl
          · exact False.elim (hnot_both hp0C hp0B)
          · exact hxC
      · intro hpB
        by_cases hp_eq : p = p0
        · subst p
          exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert.mpr (Or.inr ?_)
          have hpErase : p ∈ S.erase p0 := Finset.mem_erase.mpr ⟨hp_eq, hBsub hpB⟩
          refine Finset.mem_image.mpr ⟨⟨p, hpErase⟩, ?_, rfl⟩
          exact mem_partitionTrace.mpr ⟨B, hB, hp0B, hpB⟩
    have hAcomp : A = S \ B := by
      rw [Finset.union_comm] at hunion
      rw [Finset.inter_comm] at hinter
      exact side_complement_of_partition hunion hinter
    rw [partitionFromSubset, hside, hABeq, hAcomp]
    ext C
    simp [or_comm]

lemma partitionTrace_mem_normalizedCutFamily
    (IsLinearPartition : Finset Pt → Finset (Finset Pt) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    {S : Finset Pt} {AB : Finset (Finset Pt)} {p0 : Pt} (hp0 : p0 ∈ S)
    (hAB : IsLinearPartition S AB) :
    partitionTrace S p0 AB ∈ normalizedCutFamily S p0 := by
  classical
  rw [IsLinearPartition_def] at hAB
  rcases hAB with
    ⟨hcard, A, hA, B, hB, hABne, hunion, hinter, m, b, hAabove, hBbelow⟩
  have hABeq : AB = {A, B} := partition_pair_eq_of_card_two hcard hA hB hABne
  have hnot_both {p : Pt} (hpA : p ∈ A) (hpB : p ∈ B) : False := by
    have : p ∈ A ∩ B := Finset.mem_inter.mpr ⟨hpA, hpB⟩
    simp [hinter] at this
  have havoid : lineAvoids S m b := by
    intro p hpS
    have hpUnion : p ∈ A ∪ B := by simpa [hunion] using hpS
    rcases Finset.mem_union.mp hpUnion with hpA | hpB
    · exact Or.inl (by simpa [aboveLine, lineHeight] using hAabove p hpA)
    · exact Or.inr (by simpa [belowLine, lineHeight] using hBbelow p hpB)
  rw [normalizedCutFamily]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, b, havoid, ?_⟩
  have hp0_union : p0 ∈ A ∪ B := by simpa [hunion] using hp0
  rcases Finset.mem_union.mp hp0_union with hp0A | hp0B
  · have hp0Above : aboveLine m b p0 := by
      simpa [aboveLine, lineHeight] using hAabove p0 hp0A
    ext x
    constructor
    · intro hx
      rw [mem_sameSideSet]
      rcases mem_partitionTrace.mp hx with ⟨C, hC, hp0C, hxC⟩
      have hCpair : C = A ∨ C = B := by
        have : C ∈ ({A, B} : Finset (Finset Pt)) := by simpa [hABeq] using hC
        simpa using this
      rcases hCpair with rfl | rfl
      · exact Or.inl ⟨by simpa [aboveLine, lineHeight] using hAabove x.1 hxC, hp0Above⟩
      · exact False.elim (hnot_both hp0A hp0C)
    · intro hx
      rw [mem_partitionTrace]
      rcases mem_sameSideSet.mp hx with hxSame | hxSame
      · refine ⟨A, hA, hp0A, ?_⟩
        have hxS : x.1 ∈ S := (Finset.mem_erase.mp x.2).2
        have hxUnion : x.1 ∈ A ∪ B := by simpa [hunion] using hxS
        rcases Finset.mem_union.mp hxUnion with hxA | hxB
        · exact hxA
        · have hxBelow : belowLine m b x.1 := by
            simpa [belowLine, lineHeight] using hBbelow x.1 hxB
          exact False.elim ((not_belowLine_of_aboveLine hxSame.1) hxBelow)
      · exact False.elim ((not_belowLine_of_aboveLine hp0Above) hxSame.2)
  · have hp0Below : belowLine m b p0 := by
      simpa [belowLine, lineHeight] using hBbelow p0 hp0B
    ext x
    constructor
    · intro hx
      rw [mem_sameSideSet]
      rcases mem_partitionTrace.mp hx with ⟨C, hC, hp0C, hxC⟩
      have hCpair : C = A ∨ C = B := by
        have : C ∈ ({A, B} : Finset (Finset Pt)) := by simpa [hABeq] using hC
        simpa using this
      rcases hCpair with rfl | rfl
      · exact False.elim (hnot_both hp0C hp0B)
      · exact Or.inr ⟨by simpa [belowLine, lineHeight] using hBbelow x.1 hxC, hp0Below⟩
    · intro hx
      rw [mem_partitionTrace]
      rcases mem_sameSideSet.mp hx with hxSame | hxSame
      · exact False.elim ((not_aboveLine_of_belowLine hp0Below) hxSame.2)
      · refine ⟨B, hB, hp0B, ?_⟩
        have hxS : x.1 ∈ S := (Finset.mem_erase.mp x.2).2
        have hxUnion : x.1 ∈ A ∪ B := by simpa [hunion] using hxS
        rcases Finset.mem_union.mp hxUnion with hxA | hxB
        · have hxAbove : aboveLine m b x.1 := by
            simpa [aboveLine, lineHeight] using hAabove x.1 hxA
          exact False.elim ((not_aboveLine_of_belowLine hxSame.1) hxAbove)
        · exact hxB

lemma upper_encard_bound
    (IsLinearPartition : Finset Pt → Finset (Finset Pt) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    {S : Finset Pt} (hSne : S.Nonempty) :
    {AB | IsLinearPartition S AB}.encard ≤ (Nat.choose S.card 2 + 1 : ℕ∞) := by
  classical
  rcases hSne with ⟨p0, hp0⟩
  let traceFun : Finset (Finset Pt) → Finset (S.erase p0) := partitionTrace S p0
  have hmaps :
      Set.MapsTo traceFun {AB | IsLinearPartition S AB}
        (normalizedCutFamily S p0 : Set (Finset (S.erase p0))) := by
    intro AB hAB
    exact partitionTrace_mem_normalizedCutFamily IsLinearPartition IsLinearPartition_def hp0 hAB
  have hinj : Set.InjOn traceFun {AB | IsLinearPartition S AB} := by
    intro AB hAB CD hCD htrace
    have hABeq :=
      linearPartition_eq_partitionFromTrace IsLinearPartition IsLinearPartition_def hp0 hAB
    have hCDeq :=
      linearPartition_eq_partitionFromTrace IsLinearPartition IsLinearPartition_def hp0 hCD
    have hpoints :
        partitionTracePoints S p0 AB = partitionTracePoints S p0 CD := by
      have htrace' : partitionTrace S p0 AB = partitionTrace S p0 CD := by
        simpa [traceFun] using htrace
      simp [partitionTracePoints, htrace']
    rw [hABeq, hCDeq, hpoints]
  have henc :=
    Set.encard_le_encard_of_injOn (s := {AB | IsLinearPartition S AB})
      (t := (normalizedCutFamily S p0 : Set (Finset (S.erase p0)))) hmaps hinj
  have hnormNat := normalizedCutFamily_card_le_solution S hp0
  have hnorm :
      (normalizedCutFamily S p0 : Set (Finset (S.erase p0))).encard ≤
        (Nat.choose S.card 2 + 1 : ℕ∞) := by
    have hnorm' :
        ((normalizedCutFamily S p0).card : ℕ∞) ≤
          (Nat.choose S.card 2 + 1 : ℕ∞) := by
      exact_mod_cast hnormNat
    simpa [Set.encard_coe_eq_coe_finsetCard] using hnorm'
  exact henc.trans hnorm

def gapPairSigma (n : ℕ) : Finset (Sigma fun _j : ℕ => ℕ) :=
  (Finset.range n).sigma fun j => Finset.range j

lemma mem_gapPairSigma {n : ℕ} {q : Sigma fun _j : ℕ => ℕ} :
    q ∈ gapPairSigma n ↔ q.2 < q.1 ∧ q.1 < n := by
  cases q with
  | mk j i =>
      simp [gapPairSigma, and_comm]

lemma card_gapPairSigma (n : ℕ) : (gapPairSigma n).card = Nat.choose n 2 := by
  rw [gapPairSigma, Finset.card_sigma]
  simp [Finset.sum_range_id, Nat.choose_two_right]

lemma parabolaInterval_nonempty_of_lt {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    (parabolaInterval n i j).Nonempty := by
  exact ⟨parabolaPoint i, mem_parabolaInterval.mpr ⟨lt_trans hij hjn, le_rfl, hij⟩⟩

lemma parabolaInterval_not_full {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    parabolaPoint (n - 1) ∈ parabolaSet n ∧
      parabolaPoint (n - 1) ∉ parabolaInterval n i j := by
  have hnpos : 0 < n := lt_trans (Nat.zero_lt_of_lt hij) hjn
  constructor
  · exact mem_parabolaSet.mpr (Nat.sub_one_lt_of_lt hnpos)
  · intro hmem
    have h := mem_parabolaInterval.mp hmem
    omega

lemma parabolaInterval_eq_imp {n i j i' j' : ℕ}
    (hij : i < j) (hjn : j < n) (hi'j' : i' < j') (hj'n : j' < n)
    (hEq : parabolaInterval n i j = parabolaInterval n i' j') : i = i' ∧ j = j' := by
  have hi_mem : parabolaPoint i ∈ parabolaInterval n i j :=
    mem_parabolaInterval.mpr ⟨lt_trans hij hjn, le_rfl, hij⟩
  have hi'_mem : parabolaPoint i' ∈ parabolaInterval n i' j' :=
    mem_parabolaInterval.mpr ⟨lt_trans hi'j' hj'n, le_rfl, hi'j'⟩
  have hi'_le_i : i' ≤ i := by
    have hmem : parabolaPoint i ∈ parabolaInterval n i' j' := by simpa [hEq] using hi_mem
    exact (mem_parabolaInterval.mp hmem).2.1
  have hi_le_i' : i ≤ i' := by
    have hmem : parabolaPoint i' ∈ parabolaInterval n i j := by simpa [hEq] using hi'_mem
    exact (mem_parabolaInterval.mp hmem).2.1
  have hii' : i = i' := le_antisymm hi_le_i' hi'_le_i
  have hjpred_mem : parabolaPoint (j - 1) ∈ parabolaInterval n i j := by
    refine mem_parabolaInterval.mpr ⟨?_, ?_, ?_⟩ <;> omega
  have hj'pred_mem : parabolaPoint (j' - 1) ∈ parabolaInterval n i' j' := by
    refine mem_parabolaInterval.mpr ⟨?_, ?_, ?_⟩ <;> omega
  have hj_le_j' : j ≤ j' := by
    have hmem : parabolaPoint (j - 1) ∈ parabolaInterval n i' j' := by
      simpa [hEq] using hjpred_mem
    have hlt : j - 1 < j' := (mem_parabolaInterval.mp hmem).2.2
    omega
  have hj'_le_j : j' ≤ j := by
    have hmem : parabolaPoint (j' - 1) ∈ parabolaInterval n i j := by
      simpa [hEq] using hj'pred_mem
    have hlt : j' - 1 < j := (mem_parabolaInterval.mp hmem).2.2
    omega
  exact ⟨hii', le_antisymm hj_le_j' hj'_le_j⟩

def intervalPartitionOfPair (n : ℕ) (q : Sigma fun _j : ℕ => ℕ) : Finset (Finset Pt) :=
  partitionFromSubset (parabolaSet n) (parabolaInterval n q.2 q.1)

def lowerPartitionFamily (n : ℕ) : Finset (Finset (Finset Pt)) :=
  insert (partitionFromSubset (parabolaSet n) ∅)
    ((gapPairSigma n).image (intervalPartitionOfPair n))

lemma intervalPartitionOfPair_injOn (n : ℕ) :
    Set.InjOn (intervalPartitionOfPair n) (gapPairSigma n : Set (Sigma fun _j : ℕ => ℕ)) := by
  rintro ⟨j, i⟩ hq ⟨j', i'⟩ hr hEq
  have hq' := mem_gapPairSigma.mp hq
  have hr' := mem_gapPairSigma.mp hr
  let S := parabolaSet n
  let B := parabolaInterval n i j
  let B' := parabolaInterval n i' j'
  have hBmem : B ∈ partitionFromSubset S B := by
    change B ∈ ({B, S \ B} : Finset (Finset Pt))
    simp
  have hBmem' : B ∈ partitionFromSubset S B' := by
    have hsource : B ∈ intervalPartitionOfPair n ⟨j, i⟩ := by
      simpa [intervalPartitionOfPair, S, B] using hBmem
    have htarget : B ∈ intervalPartitionOfPair n ⟨j', i'⟩ := by
      simpa [hEq] using hsource
    simpa [intervalPartitionOfPair, S, B'] using htarget
  have hcases : B = B' ∨ B = S \ B' := by
    simpa [partitionFromSubset, B, B'] using hBmem'
  have hB_eq : B = B' := by
    rcases hcases with hsame | hcomp
    · exact hsame
    · have hlastB := parabolaInterval_not_full (n := n) (i := i) (j := j) hq'.1 hq'.2
      have hlastB' := parabolaInterval_not_full (n := n) (i := i') (j := j') hr'.1 hr'.2
      have hpComp : parabolaPoint (n - 1) ∈ S \ B' :=
        Finset.mem_sdiff.mpr ⟨hlastB'.1, hlastB'.2⟩
      have hpB : parabolaPoint (n - 1) ∈ B := by simpa [hcomp] using hpComp
      exact False.elim (hlastB.2 hpB)
  have hij := parabolaInterval_eq_imp (n := n) (i := i) (j := j) (i' := i') (j' := j')
    hq'.1 hq'.2 hr'.1 hr'.2 hB_eq
  cases hij.1
  cases hij.2
  rfl

lemma emptyPartition_not_mem_intervalImage (n : ℕ) :
    partitionFromSubset (parabolaSet n) ∅ ∉
      (gapPairSigma n).image (intervalPartitionOfPair n) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨q, hq, hEq⟩
  rcases q with ⟨j, i⟩
  have hq' := mem_gapPairSigma.mp hq
  let S := parabolaSet n
  let B := parabolaInterval n i j
  have hempty_mem : (∅ : Finset Pt) ∈ partitionFromSubset S B := by
    have htarget : (∅ : Finset Pt) ∈ partitionFromSubset (parabolaSet n) ∅ := by
      change (∅ : Finset Pt) ∈ ({(∅ : Finset Pt), parabolaSet n} : Finset (Finset Pt))
      simp
    have hsource : (∅ : Finset Pt) ∈ intervalPartitionOfPair n ⟨j, i⟩ := by
      simpa [hEq] using htarget
    simpa [intervalPartitionOfPair, S, B] using hsource
  have hcases : (∅ : Finset Pt) = B ∨ (∅ : Finset Pt) = S \ B := by
    simpa [partitionFromSubset, B] using hempty_mem
  rcases hcases with hBempty | hDiffEmpty
  · have hBne := parabolaInterval_nonempty_of_lt (n := n) (i := i) (j := j) hq'.1 hq'.2
    exact hBne.ne_empty hBempty.symm
  · have hlastB := parabolaInterval_not_full (n := n) (i := i) (j := j) hq'.1 hq'.2
    have hpDiff : parabolaPoint (n - 1) ∈ S \ B :=
      Finset.mem_sdiff.mpr ⟨hlastB.1, hlastB.2⟩
    have : parabolaPoint (n - 1) ∈ (∅ : Finset Pt) := by simpa [hDiffEmpty] using hpDiff
    simp at this

lemma card_lowerPartitionFamily (n : ℕ) :
    (lowerPartitionFamily n).card = Nat.choose n 2 + 1 := by
  rw [lowerPartitionFamily, Finset.card_insert_of_notMem (emptyPartition_not_mem_intervalImage n)]
  rw [Finset.card_image_of_injOn]
  · rw [card_gapPairSigma]
  · exact intervalPartitionOfPair_injOn n

def gapRoot (i : ℕ) : ℝ := (i : ℝ) - (1 / 2 : ℝ)

def intervalSlope (i j : ℕ) : ℝ := gapRoot i + gapRoot j

def intervalIntercept (i j : ℕ) : ℝ := -gapRoot i * gapRoot j

lemma gapRoot_lt_nat {i k : ℕ} (h : i ≤ k) : gapRoot i < (k : ℝ) := by
  have hcast : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
  unfold gapRoot
  linarith

lemma nat_lt_gapRoot {k i : ℕ} (h : k < i) : (k : ℝ) < gapRoot i := by
  have hsucc : k + 1 ≤ i := Nat.succ_le_iff.mpr h
  have hcast : ((k + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hsucc
  unfold gapRoot
  norm_num at hcast ⊢
  linarith

lemma parabola_line_difference (i j k : ℕ) :
    (parabolaPoint k) 1 - lineHeight (intervalSlope i j) (intervalIntercept i j)
      (parabolaPoint k) =
    ((k : ℝ) - gapRoot i) * ((k : ℝ) - gapRoot j) := by
  simp [lineHeight, intervalSlope, intervalIntercept, parabolaPoint_apply_zero,
    parabolaPoint_apply_one]
  ring

lemma parabolaPoint_below_interval_line {i j k : ℕ} (hik : i ≤ k) (hkj : k < j) :
    belowLine (intervalSlope i j) (intervalIntercept i j) (parabolaPoint k) := by
  have hleft : 0 < (k : ℝ) - gapRoot i := sub_pos.mpr (gapRoot_lt_nat hik)
  have hright : (k : ℝ) - gapRoot j < 0 := sub_neg.mpr (nat_lt_gapRoot hkj)
  have hprod : ((k : ℝ) - gapRoot i) * ((k : ℝ) - gapRoot j) < 0 :=
    mul_neg_of_pos_of_neg hleft hright
  rw [belowLine]
  have hdiff := parabola_line_difference i j k
  nlinarith

lemma parabolaPoint_above_interval_line_of_lt_left {i j k : ℕ} (hki : k < i) (hij : i < j) :
    aboveLine (intervalSlope i j) (intervalIntercept i j) (parabolaPoint k) := by
  have hleft : (k : ℝ) - gapRoot i < 0 := sub_neg.mpr (nat_lt_gapRoot hki)
  have hkj : k < j := lt_trans hki hij
  have hright : (k : ℝ) - gapRoot j < 0 := sub_neg.mpr (nat_lt_gapRoot hkj)
  have hprod : 0 < ((k : ℝ) - gapRoot i) * ((k : ℝ) - gapRoot j) :=
    mul_pos_of_neg_of_neg hleft hright
  rw [aboveLine]
  have hdiff := parabola_line_difference i j k
  nlinarith

lemma parabolaPoint_above_interval_line_of_right_le {i j k : ℕ} (hij : i < j) (hjk : j ≤ k) :
    aboveLine (intervalSlope i j) (intervalIntercept i j) (parabolaPoint k) := by
  have hik : i ≤ k := le_trans hij.le hjk
  have hleft : 0 < (k : ℝ) - gapRoot i := sub_pos.mpr (gapRoot_lt_nat hik)
  have hright : 0 < (k : ℝ) - gapRoot j := sub_pos.mpr (gapRoot_lt_nat hjk)
  have hprod : 0 < ((k : ℝ) - gapRoot i) * ((k : ℝ) - gapRoot j) :=
    mul_pos hleft hright
  rw [aboveLine]
  have hdiff := parabola_line_difference i j k
  nlinarith

lemma intervalPartition_isLinear
    (IsLinearPartition : Finset Pt → Finset (Finset Pt) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    {n i j : ℕ} (hij : i < j) (hjn : j < n) :
    IsLinearPartition (parabolaSet n)
      (partitionFromSubset (parabolaSet n) (parabolaInterval n i j)) := by
  classical
  let S := parabolaSet n
  let B := parabolaInterval n i j
  have hBsub : B ⊆ S := parabolaInterval_subset_parabolaSet n i j
  have hBne : B.Nonempty := parabolaInterval_nonempty_of_lt hij hjn
  have hB_ne_diff : B ≠ S \ B := by
    rcases hBne with ⟨p, hpB⟩
    intro h
    have hpDiff : p ∈ S \ B := by
      rw [← h]
      exact hpB
    exact (Finset.mem_sdiff.mp hpDiff).2 hpB
  rw [IsLinearPartition_def]
  refine ⟨partitionFromSubset_card hBne, ?_⟩
  refine ⟨S \ B, ?_, B, ?_, hB_ne_diff.symm, ?_, ?_, ?_⟩
  · change S \ B ∈ ({B, S \ B} : Finset (Finset Pt))
    simp
  · change B ∈ ({B, S \ B} : Finset (Finset Pt))
    simp
  · rw [Finset.union_comm]
    exact partitionFromSubset_union hBsub
  · ext p
    simp
  · refine ⟨intervalSlope i j, intervalIntercept i j, ?_, ?_⟩
    · intro p hpA
      have hpS : p ∈ S := (Finset.mem_sdiff.mp hpA).1
      have hpNotB : p ∉ B := (Finset.mem_sdiff.mp hpA).2
      rcases Finset.mem_image.mp hpS with ⟨k, hkRange, rfl⟩
      have hk_lt_n : k < n := Finset.mem_range.mp hkRange
      have hnot : ¬ (i ≤ k ∧ k < j) := by
        intro hkij
        exact hpNotB (mem_parabolaInterval.mpr ⟨hk_lt_n, hkij.1, hkij.2⟩)
      have hcase : k < i ∨ j ≤ k := by omega
      rcases hcase with hki | hjk
      · simpa [aboveLine, lineHeight] using
          parabolaPoint_above_interval_line_of_lt_left (i := i) (j := j) (k := k) hki hij
      · simpa [aboveLine, lineHeight] using
          parabolaPoint_above_interval_line_of_right_le (i := i) (j := j) (k := k) hij hjk
    · intro p hpB
      rcases Finset.mem_image.mp hpB with ⟨k, hk, rfl⟩
      simp [mem_intervalIndices] at hk
      exact parabolaPoint_below_interval_line (i := i) (j := j) (k := k) hk.1.1 hk.1.2

lemma emptyPartition_isLinear
    (IsLinearPartition : Finset Pt → Finset (Finset Pt) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    {n : ℕ} (npos : 0 < n) :
    IsLinearPartition (parabolaSet n) (partitionFromSubset (parabolaSet n) ∅) := by
  classical
  let S := parabolaSet n
  have hSne : S.Nonempty := by
    exact ⟨parabolaPoint 0, mem_parabolaSet.mpr npos⟩
  have hcard : (partitionFromSubset S ∅).card = 2 := by
    rw [partitionFromSubset]
    refine Finset.card_pair ?_
    intro h
    have : S = ∅ := by simpa using h.symm
    exact hSne.ne_empty this
  rw [IsLinearPartition_def]
  refine ⟨hcard, ?_⟩
  refine ⟨S, ?_, ∅, ?_, ?_, ?_, ?_, ?_⟩
  · change S ∈ ({(∅ : Finset Pt), S} : Finset (Finset Pt))
    simp
  · change (∅ : Finset Pt) ∈ ({(∅ : Finset Pt), S} : Finset (Finset Pt))
    simp
  · exact hSne.ne_empty
  · change S ∪ (∅ : Finset Pt) = S
    simp
  · change S ∩ (∅ : Finset Pt) = ∅
    simp
  · refine ⟨0, -1, ?_, ?_⟩
    · intro p hpS
      rcases Finset.mem_image.mp hpS with ⟨k, hk, rfl⟩
      simp [parabolaPoint_apply_zero, parabolaPoint_apply_one]
      nlinarith [sq_nonneg (k : ℝ)]
    · intro p hp
      simp at hp

lemma lowerPartitionFamily_isLinear
    (IsLinearPartition : Finset Pt → Finset (Finset Pt) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    {n : ℕ} (npos : 0 < n) :
    ∀ AB ∈ lowerPartitionFamily n, IsLinearPartition (parabolaSet n) AB := by
  intro AB hAB
  rw [lowerPartitionFamily] at hAB
  rcases Finset.mem_insert.mp hAB with htrivial | hinterval
  · subst AB
    exact emptyPartition_isLinear IsLinearPartition IsLinearPartition_def npos
  · rcases Finset.mem_image.mp hinterval with ⟨q, hq, rfl⟩
    rcases q with ⟨j, i⟩
    have hq' := mem_gapPairSigma.mp hq
    exact intervalPartition_isLinear IsLinearPartition IsLinearPartition_def hq'.1 hq'.2

lemma lower_encard_bound
    (IsLinearPartition : Finset Pt → Finset (Finset Pt) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    {n : ℕ} (npos : 0 < n) :
    (Nat.choose n 2 + 1 : ℕ∞) ≤
      {AB | IsLinearPartition (parabolaSet n) AB}.encard := by
  have hsub :
      (lowerPartitionFamily n : Set (Finset (Finset Pt))) ⊆
        {AB | IsLinearPartition (parabolaSet n) AB} := by
    intro AB hAB
    exact lowerPartitionFamily_isLinear IsLinearPartition IsLinearPartition_def npos AB hAB
  have hmono := Set.encard_le_encard hsub
  simpa [Set.encard_coe_eq_coe_finsetCard, card_lowerPartitionFamily] using hmono

end
end Putnam2006B3

/--
Let $S$ be a finite set of points in the plane. A linear partition of $S$ is an unordered pair $\{A,B\}$ of subsets of $S$ such that $A \cup B=S$, $A \cap B=\emptyset$, and $A$ and $B$ lie on opposite sides of some straight line disjoint from $S$ ($A$ or $B$ may be empty). Let $L_S$ be the number of linear partitions of $S$. For each positive integer $n$, find the maximum of $L_S$ over all sets $S$ of $n$ points.
-/
theorem putnam_2006_b3
    (IsLinearPartition : Finset (Fin 2 → ℝ) → Finset (Finset (Fin 2 → ℝ)) → Prop)
    (IsLinearPartition_def : ∀ S AB, IsLinearPartition S AB ↔
      (AB.card = 2 ∧ ∃ A ∈ AB, ∃ B ∈ AB,
        A ≠ B ∧ (A ∪ B = S) ∧ (A ∩ B = ∅) ∧
        (∃ m b : ℝ,
          (∀ p ∈ A, p 1 > m * p 0 + b) ∧
          (∀ p ∈ B, p 1 < m * p 0 + b))))
    (L : Finset (Fin 2 → ℝ) → ℕ)
    (hL : ∀ S, L S = {AB | IsLinearPartition S AB}.encard)
    (n : ℕ) (npos : 0 < n) :
    IsGreatest {L S | (S) (hS : S.card = n)} (putnam_2006_b3_solution n) :=
  by
  classical
  constructor
  · refine ⟨Putnam2006B3.parabolaSet n, Putnam2006B3.card_parabolaSet n, ?_⟩
    have hpara_ne : (Putnam2006B3.parabolaSet n).Nonempty :=
      ⟨Putnam2006B3.parabolaPoint 0, Putnam2006B3.mem_parabolaSet.mpr npos⟩
    apply ENat.coe_inj.mp
    calc
      (L (Putnam2006B3.parabolaSet n) : ℕ∞)
          = {AB | IsLinearPartition (Putnam2006B3.parabolaSet n) AB}.encard := hL _
      _ = (putnam_2006_b3_solution n : ℕ∞) := by
        apply le_antisymm
        · have hupper :=
            Putnam2006B3.upper_encard_bound IsLinearPartition IsLinearPartition_def hpara_ne
          simpa [putnam_2006_b3_solution, Putnam2006B3.card_parabolaSet n] using hupper
        · simpa [putnam_2006_b3_solution] using
            (Putnam2006B3.lower_encard_bound IsLinearPartition IsLinearPartition_def npos)
  · intro y hy
    rcases hy with ⟨S, hS, rfl⟩
    have hSne : S.Nonempty := by
      apply Finset.card_pos.mp
      rw [hS]
      exact npos
    have hupper := Putnam2006B3.upper_encard_bound IsLinearPartition IsLinearPartition_def hSne
    have hy_le : (L S : ℕ∞) ≤ (putnam_2006_b3_solution n : ℕ∞) := by
      calc
        (L S : ℕ∞) = {AB | IsLinearPartition S AB}.encard := hL S
        _ ≤ (Nat.choose S.card 2 + 1 : ℕ∞) := hupper
        _ = (putnam_2006_b3_solution n : ℕ∞) := by
          simp [putnam_2006_b3_solution, hS]
    exact ENat.coe_le_coe.mp hy_le
