import Submission.Obl.RankTrackFilling.Interfaces

set_option maxRecDepth 8192

namespace Submission.Obl.RankTrackFilling

open Submission.Lib.FixedPriceRankInfrastructure

lemma exterior_pos {n : ℕ} (A : Finset (Fin n)) (Z : Word n)
    (hZ : ∃ u ∈ Z, u.1 ∉ A) :
    0 < (Z.filter (fun u => decide (u.1 ∉ A))).length := by
  obtain ⟨u, hu, hA⟩ := hZ
  exact List.length_pos_iff_exists_mem.mpr ⟨u, List.mem_filter.mpr ⟨hu, by simp [hA]⟩⟩

lemma exterior_ne_nil {n : ℕ} (A : Finset (Fin n)) (Z : Word n)
    (hZ : 0 < (Z.filter (fun u => decide (u.1 ∉ A))).length) : Z ≠ [] := by
  intro he
  simp [he] at hZ

lemma signedRow_exterior {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (t : Fin n) (b : Bool)
    (ht : ¬ rowColumns c t ⊆ A) :
    0 < ((signedRow c t b).filter (fun u => decide (u.1 ∉ A))).length := by
  obtain ⟨u, hu, hA⟩ := Finset.not_subset.mp ht
  obtain ⟨i, rfl⟩ := (mem_rowColumns c t u).mp hu
  apply exterior_pos
  cases b
  · refine ⟨(c t i, false), ?_, hA⟩
    apply List.mem_map.mpr
    refine ⟨(c t i, true), List.mem_reverse.mpr ?_, rfl⟩
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · exact ⟨(c t i, true), List.mem_ofFn.mpr ⟨i, rfl⟩, hA⟩

lemma presented_row_value {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (t : Fin n) (b : Bool) :
    value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c))
      (signedRow c t b) = 1 := by
  rw [value_signedRow]
  have hrow : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c))
      (rowWord c t) = 1 := by
    rw [value_row]
    change (PresentedGroup.mk (rowRelations c)) (rowRelator c t) = 1
    exact PresentedGroup.one_of_mem ⟨t, rfl⟩
  cases b
  · change (value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c))
      (rowWord c t))⁻¹ = 1
    rw [hrow, inv_one]
  · exact hrow

/-- A free-alphabet certificate feeds the two independent geometric children. -/
theorem relativeRibbon_of_certificate (free : FreeRibbonExists)
    (erase : EraseCoefficients) {n : ℕ} (c : Fin n → Fin 100 → Fin n)
    (A : Finset (Fin n)) (W : Word n) (N M : ℕ)
    (r : Fin N → Fin n) (s : Fin N → Bool) (C : Fin M → Word n)
    (a : Fin (N + M) → FreeGroup (Fin n))
    (hmixed : ∀ i, ¬ rowColumns c (r i) ⊆ A)
    (hC : ∀ j, C j ≠ [] ∧ (∀ u ∈ C j, u.1 ∈ A) ∧
      value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) (C j) = 1)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1)
    (hExt : 0 < (W.filter (fun u => decide (u.1 ∉ A))).length)
    (heq : (List.ofFn (fun i => a i *
      (FreeGroup.mk (Fin.addCases (fun j => signedRow c (r j) (s j)) C i))⁻¹ *
      (a i)⁻¹)).prod = FreeGroup.mk W) :
    ∃ (d E : ℕ) (h : Option (Fin N) → ℕ) (q : Fin d → Option (Fin N))
      (p : Option (Fin N) → List (Fin d)) (l : Fin d → Fin n × Bool)
      (g : Fin d → Word n) (ρ α φ : Equiv.Perm (Fin d)),
      RelativeRibbon (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) A
        (fun v => v.elim W (fun j => signedRow c (r j) (s j)))
        d E h q p l g ρ α φ := by
  let B : Option (Fin (N + M)) → Word n :=
    fun v => v.elim W (Fin.addCases (fun j => signedRow c (r j) (s j)) C)
  have hB : ∀ v, B v ≠ [] := by
    intro v
    cases v with
    | none => exact exterior_ne_nil A W hExt
    | some i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [B] using exterior_ne_nil A _
          (signedRow_exterior c A (r j) (s j) (hmixed j))
      · simpa [B] using (hC j).1
  obtain ⟨d, E, h, q, p, l, ρ, α, hfull⟩ := free n (N + M) B a hB heq
  have hnull : ∀ v, value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c))
      (B v) = 1 := by
    intro v
    cases v with
    | none => exact hW
    | some i =>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa [B] using presented_row_value c (r j) (s j)
      · simpa [B] using (hC j).2.2
  have hout : ∀ v : Option (Fin N),
      0 < ((B (v.map (Fin.castAdd M))).filter (fun u => decide (u.1 ∉ A))).length := by
    intro v
    cases v with
    | none => exact hExt
    | some j => simpa [B] using signedRow_exterior c A (r j) (s j) (hmixed j)
  have hcoef : ∀ j : Fin M, ∀ u ∈ B (some (j.natAdd N)), u.1 ∈ A := by
    intro j
    simpa [B] using (hC j).2.1
  have hresult := erase n N M (PresentedGroup (rowRelations c)) inferInstance
    PresentedGroup.of A B hnull hout hcoef d E h q p l ρ α hfull
  have hretained : (fun v : Option (Fin N) => B (v.map (Fin.castAdd M))) =
      (fun v => v.elim W (fun j => signedRow c (r j) (s j))) := by
    funext v
    cases v <;> simp [B]
  rw [hretained] at hresult
  exact hresult

/-- The minimum and coefficient lifting pass unchanged through geometric extraction. -/
theorem fillingWitness_of_certificate (free : FreeRibbonExists) (erase : EraseCoefficients)
    {n : ℕ} (c : Fin n → Fin 100 → Fin n) (A : Finset (Fin n)) (W : Word n)
    (L : Type) [Group L] (y : Fin n → L)
    (hLift : ∀ Z : Word n, (∀ u ∈ Z, u.1 ∈ A) →
      value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) Z = 1 →
      value y Z = 1)
    (N M : ℕ) (r : Fin N → Fin n) (s : Fin N → Bool) (C : Fin M → Word n)
    (a : Fin (N + M) → FreeGroup (Fin n))
    (hmin : ∀ T : List (L × (Fin n × Bool)),
      (T.map (fun e => e.1 * value y (signedRow c e.2.1 e.2.2) * e.1⁻¹)).prod =
        value y W → N ≤ T.length)
    (hmixed : ∀ i, ¬ rowColumns c (r i) ⊆ A)
    (hC : ∀ j, C j ≠ [] ∧ (∀ u ∈ C j, u.1 ∈ A) ∧
      value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) (C j) = 1)
    (hW : value (PresentedGroup.of : Fin n → PresentedGroup (rowRelations c)) W = 1)
    (hExt : 0 < (W.filter (fun u => decide (u.1 ∉ A))).length)
    (heq : (List.ofFn (fun i => a i *
      (FreeGroup.mk (Fin.addCases (fun j => signedRow c (r j) (s j)) C i))⁻¹ *
      (a i)⁻¹)).prod = FreeGroup.mk W) :
    FillingWitness c A PresentedGroup.of W := by
  obtain ⟨d, E, h, q, p, l, g, ρ, α, φ, hrel⟩ :=
    relativeRibbon_of_certificate free erase c A W N M r s C a hmixed hC hW hExt heq
  rcases hrel with ⟨⟨hp, hg, hB⟩, hα, htop, hfaces⟩
  exact ⟨L, inferInstance, y, hLift, N, d, E, r, s, h, q, p, l, g, ρ, α, φ,
    hmin, ⟨hp, hg, hmixed, hB none, fun v => hB (some v)⟩, hα, htop, hfaces⟩

end Submission.Obl.RankTrackFilling
