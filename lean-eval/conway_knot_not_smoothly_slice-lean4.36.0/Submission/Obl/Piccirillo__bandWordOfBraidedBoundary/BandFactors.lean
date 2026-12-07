import Submission.Obl.Piccirillo__bandWordOfBraidedBoundary.WordLoops

namespace Submission.Obl.Piccirillo__bandWordOfBraidedBoundary

open Submission.Lib.DiskMeridians (GeometricBraid)
open Equiv Equiv.Perm Set Function
open Submission.Lib.BraidBands

variable {n : ℕ}

theorem wordClass_bands (n : ℕ) (L : List Band) :
    wordClass n (L.flatMap Band.word) = (L.map (fun B => wordClass n B.word)).prod := by
  induction L with
  | nil => simp [wordClass, Submission.Lib.DiskMeridians.PositiveLoops.wordClass]
  | cons B L ih => simp [wordClass_append,ih]

/-- If the based meridians generate transitive transport, their matching edges connect
every sheet. A setoid containing the edges contains every transport orbit. -/
theorem connected_of_transitive_factors (hn : 0 < n) (L : List Band) (hL : ∀ b ∈ L, b.Valid n)
    (ht : ∀ i j : Fin n, ∃ b ∈ Subgroup.closure {a | ∃ B ∈ L, wordClass n B.word = a},
      transportPerm n b i = j) :
    BandsConnected 1 (fun B : Band => B.ends hn) L := by
  intro r _ edges i j
  obtain ⟨b,hb,rfl⟩ := ht i j
  suffices ∀ k, r k (transportPerm n b k) from this i
  induction hb using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨B,hB,rfl⟩ := hg
    rw [transport_band hn _ (hL _ hB)]
    intro k
    obtain hk | hk := eq_or_ne k (B.ends hn).1
    · simpa [hk] using edges _ hB
    obtain hj | hj := eq_or_ne k (B.ends hn).2
    · simpa [hj] using r.symm (edges _ hB)
    simp [Equiv.swap_apply_of_ne_of_ne hk hj]
  | one => simp
  | mul x y _ _ hx hy =>
    intro k
    rw [map_mul, Equiv.Perm.mul_apply]
    exact r.trans (hy k) (hx _)
  | inv x _ hx =>
    intro k
    rw [map_inv]
    simpa using r.symm (hx ((transportPerm n x)⁻¹ k))

/-- Realize a conjugated inverse meridian by the path and signed crossing of a frozen band. -/
theorem exists_band_of_conjugate {a : GeometricBraid n}
    (spell : ∀ h : GeometricBraid n, ∃ w, WordValid n w ∧ wordClass n w = h)
    (hc : ∃ (h : GeometricBraid n) (g : ℤ), (0 < g.natAbs ∧ g.natAbs < n) ∧
      a = h * (generator n g)⁻¹ * h⁻¹) :
    ∃ B : Band, B.Valid n ∧ wordClass n B.word = a := by
  obtain ⟨h,g,hg,rfl⟩ := hc
  obtain ⟨w,hw,rfl⟩ := spell h
  refine ⟨⟨w,g⟩,⟨hw,hg⟩,?_⟩
  change wordClass n (w ++ [g] ++ inverseWord w) = _
  simp only [wordClass_append, wordClass_inverse]
  congr 2
  simp [wordClass, Submission.Lib.DiskMeridians.PositiveLoops.wordClass]

/-- Turn a transitive meridian factorization into a connected list of bands without
changing the number or order of the factors. -/
theorem bands_of_meridians (hn : 0 < n) (T : List (GeometricBraid n))
    (spell : ∀ h : GeometricBraid n, ∃ w, WordValid n w ∧ wordClass n w = h)
    (twists : ∀ a ∈ T, ∃ (h : GeometricBraid n) (g : ℤ), (0 < g.natAbs ∧ g.natAbs < n) ∧
      a = h * (generator n g)⁻¹ * h⁻¹)
    (transitive : ∀ i j : Fin n, ∃ b ∈ Subgroup.closure {a | a ∈ T}, transportPerm n b i = j) :
    ∃ L : List Band, (∀ B ∈ L, B.Valid n) ∧ BandsConnected 1 (fun B : Band => B.ends hn) L ∧
      L.length = T.length ∧ wordClass n (L.flatMap Band.word) = T.prod := by
  classical
  choose B hv he using fun a : {x // x ∈ T} => exists_band_of_conjugate spell (twists a a.2)
  let L := T.attach.map B
  have readL : L.map (fun b => wordClass n b.word) = T := by
    simp only [L,List.map_map]
    simpa only [Function.comp_def,he] using (List.attach_map_subtype_val T)
  have valid : ∀ b ∈ L, b.Valid n := fun b hb => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hb
    exact hv a
  refine ⟨L, valid, connected_of_transitive_factors hn L valid ?_, by simp [L], ?_⟩
  · have eq : {a | ∃ B ∈ L, wordClass n B.word = a} = {a | a ∈ T} := by
      ext a; change _ ↔ a ∈ T
      rw [← readL, List.mem_map]
      rfl
    rwa [eq]
  · rw [wordClass_bands,readL]

end Submission.Obl.Piccirillo__bandWordOfBraidedBoundary
