import Submission.Lib.HS304HomotopyMaps

/-!
# Homotopy groups from relative cube compression

Compression preserves based boundaries. Compression one dimension higher
also lifts relative homotopies between based cubes.
-/

namespace Submission.Obl.hs304_relative_cube_compression_homotopy_groups

open scoped Topology unitInterval

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- Compressing based cubes gives surjectivity on their homotopy classes. -/
theorem inducedMap_surjective_of_compression (n : ℕ) (x : X) (f : C(X, Y))
    (hf : Function.Injective f)
    (hc : ∀ g : C((Fin n → I), Y), ∃ h : C((Fin n → I), X),
      g.HomotopicRel (f.comp h) (g ⁻¹' Set.range f)) :
    Function.Surjective (HomotopyGroup.inducedMap n x f) := by
  intro a
  refine Quotient.inductionOn a fun p => ?_
  obtain ⟨h, ⟨H⟩⟩ := hc p.val
  have hb (z : Fin n → I) (hz : z ∈ Cube.boundary (Fin n)) : h z = x := by
    apply hf
    exact (H.fst_eq_snd ⟨x, (p.property z hz).symm⟩).symm.trans (p.property z hz)
  let q : GenLoop (Fin n) X x := ⟨h, hb⟩
  refine ⟨Quotient.mk' q, Quotient.sound ?_⟩
  change GenLoop.Homotopic (GenLoop.inducedMap n x f q) p
  apply GenLoop.Homotopic.symm
  exact ⟨{ toHomotopy := H.toHomotopy
           prop' := fun t z hz => H.eq_fst t ⟨x, (p.property z hz).symm⟩ }⟩

/-- Compression of the homotopy prism lifts a relative homotopy to the source. -/
theorem homotopic_of_compression (n : ℕ) (x : X) (f : C(X, Y))
    (hf : Function.Injective f)
    (hc : ∀ g : C((Fin (n + 1) → I), Y), ∃ h : C((Fin (n + 1) → I), X),
      g.HomotopicRel (f.comp h) (g ⁻¹' Set.range f))
    (p q : GenLoop (Fin n) X x)
    (hpq : GenLoop.Homotopic (GenLoop.inducedMap n x f p)
      (GenLoop.inducedMap n x f q)) : GenLoop.Homotopic p q := by
  obtain ⟨H⟩ := hpq
  let g : C((Fin (n + 1) → I), Y) :=
    ⟨fun z => H (z 0, fun i => z i.succ), by fun_prop⟩
  obtain ⟨h, ⟨K⟩⟩ := hc g
  have hg0 (z : Fin n → I) : g (Fin.cons 0 z) = f (p z) := by
    exact H.apply_zero z
  have hg1 (z : Fin n → I) : g (Fin.cons 1 z) = f (q z) := by
    exact H.apply_one z
  have hgb (t : I) (z : Fin n → I) (hz : z ∈ Cube.boundary (Fin n)) :
      g (Fin.cons t z) = f x := by
    exact (H.eq_fst t hz).trans (congrArg f (p.property z hz))
  refine ⟨{
    toFun := fun z => h (Fin.cons z.1 z.2)
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro z
    apply hf
    exact (K.fst_eq_snd ⟨p z, (hg0 z).symm⟩).symm.trans (hg0 z)
  · intro z
    apply hf
    exact (K.fst_eq_snd ⟨q z, (hg1 z).symm⟩).symm.trans (hg1 z)
  · intro t z hz
    apply hf
    exact ((K.fst_eq_snd ⟨x, (hgb t z hz).symm⟩).symm.trans
      (hgb t z hz)).trans (congrArg f (p.property z hz)).symm

/-- Compression one dimension above the group degree gives injectivity. -/
theorem inducedMap_injective_of_compression (n : ℕ) (x : X) (f : C(X, Y))
    (hf : Function.Injective f)
    (hc : ∀ g : C((Fin (n + 1) → I), Y), ∃ h : C((Fin (n + 1) → I), X),
      g.HomotopicRel (f.comp h) (g ⁻¹' Set.range f)) :
    Function.Injective (HomotopyGroup.inducedMap n x f) := by
  intro a b
  refine Quotient.inductionOn₂ a b fun p q hpq => ?_
  exact Quotient.sound (homotopic_of_compression n x f hf hc p q (Quotient.exact hpq))

end Submission.Obl.hs304_relative_cube_compression_homotopy_groups
