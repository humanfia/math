import Mathlib

open Metric Set EuclideanGeometry Filter Topology

/--
A closed subset $S$ of $\mathbb{R}^2$ lies in $a < x < b$. Show that its projection on the y-axis is closed.
-/
theorem putnam_1970_b3
(S : Set (ℝ × ℝ))
(a b : ℝ)
(hab : a < b)
(hS : ∀ s ∈ S, s.1 ∈ Ioo a b)
(hSclosed : IsClosed S)
: IsClosed {y | ∃ x : ℝ, ⟨x,y⟩ ∈ S} :=
by
  let K : Set ℝ := Icc a b
  have _ : K.Nonempty := ⟨a, le_rfl, le_of_lt hab⟩
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_Icc : IsCompact K)
  let T : Set (K × ℝ) := {p | ((p.1 : ℝ), p.2) ∈ S}
  have hTclosed : IsClosed T := by
    change IsClosed ((fun p : K × ℝ => ((p.1 : ℝ), p.2)) ⁻¹' S)
    exact hSclosed.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hproj_closed : IsClosed (Prod.snd '' T) :=
    (isClosedMap_snd_of_compactSpace (X := K) (Y := ℝ)) T hTclosed
  have hseteq : Prod.snd '' T = {y | ∃ x : ℝ, ⟨x, y⟩ ∈ S} := by
    ext y
    constructor
    · rintro ⟨p, hpT, rfl⟩
      exact ⟨(p.1 : ℝ), hpT⟩
    · rintro ⟨x, hxS⟩
      have hxIcc : x ∈ K := by
        have hxIoo : x ∈ Ioo a b := hS (x, y) hxS
        exact ⟨hxIoo.1.le, hxIoo.2.le⟩
      refine ⟨(⟨x, hxIcc⟩, y), ?_, rfl⟩
      exact hxS
  simpa [hseteq] using hproj_closed
