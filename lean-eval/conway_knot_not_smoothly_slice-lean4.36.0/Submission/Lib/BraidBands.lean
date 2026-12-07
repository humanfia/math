-- Adapted from: here:o011
import Submission.Lib.BraidBands.WordPermutation
import Submission.Lib.BraidBands.KnotTarget

/-! Common knot targets for connected signed band presentations of capped ribbon surfaces. -/

namespace Submission.Lib.BraidBands

open Equiv Equiv.Perm
open Submission.Lib.RibbonPresentation Submission.Lib.BraidLee

/-- The split source of a fusion, before any of the bands are attached. -/
def withUnknots (e : KnotEnd) (m : ℕ) : Diagram :=
  ⟨e.diagram.strands + m, e.diagram.word⟩

/-- Two resolutions of a connected set of bands on a common braid. The
Euler characteristic condition counts bands; it does not specify the order
of attachment or an intermediate knot. -/
theorem commonFusion_of_bands {b : KnotBraid} {n low high : ℕ} (hn : 0 < n)
    (w : List ℤ) (L : List Band) (hL : ∀ B ∈ L, B.Valid n)
    (connected : BandsConnected (wordPerm hn w) (fun B : Band => B.ends hn) L)
    (components : Nat.card (Orbits (wordPerm hn w)) = low + 1)
    (numBands : L.length = low + high)
    (bottom : Movie (withUnknots .unknot low) ⟨n, w⟩ 0)
    (top : Movie (withUnknots (.braid b) high) ⟨n, w ++ L.flatMap Band.word⟩ 0) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨S, sub, hlen, hconn⟩ := select_bands _ _ _ connected
  have hw := (movie_target_valid bottom).2
  have lower := insert_sublist hn (List.nil_sublist S) (fun B hB => hL B (sub.subset hB)) w hw
  have upper := movie_reverse (insert_sublist hn sub hL w hw)
  simp only [List.flatMap_nil, List.append_nil, List.length_nil, Nat.sub_zero] at lower
  have ht := movie_target_valid lower
  have hc := (all_sameCycle_iff hn _ ht.2).mp (by rwa [wordPerm_afterBands])
  obtain ⟨j, markov⟩ := knot_target _ ht hc
  have hl : S.length = low := by omega
  have hu : L.length - S.length = high := by omega
  exact ⟨j, ⟨high, by simpa [hu, withUnknots] using movie_comp (movie_comp top upper) markov⟩,
    ⟨low, by simpa [hl, withUnknots] using movie_comp (movie_comp bottom lower) markov⟩⟩

/-- A connected disk-and-band presentation with d caps. The cap boundaries
are split from the boundary knot. -/
def CappedBandPresentation (b : KnotBraid) : Prop :=
  ∃ (n d : ℕ) (hn : 0 < n) (L : List Band),
    (∀ B ∈ L, B.Valid n) ∧
    BandsConnected (1 : Perm (Fin n)) (fun B : Band => B.ends hn) L ∧
    L.length + 1 = n + d ∧
    Movie (withUnknots (.braid b) d) ⟨n, L.flatMap Band.word⟩ 0

/-- Splitting off d caps from a slice disk reduces the common-fusion theorem
to finding a band presentation of the residual connected ribbon surface. -/
theorem commonFusion_of_capped {b : KnotBraid} (h : CappedBandPresentation b) :
    ∃ j : KnotBraid, Fusion (.braid b) j ∧ Fusion .unknot j := by
  obtain ⟨n, d, hn, L, hv, hconn, hlen, top⟩ := h
  have horb : Nat.card (Orbits (1 : Perm (Fin n))) = n := by
    let e : Orbits (1 : Perm (Fin n)) ≃ Fin n :=
      (Quotient.congr (Equiv.refl _) (rb := Setoid.ker (id : Fin n → Fin n))
        (fun _ _ => sameCycle_one)).trans (Setoid.quotientKerEquivOfSurjective id Function.surjective_id)
    simp [Nat.card_congr e]
  have hbottom : withUnknots .unknot (n-1) = ⟨n, []⟩ := by
    change Diagram.mk (1 + (n-1)) [] = _
    rw [show 1 + (n-1) = n by omega]
  apply commonFusion_of_bands (low := n-1) (high := d) hn [] L hv hconn
  · change Nat.card (Orbits (1 : Perm (Fin n))) = _
    omega
  · omega
  · rw [hbottom]
    exact Movie.refl _ ⟨hn, by simp⟩
  · exact top

end Submission.Lib.BraidBands
