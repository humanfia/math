import Submission.CoordinateKoszul
import Submission.FaceRingKoszulBigraded

namespace Submission.Helpers.FaceRing

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V]

/-!
The row-change construction only needs the elementary rank formula below
from the former coordinate-component development.  The componentwise
detour is otherwise independent of the normalized mapping-cone proof.
-/

omit [Fintype V] in
lemma card_filter_lt_orderEmbOfFin
    (s : Finset V) {r : ℕ} (hs : s.card = r)
    (i : Fin r) :
    (s.filter (· < s.orderEmbOfFin hs i)).card = i := by
  let e : Fin r ↪o V := s.orderEmbOfFin hs
  have hsimage : Finset.image e Finset.univ = s :=
    s.image_orderEmbOfFin_univ hs
  calc
    (s.filter (· < s.orderEmbOfFin hs i)).card =
        ((Finset.image e Finset.univ).filter (· < e i)).card := by
      rw [hsimage]
    _ = (Finset.image e
          (Finset.univ.filter fun j => e j < e i)).card := by
      rw [Finset.filter_image]
    _ = (Finset.univ.filter fun j : Fin r => e j < e i).card := by
      exact Finset.card_image_of_injective _ e.injective
    _ = (Finset.univ.filter fun j : Fin r => j < i).card := by
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        OrderEmbedding.lt_iff_lt]
    _ = i := by
      simp only [Finset.filter_gt_eq_Iio, Fin.card_Iio]

end

end Submission.Helpers.FaceRing
