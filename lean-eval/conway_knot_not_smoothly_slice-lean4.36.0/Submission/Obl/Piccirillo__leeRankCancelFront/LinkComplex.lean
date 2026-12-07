import Submission.Obl.Piccirillo__leeRankCrossingSmoothing.BandRank
import Submission.Obl.Piccirillo__leeBoundariesAreCycles.ColorCube
import Submission.Lib.LeeKnotCompletion

namespace Submission.Obl.Piccirillo__leeRankCancelFront

open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeRankCrossingSmoothing
open scoped Classical

noncomputable section
attribute [local instance] smoothCircleFintype

/-- A nonzero entry belongs to an edge with compatible labels. -/
theorem edge_of_ne {d : Diagram} {a z : Enhancement d} (h : coefficient a z ≠ 0) :
    ∃ j, cubeEdge j a.1 z.1 ∧ saddleLabels j a z := by
  by_contra! hn
  apply h
  unfold coefficient
  apply Finset.sum_eq_zero
  intro j _
  exact ite_eq_right (fun he => hn j he.1 he.2)

/-- The square and the bidegree bounds on the frozen differential. -/
structure CubeLaws (d : Diagram) : Prop where
  square : Submission.Lib.LeeKnotCompletion.Square d
  degree : ∀ a z : Enhancement d, coefficient a z ≠ 0 →
    homDegree z = homDegree a + 1 ∧ quantumDegree a ≤ quantumDegree z

private def sumUsing {X : Type} (i : Fintype X) (f : X → ℚ) : ℚ := ∑ x, f x

private theorem sumUsing_congr {X : Type} (i j : Fintype X) (f : X → ℚ) :
    sumUsing i f = sumUsing j f := by rw [Subsingleton.elim i j]

private theorem knotLaws (b : Submission.Lib.BraidLee.KnotBraid) :
    CubeLaws ⟨b.strands, b.word⟩ where
  square a z := (sumUsing_congr _ _ (fun x => coefficient x z * coefficient a x)).trans
    (Piccirillo__leeBoundariesAreCycles.sum_coefficient_comp b a z)
  degree a z h := ⟨Piccirillo__leeBoundariesAreCycles.homDegree_of_coefficient_ne_zero (b := b) h,
    by rcases Submission.Lib.LeeSaddles.quantumDegree_of_coefficient_ne_zero (b := b) h with h | h <;>
         change Submission.Lib.BraidLee.quantumDegree (b := b) a ≤ Submission.Lib.BraidLee.quantumDegree z <;> omega⟩

private theorem positive_face_laws {d : Diagram} (L : CubeLaws d) (hd : d.Valid)
    (j : Crossing d) (hlen : 1 < d.word.length) (hj : oriented d j = false) :
    CubeLaws (eraseCrossing d j) := by
  let e := eraseEnhancement j hlen
  have hz (a : Face j (oriented d j)) : a.val.1 j = false := a.property.trans hj
  have coeff (a z : Face j (oriented d j)) : coefficient (e a) (e z) = coefficient a.val z.val := by
    simpa [eraseSign, hz, e] using (erase_coefficient j hlen a z).symm
  constructor
  · let castFace : Face j false ≃ Face j (oriented d j) :=
      ⟨fun a => ⟨a.val,a.property.trans hj.symm⟩, fun a => ⟨a.val,hz a⟩, fun _ => rfl, fun _ => rfl⟩
    apply Submission.Lib.LeeKnotCompletion.square_zeroFace j (castFace.trans e) _ L.square
    exact fun a z => coeff (castFace a) (castFace z)
  · rintro a z
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨z,rfl⟩ := e.surjective z
    rw [coeff]
    intro hn
    obtain ⟨hh,hq⟩ := L.degree _ _ hn
    change homDegree (eraseEnhancement _ _ _) = _ ∧ quantumDegree (eraseEnhancement _ _ _) ≤ _
    simp only [e, erase_homDegree, erase_quantumDegree hd, faceQuantumDegree]
    exact ⟨hh, by omega⟩

theorem diagram_laws {d : Diagram} (hd : d.Valid) (hw : d.word ≠ []) : CubeLaws d := by
  apply Submission.Lib.LeeKnotCompletion.of_positive_faces CubeLaws knotLaws _ d hd hw
  intro n w g hd hw hg hn L
  let d' : Diagram := ⟨n,g::w⟩
  let j : Crossing d' := ⟨0, by simp [d']⟩
  have hd' : d'.Valid := ⟨hd.1, by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨Int.natAbs_pos.mpr hg.ne',hn⟩
    exact hd.2 i hi⟩
  have len := List.length_pos_iff.mpr hw
  exact positive_face_laws L hd' j (by simp; omega) (by simpa [d', j, oriented] using hg.not_gt)

def flow (d : Diagram) (dual : Bool) : Matrix (Enhancement d) (Enhancement d) ℚ :=
  if dual then (fullDifferential d).transpose else fullDifferential d

theorem flow_edge {d : Diagram} {dual : Bool} {z a : Enhancement d} (h : flow d dual z a ≠ 0) :
    ∃ j, a.1 j = dual ∧ z.1 j = !dual ∧ (∀ l ≠ j, a.1 l = z.1 l) ∧
      (if dual then saddleLabels j z a else saddleLabels j a z) := by
  cases dual
  · obtain ⟨j, ⟨hx,hy,he⟩,hs⟩ := edge_of_ne h
    exact ⟨j,hx,hy,he,hs⟩
  · obtain ⟨j, ⟨hx,hy,he⟩,hs⟩ := edge_of_ne h
    exact ⟨j,hy,hx,fun k hk => (he k hk).symm,hs⟩

theorem flow_square {d : Diagram} (L : CubeLaws d) (dual : Bool) : flow d dual * flow d dual = 0 := by
  have sq : fullDifferential d * fullDifferential d = 0 := by
    ext z a
    exact (sumUsing_congr _ _ (fun x => coefficient x z * coefficient a x)).trans (L.square a z)
  cases dual
  · exact sq
  · change (fullDifferential d).transpose * _ = _
    rw [show flow d true = (fullDifferential d).transpose from rfl, ← Matrix.transpose_mul, sq, Matrix.transpose_zero]

theorem flow_degree {d : Diagram} (L : CubeLaws d) {dual : Bool} {z a : Enhancement d}
    (h : flow d dual z a ≠ 0) :
    homDegree z = homDegree a + (if dual then -1 else 1) ∧
      signedDegree dual (quantumDegree a) ≤ signedDegree dual (quantumDegree z) := by
  cases dual
  · exact L.degree _ _ h
  · obtain ⟨hh,hq⟩ := L.degree _ _ h
    exact ⟨by dsimp; omega, neg_le_neg hq⟩

end
end Submission.Obl.Piccirillo__leeRankCancelFront
