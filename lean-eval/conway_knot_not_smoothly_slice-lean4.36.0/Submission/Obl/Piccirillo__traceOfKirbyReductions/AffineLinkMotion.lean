import Submission.Obl.Piccirillo__traceOfKirbyReductions.AffineMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RationalMotion

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function LeanEval.KnotTheory
open scoped Topology ContDiff unitInterval

noncomputable section

/-- Carry the regular parametrization itself along an affine embedding. -/
def affineKnot (J : Knot) (L : R3 →L[ℝ] R3) (b : R3) (inj : Injective L) : Knot where
  curve s := L (J.curve s) + b
  smooth := (L.contDiff.comp J.smooth).add contDiff_const
  periodic s := by rw [J.periodic s]
  injOn := fun _ hs _ ht he => J.injOn hs ht (inj (add_right_cancel he))
  immersion s := by
    have hd := (L.hasFDerivAt.comp_hasDerivAt s ((J.smooth.differentiable (by simp) s).hasDerivAt)).add_const b
    change deriv (fun x => L (J.curve x) + b) s ≠ 0
    exact hd.deriv.trans_ne (fun h => J.immersion s (inj (h.trans L.map_zero.symm)))

theorem affineKnot_deriv (J : Knot) (L : R3 →L[ℝ] R3) (b : R3) (inj : Injective L) (s : ℝ) :
    deriv (affineKnot J L b inj).curve s = L (deriv J.curve s) :=
  ((L.hasFDerivAt.comp_hasDerivAt s ((J.smooth.differentiable (by simp) s).hasDerivAt)).add_const b).deriv

/-- Compactly localize an affine change of meridian coordinates on all marked
components at once, without imposing any restriction on its action at infinity. -/
theorem AffineSlices.carry {Φ : TopAmbientIsotopy} (aff : AffineSlices Φ) {ι : Type*} [Fintype ι]
    (J : ι → Knot) (apart : Pairwise fun i j => Disjoint (range (J i).curve) (range (J j).curve)) :
    CarriesIn univ (fun i => range (J i).curve) (fun i => Φ.H 1 '' range (J i).curve) := by
  choose L lin using aff
  have inj (t : ℝ) : Injective (L t) := by
    intro x y eq
    apply LeftInverse.injective (Φ.inv_left t)
    rw [lin t x,lin t y,eq]
  let G (t : I) (i : ι) := affineKnot (J i) (L t) (Φ.H t 0) (inj t)
  have val (t i s) : (G t i).curve s = Φ.H t ((J i).curve s) := (lin ..).symm
  have vel (t i s) : deriv (G t i).curve s = Φ.H t (deriv (J i).curve s) - Φ.H t 0 := by
    rw [affineKnot_deriv,lin]
    abel
  have im (t i) : range (G t i).curve = Φ.H t '' range (J i).curve := by
    rw [← range_comp,show (G t i).curve = Φ.H t ∘ (J i).curve from funext (val t i)]
  have ct : Continuous (fun p : I × ℝ => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  have d := compact_link_move_of_family G isOpen_univ (fun _ _ => subset_univ _)
    (fun t i j ij => by
      change Disjoint (range (G t i).curve) (range (G t j).curve)
      rw [im,im]
      exact Set.disjoint_image_of_injective (LeftInverse.injective (Φ.inv_left (t:ℝ))) (apart ij))
    (fun i => by
      simp_rw [val]
      exact Φ.continuous.comp (ct.prodMk ((J i).smooth.continuous.comp continuous_snd)))
    (fun i => by
      simp_rw [vel]
      exact (Φ.continuous.comp (ct.prodMk (((J i).smooth.continuous_deriv (by simp)).comp continuous_snd))).sub
        (Φ.continuous.comp (ct.prodMk continuous_const))) 0 1
  have h := CarriesIn.of_compact_move d
  change CarriesIn _ (fun i => range (G 0 i).curve) (fun i => range (G 1 i).curve) at h
  simpa only [im,show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ)=1 from rfl,Φ.start,image_id] using h

theorem affineImageKnot (A : R3 ≃ᵃ[ℝ] R3) (J : Knot) :
    ∃ K : Knot, range K.curve = A '' range J.curve := by
  let K := affineKnot J A.linear.toContinuousLinearEquiv.toContinuousLinearMap (A 0) A.linear.injective
  refine ⟨K,?_⟩
  rw [← range_comp]
  apply congrArg range
  funext s
  change A.linear ((J.curve s)) + A 0 = A (J.curve s)
  simpa using (A.map_vadd (0 : R3) (J.curve s)).symm

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
