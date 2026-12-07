import Submission.Lib.AffineApproximation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PolyhedralLipschitzExtension

open LeanEval.KnotTheory Set Function
open Submission.Lib.AffineApproximation Submission.Lib.CubicalNeighborhood
open scoped ContDiff NNReal

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

private theorem formulas_of_sign_cells (q : R3 → R3) (cuts : Finset Cut)
    (h : ∀ x, ∃ A : R3 →ᵃ[ℝ] R3, ∀ y, KeepsSigns cuts x y → q y = A y) :
    AffineFormulasOn q univ := by
  classical
  let signs (x : R3) (L : cuts) : Bool := decide (0 ≤ L.val x)
  let point (s : range signs) : R3 := s.property.choose
  choose A hA using h
  refine ⟨Finset.univ.image (fun s : range signs => A (point s)), fun x _ => ?_⟩
  let s : range signs := ⟨signs x, mem_range_self x⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), hA _ _ ?_⟩
  intro L hL hp
  have he := congrFun s.property.choose_spec (⟨L,hL⟩ : cuts)
  change decide (0 ≤ L (point s)) = decide (0 ≤ L x) at he
  simpa [hp] using he.symm

/-- The piecewise affine approximation has small Lipschitz error even on
segments that cross many of its cells. -/
theorem approximate_smooth_with_small_error {B : Set R3} (hc : IsCompact B) (hne : B.Nonempty)
    (hconv : Convex ℝ B) {f : R3 → R3} (hf : ContDiff ℝ ∞ f) {δ : ℝ≥0} (hd : 0 < δ) :
    ∃ q : R3 → R3, Continuous q ∧ AffineFormulasOn q univ ∧
      (∀ x ∈ B, dist (q x) (f x) < δ) ∧ LipschitzOnWith δ (fun x => q x - f x) B := by
  obtain ⟨q,cuts,cq,hq⟩ := approximate_on_cells hc hne hconv hf (show 0 < (δ : ℝ) from hd)
  refine ⟨q,cq,formulas_of_sign_cells q cuts (fun x => ?_),fun x hx => ?_,?_⟩
  · obtain ⟨A,hA,_⟩ := hq x
    exact ⟨A,hA⟩
  · obtain ⟨_,_,h⟩ := hq x
    exact (h x hx (fun _ _ hp => hp)).1
  · apply lipschitzOn_of_cell_derivatives cuts hconv (cq.sub hf.continuous)
    intro x _
    obtain ⟨A,he,ha⟩ := hq x
    let C : R3 →ᴬ[ℝ] R3 := ⟨A,A.continuous_of_finiteDimensional⟩
    refine ⟨fun y => A y - f y, fun y => A.linear.toContinuousLinearMap - fderiv ℝ f y,
      fun y hy => congrArg (· - f y) (he y hy.2), fun y hy => ⟨?_,?_⟩⟩
    · exact C.hasFDerivAt.sub (hf.differentiable (by simp) y).hasFDerivAt
    · simpa only [dist_eq_norm] using (ha y hy.1 hy.2).2.le

/-- Approximate a smooth map on a convex compact set with an exact prescribed
polyhedral trace. The Lipschitz error is controlled by the trace error and
the tolerance of the unconstrained approximation. -/
theorem approximate_smooth_with_trace {B S : Set R3} (hc : IsCompact B) (hne : B.Nonempty)
    (hconv : Convex ℝ B) {f : R3 → R3} (hf : ContDiff ℝ ∞ f)
    {ι : Type*} [Fintype ι] [Nonempty ι] (V : ι → Finset R3) (hV : ∀ i, (V i).Nonempty)
    (hS : S = ⋃ i, convexHull ℝ (V i : Set R3)) (hSB : S ⊆ B)
    (u : R3 → R3) (hu : AffineFormulasOn u S) {k δ : ℝ≥0}
    (hk : LipschitzOnWith k (fun x => u x - f x) S) (hd : 0 < δ) :
    ∃ p : R3 → R3, Continuous p ∧ AffineFormulasOn p univ ∧ EqOn p u S ∧
      LipschitzOnWith (δ + 21*(k+δ)) (fun x => p x - f x) B := by
  obtain ⟨q,cq,fq,_,hq⟩ := approximate_smooth_with_small_error hc hne hconv hf hd
  have ferr : AffineFormulasOn (fun x => u x - q x) S := by
    obtain ⟨F,hF⟩ := fq
    exact hu.sub ⟨F,fun x _ => hF x (mem_univ _)⟩
  have lerr : LipschitzOnWith (k+δ) (fun x => u x - q x) S := by
    simpa only [sub_sub_sub_cancel_right] using hk.sub (hq.mono hSB)
  obtain ⟨e,le',eqe,fe⟩ := extend_polyhedral_vector V hV hS _ lerr ferr
  refine ⟨fun x => q x + e x,cq.add le'.continuous,fq.add fe,fun x hx => ?_,?_⟩
  · change q x + e x = u x
    simp only [eqe hx, add_sub_cancel]
  · convert hq.add le'.lipschitzOnWith using 1
    funext x
    change q x + e x - f x = q x - f x + e x
    simp only [sub_eq_add_neg,add_right_comm]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
