import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiamondBoundary
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.DiskCircleFamilies
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ReversedSamples

open Set Function Metric LeanEval.KnotTheory
open Submission.Lib.KnotMotion Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__inscribedPolygonRoundings
open scoped Topology ContDiff

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair

noncomputable section

/-- A finite PL equivalence of fine samples of a polygon with those of a
regular smooth disk rim suffices to flatten the original polygon inside W. -/
theorem finitePL_square_of_sampled_rim (P : PLKnot) (f : ℂ → R3)
    {V : Set ℂ} {W : Set R3} (oV : IsOpen V) (dom : closedBall 0 1 ⊆ V)
    (sf : ContDiffOn ℝ ∞ f V) (fi : InjOn f (closedBall 0 1))
    (reg : ∀ x ∈ closedBall 0 1, Injective (fderiv ℝ f x)) (ow : IsOpen W)
    (track : MapsTo f (closedBall 0 1) W)
    (matchRim : SampleEquivalenceIn W (parameter P) (fun s => f (diskCircle s))) :
    ∃ (g : R3 ≃ₜ R3) (a : R3) (A : ℂ →L[ℝ] R3), FinitePL g ∧ EqOn g id Wᶜ ∧
      Injective A ∧ g '' P.image = affineDiskPlane a A '' frontier parameterSquare ∧
      MapsTo (affineDiskPlane a A) parameterSquare W := by
  obtain ⟨r,hr,flat,sampling⟩ := disk_rim_tangent_samples f oV dom sf fi reg ow track
  let a := f 0
  let A := r • fderiv ℝ f 0
  have ia : Injective A := fun x y e =>
    reg 0 (mem_closedBall_self zero_le_one) (smul_right_injective R3 hr.1.ne' e)
  have nearby (z : ℂ) (hz : ‖z‖ ≤ 2) : a+A z ∈ W := by
    have mem : r • z ∈ closedBall (0:ℂ) (2*r) := by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,mul_comm 2]
      exact mul_le_mul_of_nonneg_left hz hr.1.le
    simpa only [a,A,smul_apply,map_smul] using flat _ mem
  let diamond (s : ℝ) := a+A (diamondRim s)
  let Q := sampledPolygon 4 (by decide) diamond
  have Qend : diamond = parameter Q := (affine_diamond_parameter a A).symm
  have path := (affine_diamond_projected a A ia).sampleEquivalenceIn ow
    (fun t s => nearby _ (diamondPoint_norm t (diskCircle_norm s).le))
  have last : SampleEquivalenceIn W (fun s => a+A (diskCircle s)) diamond := by
    simpa only [diamond,diamondRim,diamondPoint_zero] using path
  have samples := sampling.trans last
  obtain ⟨g,hg,off,boundary⟩ := finitePL_of_sample_equivalence_in P Q (.inl rfl) (.inl Qend)
    (matchRim.trans samples)
  exact ⟨g,a,A,hg,off,ia,boundary.trans (affine_diamond_boundary a A).symm,
    fun _ hp => nearby _ (squareDiamond_bounded hp)⟩

/-- Move a polygon onto the boundary of a flat square in W when a projected
family from that polygon ends on the rim of a smooth embedded disk in W.
The disk and the moving boundary may use independent circle parameters. -/
theorem finitePL_square_of_smooth_disk (P : PLKnot) {F : unitInterval → ℝ → R3}
    (family : ProjectedFamily F) (start : F 0 = parameter P) (f : ℂ → R3)
    {V : Set ℂ} {W : Set R3} (oV : IsOpen V) (dom : closedBall 0 1 ⊆ V)
    (sf : ContDiffOn ℝ ∞ f V) (fi : InjOn f (closedBall 0 1))
    (reg : ∀ x ∈ closedBall 0 1, Injective (fderiv ℝ f x)) (ow : IsOpen W)
    (track : MapsTo f (closedBall 0 1) W) (inside : ∀ t s, F t s ∈ W)
    (rim : range (fun s => f (diskCircle s)) = range (F 1)) :
    ∃ (g : R3 ≃ₜ R3) (a : R3) (A : ℂ →L[ℝ] R3), FinitePL g ∧ EqOn g id Wᶜ ∧
      Injective A ∧ g '' P.image = affineDiskPlane a A '' frontier parameterSquare ∧
      MapsTo (affineDiskPlane a A) parameterSquare W := by
  have circ (s : ℝ) : diskCircle s ∈ closedBall (0:ℂ) 1 :=
    mem_closedBall_zero_iff.mpr (diskCircle_norm s).le
  have matched := family.match_samples_in_open ow inside
    (sf.continuousOn.comp_continuous diskCircle_smooth.continuous (fun s => dom (circ s)))
    (fun s => congrArg f (diskCircle_periodic s))
    (fun s hs z hz eq => diskCircle_injective hs hz (fi (circ s) (circ z) eq)) rim
  exact finitePL_square_of_sampled_rim P f oV dom sf fi reg ow track (start ▸ matched)

/-- Pull back a flat square by the inverse ambient PL map. The resulting
embedding of the plane selects among finitely many affine formulas, its
whole parameter square lies inside W, and its boundary is exactly P. -/
theorem embedded_square_of_finitePL (P : PLKnot) {W : Set R3}
    {g : R3 ≃ₜ R3} {a : R3} {A : ℂ →L[ℝ] R3} (hg : FinitePL g)
    (off : EqOn g id Wᶜ) (inj : Injective A)
    (rim : g '' P.image = affineDiskPlane a A '' frontier parameterSquare)
    (inside : MapsTo (affineDiskPlane a A) parameterSquare W) :
    ∃ D : (ℝ × ℝ) → R3, Continuous D ∧ Injective D ∧
      (∃ E : Finset ((ℝ × ℝ) →ᵃ[ℝ] R3), ∀ x, ∃ T ∈ E, D x = T x) ∧
        MapsTo D parameterSquare W ∧ D '' frontier parameterSquare = P.image := by
  classical
  let B := affineDiskPlane a A
  let D := g.symm ∘ B
  have cB : Continuous B := continuous_const.add (A.continuous.comp squareDiamond.continuous_of_finiteDimensional)
  have iB : Injective B := fun x y e => squareDiamond_injective (inj (add_left_cancel e))
  obtain ⟨E,hE⟩ := ((finitePL_iff_formulas _).mp (finitePL_symm hg)).2
  refine ⟨D,g.symm.continuous.comp cB,g.symm.injective.comp iB,⟨E.image (·.comp B),fun x => ?_⟩,?_,?_⟩
  · obtain ⟨T,hT,e⟩ := hE (B x)
    exact ⟨T.comp B,Finset.mem_image_of_mem _ hT,e⟩
  · intro x hx
    by_contra outside
    have fixed : g (D x) = D x := off outside
    change g (g.symm (B x)) = D x at fixed
    rw [g.apply_symm_apply] at fixed
    exact outside (fixed ▸ inside hx)
  · rw [show D = g.symm ∘ B from rfl,image_comp,show B '' frontier parameterSquare = g '' P.image from rim.symm]
    exact g.toEquiv.symm_image_image P.image

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair
