-- Adapted from this LOT tree, o093/x0192 at 34cb04e, Submission/Obl/Piccirillo__boundaryProductOfIncompressibleTorus/TwoFiberBall.lean.
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.FiberRecognition
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling.RelativeCollapse

/-! The inverse image of a polar cap under a two-exceptional-fiber map of spheres. -/

noncomputable section

namespace Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling

open Metric Set Function Topology LeanEval.KnotTheory

private abbrev S3 := OnePoint R3

/-- After collapsing the fiber at zero, all fibers over the finite part of the
target sphere are singletons. -/
private theorem factor_at_pole (f : C(S3,S3)) (hs : Surjective f)
    (hf : ∀ x y, f x = f y → f x = OnePoint.some 0 ∨ f x = OnePoint.infty ∨ x = y)
    {A : Set S3} (hA : IsClosed A) (eA : A = f ⁻¹' {OnePoint.some 0}) :
    ∃ g : C(OnePoint (↥(Aᶜ)),S3), Surjective g ∧
      (∀ x, g (collapseClosed A hA x) = f x) ∧
      (∀ x y, g x ≠ OnePoint.infty → g x = g y → x = y) := by
  let := hA.isOpen_compl.locallyCompactSpace
  obtain ⟨z,hz⟩ := hs (OnePoint.some 0)
  have hn : A.Nonempty := ⟨z,eA.symm ▸ hz⟩
  let p := collapseClosed A hA
  have hp := collapse_closed_surjective hA hn
  let hq : IsQuotientMap p := .of_surjective_continuous hp p.continuous
  have memA (x : S3) : x ∈ A ↔ f x = OnePoint.some 0 := by rw [eA]; rfl
  have hfac : FactorsThrough f p := by
    intro x y h
    rcases (collapse_closed_eq_iff hA x y).mp h with rfl|⟨hx,hy⟩
    · rfl
    · exact ((memA x).mp hx).trans ((memA y).mp hy).symm
  let g := hq.lift f hfac
  have hgf (x : S3) : g (p x) = f x := DFunLike.congr_fun (hq.lift_comp f hfac) x
  refine ⟨g,fun v => ?_,hgf,?_⟩
  · obtain ⟨x,hx⟩ := hs v
    exact ⟨p x,(hgf x).trans hx⟩
  · intro u v
    obtain ⟨x,rfl⟩ := hp u
    obtain ⟨y,rfl⟩ := hp v
    rw [hgf,hgf]
    intro hx hxy
    rcases hf x y hxy with h|h|h
    · exact (collapse_closed_eq_iff hA x y).mpr (Or.inr ⟨(memA x).mpr h,(memA y).mpr (hxy.symm.trans h)⟩)
    · exact (hx h).elim
    · exact congrArg p h

private theorem chart_over_finite {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (g : C(M,S3)) (hs : Surjective g)
    (hr : ∀ x y, g x ≠ OnePoint.infty → g x = g y → x = y)
    {a : M} (ha : g a ≠ OnePoint.infty) :
    ∃ w : R3 → M, IsOpenEmbedding w ∧ a ∈ range w := by
  let R : Set S3 := {OnePoint.infty}ᶜ
  let d := regularRegion g g.continuous.isClosedMap hs R hr
  let e := (sphere_puncture OnePoint.infty).symm.trans d.symm
  let w := Subtype.val ∘ e
  refine ⟨w,(isOpen_compl_singleton.preimage g.continuous).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,?_⟩
  exact ⟨e.symm ⟨a,ha⟩, congrArg Subtype.val (e.apply_symm_apply ⟨a,ha⟩)⟩

/-- A polar cap containing just one of the two exceptional values pulls back to a closed ball. -/
theorem two_fiber_closed_ball (f : C(OnePoint R3,OnePoint R3)) (hs : Surjective f)
    (hf : ∀ x y, f x = f y → f x = OnePoint.some 0 ∨ f x = OnePoint.infty ∨ x = y) :
    Nonempty (↥(f ⁻¹' (OnePoint.some '' closedBall (0 : R3) 1)) ≃ₜ ↥(closedBall (0 : R3) 1)) := by
  let A := f ⁻¹' {OnePoint.some 0}
  have hA : IsClosed A := isClosed_singleton.preimage f.continuous
  obtain ⟨z,hz⟩ := hs (OnePoint.some 0)
  have hn : A.Nonempty := ⟨z,hz⟩
  let := hA.isOpen_compl.locallyCompactSpace
  let p := collapseClosed A hA
  obtain ⟨g,hg,hgf,hr⟩ := factor_at_pole f hs hf hA rfl
  have hga : g OnePoint.infty = OnePoint.some 0 := by
    rw [← (collapse_closed_infty hA z).mpr hz,hgf,hz]
  obtain ⟨w,hw,ha⟩ := chart_over_finite g hg hr (hga ▸ OnePoint.coe_ne_infty _)
  let C := OnePoint.some '' closedBall (0 : R3) 1
  let O := OnePoint.some '' ball (0 : R3) 1
  have ho : IsOpen O := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have hUC : f ⁻¹' O ⊆ f ⁻¹' C := preimage_mono (image_mono ball_subset_closedBall)
  have hAU : A ⊆ f ⁻¹' O := fun x hx => ⟨0,mem_ball_self one_pos,hx.symm⟩
  let sph : S3 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := onePointEquivSphereOfFinrankEq (by simp)
  let := sph.isEmbedding.metrizableSpace
  obtain ⟨H,hH⟩ := relative_collapse_region hA hn
    (fun _ hW hAW => charts_of_collapse hA hn w hw ha hW hAW) (ho.preimage f.continuous) hAU hUC
  have hp := collapse_closed_surjective hA hn
  let E := H.subtype (p := fun x => x ∈ g ⁻¹' C) (q := fun x => x ∈ f ⁻¹' C) (by
    intro x
    obtain ⟨y,rfl⟩ := hp x
    exact (show g (p y) ∈ C ↔ f y ∈ C by rw [hgf]).trans (hH y).symm)
  let d := regularRegion g g.continuous.isClosedMap hg C
    (fun x y hx => hr x y (fun e => OnePoint.infty_notMem_image_coe (e ▸ hx)))
  let D := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage (closedBall (0 : R3) 1)
  exact ⟨(E.symm.trans d).trans D.symm⟩

end Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.Filling
