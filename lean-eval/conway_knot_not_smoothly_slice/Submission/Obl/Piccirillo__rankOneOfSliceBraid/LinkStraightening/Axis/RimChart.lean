-- Adapted from this LOT tree, o154/6b16d33 at 6b16d33, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RimChart.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RimParameters
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.CapCompression

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (HasAffineFormulasAt)
open Submission.Obl.Piccirillo__collarTriangulatedRegion

noncomputable section

abbrev Frame := (V × ℝ) ≃ᵃ[ℝ] R3

def sheet (H : Frame) : V →ᵃ[ℝ] R3 :=
  H.toAffineMap.comp ((AffineMap.id ℝ V).prod (AffineMap.const ℝ V (0:ℝ)))

def coords (H : Frame) : R3 →ᵃ[ℝ] V := AffineMap.fst.comp H.symm.toAffineMap

@[simp] theorem coords_sheet (H : Frame) (x : V) : coords H (sheet H x) = x :=
  congrArg Prod.fst (H.symm_apply_apply (x,0))

theorem sheet_inj (H : Frame) : Function.Injective (sheet H) := fun _ _ eq =>
  by simpa only [coords_sheet] using congrArg (coords H) eq

private def lift (H : Frame) (e : Rim ≃ₜ Rim) : R3 ≃ₜ R3 :=
  let A := H.toContinuousAffineEquiv.toHomeomorph
  (A.symm.trans ((extend e).prodCongr (Homeomorph.refl ℝ))).trans A

private theorem lift_sheet (H : Frame) (e : Rim ≃ₜ Rim) (x : Rim) :
    lift H e (sheet H x) = sheet H (e x) := by
  change H (extend e (H.symm (H (x.val,0))).1,(H.symm (H (x.val,0))).2) = H ((e x).val,0)
  rw [H.symm_apply_apply,extend_rim]

private theorem lift_germ (H : Frame) (e : Rim ≃ₜ Rim) (p : Rim) (F : Finset (V →ᵃ[ℝ] V))
    (near : ∀ᶠ x in 𝓝 p, ∃ A ∈ F, (e x : V) = A x) : PLAt (lift H e) (sheet H p) := by
  classical
  obtain ⟨G,hG⟩ := extend_germ e p F near
  let piece (A : V →ᵃ[ℝ] V) := H.toAffineMap.comp ((A.prodMap (AffineMap.id ℝ ℝ)).comp H.symm.toAffineMap)
  have tp := (coords H).continuous_of_finiteDimensional.tendsto (sheet H p)
  rw [coords_sheet] at tp
  refine ⟨G.image piece,?_⟩
  filter_upwards [tp.eventually hG] with x ⟨A,hA,hx⟩
  refine ⟨piece A,Finset.mem_image_of_mem piece hA,?_⟩
  change H (extend e (coords H x),(H.symm x).2) = H (A (coords H x),(H.symm x).2)
  rw [hx]

/-- Reparametrize a setwise unknot chart so that it follows the specified
polygonal subarc exactly and retains a full PL germ at a chosen interior
point. The initial chart need only be PL over that one physical point. -/
theorem realize_rim_arc (H : Frame) (q P : R3 ≃ₜ R3) (cP : AffineCharts P)
    (f : ℝ → V) (cf : ContinuousOn f unitInterval) (fi : InjOn f unitInterval)
    (sf : MapsTo f unitInterval Rim)
    (rim : ∀ t ∈ unitInterval, P (sheet H (f t)) ∈ q '' (sheet H '' Rim))
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (pl : PLAt q (q.symm (P (sheet H (f t))))) :
    ∃ Q : R3 ≃ₜ R3, Q '' (sheet H '' Rim) = q '' (sheet H '' Rim) ∧
      (∀ u ∈ unitInterval, Q (sheet H (f u)) = P (sheet H (f u))) ∧ PLAt Q (sheet H (f t)) := by
  classical
  let k := P.trans q.symm
  let g (s : ℝ) := coords H (k (sheet H (f s)))
  have cs := (sheet H).continuous_of_finiteDimensional
  have cg : ContinuousOn g unitInterval := (coords H).continuous_of_finiteDimensional.comp_continuousOn
    (k.continuous.comp_continuousOn (cs.comp_continuousOn cf))
  have trace (s : ℝ) (hs : s ∈ unitInterval) :
      g s ∈ Rim ∧ sheet H (g s) = k (sheet H (f s)) := by
    obtain ⟨_,⟨z,hz,rfl⟩,eq⟩ := rim s hs
    have val : k (sheet H (f s)) = sheet H z := q.symm_apply_eq.mpr eq.symm
    have flat : g s = z := by change coords H (k _) = z; rw [val,coords_sheet]
    exact ⟨flat ▸ hz,(congrArg (sheet H) flat).trans val.symm⟩
  have ig : InjOn g unitInterval := fun x hx y hy eq => fi hx hy ((sheet_inj H) (k.injective
    ((trace x hx).2.symm.trans ((congrArg (sheet H) eq).trans (trace y hy).2))))
  obtain ⟨e,act⟩ := match_rim_parameters f g cf fi sf cg ig (fun _ hs => (trace _ hs).1)
  let p : Rim := ⟨f t,sf (Ioo_subset_Icc_self ht)⟩
  have point (u : ℝ) (hu : u ∈ unitInterval) : lift H e (sheet H (f u)) = k (sheet H (f u)) := by
    rw [lift_sheet H e (⟨f u,sf hu⟩ : Rim),act u hu]
    exact (trace u hu).2
  obtain ⟨F,hF⟩ := cP.forward
  have pc : HasAffineFormulasAt P (sheet H p) := ⟨F,Eventually.of_forall hF⟩
  have pi : HasAffineFormulasAt q.symm (P (sheet H p)) := by
    change PLAt q.symm (P (sheet H (f t)))
    simpa only [q.apply_symm_apply] using inverse_PLAt pl
  obtain ⟨G,hG⟩ := pi.comp pc P.continuous.continuousAt
  let piece (A : R3 →ᵃ[ℝ] R3) := (coords H).comp (A.comp (sheet H))
  have prep : ∀ᶠ z in 𝓝 p, ∃ A ∈ G.image piece, (e z : V) = A z := by
    have lp := (cs.comp (continuous_subtype_val (p := fun x : V => x ∈ Rim))).tendsto p
    filter_upwards [near_in_arc f cf fi sf ht,lp.eventually hG] with z ⟨u,hu,eq⟩ ⟨A,hA,agree⟩
    have zEq : z = ⟨f u,sf hu⟩ := Subtype.ext eq.symm
    refine ⟨piece A,Finset.mem_image_of_mem piece hA,?_⟩
    have ea : (e z : V) = g u := zEq ▸ act u hu
    exact ea.trans (congrArg (coords H) ((congrArg (fun v => k (sheet H v)) eq).trans agree))
  have plB := lift_germ H e p _ prep
  let Q := (lift H e).trans q
  refine ⟨Q,?_,fun u hu => (congrArg q (point u hu)).trans (q.apply_symm_apply _),?_⟩
  · have same : lift H e '' (sheet H '' Rim) = sheet H '' Rim := by
      apply Subset.antisymm
      · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
        exact ⟨_,(e ⟨x,hx⟩).2,(lift_sheet H e ⟨x,hx⟩).symm⟩
      · rintro _ ⟨x,hx,rfl⟩
        let y := e.symm ⟨x,hx⟩
        exact ⟨_,mem_image_of_mem (sheet H) y.2,(lift_sheet H e y).trans
          (congrArg (fun z : Rim => sheet H z) (e.apply_symm_apply ⟨x,hx⟩))⟩
    change (q ∘ lift H e) '' _ = _
    exact (image_image (g := q) (f := lift H e) (s := sheet H '' Rim)).symm.trans (congrArg (q '' ·) same)
  · have fix : lift H e (sheet H p) = q.symm (P (sheet H p)) := point t (Ioo_subset_Icc_self ht)
    have atP : HasAffineFormulasAt q (lift H e (sheet H p)) := fix ▸ pl
    exact atP.comp plB (lift H e).continuous.continuousAt

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock
