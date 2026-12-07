import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SmoothCorners

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Function Filter LeanEval.KnotTheory
open Lib.OrientedPolygonMoves Lib.PolygonalMoves
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier component_subset loop_range)
open scoped Topology unitInterval ContDiff
noncomputable section

def shift (a : I) (v : R3) : R3 := (1-(a:ℝ)) • v

/-- The union of the translated source links from displacement v to zero. -/
def swept (L : Set PLKnot) (v : R3) : Set R3 := ⋃ a : I, (fun x => x + shift a v) '' carrier L

theorem mem_swept {L : Set PLKnot} {x : R3} (hx : x ∈ carrier L) (v : R3) (a : I) :
    x + shift a v ∈ swept L v := mem_iUnion.mpr ⟨a,mem_image_of_mem _ hx⟩

/-- A compactly supported homeomorphism need only be differentiable on a
translation sweep of the link, with continuously varying nonsingular derivative
there, to give a finite PL map of the oriented endpoint links. -/
theorem finitePL_of_regular_sweep (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (h : R3 ≃ₜ R3) (carry : CarriesLink h L M) (v : R3)
    (fixed : ∀ x ∈ carrier L, h (x+v) = x+v)
    (D : R3 → R3 →L[ℝ] R3) (cont : ContinuousOn D (swept L v))
    (diff : ∀ x ∈ swept L v, HasFDerivAt (h : R3 → R3) (D x) x)
    (reg : ∀ x ∈ swept L v, ∃ B : R3 →L[ℝ] R3, LeftInverse B (D x)) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  let F (a : I) (x : R3) := h (x+shift a v) - shift a v
  have sh : Continuous (fun a : I => shift a v) := by unfold shift; fun_prop
  have cf : Continuous (uncurry F) := (h.continuous.comp (continuous_snd.add (sh.comp continuous_fst))).sub (sh.comp continuous_fst)
  have init (P : PLKnot) (hp : P ∈ L) (t : ℝ) : F 0 (loop P t) = loop P t := by
    have hx : loop P t ∈ carrier L := component_subset hp ((loop_range P) ▸ mem_range_self t)
    simp [F,shift,fixed _ hx]
  have endF : F 1 = h := by funext x; simp [F,shift]
  refine finitePL_of_ordered_maps L M hL hM F cf ?_ init (endF ▸ carry) ?_
  · intro a x y eq
    exact add_right_cancel (h.injective (sub_left_inj.mp eq))
  · intro P hp
    let C (a : I × R3) := D (a.2 + shift a.1 v)
    have member (a : I) (t : ℝ) : plCurve P.vertices t + shift a v ∈ swept L v := by
      exact mem_swept (component_subset hp ((Lib.PolygonPresentations.image_eq_range_curve P).symm ▸ mem_range_self t)) v a
    apply locally_ordered_on_polygon F C P (hL.2.1 P hp)
    · exact cont.comp_continuous (((continuous_pl P).comp continuous_snd).add (sh.comp continuous_fst)) (fun z => member z.1 z.2)
    · intro a t
      let x := plCurve P.vertices t
      have df := (diff _ (member a t)).comp x ((hasFDerivAt_id x).add_const (shift a v))
      change HasFDerivAt (fun y : R3 => h (y+shift a v) - shift a v) (D (x+shift a v)) x
      simpa only [comp_apply,id_eq,ContinuousLinearMap.comp_id] using df.sub_const (shift a v)
    · exact fun a t => reg _ (member a t)

theorem translated_outside {L : Set PLKnot} (hL : L.Finite) {K : Set R3} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ v : R3, M < ‖v‖ → ∀ x ∈ carrier L, x+v ∉ K := by
  have bounded : Bornology.IsBounded (carrier L) :=
    (Bornology.isBounded_biUnion hL).2 fun P _ =>
      (P.vertices.finite_toSet.isCompact_convexHull ℝ).isBounded.subset (Lib.PolygonPresentations.polygon_subset_convexHull P)
  obtain ⟨a,ha⟩ := isBounded_iff_forall_norm_le.mp bounded
  obtain ⟨b,hb⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  refine ⟨a+b,fun v large x hx bad => ?_⟩
  have bound := norm_sub_le (x+v) x
  rw [add_sub_cancel_left] at bound
  linarith [ha x hx,hb _ bad]

/-- The oriented polygon-pair theorem for continuously differentiable
homeomorphisms with continuously differentiable inverse. -/
theorem finitePL_of_compact_diffeomorphism (L M : Set PLKnot) (hL : IsLink L) (hM : IsLink M)
    (h : R3 ≃ₜ R3) (K : Set R3) (hK : IsCompact K) (fix : EqOn h id Kᶜ)
    (carry : CarriesLink h L M) (hs : ContDiff ℝ 1 (h : R3 → R3))
    (hi : Differentiable ℝ (h.symm : R3 → R3)) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  obtain ⟨r,away⟩ := translated_outside hL.1 hK
  obtain ⟨v,big⟩ := NormedSpace.exists_lt_norm ℝ R3 r
  have df := hs.differentiable (by decide)
  apply finitePL_of_regular_sweep L M hL hM h carry v (fun x hx => fix (away v big x hx))
    (fderiv ℝ h) (hs.continuous_fderiv (by decide)).continuousOn (fun x _ => (df x).hasFDerivAt)
  intro x _
  refine ⟨fderiv ℝ h.symm (h x),fun z => ?_⟩
  have dc := (hi (h x)).hasFDerivAt.comp x (df x).hasFDerivAt
  rw [show (h.symm : R3 → R3) ∘ h = id from funext h.symm_apply_apply] at dc
  exact congrArg (fun T : R3 →L[ℝ] R3 => T z) (dc.unique (hasFDerivAt_id x))

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
