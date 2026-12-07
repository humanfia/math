import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RectangleArcs
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcChartUnion

open Set Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section

private theorem axis_image (b : ℝ) : vert 0 '' Icc (-b) b = central b := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩; rw [vert_apply]; exact ⟨rfl,ht⟩
  · rintro ⟨h,hz⟩; exact ⟨z 1,hz,(vert_apply ..).trans (xy_ext h.symm rfl)⟩

/-- Assign a given clock to the vertical part of the model rectangle and
a parametrization of the other physical arc to its remaining five segments. -/
theorem two_arc_clock {b : ℝ} (bp : 0 < b) (b3 : b < 3) (k : ℝ → R3)
    (ck : ContinuousOn k (Icc (-b) b)) (ik : InjOn k (Icc (-b) b))
    (pk : ∃ S : Finset (ℝ →ᵃ[ℝ] R3), ∀ t ∈ Icc (-b) b, ∃ L ∈ S, k t = L t)
    {B : Set R3} (Bpath : PolyArc (k (-b)) (k b) B)
    (meet : ∀ z ∈ k '' Icc (-b) b, z ∈ B → z = k (-b) ∨ z = k b) :
    ∃ e : perimeter.carrier ≃ₜ (k '' Icc (-b) b ∪ B : Set R3), ChartFormulas e ∧
      ∀ t ∈ Icc (-b) b, ∃ p : perimeter.carrier, p.val = xy 0 t ∧ (e p).val = k t := by
  let I := Icc (-b) b
  let J := Icc (0:ℝ) 1
  let A := k '' I
  have nondeg : -b < b := by linarith
  have lo : -b ∈ I := left_mem_Icc.mpr nondeg.le
  have up : b ∈ I := right_mem_Icc.mpr nondeg.le
  have zero : (0:ℝ) ∈ J := left_mem_Icc.mpr zero_le_one
  have one : (1:ℝ) ∈ J := right_mem_Icc.mpr zero_le_one
  have vinj : Injective (vert 0) := fun x y eq => by simpa [vert_apply] using congrArg (· 1) eq
  have cu : IsCompact (central b) := axis_image b ▸ isCompact_Icc.image (vert 0).continuous_of_finiteDimensional
  obtain ⟨e,pe,on_axis⟩ := arc_correspondence nondeg (vert 0) k
    (vert 0).continuous_of_finiteDimensional.continuousOn ck vinj.injOn ik (axis_image b) rfl
    ⟨{vert 0},fun t _ => ⟨_,by simp,rfl⟩⟩ pk
  obtain ⟨s,cs,ps,is,imS,s0,s1⟩ := exterior_clock bp b3
  obtain ⟨f,cf,pf,ij,imF,f0,f1⟩ := Crosscut.arc_clock Bpath
  have cv : IsCompact (exterior b) := imS ▸ isCompact_Icc.image cs
  obtain ⟨F,hF⟩ := ps
  obtain ⟨G,hG⟩ := pf
  obtain ⟨v,pv,on_ext⟩ := arc_correspondence zero_lt_one s f cs.continuousOn cf.continuousOn
    is ij imS imF ⟨F,fun x _ => hF x⟩ ⟨G,fun x _ => hG x⟩
  have inner {t} (ht : t ∈ I) : xy 0 t ∈ central b := ⟨rfl,ht⟩
  have inner_eq {t} (ht : t ∈ I) : (e ⟨_,inner ht⟩).val = k t := by simpa [vert_apply] using on_axis t ht
  have outer {t} (ht : t ∈ J) : s t ∈ exterior b := imS ▸ mem_image_of_mem s ht
  have leftV : xy 0 (-b) ∈ exterior b := s0 ▸ outer zero
  have rightV : xy 0 b ∈ exterior b := s1 ▸ outer one
  have vl : (v ⟨_,leftV⟩).val = k (-b) := by simpa only [s0,f0] using on_ext 0 zero
  have vr : (v ⟨_,rightV⟩).val = k b := by simpa only [s1,f1] using on_ext 1 one
  obtain ⟨g,pg,on₁,-⟩ := glue_arc_charts cu cv e v pe pv (inner lo) leftV (inner up) rightV
    ((inner_eq lo).trans vl.symm) ((inner_eq up).trans vr.symm) (fun _ => crossing bp b3)
    (fun x hx hy => (meet x hx hy).imp (·.trans (inner_eq lo).symm) (·.trans (inner_eq up).symm))
  let C := Homeomorph.setCongr (cover bp b3).symm
  have cpl : ChartFormulas C := ChartFormulas.of_ambient Formulas.id (fun _ => rfl)
  refine ⟨C.trans g,cpl.trans pg,fun t ht => ?_⟩
  have h := inner ht
  refine ⟨⟨xy 0 t,cover bp b3 ▸ (show xy 0 t ∈ central b ∪ exterior b from Or.inl h)⟩,rfl,?_⟩
  exact (on₁ ⟨_,h⟩).trans (inner_eq ht)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
