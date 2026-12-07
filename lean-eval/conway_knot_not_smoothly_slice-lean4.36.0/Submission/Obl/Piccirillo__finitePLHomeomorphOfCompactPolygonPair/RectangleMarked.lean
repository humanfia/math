import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.RectangleClock
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.TwoPoleMarking

open Set Metric Filter Function Topology LeanEval.KnotTheory
open Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section

open AxialGerm (axialPoint)

def model : Set R3 := lift '' perimeter.carrier

theorem mem_model (x : R3) : x ∈ model ↔ x 2 = 0 ∧
    ((x 0 = 0 ∨ x 0 = 4) ∧ |x 1+1| ≤ 4 ∨ x 0 ∈ Icc 0 4 ∧ |x 1+1| = 4) := by
  have lev : |x 1+1| ≤ 4 ↔ x 1 ∈ Icc (-5) 3 := by rw [abs_le,mem_Icc]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  have endv : |x 1+1| = 4 ↔ x 1 = -5 ∨ x 1 = 3 := by rw [abs_eq (by norm_num)]; constructor <;> rintro (h | h) <;> first | left; linarith | right; linarith
  rw [lev,endv]
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain h := (mem_perimeter z).mp hz
    exact ⟨rfl,h.imp id And.symm⟩
  · rintro ⟨h₀,h⟩
    let z := xy (x 0) (x 1)
    refine ⟨z,(mem_perimeter z).mpr (h.imp id And.symm),?_⟩
    ext i
    fin_cases i
    exacts [rfl,rfl,h₀.symm]

private theorem near_axis {d : ℝ} (hd : |d| ≤ 1) : model ∩ ball (axialPoint d) 1 ⊆ range axialPoint := by
  rintro x ⟨member,near⟩
  obtain ⟨zero,side⟩ := (mem_model x).mp member
  have estimate (i : Fin 3) : |x i - axialPoint d i| < 1 :=
    (PiLp.norm_apply_le (x - axialPoint d) i).trans_lt (by simpa only [← dist_eq_norm] using mem_ball.mp near)
  have l : x 0 = 0 := by
    rcases side with ⟨h|h,_⟩ | ⟨_,h⟩
    · exact h
    · have e : |x 0 - 0| < 1 := estimate 0
      rw [h] at e; norm_num at e
    · have e : |x 1 - d| < 1 := estimate 1
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 4)).mp h with h | h <;>
        linarith [(abs_lt.mp e).1,(abs_lt.mp e).2,(abs_le.mp hd).1,(abs_le.mp hd).2]
  refine ⟨x 1,?_⟩
  ext i; fin_cases i
  exacts [l.symm,rfl,zero.symm]

/-- An unknotted two-arc physical perimeter with the specified central clock
and axial pole germs gives the required marked ambient rectangle. -/
theorem two_arc_ambient (h : R3 ≃ₜ R3) {b : ℝ} (one : 1 < b) (three : b < 3)
    (k : ℝ → R3) (ck : ContinuousOn k (Icc (-b) b)) (ik : InjOn k (Icc (-b) b))
    (pk : ∃ S : Finset (ℝ →ᵃ[ℝ] R3), ∀ t ∈ Icc (-b) b, ∃ L ∈ S, k t = L t)
    {B : Set R3} (ext : PolyArc (k (-b)) (k b) B)
    (meet : ∀ z ∈ k '' Icc (-b) b, z ∈ B → z = k (-b) ∨ z = k b)
    {g : R3 ≃ₜ R3} (pl : FinitePL g) {u v w : R3} (ind : Independent u v w)
    (flat : g '' (k '' Icc (-b) b ∪ B) = DiskSweep.boundaryEdges {u,v,w})
    (neg : HasAffineFormulasAt h (axialPoint (-1))) (pos : HasAffineFormulasAt h (axialPoint 1))
    (kn : k =ᶠ[𝓝 (-1)] h ∘ axialPoint) (kp : k =ᶠ[𝓝 1] h ∘ axialPoint) :
    ∃ P : R3 ≃ₜ R3, P '' model = k '' Icc (-b) b ∪ B ∧
      (∀ t ∈ Icc (-b) b, P (axialPoint t) = k t) ∧
      (⇑P =ᶠ[𝓝 (axialPoint (-1))] h) ∧ ⇑P =ᶠ[𝓝 (axialPoint 1)] h := by
  obtain ⟨e,ep,inner⟩ := two_arc_clock (zero_lt_one.trans one) three k ck ik pk ext meet
  obtain ⟨Q,qpl,onRim⟩ := DiskSweep.realize_marked_unknot perimeter e ep pl ind flat
  have rim : Q '' model = k '' Icc (-b) b ∪ B := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rw [onRim ⟨z,hz⟩]
      exact (e ⟨z,hz⟩).prop
    · intro x hx
      let z := e.symm ⟨x,hx⟩
      exact ⟨_,⟨z.val,z.prop,rfl⟩,(onRim z).trans (congrArg Subtype.val (e.apply_symm_apply _))⟩
  have axis (t) (ht : t ∈ Icc (-b) b) : axialPoint t ∈ model ∧ Q (axialPoint t) = k t := by
    obtain ⟨z,zv,eq⟩ := inner t ht
    have hz : lift z.val = axialPoint t := by rw [zv]; rfl
    exact ⟨⟨z.val,z.prop,hz⟩,hz ▸ (onRim z).trans eq⟩
  have agree {d} (dI : d ∈ Ioo (-b) b) (kd : k =ᶠ[𝓝 d] h ∘ axialPoint) :
      ∀ᶠ t in 𝓝 d, h (axialPoint t) = Q (axialPoint t) := by
    filter_upwards [Ioo_mem_nhds dI.1 dI.2,kd] with t ht he using he.symm.trans (axis t (Ioo_subset_Icc_self ht)).2.symm
  obtain ⟨P,same,left,right⟩ := AxialGerm.correct_marked_chart Q h qpl (by norm_num : (-1:ℝ) ≠ 1)
    neg pos (agree ⟨by linarith,by linarith⟩ kn) (agree ⟨by linarith,one⟩ kp)
    (image_subset_range _ _) (by norm_num : (0:ℝ) < 1) (near_axis (by norm_num)) (near_axis (by norm_num))
  exact ⟨P,same.image_eq.trans rim,fun t ht => (same (axis t ht).1).trans (axis t ht).2,left,right⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
