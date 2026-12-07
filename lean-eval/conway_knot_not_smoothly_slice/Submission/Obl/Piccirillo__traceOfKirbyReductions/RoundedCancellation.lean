import Submission.Obl.Piccirillo__traceOfKirbyReductions.AffineLinkMotion
import Submission.Obl.Piccirillo__traceOfKirbyReductions.PiercingFrame
import Submission.Obl.Piccirillo__traceOfKirbyReductions.CircleFrame
import Submission.Obl.Piccirillo__traceOfKirbyReductions.FramedCircle
import Submission.Obl.Piccirillo__traceOfKirbyReductions.RoundedMeridianMotion
import Submission.Lib.MeridianModels

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Metric Function LeanEval.KnotTheory
open Submission.Lib.KirbyBands Submission.Lib.KirbyMeridians Submission.Lib.MarkedHandles
open Submission.Lib.ProjectedCurveSmoothing Submission.Lib.MeridianModels

noncomputable section

/-- Simultaneously normalize the three actually rounded diagram components
using a compact smooth identification. The normalized blue strand is axial
throughout the closed standard drilling ball. -/
theorem rounded_axial_cancellation {r b g : Loop} (valid : Diagram.Valid ⟨r,b,g⟩)
    (cancel : Cancels r b g) :
    ∃ ε > 0, ∀ φ : ContDiffBump (0 : ℝ), φ.rOut ≤ ε → ∃ J : Bool → Knot, AxialPassage J ∧
      CarriesIn univ (fun i : Fin 3 => range (mollify φ (loopClock (![r,b,g] i))))
        ![redCircle,range (J false).curve,range (J true).curve] ∧
      Set.UnorientedTopAmbIsotopic (range (J true).curve) (range (mollify φ (loopClock g))) := by
  obtain ⟨m⟩ := meridianDisk_of_cancels valid cancel
  obtain ⟨F,s,t,hs,ht,hst,center,rim,ρ,hρ,d,hd,near⟩ := rounded_piercing_frame valid cancel m
  obtain ⟨B,hB,contract⟩ := rounded_meridian_motion valid m F hs ht hst center rim
  let k := min B (ρ/4)
  have hk : 0 < k := lt_min hB (by positivity)
  obtain ⟨e,he,smooth⟩ := contract k ⟨hk,min_le_left ..⟩
  refine ⟨min d (min e (1/2)),lt_min hd (lt_min he (by norm_num)),?_⟩
  intro φ small
  obtain ⟨le,dims⟩ := le_min_iff.mp small
  obtain ⟨se,sc⟩ := le_min_iff.mp dims
  obtain ⟨Z,values,apart,carry⟩ := smooth φ se
  obtain ⟨l,⟨hl,lk⟩,circle⟩ := mollify_framed_circle F hk φ sc
  obtain ⟨T,Ψ,slices,act,red,axis⟩ := circle_frame_slices F hl
  choose K im using fun i => affineImageKnot T.symm (Z i)
  have img (i) : T '' range (K i).curve = range (Z i).curve := by
    rw [im]; exact T.image_symm_image _
  have test (i) (x : R3) : x ∈ range (K i).curve ↔ T x ∈ range (Z i).curve := by
    rw [← img i,T.injective.mem_set_image]
  have sep : Pairwise fun i j => Disjoint (range (K i).curve) (range (K j).curve) := by
    intro i j h
    exact Set.disjoint_left.mpr (fun x xi xj => Set.disjoint_left.mp (apart h)
      ((test i x).mp xi) ((test j x).mp xj))
  have kc : range (K 0).curve = redCircle := by
    have eq0 : (Z 0).curve = framedRadial F (fun _ => l) := (values 0).trans circle
    rw [im,eq0,range_framed_circle F hl,← red]
    exact T.symm_image_image _
  have space (x : R3) (hx : x ∈ closedBall 0 2) :
      (x ∈ range (K 1).curve ↔ x ∈ meridianAxis) ∧ x ∉ range (K 2).curve := by
    have xn : ‖x‖ ≤ 2 := by simpa using hx
    have bound : ‖F.symm (T x)‖ < ρ := by
      have leρ : k ≤ ρ/4 := min_le_right ..
      have lh := mul_le_mul_of_nonneg_left xn hl.le
      linarith [(axis x).1]
    obtain ⟨cross,away⟩ := near φ le (F.symm (T x)) (by simpa using bound)
    rw [F.apply_symm_apply] at cross away
    have one : (Z 1).curve = mollify φ (loopClock b) := values 1
    have two : (Z 2).curve = mollify φ (loopClock g) := values 2
    rw [test 1,test 2,one,two]
    exact ⟨cross.trans (axis x).2,away⟩
  let J (i : Bool) := if i then K 2 else K 1
  have axial : AxialPassage J := {
    disjoint := sep (show (1 : Fin 3) ≠ 2 by decide)
    crossing := by
      ext x
      change x ∈ range (K 1).curve ∧ _ ↔ x ∈ meridianAxis ∧ _
      exact and_congr_left (fun h => (space x h).1)
    survivor := Set.disjoint_left.mpr (fun x xg xb => (space x xb).2 xg) }
  have nor := slices.carry K sep
  simp_rw [act,img] at nor
  refine ⟨J,axial,?_,⟨Ψ,?_⟩⟩
  · have eq : (fun i => range (K i).curve) =
        ![redCircle,range (J false).curve,range (J true).curve] := by
      funext i; fin_cases i <;> first | exact kc | rfl
    rw [← eq]
    exact carry.trans nor.symm
  · change Ψ.H 1 '' range (K 2).curve = _
    rw [act,img,values]
    rfl

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
