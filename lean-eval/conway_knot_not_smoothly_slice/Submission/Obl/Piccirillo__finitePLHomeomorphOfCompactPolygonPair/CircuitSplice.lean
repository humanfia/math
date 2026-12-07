import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PhysicalCircuit
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.PolarSplice

open Set Metric Filter Function Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
noncomputable section
open AxialGerm (axialPoint)
open EdgeTube (polarSplice polarSplice_eq_connector polarSplice_image polarSplice_injOn polarSplice_formulas continuous_polarSplice TraceFormulasOn)

theorem PhysicalCircuit.separated_chart {H : R3 ≃ₜ R3} (C : PhysicalCircuit H)
    (negative : HasAffineFormulasAt H (axialPoint (-1))) (positive : HasAffineFormulasAt H (axialPoint 1)) :
    ∃ (g : R3 ≃ₜ R3) (k : ℝ → R3), TraceFormulasOn k (Icc (-1) 1) ∧
      (⇑g =ᶠ[𝓝 (axialPoint (-1))] id) ∧ (⇑g =ᶠ[𝓝 (axialPoint 1)] id) ∧
      (∀ t : ℝ, |t| < 1 → ‖g (axialPoint t)‖ < 1) ∧
      (∀ x ∈ model, 1 < ‖x‖ → 1 < ‖g x‖) ∧
      ∀ t ∈ Icc (-1:ℝ) 1, H (g (axialPoint t)) = k t := by
  let q := H ∘ axialPoint
  obtain ⟨f,cf,⟨F,hf⟩,fi,im,f₀,f₁⟩ := Crosscut.arc_clock C.inner
  let k := polarSplice q f C.a
  have ab := C.inner_lt.trans C.outer_gt
  have ca : Continuous axialPoint := by
    change Continuous (fun t : ℝ => WithLp.toLp 2 ![0,t,0]); fun_prop
  have ck : Continuous k := continuous_polarSplice C.positive (H.continuous.comp ca) cf f₀ f₁
  have iq : Injective q := H.injective.comp (fun _ _ e => congrArg (fun z : R3 => z 1) e)
  have off : Disjoint (f '' Icc 0 1) (q '' {t | |t| ∈ Ioc C.a C.b}) := by
    rw [im]
    apply disjoint_left.mpr
    rintro _ z ⟨t,ht,rfl⟩
    exact ht.1.not_ge (C.inner_height t z)
  have ik : InjOn k (Icc (-C.b) C.b) := polarSplice_injOn C.positive iq fi off
  have pk : TraceFormulasOn k (Icc (-C.b) C.b) :=
    polarSplice_formulas C.positive ⟨F,fun t _ => hf t⟩ C.collars
  have line {t} (ht : C.a ≤ |t|) : k t = H (axialPoint t) :=
    polarSplice_eq_connector C.positive f₀ f₁ ht
  have negMark : k (-C.b) = H (axialPoint (-C.b)) := line (by simpa [abs_of_pos (C.positive.trans ab)] using ab.le)
  have posMark : k C.b = H (axialPoint C.b) := line (by simpa [abs_of_pos (C.positive.trans ab)] using ab.le)
  have outArc := C.outer
  rw [← negMark,← posMark] at outArc
  have rim : k '' Icc (-C.b) C.b = C.A ∪ q '' band C.a C.b := by
    rw [← im]; exact polarSplice_image C.positive ab.le f₀ f₁
  have cross (z) (hz : z ∈ k '' Icc (-C.b) C.b) (hb : z ∈ C.B) : z = k (-C.b) ∨ z = k C.b := by
    rw [rim] at hz
    rcases hz with ha | ⟨t,ht,rfl⟩
    · exact ((C.inside z ha).not_gt (C.outside z hb)).elim
    · have eq := ht.2.antisymm (C.outer_height t hb)
      rcases (abs_eq (C.positive.trans ab).le).mp eq with e | e <;> subst t
      exacts [Or.inr posMark.symm,Or.inl negMark.symm]
  obtain ⟨G,u,v,w,pl,ind,flat⟩ := C.unknot
  have flat' : G '' (k '' Icc (-C.b) C.b ∪ C.B) = DiskSweep.boundaryEdges {u,v,w} := by
    rw [rim,show (C.A ∪ q '' band C.a C.b) ∪ C.B = (C.A ∪ C.B) ∪ q '' band C.a C.b by ac_rfl]
    exact flat
  have at_germ {d : ℝ} (val : |d|=1) : k =ᶠ[𝓝 d] q := by
    have sub : C.a < |d| := val ▸ C.inner_lt
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds sub] with t ht using line ht.le
  obtain ⟨P,pr,pa,pn,pp⟩ := two_arc_ambient H C.outer_gt C.top k ck.continuousOn ik pk outArc
    cross pl ind flat' negative positive (at_germ (by norm_num)) (at_germ (by norm_num))
  have inner (t : ℝ) (ht : |t| < 1) : ‖H.symm (k t)‖ < 1 := by
    by_cases mid : |t| ≤ C.a
    · have mem := mem_image_of_mem k (show t ∈ Icc (-C.a) C.a from abs_le.mp mid)
      have small : k '' Icc (-C.a) C.a = C.A ∪ q '' band C.a C.a := by
        rw [← im]; exact polarSplice_image C.positive le_rfl f₀ f₁
      rw [small] at mem
      rcases mem with ha | ⟨s,hs,e⟩
      · exact C.inside _ ha
      · rw [← e]; change ‖H.symm (H (axialPoint s))‖ < 1
        rw [H.symm_apply_apply,norm_axis]; exact hs.2.trans_lt C.inner_lt
    · rw [line (le_of_not_ge mid),H.symm_apply_apply,norm_axis]; exact ht
  obtain ⟨g,gn,gp,gi,go,ga⟩ := separate H P C.outer_gt pr pa pn pp inner C.outside
    (fun _ _ ht => line (C.inner_lt.trans ht).le)
  obtain ⟨M,hM⟩ := pk
  exact ⟨g,k,⟨M,fun t ht => hM t (Icc_subset_Icc (neg_le_neg C.outer_gt.le) C.outer_gt.le ht)⟩,
    gn,gp,gi,go,ga⟩

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Rectangle
