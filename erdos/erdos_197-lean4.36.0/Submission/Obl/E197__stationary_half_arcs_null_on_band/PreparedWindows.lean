import Submission.Lib.StationaryArcKernels
import Submission.Obl.E197__stationary_half_arcs_null_on_band.CharacterNormalization
import Submission.Obl.E197__stationary_half_arcs_null_on_band.Subarc

namespace Submission.Obl.E197__stationary_half_arcs_null_on_band

open MeasureTheory Set Filter
open Submission.Lib.RankedDilation Submission.Lib.LayerHalfArcs
open Submission.Lib.PhaseFibreGeometry Submission.Lib.StationaryArcKernels

noncomputable section

def Prepared (m : Model) (γ : Coeff) : Prop :=
  ¬ IsOfFinAddOrder (characterValue γ m.shift) ∨
    characterValue γ m.shift = 0 ∧ PositiveSamples m γ

private theorem arcAt_neg {m : Model} {s : Phase} {x : ℝ} {γ : Coeff} {θ : Angle}
    (h : ArcAt m s x γ θ) : ArcAt m s x (-γ) (-θ - ((1/2 : ℝ) : Angle)) := by
  let a : Angle := ((1/2 : ℝ) : Angle)
  have flip {z : Angle} (hz : z ∈ openArc 0 (1/2)) : a-z ∈ openArc 0 (1/2) := by
    obtain ⟨t,ht,rfl⟩ := hz
    exact ⟨1/2-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, AddCircle.coe_sub ..⟩
  have iff_flip (z : Angle) : a-z ∈ openArc 0 (1/2) ↔ z ∈ openArc 0 (1/2) :=
    ⟨fun hz ↦ by simpa only [sub_sub_cancel] using flip hz, flip⟩
  filter_upwards [h] with p hp
  have heval : characterValue (-γ) p = -characterValue γ p := by
    change evalChar (-γ) p = -evalChar γ p
    rw [map_neg, AddMonoidHom.neg_apply]
  change _ = (openArc 0 (1/2)).indicator _ _ at hp ⊢
  rw [heval, show -characterValue γ p - (-θ-a) = a-(characterValue γ p-θ) by abel]
  by_cases ht : characterValue γ p-θ ∈ openArc 0 (1/2)
  · simpa only [indicator_of_mem ht, indicator_of_mem ((iff_flip _).mpr ht)] using hp
  · simpa only [indicator_of_notMem ht, indicator_of_notMem (mt (iff_flip _).mp ht)] using hp

private theorem positiveSamples_or_neg {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Realizes e)
    {γ : Coeff} (hg : NontrivialOnConnected m γ) : PositiveSamples m γ ∨ PositiveSamples m (-γ) := by
  obtain ⟨p, _, hp⟩ := hg
  have hpos := (hm.2.2.2.2.2.2.2.2.2.1 γ).2 ⟨p, p.2, hp⟩
  apply frequently_or_distrib.mp
  apply Filter.Eventually.frequently
  filter_upwards [hpos.eventually_gt_atTop 0] with j hj
  let z := characterValue γ (m.frequency j)
  let t := AddCircle.equivIco (1 : ℝ) (-(1/2)) z
  have htz : ((t : ℝ) : Angle) = z := AddCircle.coe_equivIco
  have htne : (t : ℝ) ≠ 0 := by
    intro ht
    have hz : z = 0 := by rw [← htz, ht, AddCircle.coe_zero]
    change 0 < m.scale j * ‖z‖ at hj
    simp [hz] at hj
  rcases lt_or_gt_of_ne htne with hneg | hp
  · right
    refine ⟨-(t : ℝ), ⟨neg_pos.mpr hneg, by linarith [t.property.1]⟩, ?_⟩
    change _ = evalChar (-γ) (m.frequency j)
    rw [map_neg, AddMonoidHom.neg_apply, AddCircle.coe_neg, htz]
    rfl
  · exact Or.inl ⟨(t : ℝ), ⟨hp, by linarith [t.property.2]⟩, htz⟩

/-- Pointwise translation and reflection of individual cuts, followed by a
countable choice among the prepared characters and rational open windows. -/
theorem ae_no_arc_of_no_pure_strip {m : Model} {e : Bool → ℕ → ℕ} (hm : m.Full e) (lo hi : ℝ)
    (hn : ∀ W : PureStrip m lo hi, Prepared m W.character →
      2*W.left-W.right ≤ 0 → 1 < 2*W.right-W.left → False) :
    ∀ᵐ s ∂m.ordinaryHaar, ∀ (γ : Coeff) (θ : Angle), NontrivialOnConnected m γ →
      ¬ (∀ᵐ x ∂volume.restrict (Ioo lo hi), ArcAt m s x γ θ) := by
  have good (γ : Coeff) (c : Bool) (a b : ℚ) : ∀ᵐ s ∂m.ordinaryHaar,
      Prepared m γ → NontrivialOnConnected m γ → usableArc a b →
        s ∉ pureResidues m lo hi γ c a b := by
    by_cases hr : Prepared m γ ∧ NontrivialOnConnected m γ ∧ usableArc a b
    · apply ((measure_eq_zero_iff_ae_notMem (s := pureResidues m lo hi γ c a b)).mp ?_).mono
        (fun _ hs _ _ _ ↦ hs)
      by_contra hp
      have hgeom : 0 ≤ (a : ℝ) ∧ (a : ℝ) < b ∧ (b : ℝ) ≤ 1 ∧
          2*(a : ℝ)-b ≤ 0 ∧ 1 < 2*(b : ℝ)-a := by
        rcases hr.2.2 with ⟨h₁,h₂,h₃,h₄,h₅⟩ | ⟨h₁,h₂⟩
        · exact ⟨h₁,h₂,h₃,h₄.le,h₅⟩
        · rw [h₁,h₂]; norm_num
      let W : PureStrip m lo hi := {
        character := γ, nontrivial := hr.2.1, colour := c, left := a, right := b
        left_nonneg := hgeom.1, left_lt_right := hgeom.2.1, right_le_one := hgeom.2.2.1
        residues := pureResidues m lo hi γ c a b
        measurable_residues := measurableSet_pureResidues m lo hi γ c a b
        positive_residues := pos_iff_ne_zero.mpr hp, pure := fun _ hs ↦ hs }
      exact hn W hr.1 hgeom.2.2.2.1 hgeom.2.2.2.2
    · exact .of_forall fun _ h₁ h₂ h₃ ↦ (hr ⟨h₁,h₂,h₃⟩).elim
  filter_upwards [ae_all_iff.mpr fun γ ↦ ae_all_iff.mpr fun c ↦ ae_all_iff.mpr fun a ↦
    ae_all_iff.mpr (good γ c a), arcAt_sub_ordinary hm] with s hs hsub γ θ hg hbad
  have reject {δ : Coeff} {α : Angle} (hd : NontrivialOnConnected m δ) (hp : Prepared m δ)
      (h : ∀ᵐ x ∂volume.restrict (Ioo lo hi), ArcAt m s x δ α) : False := by
    obtain ⟨c,a,b,hu,ha⟩ := exists_usableArc_of_stationary h
    exact hs δ c a b hp hd hu ha
  by_cases ht : IsOfFinAddOrder (characterValue γ m.shift)
  · obtain ⟨η,hη⟩ := normalize_torsion_shift hm.1 γ ht
    let δ := γ - η.mapDomain m.ordinaryCoordinate
    have hd := nontrivial_sub_ordinary hm.1 hg η
    have hδ : evalChar δ m.shift = 0 :=
      hη m.shift (AddSubgroup.le_topologicalClosure _ (AddSubgroup.mem_zmultiples _))
    have h := hbad.mono (fun x hx ↦ (hsub x γ η θ).mp hx)
    rcases positiveSamples_or_neg hm.1 hd with hp | hp
    · exact reject hd (Or.inr ⟨hδ,hp⟩) h
    · have hneg : NontrivialOnConnected m (-δ) := by
        obtain ⟨p,hp,hn⟩ := hd
        refine ⟨p,hp,?_⟩
        change evalChar (-δ) (p : Phase) ≠ 0
        rw [map_neg, AddMonoidHom.neg_apply, neg_ne_zero]
        exact hn
      have hz : evalChar (-δ) m.shift = 0 := by
        rw [map_neg, AddMonoidHom.neg_apply, hδ, neg_zero]
      exact reject hneg (Or.inr ⟨hz,hp⟩) (h.mono fun _ ↦ arcAt_neg)
  · exact reject hg (Or.inl ht) hbad

end
end Submission.Obl.E197__stationary_half_arcs_null_on_band
