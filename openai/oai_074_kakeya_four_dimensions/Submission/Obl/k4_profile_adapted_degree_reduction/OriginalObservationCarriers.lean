import Submission.Obl.k4_profile_adapted_degree_reduction.CoarseObservationMenus
import Submission.Obl.k4_remainder_pure_profile_normalization.ObservationImages
import Submission.Lib.K4PotentialStripAtlas.OriginalFamilyOverlap

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory Classical
open Submission.Lib.K4PotentialStripAtlas

noncomputable section

/-- The full ORIGINAL observed carrier of a current atlas label: read an
actual deep original packet which touches that label, then keep its WHOLE
observation image. It contains whole touching packets, not just their
intersections with the current atlas assignment. -/
def AtlasData.originalObservedCarrier {W C : ℕ} (d : AtlasData W C)
    (lev : Fin C → ℕ) (γ : Fin C → Fin W) (F : Fin C → Set Ev)
    (B : Fin W → ℝ) (width : ℝ) (iFine : ℕ) (a : Fin d.C₂) : Set Ev :=
  {p | ∃ b : Fin C, lev b = iFine ∧ γ b = γ (d.Χ a) ∧
    (d.F₂ a ∩ F b).Nonempty ∧
    obs (B (γ (d.Χ a))) width p ∈ obs (B (γ (d.Χ a))) width '' F b}

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}
    {f : ℝ → ℝ} {κ₁ δ₀ σ : ℝ} {Mp Dp : ℕ}
    {par : Fin C → Fin C} {c u : Fin C → P2}
    {Q : Fin C → Matrix (Fin 2) (Fin 2) ℝ}
    {lst : ℕ → Fin W → Ob → Finset (Fin C)}

set_option maxHeartbeats 800000 in
/-- Formatting makes the actual full-packet observation carriers Borel;
no measurability assumption on the supplied original lists is needed. -/
theorem original_observed_carrier_measurable
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (width : ℝ) (iFine : ℕ) (a : Fin d.C₂) :
    MeasurableSet (d.originalObservedCarrier lev γ F B width iFine a) := by
  have hImage (b : Fin C) : MeasurableSet (obs (B (γ (d.Χ a))) width '' F b) := by
    obtain ⟨_,_,_,_,_,_,_,_,hfmt,_,_,_⟩ := (hpath.2.2.2.2.2.2.2 b).2.2
    exact Submission.Obl.k4_remainder_pure_profile_normalization.measurableSet_obs_image
      _ _ (fun i => (hfmt i).2)
  have hm := MeasurableSet.iUnion (fun b : Fin C =>
    show MeasurableSet (if lev b = iFine ∧ γ b = γ (d.Χ a) ∧ (d.F₂ a ∩ F b).Nonempty then
      (obs (B (γ (d.Χ a))) width) ⁻¹' (obs (B (γ (d.Χ a))) width '' F b) else ∅) by
      split_ifs
      · exact (hImage b).preimage (Submission.Lib.K4AngularCharge.measurable_gobs _ _)
      · exact MeasurableSet.empty)
  convert hm using 1
  ext p
  constructor
  · rintro ⟨b,hl,hw,ht,hp⟩
    exact mem_iUnion.mpr ⟨b,by rw [ite_eq_left ⟨hl,hw,ht⟩]; exact hp⟩
  · intro hp
    obtain ⟨b,hb⟩ := mem_iUnion.mp hp
    by_cases h : lev b = iFine ∧ γ b = γ (d.Χ a) ∧ (d.F₂ a ∩ F b).Nonempty
    · rw [ite_eq_left h] at hb
      exact ⟨b,h.1,h.2.1,h.2.2,hb⟩
    · rw [ite_eq_right h] at hb
      exact hb.elim

/-- A genuine touching packet lies WHOLE inside its observed carrier. -/
theorem whole_packet_subset_original_observed_carrier (a : Fin d.C₂) (b : Fin C)
    {iFine : ℕ} (hlev : lev b = iFine) (hworld : γ b = γ (d.Χ a))
    (htouch : (d.F₂ a ∩ F b).Nonempty) (width : ℝ) :
    F b ⊆ d.originalObservedCarrier lev γ F B width iFine a :=
  fun p hp => ⟨b,hlev,hworld,htouch,p,hp,rfl⟩

/-- The carrier is known by the actual original path's deep menu. -/
theorem original_observed_carrier_known
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (iFine : ℕ) (a : Fin d.C₂) (p : Ev)
    (hp : p ∈ d.originalObservedCarrier lev γ F B (δ Nk (r iFine)) iFine a) :
    a ∈ d.coarseObservationMenu γ lev F lst iFine (γ (d.Χ a))
      (obs (B (γ (d.Χ a))) (δ Nk (r iFine)) p) := by
  obtain ⟨b,hlev,hworld,htouch,p',hp',hobs⟩ := hp
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex⟩ := (hpath.2.2.2.2.2.2.2 b).2.2
  have hknown := hex.2.2.2.2.1 p' hp'
  simp only [hlev,hworld] at hknown
  rw [hobs] at hknown
  apply Finset.mem_biUnion.mpr
  refine ⟨b,hknown,?_⟩
  rw [ite_eq_left hlev]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hworld.symm,htouch⟩

/-- All selected original incidences belong to the SAME whole-packet
carrier which will be used to charge its typical-cell deletion. -/
theorem selected_events_subset_original_observed_carrier
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hH : ∀ w, H w ⊆ {p | ∃ b : Fin C, lev b=m-1 ∧ γ b=w ∧ p ∈ F b})
    {iFine : ℕ} (hiFine : iFine < m) (a : Fin d.C₂) (width : ℝ) :
    d.F₂ a ∩ H (γ (d.Χ a)) ⊆ d.originalObservedCarrier lev γ F B width iFine a := by
  intro p hp
  obtain ⟨b,hl,hw,hpF⟩ := original_level_cover hpath hH hiFine hp.2
  exact ⟨b,hl,hw,⟨p,hp.1,hpF⟩,p,hpF,rfl⟩

/-- Full observed carriers have the actual deep-menu overlap bound under
ALL original laws, including on a common atypical set. -/
theorem AtlasData.Valid.original_observed_carrier_overlap
    (hpath : Ψ Nk L W ω ν E B f κ₁ m s δ₀ Mp Dp σ r T nw κ C
      lev par γ j c u Q R A F lst)
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hN : 0 ≤ Nk) {iFine : ℕ} (hideep : d.i < iFine)
    (hdeep : (2 : ℝ)^T d.i*Nk^(d.β*L+|nw d.i|+4*α) ≤ (2 : ℝ)^T iFine)
    (μ : Fin W → Measure Ev) (weight : Fin W → ENNReal)
    (bad : Fin W → Set Ev) (hbad : ∀ w, MeasurableSet (bad w)) :
    (∑ a,weight (γ (d.Χ a))*μ (γ (d.Χ a))
      (d.originalObservedCarrier lev γ F B (δ Nk (r iFine)) iFine a ∩ bad (γ (d.Χ a)))) ≤
      (⌈κ*Nk^α⌉₊ : ENNReal)*(∑ w,weight w*μ w (bad w)) := by
  apply original_family_overlap μ weight (fun w => obs (B w) (δ Nk (r iFine)))
    (fun a => γ (d.Χ a)) _ (fun a => original_observed_carrier_measurable hpath _ iFine a)
    (d.coarseObservationMenu γ lev F lst iFine)
    (original_observed_carrier_known hpath iFine) ⌈κ*Nk^α⌉₊ ?_ bad hbad
  intro w o
  exact_mod_cast (hd.coarse_observation_menu_card hpath hN hideep hdeep w o).trans (Nat.le_ceil _)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
