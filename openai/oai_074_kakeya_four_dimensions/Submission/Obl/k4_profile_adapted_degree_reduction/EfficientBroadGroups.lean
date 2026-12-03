import Submission.Obl.k4_profile_adapted_degree_reduction.BroadOriginalGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupLinePriors
import Submission.Obl.k4_profile_adapted_degree_reduction.OriginalBroadRegularization
import Submission.Obl.k4_profile_adapted_degree_reduction.BroadCellCaps
import Submission.Obl.k4_profile_adapted_degree_reduction.FineOriginalPiece

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas
open scoped RealInnerProductSpace

noncomputable section

/-- Actual broad group sources after original duration pruning and cell
repair. Every retained prior is the unchanged prior on actual whole lines. -/
def AtlasData.EfficientOriginalGroupsAt {W C : ℕ} (d : AtlasData W C)
    (Nk α e g : ℝ) (q : ℕ) (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (γ : Fin C → Fin W) (R : Fin C → Po) (H : Fin W → Set Ev) (B ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (aL baseMesh width : ℝ) (bad : Fin W → Set Ev) : Prop :=
  let mesh := Nk^(-(narrowPowerCost q : ℝ)*g)
  let θ := ENNReal.ofReal (Nk^(-20*α))
  ∃ G : Finset ℤ, ∃ V : (Fin d.C₂ × G) → Set Ev, ∃ Λ : (Fin d.C₂ × G) → Set Ln,
    (∀ a, MeasurableSet (V a)) ∧ (∀ a, MeasurableSet (Λ a)) ∧
    (∀ a, V a ⊆ d.groupSource T j R γ hj (fun _ => True) H width G a) ∧
    (∀ a, Λ a ⊆ d.groupLines T j R γ hj width G a) ∧
    (∀ a, V a ⊆ Prod.fst ⁻¹' Λ a) ∧
    (∀ a, (ENNReal.ofReal (Nk^(-100*α))*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹))*
      ν (γ (d.Χ a.1)) (Λ a) ≤ 2*originalLaw ν E (γ (d.Χ a.1)) (V a)) ∧
    ENNReal.ofReal (Nk^(-5*α)) ≤ d.groupMass G ω ν E γ V ∧
    (∀ a state (normal : P2) (offset : ℝ), ‖normal‖ = 1 →
      originalLaw ν E (γ (d.Χ a.1))
        ((V a ∩ (d.nativeCell T j γ B aL baseMesh a.1) ⁻¹' {state}) ∩
          {x | |inner ℝ normal
            (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a.1) x.1)-offset| ≤ mesh}) ≤
      (2*θ)*originalLaw ν E (γ (d.Χ a.1))
        (V a ∩ (d.nativeCell T j γ B aL baseMesh a.1) ⁻¹' {state})) ∧
    ∃ hq : 2 ≤ q, ∃ U : (Fin d.C₂ × G) → Set Ev,
      ∀ a, MeasurableSet (U a) ∧
        U a ⊆ d.groupSource T j R γ hj (fun _ => True) H width G a ∧
        V a ⊆ U a ∧ (∀ p ∈ V a,
          d.ManyJetsAt (2*q+1) Nk α e r T j γ B aL baseMesh mesh q hq a.1 (U a) p) ∧
        (∀ p ∈ V a, p ∉ bad (γ (d.Χ a.1))) ∧
        (originalLaw ν E (γ (d.Χ a.1)) (V a) ≠ 0 →
          d.FineOriginalPiece Nk α e g q r T j γ R H B ν E aL baseMesh a.1 (V a))

/-- The actual producer initially uses four original fit errors. -/
abbrev AtlasData.EfficientBroadGroupsAt {W C : ℕ} (d : AtlasData W C)
    (Nk α e g : ℝ) (q : ℕ) (r : ℕ → ℝ) (T : ℕ → ℕ) (j : Fin C → ℕ)
    (γ : Fin C → Fin W) (R : Fin C → Po) (H : Fin W → Set Ev) (B ω : Fin W → ℝ)
    (ν : Fin W → Measure Ln) (E : Fin W → Set Ev)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (aL baseMesh : ℝ) (bad : Fin W → Set Ev) : Prop :=
  d.EfficientOriginalGroupsAt Nk α e g q r T j γ R H B ω ν E hj aL baseMesh
    (4*d.originalFitError Nk r T α e) bad

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e g : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1600000 in
/-- The actual raw broad family supplies efficient original group priors,
current strip breadth, and original mass. No efficiency or breadth of an
arbitrary restriction is assumed. -/
theorem AtlasData.Valid.regularize_broad_original_groups_at
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hα : 0 < α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (aL baseMesh : ℝ) (bad : Fin W → Set Ev)
    (hprob : ∀ w, IsProbabilityMeasure (ν w))
    (hω : ∀ w, 0 ≤ ω w) (hωsum : ∑ w, ω w = 1)
    (hmargin : 8*Nk^(-100*α) ≤ Nk^(-4*α)) (hlarge : 2 ≤ Nk^α)
    (hbroad : d.BroadOriginalGroupsAt Nk α e g q hq r T j γ R H B ω ν E hj aL baseMesh bad) :
    d.EfficientBroadGroupsAt Nk α e g q r T j γ R H B ω ν E hj aL baseMesh bad := by
  classical
  obtain ⟨hfin,G,U,V,hPrep,hV,hMass,hUnion⟩ := hbroad
  letI := hfin
  letI : ∀ w, IsProbabilityMeasure (ν w) := hprob
  let mesh := Nk^(-(narrowPowerCost q : ℝ)*g)
  let width := 4*d.originalFitError Nk r T α e
  let θ := ENNReal.ofReal (Nk^(-20*α))
  let mask := d.groupNarrowMask G ν E T j γ B aL baseMesh mesh θ U
  let S a := V a
  let world (a : Fin d.C₂ × G) := γ (d.Χ a.1)
  let μ a := originalLaw ν E (world a)
  let prior a := ν (world a)
  let weight a := ENNReal.ofReal (ω (world a))
  let cell (a : Fin d.C₂ × G) := d.nativeCell T j γ B aL baseMesh a.1
  let vel (a : Fin d.C₂ × G) := fun x : Ev => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a.1) x.1
  have hSm a : MeasurableSet (S a) := (hV a).1
  have hSS a : S a ⊆ d.groupSource T j R γ hj (fun _ => True) H width G a :=
    fun x hx => (hPrep a).2.1 ((hV a).2.1 hx)
  have hSE a : S a ⊆ E (world a) := by
    intro x hx
    exact ((hd.stripParent_valid hj a.1).2.2.2.2.2.2.2.2.2.2.1 x (hSS a hx).2.1).1
  have hSL a : S a ⊆ Prod.fst ⁻¹' d.groupLines T j R γ hj width G a :=
    (hSS a).trans (hd.groupSource_subset_groupLines hj (fun _ => True) width G a)
  have hlaw a : (μ a).restrict (S a) = ((prior a).prod volume).restrict (S a) := by
    rw [show μ a = ((prior a).prod volume).restrict (E (world a)) from rfl,
      Measure.restrict_restrict (hSm a),inter_eq_left.mpr (hSE a)]
  have hcell a : Measurable (cell a) := d.nativeCell_measurable T j γ B aL baseMesh a.1
  have hvel a : Measurable (vel a) := by
    simpa only [vel,CoarsePlaneAssignments.nativeVelocity_eq_packetVelocity,Function.comp_def] using
      (Narrowing.continuous_packetVelocity (d.frameOf T j a.1).q
        (d.frameOf T j a.1).D (d.frameOf T j a.1).u).measurable.comp measurable_fst
  have hb a state normal offset (hn : ‖normal‖ = 1) :
      ((μ a).restrict (S a)) ((cell a ⁻¹' {state}) ∩
        {x | |inner ℝ normal (vel a x)-offset| ≤ mesh}) ≤
      θ*((μ a).restrict (S a)) (cell a ⁻¹' {state}) := by
    rw [(hV a).2.2.2.2]
    have hc : MeasurableSet (cell a ⁻¹' {state}) := hcell a (measurableSet_singleton state)
    have hs : MeasurableSet {x | |inner ℝ normal (vel a x)-offset| ≤ mesh} :=
      measurableSet_le (by fun_prop) measurable_const
    have hh := original_broad_complement_strip_cap (μ a) (cell a) (U a) (vel a)
      mesh θ state normal offset hn
    change μ a (((U a \ mask a) ∩ cell a ⁻¹' {state}) ∩
      {x | |inner ℝ normal (vel a x)-offset| ≤ mesh}) ≤ θ*μ a ((U a \ mask a) ∩ cell a ⁻¹' {state}) at hh
    simpa only [Measure.restrict_apply (hc.inter hs),Measure.restrict_apply hc,
      inter_assoc,inter_left_comm,inter_comm] using hh
  obtain ⟨V',Λ,hVm,hΛm,hΛLong,hVS,hVΛ,hprior,hLoss,hcap⟩ :=
    regularize_original_broad_sources μ prior weight S (d.groupLines T j R γ hj width G)
      hSm (hd.groupLines_measurable hj width G) hSL hlaw cell hcell vel hvel hb
      (hd.normalized_group_prior_budget hj width G hprob hω hωsum)
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hthreshold : 0 < ENNReal.ofReal (Nk^(-100*α))*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹) := by
    positivity
  have hΛLines a : Λ a ⊆ d.groupLines T j R γ hj width G a := by
    intro l hl
    have hdur := hΛLong a hl
    obtain ⟨t,ht⟩ := nonempty_of_measure_ne_zero (ne_of_gt (hthreshold.trans_le hdur))
    exact hSL a ht
  have hVsource a : V a ⊆ d.groupSource T j R γ hj (fun _ => True) H width G a :=
    (hV a).2.1.trans (hPrep a).2.1
  have hfloor : ENNReal.ofReal (Nk^(-4*α)) ≤ d.groupMass G ω ν E γ S := by
    simpa only [d.groupUnion_mass hj (fun _ => True) width G V (fun a => (hV a).1) hVsource]
      using hMass
  have hsplit : d.groupMass G ω ν E γ V'+d.groupMass G ω ν E γ (fun a => S a \ V' a) =
      d.groupMass G ω ν E γ S := by
    unfold AtlasData.groupMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [← mul_add]
    congr 1
    simpa only [inter_eq_right.mpr (hVS a)] using measure_inter_add_sdiff (μ := μ a) (S a) (hVm a)
  have hDel : d.groupMass G ω ν E γ (fun a => S a \ V' a) ≤
      ENNReal.ofReal (Nk^(-4*α)/2) := by
    apply hLoss.trans
    have hh : 4*Nk^(-100*α) ≤ Nk^(-4*α)/2 := by linarith
    simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),ENNReal.ofReal_ofNat] using
      ENNReal.ofReal_le_ofReal hh
  have hRet := Submission.Obl.k4_quadratic_atlas_normalization.retain_half_mass
    _ _ _ (Nk^(-4*α)) (by positivity) hfloor hsplit.symm.le hDel
  have hPower : Nk^(-5*α) ≤ Nk^(-4*α)/2 := by
    have hh := mul_le_mul_of_nonneg_right hlarge (Real.rpow_nonneg hN0.le (-5*α))
    rw [← Real.rpow_add hN0] at hh
    have he : α+ -5*α = -4*α := by ring
    rw [he] at hh
    linarith
  refine ⟨G,V',Λ,hVm,hΛm,fun a => (hVS a).trans (hSS a),hΛLines,hVΛ,hprior,
    (ENNReal.ofReal_le_ofReal hPower).trans hRet,hcap,hq,U,?_⟩
  intro a
  refine ⟨(hPrep a).1,(hPrep a).2.1,(hVS a).trans (hV a).2.1,
    (fun p hp => (hV a).2.2.1 p (hVS a hp)),
    (fun p hp => ((hPrep a).2.2 p ((hV a).2.1 (hVS a hp))).2.1),?_⟩
  intro hpos
  exact hd.fine_piece_of_efficient_fine_group hN hj G a aL baseMesh
    (V' a) (U a) (Λ a) (hVm a) (hPrep a).1 (hΛm a) (hPrep a).2.1
    ((hVS a).trans (hV a).2.1) (fun l hl => (hΛLines a hl).1) (hVΛ a)
    hpos (hprior a) (hcap a) hq (fun p hp => (hV a).2.2.1 p (hVS a hp))

end
end Submission.Obl.k4_profile_adapted_degree_reduction
