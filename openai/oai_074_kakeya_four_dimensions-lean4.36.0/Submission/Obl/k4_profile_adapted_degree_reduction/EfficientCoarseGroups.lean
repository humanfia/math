import Submission.Obl.k4_profile_adapted_degree_reduction.EfficientBroadGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.CoarsenedGroups
import Submission.Obl.k4_profile_adapted_degree_reduction.NativeBaseLines

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory
open Submission.Lib.K4PotentialStripAtlas Submission.Lib.K4PotentialGroupSources

noncomputable section

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e g : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1200000 in
/-- Merge WHOLE actual fine groups into exact coarse intercept groups.
All original mass, original priors, duration efficiency, native-cell strip
caps, pointwise same-group jet witnesses and bad-set avoidance survive. -/
theorem AtlasData.Valid.coarsen_efficient_original_groups
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (aL baseMesh width : ℝ) (bad : Fin W → Set Ev)
    (hEff : d.EfficientOriginalGroupsAt Nk α e g q r T j γ R H B ω ν E hj aL baseMesh width bad)
    (multiple : ℕ) :
    d.EfficientOriginalGroupsAt Nk α e g q r T j γ R H B ω ν E hj aL baseMesh
      (width*(multiple : ℝ)) bad := by
  classical
  obtain ⟨G,V,Λ,hVm,hΛm,hVsource,hΛsource,hVL,hprior,hmass,hcap,hq,U,hU⟩ := hEff
  let Gc := CoarsenedGroups.catalogue G multiple
  let Vc (a : Fin d.C₂ × Gc) := CoarsenedGroups.source G multiple (fun g => V (a.1,g)) a.2
  let Λc (a : Fin d.C₂ × Gc) := CoarsenedGroups.source G multiple (fun g => Λ (a.1,g)) a.2
  let Uc (a : Fin d.C₂ × Gc) := CoarsenedGroups.source G multiple (fun g => U (a.1,g)) a.2
  have hΛdis a : Pairwise (fun g g' : G => Disjoint (Λ (a,g)) (Λ (a,g'))) := by
    intro g g' hne
    apply (hd.groupLines_disjoint hj width G (a := (a,g)) (a' := (a,g')) (by
      intro he
      exact hne (congrArg Prod.snd he)) rfl rfl).mono (hΛsource (a,g)) (hΛsource (a,g'))
  have hVdis a : Pairwise (fun g g' : G => Disjoint (V (a,g)) (V (a,g'))) := by
    intro g g' hne
    apply disjoint_left.mpr
    intro p hp hp'
    exact disjoint_left.mp (hΛdis a hne) (hVL (a,g) hp) (hVL (a,g') hp')
  have hVcM a : MeasurableSet (Vc a) := CoarsenedGroups.measurable_source G multiple _ (fun g => hVm (a.1,g)) a.2
  have hΛcM a : MeasurableSet (Λc a) := CoarsenedGroups.measurable_source G multiple _ (fun g => hΛm (a.1,g)) a.2
  have hUcM a : MeasurableSet (Uc a) := CoarsenedGroups.measurable_source G multiple _ (fun g => (hU (a.1,g)).1) a.2
  have hUSource a : Uc a ⊆ d.groupSource T j R γ hj (fun _ => True) H (width*(multiple : ℝ)) Gc a := by
    rintro p ⟨gf,hkey,hp⟩
    have hs := (hU (a.1,gf)).2.1 hp
    refine ⟨hs.1,hs.2.1,?_⟩
    change (⌊OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1)
      (d.stripParent T γ j R hj a.1).start p.1/(width*(multiple : ℝ))⌋ : ℤ) = (a.2 : ℤ)
    rw [original_group_coarsening]
    change OriginalInterceptGroups.code (d.stripParent T γ j R hj a.1) (d.P₂ a.1) width p/(multiple : ℤ) = (a.2 : ℤ)
    rw [hs.2.2]
    exact congrArg Subtype.val hkey
  have hVUc a : Vc a ⊆ Uc a := by
    rintro p ⟨gf,hkey,hp⟩
    exact ⟨gf,hkey,(hU (a.1,gf)).2.2.1 hp⟩
  have hΛcSource a : Λc a ⊆ d.groupLines T j R γ hj (width*(multiple : ℝ)) Gc a := by
    rintro l ⟨gf,hkey,hl⟩
    have hs := hΛsource (a.1,gf) hl
    refine ⟨hs.1,?_⟩
    change (⌊OwnInterceptMenus.intercept (R (d.Χ a.1)) (d.P₂ a.1)
      (d.stripParent T γ j R hj a.1).start l/(width*(multiple : ℝ))⌋ : ℤ) = (a.2 : ℤ)
    rw [original_group_coarsening]
    change OriginalInterceptGroups.code (d.stripParent T γ j R hj a.1) (d.P₂ a.1) width (l,0)/(multiple : ℤ) = (a.2 : ℤ)
    have hc := hs.2
    change OriginalInterceptGroups.code (d.stripParent T γ j R hj a.1) (d.P₂ a.1) width (l,0) = (gf : ℤ) at hc
    rw [hc]
    exact congrArg Subtype.val hkey
  have hVcL a : Vc a ⊆ Prod.fst ⁻¹' Λc a := by
    rintro p ⟨gf,hkey,hp⟩
    exact ⟨gf,hkey,hVL (a.1,gf) hp⟩
  have hpriorC (a : Fin d.C₂ × Gc) := CoarsenedGroups.prior_efficiency
    (originalLaw ν E (γ (d.Χ a.1))) (ν (γ (d.Χ a.1))) G multiple
    (fun gf => V (a.1,gf)) (fun gf => Λ (a.1,gf))
    (fun gf => hVm _) (fun gf => hΛm _) (hVdis a.1) (hΛdis a.1)
    (ENNReal.ofReal (Nk^(-100*α))*ENNReal.ofReal (((2 : ℝ)^T d.i)⁻¹)) 2
    (fun gf => hprior (a.1,gf)) a.2
  have hmassEq : d.groupMass Gc ω ν E γ Vc = d.groupMass G ω ν E γ V := by
    unfold AtlasData.groupMass
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Prod.fst]
    rw [← Finset.mul_sum,← Finset.mul_sum]
    congr 1
    exact CoarsenedGroups.mass_partition _ G multiple _ (fun gf => hVm (a,gf)) (hVdis a)
  refine ⟨Gc,Vc,Λc,hVcM,hΛcM,fun a => (hVUc a).trans (hUSource a),hΛcSource,hVcL,hpriorC,
    by simpa only [hmassEq] using hmass,?_,hq,Uc,?_⟩
  · intro a state normal offset hn
    let cell := (d.nativeCell T j γ B aL baseMesh a.1) ⁻¹' {state}
    let strip : Set Ev := {x | |inner ℝ normal
      (CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a.1) x.1)-offset| ≤ Nk^(-(narrowPowerCost q : ℝ)*g)}
    have hc : MeasurableSet cell := d.nativeCell_measurable T j γ B aL baseMesh a.1 (measurableSet_singleton _)
    have hs : MeasurableSet strip := by
      have hv : Measurable (fun x : Ev => CoarsePlaneAssignments.nativeVelocity (d.frameOf T j a.1) x.1) :=
        (NativeBaseLines.measurable_velocity (d.frameOf T j a.1)).comp measurable_fst
      exact measurableSet_le (by fun_prop) measurable_const
    have hh := CoarsenedGroups.cap_under_coarsening (originalLaw ν E (γ (d.Χ a.1))) G multiple
      (fun gf => V (a.1,gf)) (fun gf => hVm _) (hVdis a.1) cell (cell ∩ strip) hc (hc.inter hs)
      (2*ENNReal.ofReal (Nk^(-20*α)))
      (fun gf => by simpa only [cell,strip,inter_assoc] using hcap (a.1,gf) state normal offset hn) a.2
    simpa only [inter_assoc] using hh
  · intro a
    refine ⟨hUcM a,hUSource a,hVUc a,?_,?_⟩
    · rintro p ⟨gf,hkey,hp⟩
      obtain ⟨event,hevent,hdet⟩ := (hU (a.1,gf)).2.2.2.1 p hp
      exact ⟨event,fun i => ⟨⟨gf,hkey,(hevent i).1⟩,(hevent i).2⟩,hdet⟩
    · refine ⟨?_,?_⟩
      · rintro p ⟨gf,hkey,hp⟩
        exact (hU (a.1,gf)).2.2.2.2.1 p hp
      · intro hpos
        obtain ⟨gf,hkey,hfine⟩ := CoarsenedGroups.positive_fine_member
          (originalLaw ν E (γ (d.Χ a.1))) G multiple (fun gf => V (a.1,gf)) a.2 hpos
        exact ((hU (a.1,gf)).2.2.2.2.2 hfine).mono_source
          (fun p hp => ⟨gf,hkey,hp⟩)

end
end Submission.Obl.k4_profile_adapted_degree_reduction
