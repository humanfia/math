-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/CylinderPacking.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CylinderPacking.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.SlabFactors
import Submission.Lib.ChartMotion.ChartSupport

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization

open Set Filter Metric Function
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]

abbrev Cylinder (F : Type*) := AddCircle (1:ℝ) × F

def project (x : Cover F) : Cylinder F := ((x.1 : AddCircle (1:ℝ)),x.2)

omit [NormedSpace ℝ F] [ProperSpace F] in
theorem project_move_one (x : Cover F) : project (moveOrigin 1 x) = project x := by
  change ((↑((moveOrigin 1 x).1) : AddCircle (1:ℝ)),(moveOrigin 1 x).2) = _
  rw [moveOrigin_apply]
  exact Prod.ext (AddCircle.coe_add_period 1 x.1) rfl

private theorem compact_centered_factor (g : Cover F ≃ₜ Cover F) (hg : RadialControl g)
    {R : ℝ} (fix : ∀ x, R ≤ |x.1| → g x = x)
    {K : Set (Cover F)} (hc : IsCompact K) :
    ∃ (d : Cover F ≃ₜ Cover F) (S : Set (Cover F)), IsCompact S ∧ S ⊆ {x | |x.1| ≤ R} ∧
      EqOn d id Sᶜ ∧ EqOn d g K := by
  let P := ContinuousLinearMap.id ℝ (Cover F)
  obtain ⟨r,hr,small⟩ := (hc.union (hc.image g.continuous)).isBounded.subset_closedBall_lt 0 0
  let d := RadialPacking.localizeControlled P g hr.le hg
  let T : Set (Cover F) := {x | |x.1| ≤ R}
  have hT : IsClosed T := isClosed_le continuous_fst.abs continuous_const
  have df : EqOn d id Tᶜ := by
    apply RadialPacking.controlled_support P g hr.le hg
    · intro t ht x hx
      change |t*x.1| ≤ R
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hx
    · exact fun x hx => fix x (le_of_not_ge hx)
  let B := closedBall (0:Cover F) (r+1)
  refine ⟨d,B ∩ T,(isCompact_closedBall ..).inter_right hT,inter_subset_right,fun x hx => ?_,fun x hx => ?_⟩
  · by_cases other : x ∈ T
    · exact RadialPacking.controlled_outside P g hr.le hg (le_of_not_ge fun h => hx
        ⟨mem_closedBall_zero_iff.mpr h,other⟩)
    · exact df other
  · exact RadialPacking.controlled_agrees P g hr.le hg (mem_closedBall_zero_iff.mp (small (Or.inl hx)))
      (mem_closedBall_zero_iff.mp (small (Or.inr (mem_image_of_mem _ hx))))

/-- Make a slab-supported factor compact without enlarging its slab. -/
theorem compact_factor (c : ℝ) (g : Cover F ≃ₜ Cover F) (hg : RadialControl g)
    {R : ℝ} (fix : ∀ x, R ≤ |x.1-c| → g x = x)
    {K : Set (Cover F)} (hc : IsCompact K) :
    ∃ (d : Cover F ≃ₜ Cover F) (S : Set (Cover F)), IsCompact S ∧ S ⊆ {x | |x.1-c| ≤ R} ∧
      EqOn d id Sᶜ ∧ EqOn d g K := by
  let b := moveOrigin (F := F) c
  let f := (b.trans g).trans b.symm
  have fc : RadialControl f := (moveOrigin_control c).symm.comp (hg.comp (moveOrigin_control c))
  have ff (x : Cover F) (hx : R ≤ |x.1|) : f x = x := by
    change b.symm (g (b x)) = x
    rw [fix (b x) (by simpa [b] using hx),b.symm_apply_apply]
  obtain ⟨e,D,hD,sub,ef,agree⟩ := compact_centered_factor f fc ff (hc.image b.symm.continuous)
  refine ⟨(b.symm.trans e).trans b,b '' D,hD.image b.continuous,?_,fun x hx => ?_,fun x hx => ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    change |(b x).1-c| ≤ R
    simpa [b] using sub hx
  · change b (e (b.symm x)) = x
    rw [ef (fun hd => hx ⟨_,hd,b.apply_symm_apply x⟩),id_eq,b.apply_symm_apply]
  · change b (e (b.symm x)) = g x
    rw [agree (mem_image_of_mem _ hx)]
    change b (b.symm (g (b (b.symm x)))) = g x
    rw [b.apply_symm_apply,b.apply_symm_apply]

private noncomputable def circleChart (c : ℝ) : OpenPartialHomeomorph (Cover F) (Cylinder F) :=
  (AddCircle.openPartialHomeomorphCoe (1:ℝ) (c-1/2)).prod (OpenPartialHomeomorph.refl F)

omit [NormedSpace ℝ F] [ProperSpace F] in
private theorem source_chart (c : ℝ) (x : Cover F) :
    x ∈ (circleChart c).source ↔ x.1 ∈ Ioo (c-1/2) (c+1/2) := by
  change (x.1 ∈ Ioo (c-1/2) (c-1/2+1) ∧ x.2 ∈ univ) ↔ _
  rw [show c-1/2+1 = c+1/2 by ring]
  simp

/-- Descend a localized chart factor, including exact agreement on either
endpoint of its closed fundamental interval. -/
theorem project_factor (c : ℝ) (g : Cover F ≃ₜ Cover F) (hg : RadialControl g)
    {R : ℝ} (hr : R < 1/2) (fix : ∀ x, R ≤ |x.1-c| → g x = x)
    {K : Set (Cover F)} (hc : IsCompact K) :
    ∃ (d : Cylinder F ≃ₜ Cylinder F) (S : Set (Cylinder F)), IsCompact S ∧ EqOn d id Sᶜ ∧
      ∀ x ∈ K, x.1 ∈ Icc (c-1/2) (c+1/2) → d (project x) = project (g x) := by
  obtain ⟨e,D,hD,sub,ef,act⟩ := compact_factor c g hg fix hc
  let b := circleChart (F := F) c
  have hsub : D ⊆ b.source := fun x hx => (source_chart c x).mpr (by
    have h := abs_le.mp (show |x.1-c| ≤ R from sub hx); constructor <;> linarith [h.1,h.2])
  obtain ⟨d,he,hf⟩ := Lib.ChartMotion.transport_compact_support b e D hD hsub ef
  refine ⟨d,b '' D,hD.image_of_continuousOn (b.continuousOn.mono hsub),hf,fun x hx hz => ?_⟩
  by_cases inside : x.1 ∈ Ioo (c-1/2) (c+1/2)
  · exact (he x ((source_chart c x).mpr inside)).trans (congrArg project (act hx))
  · have hor : x.1 = c-1/2 ∨ x.1 = c+1/2 := by
      rcases not_and_or.mp inside with hl | hh
      · exact Or.inl (le_antisymm (le_of_not_gt hl) hz.1)
      · exact Or.inr (le_antisymm hz.2 (le_of_not_gt hh))
    have hcoe : (x.1 : AddCircle (1:ℝ)) = ↑(c-1/2) := by
      rcases hor with h | h
      · rw [h]
      · rw [h,show c+1/2 = (c-1/2)+1 by ring,AddCircle.coe_add_period]
    have out : project x ∉ b '' D := by
      rintro ⟨z,hz,eq⟩
      have m := b.map_source (hsub hz)
      have avoids : ((z.1 : AddCircle (1:ℝ)) ≠ ↑(c-1/2)) := m.1
      exact avoids ((congrArg Prod.fst eq).trans hcoe)
    rw [hf out,id_eq,fix x]
    rcases hor with h | h <;> rw [h] <;> norm_num <;> linarith

private theorem maps_of_fixed_complement {X : Type*} [TopologicalSpace X]
    {f : X ≃ₜ X} {A : Set X} (h : EqOn f id Aᶜ) : MapsTo f A A := by
  intro x hx
  by_contra out
  exact out ((f.injective (h out)).symm ▸ hx)

/-- A periodic lifted map with controlled radial rescaling and uniformly
small longitudinal displacement is realized on any compact part of a
whole fundamental period by a compactly supported cylinder map. -/
theorem compact_model_on_period (f : Cover F ≃ₜ Cover F) (rc : RadialControl f)
    (small : ∀ x, |(f x).1-x.1| ≤ 1/32) (deck : ∀ x, f (moveOrigin 1 x) = moveOrigin 1 (f x))
    {K : Set (Cover F)} (hc : IsCompact K) :
    ∃ (g : Cylinder F ≃ₜ Cylinder F) (L : Set (Cylinder F)), IsCompact L ∧ EqOn g id Lᶜ ∧
      ∀ x ∈ K, x.1 ∈ Icc (0:ℝ) 1 → g (project x) = project (f x) := by
  obtain ⟨d,e,dr,er,df,ef,eq⟩ := factor_small_longitude f rc small deck
  have esc (x : Cover F) (hx : 7/16 ≤ |x.1-1/2|) : e x = x := by
    apply ef x
    intro hi
    exact (not_lt_of_ge hx) (abs_lt.mpr ⟨by linarith [hi.1],by linarith [hi.2]⟩)
  obtain ⟨v,S,hS,vf,ve⟩ := project_factor (1/2) e er (by norm_num : (7/16:ℝ) < 1/2) esc hc
  let T := e '' K
  let b := moveOrigin (F := F) 1
  have hT := hc.image e.continuous
  obtain ⟨w,D,hD,wf,wd⟩ := project_factor 0 d dr (by norm_num : (1/4:ℝ) < 1/2)
    (fun x hx => df x (by simpa using hx)) (hT.union (hT.image b.symm.continuous))
  refine ⟨v.trans w,S ∪ D,hS.union hD,fun x hx => ?_,fun x hx ht => ?_⟩
  · change w (v x) = x
    rw [vf (fun h => hx (Or.inl h)),id_eq,wf (fun h => hx (Or.inr h)),id_eq]
  · let y := e x
    have yt : y ∈ T := mem_image_of_mem e hx
    have bounds : y.1 ∈ Icc (0:ℝ) 1 := by
      apply maps_of_fixed_complement (f := e) (A := Prod.fst ⁻¹' Icc (0:ℝ) 1) _ ht
      intro u hu
      exact ef u (fun j => hu ⟨by linarith [j.1],by linarith [j.2]⟩)
    change w (v (project x)) = _
    rw [ve x hx (by norm_num; exact ht),eq x ht]
    change w (project y) = project (copyAt 1 d (d y))
    by_cases lo : y.1 ≤ 1/2
    · have half : (d y).1 ≤ 1/2 := by
        apply maps_of_fixed_complement (f := d) (A := Prod.fst ⁻¹' Iic (1/2:ℝ)) _ lo
        intro u hu
        exact df u (le_trans (by change ¬u.1 ≤ 1/2 at hu; linarith) (le_abs_self _))
      have out : d (b.symm (d y)) = b.symm (d y) := df _ (by
        rw [show (b.symm (d y)).1 = (d y).1-1 from rfl]
        exact le_trans (by linarith) (neg_le_abs _))
      have cp : copyAt 1 d (d y) = d y := by
        change b (d (b.symm (d y))) = d y
        rw [out,b.apply_symm_apply]
      rw [cp]
      apply wd y (Or.inl yt)
      constructor <;> linarith [bounds.1]
    · have dy : d y = y := df _ (le_trans (by linarith) (le_abs_self _))
      have yt' : b.symm y ∈ T ∪ b.symm '' T := Or.inr (mem_image_of_mem b.symm yt)
      have same : project y = project (b.symm y) := by
        exact (congrArg project (b.apply_symm_apply y)).symm.trans (project_move_one (b.symm y))
      rw [dy,same,wd (b.symm y) yt']
      · exact (project_move_one (d (b.symm y))).symm
      · change y.1-1 ∈ Icc (0-1/2:ℝ) (0+1/2)
        constructor <;> linarith [bounds.2]

/-- Realization on an arbitrary compact set of the open cylinder. -/
theorem compact_model_of_lift (h : Cylinder F ≃ₜ Cylinder F) (f : Cover F ≃ₜ Cover F)
    (lift : ∀ x, h (project x) = project (f x)) (rc : RadialControl f)
    (small : ∀ x, |(f x).1-x.1| ≤ 1/32) (deck : ∀ x, f (moveOrigin 1 x) = moveOrigin 1 (f x))
    {K : Set (Cylinder F)} (hc : IsCompact K) :
    ∃ (g : Cylinder F ≃ₜ Cylinder F) (S : Set (Cylinder F)), IsCompact S ∧ EqOn g id Sᶜ ∧ EqOn g h K := by
  let A := Icc (0:ℝ) 1 ×ˢ (Prod.snd '' K)
  obtain ⟨g,S,hS,gf,agree⟩ := compact_model_on_period f rc small deck (K := A)
    (isCompact_Icc.prod (hc.image continuous_snd))
  refine ⟨g,S,hS,gf,fun x hx => ?_⟩
  let z := AddCircle.equivIco (1:ℝ) 0 x.1
  let y := ((z : ℝ),x.2)
  have hy : project y = x := Prod.ext AddCircle.coe_equivIco rfl
  have hz : y.1 ∈ Icc (0:ℝ) 1 := by simpa [y] using Ico_subset_Icc_self z.property
  rw [← hy,lift]
  exact agree y ⟨hz,mem_image_of_mem Prod.snd hx⟩ hz


end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization
