import Mathlib

/-! Operations on homotopies through bijections and their one-point compactifications. -/

noncomputable section

open Set Filter Topology
open scoped OnePoint

namespace Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

abbrev Isotopic (f g : X ≃ₜ Y) : Prop :=
  ContinuousMap.HomotopicWith (f : C(X, Y)) (g : C(X, Y)) (fun h => Function.Bijective h)

theorem isotopic_refl (f : X ≃ₜ Y) : Isotopic f f :=
  ContinuousMap.HomotopicWith.refl _ f.bijective

theorem isotopic_comp {f₀ f₁ : X ≃ₜ Y} {g₀ g₁ : Y ≃ₜ Z}
    (hf : Isotopic f₀ f₁) (hg : Isotopic g₀ g₁) :
    Isotopic (f₀.trans g₀) (f₁.trans g₁) := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨{ G.toHomotopy.comp F.toHomotopy with
    prop' := fun t => (G.prop' t).comp (F.prop' t) }⟩

theorem isotopic_conjugate (e : X ≃ₜ Y) {f : X ≃ₜ X}
    (hf : Isotopic f (Homeomorph.refl X)) :
    Isotopic ((e.symm.trans f).trans e) (Homeomorph.refl Y) := by
  have h := isotopic_comp (isotopic_comp (isotopic_refl e.symm) hf) (isotopic_refl e)
  rwa [show (e.symm.trans (Homeomorph.refl X)).trans e = Homeomorph.refl Y from
    Homeomorph.ext (fun y => e.apply_symm_apply y)] at h

theorem homotopic_conjugate (e : X ≃ₜ Y) {f : X ≃ₜ X}
    (hf : ContinuousMap.Homotopic (f : C(X, X)) (.id X)) :
    ContinuousMap.Homotopic (((e.symm.trans f).trans e : Y ≃ₜ Y) : C(Y, Y)) (.id Y) := by
  have h := ((ContinuousMap.Homotopic.refl (e : C(X, Y))).comp hf).comp
    (ContinuousMap.Homotopic.refl (e.symm : C(Y, X)))
  convert h using 1
  · rfl
  · ext y
    exact (e.apply_symm_apply y).symm

/-- A compact parameter space gives uniform properness from joint continuity of the inverses. -/
theorem continuous_compactified_family {T : Type*} [TopologicalSpace T] [CompactSpace T]
    [T2Space X] (A : T → X ≃ₜ X)
    (hA : Continuous (fun p : T × X => A p.1 p.2))
    (hI : Continuous (fun p : T × X => (A p.1).symm p.2)) :
    Continuous (fun p : T × OnePoint X => (A p.1).onePointCongr p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  induction x using OnePoint.rec with
  | coe x =>
    apply (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (t, x)) |>.mp
    exact (OnePoint.continuous_coe.comp hA).continuousAt
  | infty =>
    change Tendsto _ (𝓝 (t, ∞)) (𝓝 (∞ : OnePoint X))
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    rintro K ⟨_, hK⟩
    let L := (fun p : T × X => (A p.1).symm p.2) '' (univ ×ˢ K)
    have hL : IsCompact L := (isCompact_univ.prod hK).image hI
    have hN := (continuous_snd.continuousAt :
        ContinuousAt (Prod.snd : T × OnePoint X → OnePoint X) (t, ∞)).preimage_mem_nhds
      ((OnePoint.isOpen_compl_image_coe.mpr ⟨hL.isClosed, hL⟩).mem_nhds
        OnePoint.infty_notMem_image_coe)
    filter_upwards [hN] with p hp
    obtain ⟨s, z⟩ := p
    induction z using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe z =>
      refine Or.inl ⟨A s z, ?_, rfl⟩
      intro hz
      apply hp
      exact ⟨z, ⟨(s, A s z), ⟨mem_univ _, hz⟩, (A s).symm_apply_apply z⟩, rfl⟩

theorem compactify_isotopy [T2Space X] (A : unitInterval → X ≃ₜ X)
    (hA : Continuous (fun p : unitInterval × X => A p.1 p.2))
    (hI : Continuous (fun p : unitInterval × X => (A p.1).symm p.2)) :
    Isotopic (A 0).onePointCongr (A 1).onePointCongr :=
  ⟨{ toFun := fun p => (A p.1).onePointCongr p.2
     continuous_toFun := continuous_compactified_family A hA hI
     map_zero_left := fun _ => rfl
     map_one_left := fun _ => rfl
     prop' := fun t => (A t).onePointCongr.bijective }⟩

theorem compactify_refl : (Homeomorph.refl X).onePointCongr = Homeomorph.refl (OnePoint X) := by
  ext x
  induction x using OnePoint.rec <;> rfl

theorem compactify_trans (f : X ≃ₜ Y) (g : Y ≃ₜ Z) :
    (f.trans g).onePointCongr = f.onePointCongr.trans g.onePointCongr := by
  ext x
  induction x using OnePoint.rec <;> rfl

end Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy
