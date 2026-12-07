import Submission.P2M.Context_4c368b670b10418085357f067e5f6034
import Submission.Definitions.Def_Geometry_Equichordal_AffineCovering
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_iff_signed_square_root
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic
                                                          
                                                                                
                                              
                                       
                                       
                     

open Geometry.Equichordal Set

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private lemma root_inverse (b : ℂ) (p : ℂ × ℂ) (r : ℂ)
    (hr : r ^ 2 = affineDiscriminant b p) (hr0 : r ≠ 0) :
    affineRootCoordinate b (affineRootReconstruction b (p, r)) = (p, r) := by
  apply Prod.ext
  · rfl
  · dsimp [affineRootCoordinate, affineRootReconstruction,
      affineParameterInverse, signedAffineTarget]
    field_simp [hr0]
    dsimp [affineDiscriminant] at hr
    linear_combination -hr

private lemma reconstruction_mem (b : ℂ) (p : ℂ × ℂ) (r : ℂ)
    (hr : r ^ 2 = affineDiscriminant b p) (hp : affineDiscriminant b p ≠ 0) :
    affineRootReconstruction b (p, r) ∈ affineCartesianSet b := by
  have hr0 : r ≠ 0 := fun h0 => hp (by simpa [h0] using hr.symm)
  apply (cartesian_affine_iff_signed_square_root b p _ hp).mpr
  refine ⟨r, ⟨hr, rfl⟩, ?_⟩
  rintro s ⟨hs, hq⟩
  have hs0 : s ≠ 0 := fun h0 => hp (by simpa [h0, affineDiscriminant] using hs.symm)
  have he : affineRootReconstruction b (p, r) = affineRootReconstruction b (p, s) :=
    Prod.ext rfl hq
  have he' := congrArg (affineRootCoordinate b) he
  rw [root_inverse b p r hr hr0, root_inverse b p s hs hs0] at he'
  exact (congrArg Prod.snd he').symm

private lemma coordinate_mem_inverse (b : ℂ) (w : (ℂ × ℂ) × (ℂ × ℂ))
    (hw : w ∈ affineCartesianSet b) (hp : affineDiscriminant b w.1 ≠ 0) :
    affineRootCoordinate b w ∈ affineRootSet b ∧
      affineRootReconstruction b (affineRootCoordinate b w) = w := by
  obtain ⟨r, ⟨hr, hq⟩, _⟩ :=
    (cartesian_affine_iff_signed_square_root b w.1 w.2 hp).mp hw
  have hr0 : r ≠ 0 := fun h0 => hp (by simpa [h0, affineDiscriminant] using hr.symm)
  have he : affineRootReconstruction b (w.1, r) = w := Prod.ext rfl hq.symm
  have hc : affineRootCoordinate b w = (w.1, r) := by
    rw [← he]
    exact root_inverse b w.1 r hr hr0
  refine ⟨?_, ?_⟩
  · rw [hc]
    exact hr.symm
  · rw [hc]
    exact he

theorem _root_.P2M_Sol_99dc66641987423a8f7f84d91ac6e9f2.solution (b : ℂ) :
    AnalyticOnNhd ℂ (affineRootCoordinate b) Set.univ ∧
    AnalyticOnNhd ℂ (affineRootReconstruction b) {z | z.2 ≠ 0} ∧
    ∃ e : {w : affineCartesianSet b // affineDiscriminant b w.val.1 ≠ 0} ≃ₜ
        {z : affineRootSet b // affineDiscriminant b z.val.1 ≠ 0},
      (∀ w, (e w).val.val = affineRootCoordinate b w.val.val) ∧
      (∀ z, (e.symm z).val.val = affineRootReconstruction b z.val.val) := by
  have ha : AnalyticOnNhd ℂ (affineRootCoordinate b) Set.univ := by
    intro w _
    unfold affineRootCoordinate affineParameterInverse
    fun_prop
  have hi : AnalyticOnNhd ℂ (affineRootReconstruction b) {z | z.2 ≠ 0} := by
    intro z hz
    change z.2 ≠ 0 at hz
    unfold affineRootReconstruction signedAffineTarget
    fun_prop
  refine ⟨ha, hi, ?_⟩
  let A := {w : affineCartesianSet b // affineDiscriminant b w.val.1 ≠ 0}
  let R := {z : affineRootSet b // affineDiscriminant b z.val.1 ≠ 0}
  have hr (z : R) : z.val.val.2 ^ 2 = affineDiscriminant b z.val.val.1 := z.val.prop.symm
  have hr0 (z : R) : z.val.val.2 ≠ 0 := by
    intro h0
    exact z.prop (by simpa [h0] using (hr z).symm)
  refine ⟨{
    toFun := fun w => ⟨⟨affineRootCoordinate b w.val.val,
      (coordinate_mem_inverse b w.val.val w.val.prop w.prop).1⟩, w.prop⟩
    invFun := fun z => ⟨⟨affineRootReconstruction b z.val.val,
      reconstruction_mem b z.val.val.1 z.val.val.2 (hr z) z.prop⟩, z.prop⟩
    left_inv := fun w => Subtype.ext (Subtype.ext
      (coordinate_mem_inverse b w.val.val w.val.prop w.prop).2)
    right_inv := fun z => Subtype.ext (Subtype.ext
      (root_inverse b z.val.val.1 z.val.val.2 (hr z) (hr0 z)))
    continuous_toFun := ?_
    continuous_invFun := ?_
  }, fun _ => rfl, fun _ => rfl⟩
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuousOn_univ.mp ha.continuousOn).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply hi.continuousOn.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val)
    exact hr0

