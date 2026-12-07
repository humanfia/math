import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.CurveCohomology
import Mathlib.LinearAlgebra.TensorProduct.Basis
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SectionExpansion
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open Mazur__curve_picard_model_on_geometric_divisors_at_five.FrameSections
open scoped TensorProduct
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : Scheme.{u}}
  {p : X ⟶ Spec (.of k)} {q : Y ⟶ Spec (.of K)} {f : Y ⟶ X}
  (H : IsPullback f q p (baseMap k K)) (e : Frames X)
  {ι : Type u} (b : Module.Basis ι k K)
private abbrev extChart {U : X.Opens} (hU : IsAffineOpen U) :
    K ⊗[k] (overSections p e U) ≃ₗ[K] overSections q (pullFrames f e) (f ⁻¹ᵁ U) :=
  letI := sectionScalars p e U
  letI := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ U)
  letI := pullSectionScalars (R := k) q f e U
  letI : IsScalarTower k K (sections (pullFrames f e) (f ⁻¹ᵁ U)) := IsScalarTower.of_compHom ..
  (isBaseChange_sectionMapOver p q f H e hU).equiv
private def coeff {U : X.Opens} (hU : IsAffineOpen U)
    (z : sections (pullFrames f e) (f ⁻¹ᵁ U)) : ι →₀ overSections p e U :=
  open Classical in TensorProduct.equivFinsuppOfBasisLeft b ((extChart H e hU).symm z)
private theorem coeff_tmul {U : X.Opens} (hU : IsAffineOpen U) (a : K) (s : overSections p e U)
    (i : ι) : coeff H e b hU (extChart H e hU (a ⊗ₜ[k] s)) i = b.repr a i • s := by
  classical
  simp only [coeff,LinearEquiv.symm_apply_apply,TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
private theorem chart_restrict {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (j : V ≤ U) (z : sections (pullFrames f e) (f ⁻¹ᵁ U)) (i : ι) :
    restrictSections p e j (coeff H e b hU z i) =
      coeff H e b hV (restrictSections q (pullFrames f e) (f.preimage_mono j) z) i := by
  classical
  let := sectionScalars p e U
  let := sectionScalars p e V
  let := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ U)
  let := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ V)
  obtain ⟨v,rfl⟩ := (extChart H e hU).surjective z
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simpa [coeff] using congrArg₂ (· + ·) hv hw
  | tmul a s =>
    have h : restrictSections q (pullFrames f e) (f.preimage_mono j)
          (extChart H e hU (a ⊗ₜ[k] s)) = extChart H e hV (a ⊗ₜ[k] restrictSections p e j s) := by
      let := pullSectionScalars (R := k) q f e U
      let := pullSectionScalars (R := k) q f e V
      let : IsScalarTower k K (sections (pullFrames f e) (f ⁻¹ᵁ U)) := IsScalarTower.of_compHom ..
      let : IsScalarTower k K (sections (pullFrames f e) (f ⁻¹ᵁ V)) := IsScalarTower.of_compHom ..
      change restrictSections q _ _ ((isBaseChange_sectionMapOver p q f H e hU).equiv _) =
        (isBaseChange_sectionMapOver p q f H e hV).equiv _
      simp only [IsBaseChange.equiv_tmul]
      exact (restrictSections q _ _).map_smul a _
    rw [h, coeff_tmul, coeff_tmul]
    exact (restrictSections p e j).map_smul ..
private theorem chart_sum {U : X.Opens} (hU : IsAffineOpen U)
    (z : sections (pullFrames f e) (f ⁻¹ᵁ U)) (J : Finset ι)
    (hJ : (coeff H e b hU z).support ⊆ J) :
    letI := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ U)
    (∑ i ∈ J, b i • (pullSections f e U (coeff H e b hU z i) :
      overSections q (pullFrames f e) (f ⁻¹ᵁ U))) = (z : overSections q (pullFrames f e) (f ⁻¹ᵁ U)) := by
  classical
  let := sectionScalars p e U
  let := sectionScalars q (pullFrames f e) (f ⁻¹ᵁ U)
  let := pullSectionScalars (R := k) q f e U
  let : IsScalarTower k K (sections (pullFrames f e) (f ⁻¹ᵁ U)) := IsScalarTower.of_compHom ..
  let c := coeff H e b hU z
  have h : (TensorProduct.equivFinsuppOfBasisLeft b).symm c = (extChart H e hU).symm z :=
    LinearEquiv.symm_apply_apply _ _
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at h
  apply_fun (extChart H e hU) at h
  rw [LinearEquiv.apply_symm_apply] at h
  apply Eq.trans _ h
  rw [Finsupp.sum, map_sum]
  apply (Finset.sum_subset hJ ?_).symm.trans
  · apply Finset.sum_congr rfl
    intro i _
    exact ((isBaseChange_sectionMapOver p q f H e hU).equiv_tmul _ _).symm
  · intro i _ hi
    change b i • (pullSections f e U (c i) : overSections q _ _) = 0
    rw [Finsupp.notMem_support_iff.mp hi, map_zero, smul_zero]
def globalPull (f : Y ⟶ X) {e : Frames X} (s : sections e ⊤) : sections (pullFrames f e) ⊤ :=
  pullSections f e ⊤ s
include H in
/-- Each global section after changing fields is a finite linear combination
of pullbacks of global sections. -/
theorem expand [CompactSpace X] (z : sections (pullFrames f e) ⊤) :
    ∃ (J : Finset ι) (s : ι → sections e ⊤),
      letI := sectionScalars q (pullFrames f e) ⊤
      ∑ i ∈ J, b i • globalPull f (s i) = z := by
  classical
  let e' := pullFrames f e
  let := sectionScalars q e' ⊤
  let c {U : X.Opens} (hU : IsAffineOpen U) :=
    coeff H e b hU (restriction e' (le_top : f ⁻¹ᵁ U ≤ ⊤) z)
  have comp {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
      (j : V ≤ U) (i : ι) (x : V) :
      ((c hU i : sections e U).val ⟨x.val,j x.prop⟩) = (c hV i : sections e V).val x :=
    congrArg (fun t : sections e V ↦ t.val x)
      (chart_restrict H e b hU hV j (restriction e' le_top z) i)
  choose U hU hx _ using fun x : X ↦ exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  let v (i : ι) : Values (⊤ : X.Opens) := fun x ↦
    (c (hU x.val) i : sections e (U x.val)).val ⟨x.val,hx x.val⟩
  have hv {V : X.Opens} (hV : IsAffineOpen V) (i : ι) (y : V) :
      v i ⟨y.val,trivial⟩ = (c hV i : sections e V).val y := by
    obtain ⟨W,hW,hy,j⟩ := exists_isAffineOpen_mem_and_subset
      (show y.val ∈ U y.val ⊓ V from ⟨hx y.val,y.prop⟩)
    exact (comp (hU y.val) hW (j.trans inf_le_left) i ⟨y.val,hy⟩).trans
      (comp hV hW (j.trans inf_le_right) i ⟨y.val,hy⟩).symm
  have hmem (i : ι) : v i ∈ sections e ⊤ := by
    apply (predicate e).locality
    intro x
    refine ⟨U x.val,hx x.val,homOfLE le_top,?_⟩
    exact (funext (hv (hU x.val) i)).symm ▸ (c (hU x.val) i : sections e _).prop
  let s (i : ι) : sections e ⊤ := ⟨v i,hmem i⟩
  obtain ⟨D,hD⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen.mem_nhds (hx x))
  let J := D.biUnion fun x ↦ (c (hU x)).support
  refine ⟨J,s,Subtype.ext (funext fun y ↦ ?_)⟩
  obtain ⟨x,hd,hy⟩ : ∃ x ∈ D, f y.val ∈ U x := by
    have h : f y.val ∈ ⋃ x ∈ D, (U x : Set X) := hD ▸ trivial
    simpa using h
  let V := U x
  let := sectionScalars q e' (f ⁻¹ᵁ V)
  let r := restrictSections q e' (le_top : f ⁻¹ᵁ V ≤ ⊤)
  have hsum := chart_sum H e b (hU x) (r z) J (Finset.subset_biUnion_of_mem (fun w ↦ (c (hU w)).support) hd)
  have hr (i : ι) : r (globalPull f (s i)) = pullSections f e V (c (hU x) i) := by
    apply Subtype.ext
    funext a
    exact congrArg (f.stalkMap a.val) (hv (hU x) i ⟨f a.val,a.prop⟩)
  change (r (∑ i ∈ J, b i • globalPull f (s i))).val ⟨y.val,hy⟩ = (r z).val ⟨y.val,hy⟩
  rw [map_sum]
  simp_rw [map_smul,hr]
  exact congrArg (fun t : sections e' (f ⁻¹ᵁ V) ↦ t.val ⟨y.val,hy⟩) hsum
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.SectionExpansion
