module

public import Submission.Obl.Sphere__orientationFiberLowHomology.MayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1

/-! # The Mayer–Vietoris sequence in chart coordinates -/

namespace Submission.Obl.Sphere__orientationFiberLowHomology

open Mathoverflow1973.SingularMayerVietoris Mathoverflow1973.PeriodTorusHigherHomology
open scoped ContinuousMap
noncomputable section

public abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) := (SingularHomology X n : Type)

/-- The signed pair of maps on homology supplied by two chart restrictions. -/
public def pairMap {W G : Type} [TopologicalSpace W] [TopologicalSpace G]
    (p t : C(W, G)) (n : ℕ) : H W n →+ H G n × H G n :=
  (singularHomologyMap p n).toAddMonoidHom.prod (-(singularHomologyMap t n).toAddMonoidHom)

private theorem homology_chart {A B P Q : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace P] [TopologicalSpace Q] (a : A ≃ₕ P) (b : B ≃ₕ Q)
    (i : C(A, B)) (p : C(P, Q)) (hi : ((b.toFun.comp i).comp a.invFun).Homotopic p)
    (n : ℕ) (x : H A n) :
    homotopyEquivHomologyEquiv b n (singularHomologyMap i n x) =
      singularHomologyMap p n (homotopyEquivHomologyEquiv a n x) := by
  have h := LinearMap.congr_fun (homotopic_homologyMap hi n) (homotopyEquivHomologyEquiv a n x)
  simp only [singularHomologyMap_comp, LinearMap.comp_apply] at h
  change singularHomologyMap b.toFun n (singularHomologyMap i n
    ((homotopyEquivHomologyEquiv a n).symm ((homotopyEquivHomologyEquiv a n) x))) = _ at h
  rwa [LinearEquiv.symm_apply_apply] at h

/-- The two middle arrows in the long exact sequence, with overlap and chart homology
expressed in the indicated coordinates. -/
public theorem cover_exact_sequence {X W G : Type}
    [TopologicalSpace X] [TopologicalSpace W] [TopologicalSpace G]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = Set.univ)
    (eU : U ≃ₕ G) (eV : V ≃ₕ G) (eW : ↥(U ∩ V) ≃ₕ W)
    (p t : C(W, G))
    (hp : ((eU.toFun.comp (ContinuousMap.inclusion Set.inter_subset_left)).comp eW.invFun).Homotopic p)
    (ht : ((eV.toFun.comp (ContinuousMap.inclusion Set.inter_subset_right)).comp eW.invFun).Homotopic t)
    (n : ℕ) :
    ∃ (i : H G (n + 1) × H G (n + 1) →+ H X (n + 1)) (d : H X (n + 1) →+ H W n),
      Function.Exact (pairMap p t (n + 1)) i ∧ Function.Exact i d ∧
      Function.Exact d (pairMap p t n) := by
  let s (j : ℕ) := (homotopyEquivHomologyEquiv eW j).toAddEquiv
  let b (j : ℕ) := (homotopyEquivHomologyEquiv eU j).toAddEquiv.prodCongr
    (homotopyEquivHomologyEquiv eV j).toAddEquiv
  have comm (j : ℕ) (x : H (U ∩ V : Set X) j) :
      b j (leftHomologyMap U V j x) = pairMap p t j (s j x) := by
    rw [leftHomologyMap_apply]
    refine Prod.ext (homology_chart _ _ _ _ hp j x) ?_
    change (homotopyEquivHomologyEquiv eV j) (-_) = -_
    rw [map_neg, homology_chart _ _ _ _ ht]
    rfl
  let incl := rightHomologyMap U V (n + 1)
  let δ := connectingHomomorphism U V hU hV hc n
  let i := incl.toAddMonoidHom.comp (b (n + 1)).symm.toAddMonoidHom
  let d := (s n).toAddMonoidHom.comp δ.toAddMonoidHom
  have h₁ := LinearMap.exact_iff.mpr (exact_at_pair U V hU hV hc (n + 1)).symm
  have h₂ := LinearMap.exact_iff.mpr (exact_at_ambient U V hU hV hc n).symm
  have h₃ := LinearMap.exact_iff.mpr (exact_at_intersection U V hU hV hc n).symm
  refine ⟨i, d, ?_, ?_, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := (b (n + 1)).surjective z
    change incl ((b (n + 1)).symm (b (n + 1) x)) = 0 ↔ _
    rw [AddEquiv.symm_apply_apply, h₁]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨s _ w, (comm _ w).symm⟩
    · rintro ⟨w, hw⟩
      obtain ⟨v, rfl⟩ := (s (n + 1)).surjective w
      exact ⟨v, (b _).injective ((comm _ _).trans hw)⟩
  · intro z
    change s n (δ z) = 0 ↔ _
    rw [map_eq_zero_iff _ (s n).injective, h₂]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨b _ x, congrArg incl ((b _).symm_apply_apply _)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(b _).symm x, rfl⟩
  · intro x
    obtain ⟨w, rfl⟩ := (s n).surjective x
    rw [← comm, map_eq_zero_iff _ (b n).injective, h₃]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (s _).injective hz⟩

end
end Submission.Obl.Sphere__orientationFiberLowHomology
