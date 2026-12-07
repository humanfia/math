import Mathlib
import Submission.Lib.PrincipalDelooping
import Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology.Computation
import Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass.Cells
import Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass.SphereFilling

/-! Realizing a based two-cube on the projective line and extending the map
across the four- and six-cells of complex projective three-space. -/

open scoped LinearAlgebra.Projectivization unitInterval
open Set Metric
open Submission.Lib.PrincipalDelooping (mapLoop piMap)
open Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology
  (projectiveHomeo complexProjectiveZero_subsingleton ComplexProjective)
open Submission.Obl.Disk__framingKernelFromSixthHomotopy (exists_cube_disk)

namespace Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass

noncomputable section

private theorem exists_complex_disk :
    ∃ d : (Fin 2 → I) ≃ₜ closedBall (0 : ℂ) 1,
      ∀ x, x ∈ Cube.boundary (Fin 2) ↔ ‖(d x).val‖ = 1 := by
  obtain ⟨e, he⟩ := exists_cube_disk 2
  let L := Complex.orthonormalBasisOneI.repr.symm
  let d : (Fin 2 → I) ≃ₜ closedBall (0 : ℂ) 1 := e.trans (L.toHomeomorph.subtype
    (fun x ↦ by change x ∈ closedBall 0 1 ↔ L x ∈ closedBall 0 1
                rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, L.norm_map]))
  refine ⟨d, fun x ↦ ?_⟩
  change x ∈ Cube.boundary (Fin 2) ↔ ‖L (e x).val‖ = 1
  rw [L.norm_map]
  exact he x

/-- A representing cube factors through the projective line by collapsing its boundary. -/
theorem realize_on_line {T : Type*} [TopologicalSpace T] {t : T} (a : GenLoop (Fin 2) T t) :
    ∃ (p : ℙ ℂ (ℂ × ℂ)) (v : C(ℙ ℂ (ℂ × ℂ), T)), v p = t ∧
      ∃ q : GenLoop (Fin 2) (ℙ ℂ (ℂ × ℂ)) p, ∀ x, v (q x) = a x := by
  let e : ℙ ℂ ℂ ≃ₜ ComplexProjective 0 := projectiveHomeo
    (ContinuousLinearEquiv.ofFinrankEq (by simp))
  have := complexProjectiveZero_subsingleton
  have hs : Subsingleton (ℙ ℂ ℂ) := e.injective.subsingleton
  let p₀ := Projectivization.mk ℂ (1 : ℂ) one_ne_zero
  obtain ⟨d,hd⟩ := exists_complex_disk
  let q : GenLoop (Fin 2) (ℙ ℂ (ℂ × ℂ)) (includeLine ℂ p₀) :=
    ⟨(projectiveCell ℂ).comp (.ofClass d), fun x hx ↦ by
      let u : sphere (0 : ℂ) 1 := ⟨(d x).val, mem_sphere_zero_iff_norm.mpr ((hd x).mp hx)⟩
      exact (projectiveCell_boundary u).trans (congrArg (includeLine ℂ) (hs.elim _ _))⟩
  let g := a.val.comp (ContinuousMap.ofClass d.symm)
  obtain ⟨v, hdisk, hbase⟩ := glue_projectiveCell (ContinuousMap.const (ℙ ℂ ℂ) t) g
    (fun u ↦ by
      apply a.prop
      apply (hd _).mpr
      change ‖(d (d.symm ⟨u.val, sphere_subset_closedBall u.prop⟩)).val‖ = 1
      rw [d.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp u.prop)
  exact ⟨_, v, DFunLike.congr_fun hbase p₀, q, fun x ↦
    (DFunLike.congr_fun hdisk (d x)).trans (congrArg a (d.symm_apply_apply x))⟩

/-- The boundary of the next projective cell can be based above any point of the
hyperplane. The vanishing group at its image supplies the extension. -/
theorem extend_to_next {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace Y]
    {n : ℕ} [NeZero n] (dim : Module.finrank ℝ E = n+1) (p : ℙ ℂ E) (v : C(ℙ ℂ E, Y))
    (hpi : Subsingleton (HomotopyGroup.Pi n Y (v p))) :
    ∃ w : C(ℙ ℂ (ℂ × E), Y), w.comp (includeLine E) = v := by
  obtain ⟨b,hb⟩ := sphereProject_surjective p
  let f := v.comp (sphereProject E)
  have hf : f b = v p := congrArg v hb
  obtain ⟨g,hg⟩ := fill_of_pi dim b f (hf.symm ▸ hpi)
  obtain ⟨w,_,hw⟩ := glue_projectiveCell v g hg
  exact ⟨w,hw⟩

end
end Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass

open Submission.Obl.ProjectiveSpace__realizeSecondHomotopyClass in
theorem Submission.ProjectiveSpace.realizeSecondHomotopyClass : ∀ (T : TopCat.{0}) (t : T), SimplyConnectedSpace T → Subsingleton (HomotopyGroup.Pi 3 T t) → Subsingleton (HomotopyGroup.Pi 5 T t) → ∀ a : HomotopyGroup.Pi 2 T t, ∃ (p : (Projectivization ℂ (EuclideanSpace ℂ (Fin 4)))) (v : C((Projectivization ℂ (EuclideanSpace ℂ (Fin 4))), T)) (h : v p = t) (c : HomotopyGroup.Pi 2 (Projectivization ℂ (EuclideanSpace ℂ (Fin 4))) p), Submission.Lib.PrincipalDelooping.piMap v h c = a := by
  intro T t _ h₃ h₅
  rintro ⟨a⟩
  obtain ⟨p,v,hp,q,hq⟩ := realize_on_line a
  let E₂ := ℂ × ℂ
  let E₃ := ℂ × E₂
  obtain ⟨v₂,h₂⟩ := extend_to_next (n := 3) (E := E₂) (by simp [E₂]) p v (hp.symm ▸ h₃)
  let p₂ := includeLine E₂ p
  have hp₂ : v₂ p₂ = t := (DFunLike.congr_fun h₂ p).trans hp
  obtain ⟨v₃,h₃'⟩ := extend_to_next (n := 5) (E := E₃) (by simp [E₃,E₂]) p₂ v₂ (hp₂.symm ▸ h₅)
  let e : ℙ ℂ (ℂ × E₃) ≃ₜ ℙ ℂ (EuclideanSpace ℂ (Fin 4)) :=
    projectiveHomeo (ContinuousLinearEquiv.ofFinrankEq (by simp [E₃,E₂]))
  let i := (ContinuousMap.ofClass e).comp ((includeLine E₃).comp (includeLine E₂))
  let F := v₃.comp (ContinuousMap.ofClass e.symm)
  have restrict (z : ℙ ℂ E₂) : F (i z) = v z := by
    change v₃ (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    exact (DFunLike.congr_fun h₃' (includeLine E₂ z)).trans (DFunLike.congr_fun h₂ z)
  let h := (restrict p).trans hp
  refine ⟨i p,F,h,⟦mapLoop i rfl q⟧,?_⟩
  exact congrArg Quotient.mk'' (GenLoop.ext (mapLoop F h (mapLoop i rfl q)) a
    (fun x ↦ (restrict (q x)).trans (hq x)))
