import Submission.P2M.Context_820f64b7e5e84d4890f38f3bb2b57c2c
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Definitions.Def_Geometry_Equichordal_RawBoundaryTrajectories
import Submission.Theorems.Thm_Geometry_Equichordal_primitive_projection_of_directed_open_cover
                                                                          
                                                                   
                                                                                    

open Geometry.Equichordal Set Filter Topology Function

theorem _root_.P2M_Sol_f461435ccaf24a66b0f73f1887771681.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (M : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n)
    (f : ∀ i j, i ≤ j → C((M i).carrier, (M j).carrier))
    [DirectedSystem (fun n => (M n).carrier) (f · · ·)]
    (hstage : ∀ n, IsOpenEmbedding (fun x : (M n).carrier =>
      (⟦⟨n, x⟩⟧ : DirectLimit (fun n => (M n).carrier) f)))
    (P : DirectLimit (fun n => (M n).carrier) f →
      DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : ∀ n (x : (M n).carrier), P ⟦⟨n, x⟩⟧ = ⟦⟨n, (M n).history x⟩⟧) :
    Injective (pointedImageGerm P) ∧
      (∀ x, ∃ U : Set (DirectLimit (fun n => (M n).carrier) f),
        IsOpen U ∧ x ∈ U ∧ InjOn P U) ∧
      (∀ x, ¬ ∀ᶠ y in 𝓝 x, P y = P x) ∧
      ∀ n (x : (M n).carrier), Filter.map P (𝓝 ⟦⟨n, x⟩⟧) =
        Filter.map (fun H : BoundaryAnchoredHistory D n =>
          (⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition))
          (Filter.map (M n).history (𝓝 x)) := by
  let e (n : ℕ) (x : (M n).carrier) : DirectLimit (fun n => (M n).carrier) f :=
    ⟦⟨n, x⟩⟧
  let j (n : ℕ) (H : BoundaryAnchoredHistory D n) :
      DirectLimit (BoundaryAnchoredHistory D) T.transition := ⟦⟨n, H⟩⟧
  obtain ⟨hgerms, hlocal, hnonconstant, hformula⟩ :=
    primitive_projection_of_directed_open_cover P e j (fun n => (M n).history)
      hstage (fun n => (T.stage_open n).injective)
      (fun x y => by
        obtain ⟨n, a, b, ha, hb⟩ := DirectLimit.exists_eq_mk₂ f x y
        exact ⟨n, a, b, ha.symm, hb.symm⟩)
      (fun n => funext (hP n)) (fun n => (M n).history_germs)
      (fun n => (M n).history_local) (fun n => (M n).history_nonconstant)
  exact ⟨hgerms, hlocal, hnonconstant, fun n x => congrArg Prod.snd (hformula n x)⟩

