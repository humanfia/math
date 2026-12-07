import Submission.P2M.Context_5192543a572e4eadbb5c9cbebb271bd5
import Submission.Definitions.Def_Geometry_Equichordal_PrimitiveBoundaryHistoryModels
import Submission.Theorems.Thm_Geometry_Equichordal_boundaryAnchoredHistory_primitive_ordinary_identification
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_stage_regular_loci
import Submission.Theorems.Thm_Geometry_Equichordal_rawBoundaryTrajectory_regularAffineLocus_open
import Mathlib.Topology.Homeomorph.Lemmas
                                                                          
                                                                                                  
                                                                                 
                                                                                      
                                         

open Geometry.Equichordal Set Filter Topology Function

theorem _root_.P2M_Sol_0fd7dbbcce504df18e1e463de2394076.solution (cfg : GeneralizedConfig) (D : BoundaryFanData cfg)
    (T : RawBoundaryTrajectory cfg D)
    (N : ∀ n : ℕ, PrimitiveBoundaryHistoryModel cfg D n)
    {X : Type*} [TopologicalSpace X]
    (P : X → DirectLimit (BoundaryAnchoredHistory D) T.transition)
    (hP : IsProperMap P)
    (hfib : ∀ n (H : BoundaryAnchoredHistory D n),
      (P ⁻¹' {(⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)}).ncard =
        ((N n).history ⁻¹' {H}).ncard) :
    (∀ y ∈ T.regularAffineLocus, ∃! x, P x = y) ∧
      (∃ e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus,
        ∀ x, (e x).val = P x.val) ∧
      IsLocalHomeomorphOn P (P ⁻¹' T.regularAffineLocus) ∧
      IsLocalHomeomorphOn (T.parameter ∘ P) (P ⁻¹' T.regularAffineLocus) := by
  have hu : ∀ y ∈ T.regularAffineLocus, ∃! x, P x = y := by
    intro y
    refine Quotient.inductionOn y ?_
    rintro ⟨n, H⟩ hH
    have hordinary : H.IsOrdinary := by
      have h := (rawBoundaryTrajectory_stage_regular_loci cfg D T n).1
      exact (Set.ext_iff.mp h H).mp hH
    have hcover : ∀ H : BoundaryAnchoredHistory D n, H.IsOrdinary →
        ∃ x, (N n).history x = H := by
      intro H hH
      have : H ∈ range (N n).history := by
        rw [(N n).history_image]
        exact subset_closure hH
      exact this
    obtain ⟨z, hz, hzu⟩ :=
      (boundaryAnchoredHistory_primitive_ordinary_identification cfg D n
        (N n).history (N n).history_proper.continuous
        (N n).parameter_open (N n).history_germs hcover).2.2.2.2.2.1 H hordinary
    have hcard : ((N n).history ⁻¹' {H}).ncard = 1 := by
      apply ncard_eq_one.mpr
      refine ⟨z, ?_⟩
      ext w
      exact ⟨fun hw => hzu w hw, fun hw => (mem_singleton_iff.mp hw) ▸ hz⟩
    obtain ⟨x, hx⟩ := ncard_eq_one.mp ((hfib n H).trans hcard)
    refine ⟨x, ?_, ?_⟩
    · have : x ∈ P ⁻¹' {(⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)} := by
        rw [hx]
        exact mem_singleton x
      exact this
    · intro z hz
      have : z ∈ P ⁻¹' {(⟦⟨n, H⟩⟧ : DirectLimit (BoundaryAnchoredHistory D) T.transition)} := hz
      rw [hx] at this
      exact this
  let p : (P ⁻¹' T.regularAffineLocus) → T.regularAffineLocus :=
    fun x => ⟨P x.val, x.property⟩
  have hbij : Bijective p := by
    constructor
    · intro x y hxy
      apply Subtype.ext
      obtain ⟨z, hz, hzu⟩ := hu (P x.val) x.property
      exact (hzu x.val rfl).trans (hzu y.val (congrArg Subtype.val hxy).symm).symm
    · intro y
      obtain ⟨x, hx, _⟩ := hu y.val y.property
      exact ⟨⟨x, by change P x ∈ T.regularAffineLocus; rw [hx]; exact y.property⟩, Subtype.ext hx⟩
  have hpc : Continuous p := (hP.continuous.comp continuous_subtype_val).subtype_mk _
  have hpclosed : IsClosedMap p := hP.isClosedMap.restrictPreimage T.regularAffineLocus
  have hhomeo : IsHomeomorph p :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hpc, hpclosed, hbij⟩
  let e : (P ⁻¹' T.regularAffineLocus) ≃ₜ T.regularAffineLocus :=
    hhomeo.isEmbedding.toHomeomorphOfSurjective hbij.2
  have hreg := rawBoundaryTrajectory_regularAffineLocus_open cfg D T
  have hPopen : IsOpen (P ⁻¹' T.regularAffineLocus) := hreg.1.preimage hP.continuous
  have hrestr : IsOpenEmbedding ((P ⁻¹' T.regularAffineLocus).domRestrict P) := by
    exact (hreg.1.isOpenEmbedding_subtypeVal).comp hhomeo.isOpenEmbedding
  have hlocal : IsLocalHomeomorphOn P (P ⁻¹' T.regularAffineLocus) := by
    apply (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict (f := P) (P ⁻¹' T.regularAffineLocus)).mpr
    intro x hx
    exact ⟨P ⁻¹' T.regularAffineLocus, hPopen.mem_nhds hx, hrestr⟩
  exact ⟨hu, ⟨e, fun _ => rfl⟩, hlocal, hreg.2.2.2.2.1.comp hlocal (fun _ hx => hx)⟩

