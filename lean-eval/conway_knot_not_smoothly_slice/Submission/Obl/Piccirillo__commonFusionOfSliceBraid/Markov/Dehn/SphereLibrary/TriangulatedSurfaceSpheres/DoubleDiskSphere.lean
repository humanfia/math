-- Adapted from this LOT tree, o022/x0272 at 891cb6e, Submission/Lib/TriangulatedSurfaceSpheres/DoubleDiskSphere.lean.
-- Adapted from: here:o022
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.PlaneFacts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.GlueDiskArcs

open Submission.Lib.LiftedPolyhedra Submission.Lib.LiftedPolyhedra.MarkedWeights

open Set Function Topology Metric
open LeanEval.Topology.ClassificationOfSurfaces

open Submission.Lib
namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions

noncomputable abbrev ModelSphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private noncomputable def height (z : ModelDisk) := Real.sqrt (1-‖z.val‖^2)

private theorem height_sq (z : ModelDisk) : height z ^ 2 = 1-‖z.val‖^2 := by
  have hz : ‖z.val‖ ≤ 1 := by simpa only [dist_zero_right] using (show dist z.val 0 ≤ 1 from z.property)
  exact Real.sq_sqrt (by nlinarith [norm_nonneg z.val])

private noncomputable def vector (up : Bool) (z : ModelDisk) : EuclideanSpace ℝ (Fin 3) :=
  !₂[z.val.re,z.val.im,if up then height z else -height z]

private noncomputable def hemisphere (up : Bool) : C(ModelDisk,ModelSphere) where
  toFun z := ⟨vector up z,by
    rw [mem_sphere,dist_zero_right]
    have h := EuclideanSpace.real_norm_sq_eq (vector up z)
    rw [Fin.sum_univ_three] at h
    have h' := height_sq z
    rw [Complex.sq_norm,Complex.normSq_apply] at h'
    have nn := norm_nonneg (vector up z)
    cases up <;> simp only [vector, Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two] at * <;>
      simp at h <;> nlinarith⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i <;> cases up <;> simp [height] <;> fun_prop

private theorem hemisphere_injective (up : Bool) : Injective (hemisphere up) := by
  intro x y h
  exact Subtype.ext (Complex.ext (congrArg (fun z : ModelSphere => z.val 0) h)
    (congrArg (fun z : ModelSphere => z.val 1) h))

private theorem hemisphere_cover (z : ModelSphere) :
    z ∈ range (hemisphere true) ∪ range (hemisphere false) := by
  let v := z.val
  have h := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_three,show ‖v‖ = 1 from norm_eq_of_mem_sphere z] at h
  let w : ℂ := ⟨v 0,v 1⟩
  have sq : ‖w‖^2 = v 0*v 0 + v 1*v 1 := (Complex.sq_norm w).trans (Complex.normSq_apply w)
  let p : ModelDisk := ⟨w,by rw [mem_closedBall,dist_zero_right]; nlinarith [sq_nonneg (v 2)]⟩
  have hp := height_sq p
  change height p ^ 2 = 1-‖w‖^2 at hp
  have hs : height p ^ 2 = (v 2)^2 := by nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · left
    refine ⟨p,Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact he
  · right
    refine ⟨p,Subtype.ext ?_⟩
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact neg_eq_iff_eq_neg.mpr he

private theorem hemisphere_cross (x y : ModelDisk) :
    hemisphere true x = hemisphere false y ↔ ∃ w : Circle, x = rim w ∧ y = rim w := by
  constructor
  · intro h
    have xy : x = y := Subtype.ext (Complex.ext (congrArg (fun z : ModelSphere => z.val 0) h)
      (congrArg (fun z : ModelSphere => z.val 1) h))
    subst y
    have he : height x = -height x := congrArg (fun z : ModelSphere => z.val 2) h
    have hh := height_sq x
    have hn : ‖x.val‖ = 1 := by nlinarith [norm_nonneg x.val]
    let w : Circle := ⟨x.val,by change dist x.val 0 = 1; rwa [dist_zero_right]⟩
    exact ⟨w,rfl,rfl⟩
  · rintro ⟨w,rfl,rfl⟩
    have hz : height (rim w) = 0 := by simp [height,rim]
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · rfl
    · change height (rim w) = -height (rim w)
      rw [hz,neg_zero]

private noncomputable def extend_rim (c : Circle ≃ₜ Circle) : ModelDisk ≃ₜ ModelDisk :=
  polygonDisk.symm.trans ((PolygonCell.radialHomeomorph c).trans polygonDisk)

private theorem extend_rim_eq (c : Circle ≃ₜ Circle) (w : Circle) :
    extend_rim c (rim w) = rim (c w) := by
  exact congrArg polygonDisk (PolygonCell.radialHomeomorph_ofCircle (n := 0) (m := 0) c w)

variable {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {A B : Set X}

private theorem frontier_inter [PlaneFacts] (a : ModelDisk ≃ₜ A) (b : ModelDisk ≃ₜ B)
    (cover : A ∪ B = univ) (empty : interior (A ∩ B) = ∅) : frontier A = A ∩ B := by
  refine Subset.antisymm ?_ (inter_subset_frontier b empty)
  intro x hx
  have h := hx
  rw [frontier,(isClosed_region a).closure_eq] at h
  refine ⟨h.1,?_⟩
  by_contra hb
  have sub : Bᶜ ⊆ A := by
    intro y hy
    have m : y ∈ A ∪ B := cover.symm ▸ mem_univ y
    exact m.resolve_right hy
  exact h.2 ((isClosed_region b).isOpen_compl.subset_interior_iff.mpr sub hb)

/-- A surface covered by two embedded closed disks with disjoint interiors
is homeomorphic to the standard Euclidean two-sphere. -/
theorem sphere_of_two_disks [PlaneFacts] (da : IsDiskRegion A) (db : IsDiskRegion B)
    (cover : A ∪ B = univ) (empty : interior (A ∩ B) = ∅) :
    Nonempty (X ≃ₜ ModelSphere) := by
  obtain ⟨a⟩ := da
  obtain ⟨b⟩ := db
  obtain ⟨ra,hra⟩ := parametrized_frontier a
  obtain ⟨rb,hrb⟩ := parametrized_frontier b
  have ab := frontier_inter a b cover empty
  have ba : frontier B = A ∩ B := by
    rw [inter_comm] at empty ⊢
    rw [union_comm] at cover
    exact frontier_inter b a cover empty
  let j := ra.trans ((Homeomorph.setCongr (ab.trans ba.symm)).trans rb.symm)
  let b' := (extend_rim j).trans b
  have seam (w : Circle) : (b' (rim w)).val = (a (rim w)).val := by
    change (b (extend_rim j (rim w))).val = _
    rw [extend_rim_eq,← hrb,← hra]
    exact congrArg Subtype.val (rb.apply_symm_apply _)
  let p : C(ModelDisk,X) := ⟨Subtype.val ∘ a,continuous_subtype_val.comp a.continuous⟩
  let q : C(ModelDisk,X) := ⟨Subtype.val ∘ b',continuous_subtype_val.comp b'.continuous⟩
  have ip : Injective p := Subtype.val_injective.comp a.injective
  have iq : Injective q := Subtype.val_injective.comp b'.injective
  obtain ⟨H⟩ := homeomorph_of_two_pieces (hemisphere true) (hemisphere false) p q
    (hemisphere_injective _) (hemisphere_injective _) ip iq hemisphere_cover (by
      intro x
      have mem : x ∈ A ∪ B := cover.symm ▸ mem_univ x
      obtain hx | hx := mem
      · exact Or.inl ⟨a.symm ⟨x,hx⟩,congrArg Subtype.val (a.apply_symm_apply _)⟩
      · exact Or.inr ⟨b'.symm ⟨x,hx⟩,congrArg Subtype.val (b'.apply_symm_apply _)⟩)
    (by
      intro x y
      rw [hemisphere_cross]
      constructor
      · rintro ⟨w,rfl,rfl⟩
        exact (seam w).symm
      · intro h
        have mem : p x ∈ A ∩ B := ⟨(a x).property,h ▸ (b' y).property⟩
        let w := ra.symm ⟨p x, ab.symm ▸ mem⟩
        have law : (a (rim w)).val = p x := (hra w).symm.trans (congrArg Subtype.val (ra.apply_symm_apply _))
        exact ⟨w,ip law.symm,iq (((seam w).trans law).trans h).symm⟩)
  exact ⟨H.symm⟩

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphereLibrary.TriangulatedSurfaceSpheres.DiskRegions
