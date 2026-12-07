module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology2
import all LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology1
import all LeanPool.HopfProblem.TorusHomology.PeriodTorusHigherHomology3

/-! # Integral homology of finite-dimensional complex projective spaces

The two standard affine and hyperplane neighborhoods give the induction in
Mayer–Vietoris. The overlap in complex dimension n+1 retracts to the (2n+1)-sphere.
-/

namespace Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

open scoped ContinuousMap
public abbrev H (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (Mathoverflow1973.SingularMayerVietoris.SingularHomology X n : Type)

public noncomputable abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Projection off a contractible factor is an equivalence up to homotopy. -/
private noncomputable def contractibleProd (D G : Type*) [TopologicalSpace D] [TopologicalSpace G]
    [ContractibleSpace D] : D × G ≃ₕ G :=
  (((ContractibleSpace.hequiv_unit D).some).prodCongr (.refl G)).trans
    (Homeomorph.uniqueProd Unit G).toHomotopyEquiv


end Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

namespace Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

open scoped LinearAlgebra.Projectivization unitInterval ContinuousMap

noncomputable section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]

private def affineLocus : Set (ℙ ℂ (ℂ × E)) := {q | q.rep.1 ≠ 0}

private def tailLocus : Set (ℙ ℂ (ℂ × E)) := {q | q.rep.2 ≠ 0}

private theorem affine_mk (v : ℂ × E) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ affineLocus E ↔ v.1 ≠ 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep.1 ≠ 0 ↔ _
  rw [← hc]
  change (c : ℂ) * v.1 ≠ 0 ↔ _
  simp

private theorem tail_mk (v : ℂ × E) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ tailLocus E ↔ v.2 ≠ 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep.2 ≠ 0 ↔ _
  rw [← hc]
  change (c : ℂ) • v.2 ≠ 0 ↔ _
  simp

private theorem affine_open : IsOpen (affineLocus E) := by
  apply Projectivization.isQuotientMap_mk'.isOpen_preimage.1
  simp only [Set.preimage, Projectivization.mk'_eq_mk, affine_mk]
  exact isOpen_ne_fun (by fun_prop) continuous_const

private theorem tail_open : IsOpen (tailLocus E) := by
  apply Projectivization.isQuotientMap_mk'.isOpen_preimage.1
  simp only [Set.preimage, Projectivization.mk'_eq_mk, tail_mk]
  exact isOpen_ne_fun (by fun_prop) continuous_const

private theorem projective_cover : affineLocus E ∪ tailLocus E = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  exact not_and_or.mp (fun h : q.rep.1 = 0 ∧ q.rep.2 = 0 ↦
    q.rep_ne_zero (Prod.ext h.1 h.2))

private def divideFirst (q : ℙ ℂ (ℂ × E)) : E := q.rep.1⁻¹ • q.rep.2

private theorem divideFirst_mk (v : ℂ × E) (hv : v ≠ 0) :
    divideFirst E (Projectivization.mk ℂ v hv) = v.1⁻¹ • v.2 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  unfold divideFirst
  rw [← hc]
  change ((c : ℂ) * v.1)⁻¹ • ((c : ℂ) • v.2) = _
  rw [mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ c.ne_zero, mul_one]

private def affinePoint (w : E) : affineLocus E :=
  let hv : ((1 : ℂ), w) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
  ⟨Projectivization.mk ℂ (1, w) hv, (affine_mk E _ _).2 one_ne_zero⟩

private def affineHomeo : affineLocus E ≃ₜ E where
  toFun q := divideFirst E q.1
  invFun := affinePoint E
  left_inv q := by
    apply Subtype.ext
    dsimp only [affinePoint, divideFirst]
    conv_rhs => rw [← q.1.mk_rep]
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨q.1.rep.1⁻¹, Prod.ext ?_ rfl⟩
    exact inv_mul_cancel₀ q.2
  right_inv w := by
    change divideFirst E (Projectivization.mk ℂ (1, w) _) = _
    simp [divideFirst_mk]
  continuous_toFun := by
    apply (Projectivization.isOpenQuotientMap_mk'.restrictPreimage (affineLocus E)).isQuotientMap.continuous_iff.2
    change Continuous fun v : Projectivization.mk' ℂ ⁻¹' affineLocus E ↦
      divideFirst E (Projectivization.mk ℂ v.1.1 v.1.2)
    simp only [divideFirst_mk]
    refine Continuous.smul (Continuous.inv₀ (by fun_prop) (fun v ↦ ?_)) (by fun_prop)
    exact (affine_mk E v.1.1 v.1.2).1 v.2
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact Projectivization.continuous_mk (continuous_const.prodMk continuous_id) _


private def hyperplaneProjection (q : tailLocus E) : ℙ ℂ E :=
  Projectivization.mk ℂ q.1.rep.2 q.2

private theorem hyperplaneProjection_mk (v : ℂ × E) (hv : v ≠ 0) (hw : v.2 ≠ 0) :
    hyperplaneProjection E ⟨Projectivization.mk ℂ v hv, (tail_mk E v hv).2 hw⟩ =
      Projectivization.mk ℂ v.2 hw := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨c, congrArg Prod.snd hc⟩

private def hyperplaneInclusion (q : ℙ ℂ E) : tailLocus E :=
  let hv : ((0 : ℂ), q.rep) ≠ 0 := fun h ↦ q.rep_ne_zero (congrArg Prod.snd h)
  ⟨Projectivization.mk ℂ (0, q.rep) hv, (tail_mk E _ _).2 q.rep_ne_zero⟩

private theorem hyperplaneInclusion_mk (w : E) (hw : w ≠ 0) :
    (hyperplaneInclusion E (Projectivization.mk ℂ w hw)).1 =
      Projectivization.mk ℂ ((0 : ℂ), w) (fun h ↦ hw (congrArg Prod.snd h)) := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ w hw
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨c, Prod.ext (smul_zero _) hc⟩

private def scaleFirst (s : ℂ) (q : tailLocus E) : tailLocus E :=
  let v : ℂ × E := (s * q.1.rep.1, q.1.rep.2)
  let hv : v ≠ 0 := fun h ↦ q.2 (congrArg Prod.snd h)
  ⟨Projectivization.mk ℂ v hv, (tail_mk E v hv).2 q.2⟩

private theorem scaleFirst_mk (s : ℂ) (v : ℂ × E) (hv : v ≠ 0) (hw : v.2 ≠ 0) :
    (scaleFirst E s ⟨Projectivization.mk ℂ v hv, (tail_mk E v hv).2 hw⟩).1 =
      Projectivization.mk ℂ (s * v.1, v.2) (fun h ↦ hw (congrArg Prod.snd h)) := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2
  have ht := congrArg (Prod.snd : ℂ × E → E) hc
  refine ⟨c, Prod.ext ?_ ht⟩
  change (c : ℂ) * (s * v.1) = s * (Projectivization.mk ℂ v hv).rep.1
  rw [← hc]
  change (c : ℂ) * (s * v.1) = s * (c * v.1)
  ring

private theorem continuous_hyperplaneProjection : Continuous (hyperplaneProjection E) := by
  apply (Projectivization.isOpenQuotientMap_mk'.restrictPreimage (tailLocus E)).isQuotientMap.continuous_iff.2
  let P := Projectivization.mk' ℂ ⁻¹' tailLocus E
  have hn (v : P) : v.1.1.2 ≠ 0 := (tail_mk E v.1.1 v.1.2).1 v.2
  refine (Projectivization.continuous_mk (f := fun v : P ↦ v.1.1.2) (by fun_prop) hn).congr ?_
  exact fun v ↦ (hyperplaneProjection_mk E v.1.1 v.1.2 (hn v)).symm

private theorem continuous_hyperplaneInclusion : Continuous (hyperplaneInclusion E) := by
  apply continuous_induced_rng.2
  apply Projectivization.continuous_iff.2
  change Continuous fun v : {w : E // w ≠ 0} ↦
    (hyperplaneInclusion E (Projectivization.mk ℂ v.1 v.2)).1
  simp only [hyperplaneInclusion_mk]
  exact Projectivization.continuous_mk (by fun_prop) _

private theorem continuous_scaleFirst : Continuous fun x : ℂ × tailLocus E ↦ scaleFirst E x.1 x.2 := by
  apply continuous_induced_rng.2
  apply (IsOpenQuotientMap.id.prodMap
    (Projectivization.isOpenQuotientMap_mk'.restrictPreimage (tailLocus E))).isQuotientMap.continuous_iff.2
  let P := Projectivization.mk' ℂ ⁻¹' tailLocus E
  have hn (v : P) : v.1.1.2 ≠ 0 := (tail_mk E v.1.1 v.1.2).1 v.2
  let g (z : ℂ × P) : ℂ × E := (z.1 * z.2.1.1.1, z.2.1.1.2)
  have hg (z : ℂ × P) : g z ≠ 0 := fun h ↦ hn z.2 (congrArg Prod.snd h)
  refine (Projectivization.continuous_mk (f := g) (by dsimp [g]; fun_prop) hg).congr ?_
  exact fun z ↦ (scaleFirst_mk E z.1 z.2.1.1 z.2.1.2 (hn z.2)).symm

set_option maxHeartbeats 500000 in
private def hyperplaneEquiv : tailLocus E ≃ₕ ℙ ℂ E where
  toFun := ⟨_, continuous_hyperplaneProjection E⟩
  invFun := ⟨_, continuous_hyperplaneInclusion E⟩
  left_inv := by
    refine ⟨{ toFun := fun z : I × tailLocus E ↦ scaleFirst E (z.1.1 : ℂ) z.2
              continuous_toFun := (continuous_scaleFirst E).comp
                (by fun_prop : Continuous fun z : I × tailLocus E ↦ ((z.1.1 : ℂ), z.2))
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro q
      apply Subtype.ext
      change Projectivization.mk ℂ (0 * q.1.rep.1, q.1.rep.2) _ =
        (hyperplaneInclusion E (Projectivization.mk ℂ q.1.rep.2 q.2)).1
      refine Eq.trans ?_ (hyperplaneInclusion_mk E q.1.rep.2 q.2).symm
      congr 2
      exact zero_mul _
    · intro q
      apply Subtype.ext
      change Projectivization.mk ℂ (1 * q.1.rep.1, q.1.rep.2) _ = q.1
      simp
  right_inv := by
    refine ⟨(ContinuousMap.Homotopy.refl (ContinuousMap.id _)).cast ?_ rfl⟩
    apply ContinuousMap.ext
    intro q
    change q = hyperplaneProjection E (hyperplaneInclusion E q)
    exact q.mk_rep.symm.trans (hyperplaneProjection_mk E (0, q.rep)
      (fun h ↦ q.rep_ne_zero (congrArg Prod.snd h)) q.rep_ne_zero).symm

set_option maxHeartbeats 500000 in
private def affineIntersection :
    ↥(affineLocus E ∩ tailLocus E) ≃ₜ {v : E // v ≠ 0} where
  toFun q := ⟨divideFirst E q.1, smul_ne_zero (inv_ne_zero q.2.1) q.2.2⟩
  invFun w := ⟨(affinePoint E w.1).1, (affinePoint E w.1).2, (tail_mk E _ _).2 w.2⟩
  left_inv q := Subtype.ext (congrArg (Subtype.val : affineLocus E → _) ((affineHomeo E).left_inv ⟨q.1, q.2.1⟩))
  right_inv w := Subtype.ext ((affineHomeo E).right_inv w.1)
  continuous_toFun := by
    let i : ↥(affineLocus E ∩ tailLocus E) → affineLocus E := Set.inclusion Set.inter_subset_left
    have hi : Continuous i := continuous_inclusion _
    exact ((affineHomeo E).continuous.comp hi).subtype_mk _
  continuous_invFun := by
    have h := ((affineHomeo E).symm.continuous.comp
      (continuous_subtype_val (p := fun w : E ↦ w ≠ 0)))
    exact (continuous_subtype_val.comp h).subtype_mk _


/-- The affine open chart, the projective hyperplane neighborhood, and the
punctured affine overlap in homogeneous coordinates. -/
public theorem projective_charts :
    ∃ U V : Set (ℙ ℂ (ℂ × E)), IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      Nonempty (U ≃ₜ E) ∧ Nonempty (V ≃ₕ ℙ ℂ E) ∧
      Nonempty (↥(U ∩ V) ≃ₜ {v : E // v ≠ 0}) :=
  ⟨_, _, affine_open E, tail_open E, projective_cover E,
    ⟨affineHomeo E⟩, ⟨hyperplaneEquiv E⟩, ⟨affineIntersection E⟩⟩

end
end Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

namespace Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

open scoped LinearAlgebra.Projectivization ContinuousMap

noncomputable section

public abbrev ComplexProjective (n : ℕ) := ℙ ℂ (Fin (n + 1) → ℂ)

/-- An invertible linear change of homogeneous coordinates. -/
public def projectiveHomeo {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F) : ℙ ℂ E ≃ₜ ℙ ℂ F where
  toFun := Projectivization.map e.toLinearEquiv.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearEquiv.toLinearMap e.symm.injective
  left_inv := Projectivization.ind fun v hv ↦ by
    simp [Projectivization.map_mk]
  right_inv := Projectivization.ind fun v hv ↦ by
    simp [Projectivization.map_mk]
  continuous_toFun := Projectivization.continuous_map _ e.continuous
  continuous_invFun := Projectivization.continuous_map _ e.symm.continuous

private theorem realDimension (n : ℕ) : Module.finrank ℝ (Fin n → ℂ) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (Fin n → ℂ)]
  simp

private theorem punctured_connected (n : ℕ) : PathConnectedSpace {v : Fin (n + 1) → ℂ // v ≠ 0} :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank (by rw [realDimension]; omega)) 0)

public theorem complexProjective_connected (n : ℕ) : PathConnectedSpace (ComplexProjective n) := by
  let := punctured_connected n
  exact Projectivization.isQuotientMap_mk'.surjective.pathConnectedSpace
    Projectivization.continuous_mk'

private def puncturedSphere (n : ℕ) : {v : Fin (n + 1) → ℂ // v ≠ 0} ≃ₕ Sphere (2 * n + 1) := by
  let F := EuclideanSpace ℝ (Fin (2 * n + 1 + 1))
  let e : (Fin (n + 1) → ℂ) ≃L[ℝ] F :=
    (LinearEquiv.ofFinrankEq _ _ (by rw [realDimension]; simp [F]; omega)).toContinuousLinearEquiv
  let d : {v : Fin (n + 1) → ℂ // v ≠ 0} ≃ₜ ({0}ᶜ : Set F) :=
    e.toHomeomorph.subtype fun x ↦ by change x ≠ 0 ↔ e x ≠ 0; simp
  letI : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace ⟨1, zero_lt_one⟩
  exact ((d.trans (homeomorphUnitSphereProd F)).trans (Homeomorph.prodComm _ _)).toHomotopyEquiv.trans
    (contractibleProd (Set.Ioi (0 : ℝ)) (Sphere (2 * n + 1)))

/-- The affine open set is contractible, the hyperplane neighborhood retracts
to the previous projective space, and the overlap retracts to an odd sphere. -/
public theorem complexProjective_cover (n : ℕ) :
    ∃ U V : Set (ComplexProjective (n + 1)), IsOpen U ∧ IsOpen V ∧ U ∪ V = Set.univ ∧
      ContractibleSpace U ∧ PathConnectedSpace (U ∩ V : Set _) ∧
      Nonempty (V ≃ₕ ComplexProjective n) ∧ Nonempty (↥(U ∩ V) ≃ₕ Sphere (2 * n + 1)) := by
  let E := Fin (n + 1) → ℂ
  let e : ℙ ℂ (ℂ × E) ≃ₜ ComplexProjective (n + 1) := projectiveHomeo
    (LinearEquiv.ofFinrankEq _ _ (by simp [E]; omega)).toContinuousLinearEquiv
  obtain ⟨U, V, hU, hV, hc, ⟨eU⟩, ⟨eV⟩, ⟨eW⟩⟩ := projective_charts E
  have hi := Set.image_inter e.injective (s := U) (t := V)
  let w := ((Homeomorph.setCongr hi.symm).trans (e.image (U ∩ V)).symm).trans eW
  let := punctured_connected n
  refine ⟨e '' U, e '' V, e.isOpenMap _ hU, e.isOpenMap _ hV, ?_,
    ((e.image U).symm.trans eU).contractibleSpace, w.symm.pathConnectedSpace,
    ⟨(e.image V).symm.toHomotopyEquiv.trans eV⟩, ⟨w.toHomotopyEquiv.trans (puncturedSphere n)⟩⟩
  rw [← Set.image_union, hc, Set.image_univ, e.surjective.range_eq]

public theorem complexProjectiveZero_subsingleton : Subsingleton (ComplexProjective 0) := by
  let e : ℙ ℂ (Fin (0 + 1) → ℂ) ≃ₜ ℙ ℂ ℂ :=
    projectiveHomeo (LinearEquiv.ofFinrankEq _ _ (by simp)).toContinuousLinearEquiv
  let : Subsingleton (ℙ ℂ ℂ) := ⟨fun p q ↦ by
    calc
      p = Projectivization.mk ℂ p.rep p.rep_ne_zero := p.mk_rep.symm
      _ = Projectivization.mk ℂ q.rep q.rep_ne_zero := by
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
        exact ⟨p.rep / q.rep, div_mul_cancel₀ _ q.rep_ne_zero⟩
      _ = q := q.mk_rep⟩
  exact e.injective.subsingleton

end
end Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

namespace Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

open Mathoverflow1973.SingularMayerVietoris Mathoverflow1973.PeriodTorusHigherHomology
open Mathoverflow1973.SphereHomology
open scoped ContinuousMap
noncomputable section

/-- Integral homology of a space with one generator in every even degree up to 2n. -/
public def EvenHomology (X : Type) [TopologicalSpace X] (n : ℕ) : Prop :=
  (∀ k : ℕ, k ≤ n → Nonempty (H X (2 * k) ≃+ ℤ)) ∧
    ∀ j : ℕ, Odd j ∨ 2 * n < j → Subsingleton (H X j)

private theorem injective_left_zero {X : Type} [TopologicalSpace X] (U V : Set X)
    [PathConnectedSpace U] [PathConnectedSpace (U ∩ V : Set X)] :
    Function.Injective (leftHomologyMap U V 0) := by
  intro a b hab
  apply (connectedHomologyZeroEquiv (U ∩ V : Set X)).injective
  let f := ContinuousMap.inclusion (Set.inter_subset_left : U ∩ V ⊆ U)
  rw [← connectedHomologyZeroEquiv_natural f a, ← connectedHomologyZeroEquiv_natural f b]
  exact congrArg (connectedHomologyZeroEquiv U)
    (congrArg Prod.fst ((leftHomologyMap_apply U V 0 a).symm.trans (hab.trans (leftHomologyMap_apply U V 0 b))))

private theorem zero_from_subsingleton {A B : Type*} [AddCommGroup A] [Module ℤ A]
    [AddCommGroup B] [Module ℤ B] [Subsingleton A] (f : A →ₗ[ℤ] B) : f = 0 := by
  ext x
  rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Mayer–Vietoris for an affine chart and a hyperplane neighborhood. -/
public theorem evenHomology_of_charts {X P : Type} [TopologicalSpace X] [PathConnectedSpace X]
    [TopologicalSpace P] (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hc : U ∪ V = Set.univ) [ContractibleSpace U] [PathConnectedSpace (U ∩ V : Set X)]
    (eV : V ≃ₕ P) (eW : ↥(U ∩ V) ≃ₕ Sphere (2*n+1)) (ih : EvenHomology P n) :
    EvenHomology X (n+1) := by
  let W := (U ∩ V : Set X)
  have uZero (j : ℕ) (hj : j ≠ 0) : Subsingleton (H U j) :=
    contractible_homology_subsingleton U j hj
  have vZero (j : ℕ) (hj : Odd j ∨ 2*n < j) : Subsingleton (H V j) := by
    have := ih.2 j hj
    exact (homotopyEquivHomologyEquiv eV j).injective.subsingleton
  have wZero (j : ℕ) (hj : j ≠ 0) (ht : j ≠ 2*n+1) : Subsingleton (H W j) := by
    have := unitSphere_homology_subsingleton (2*n) j hj ht
    exact (homotopyEquivHomologyEquiv eW j).injective.subsingleton
  have atPair (j : ℕ) := LinearMap.exact_iff.mpr (exact_at_pair U V hU hV hc j).symm
  have atAmbient (j : ℕ) := LinearMap.exact_iff.mpr (exact_at_ambient U V hU hV hc j).symm
  have atOverlap (j : ℕ) := LinearMap.exact_iff.mpr (exact_at_intersection U V hU hV hc j).symm
  have onto (j : ℕ) (ht : j ≠ 2*n+1) : Function.Surjective (rightHomologyMap U V (j+1)) := by
    apply (LinearMap.surjective_iff_eq_zero_of_exact (atAmbient j)).2
    apply (LinearMap.injective_iff_eq_zero_of_exact (atOverlap j)).1
    cases j with
    | zero => exact injective_left_zero U V
    | succ j =>
      have := wZero (j+1) (by omega) ht
      exact fun a b _ ↦ Subsingleton.elim (α := H W (j+1)) a b
  constructor
  · intro k hk
    cases k with
    | zero => exact ⟨(connectedHomologyZeroEquiv X).toAddEquiv⟩
    | succ k =>
      by_cases he : k = n
      · subst k
        let j := 2*n+1
        have u₁ := uZero j (by dsimp [j]; omega)
        have u₂ := uZero (j+1) (by omega)
        have v₁ := vZero j (Or.inr (by dsimp [j]; omega))
        have v₂ := vZero (j+1) (Or.inr (by dsimp [j]; omega))
        have hi := (LinearMap.injective_iff_eq_zero_of_exact (atAmbient j)).2
          (zero_from_subsingleton _)
        have hs := (LinearMap.surjective_iff_eq_zero_of_exact (atOverlap j)).2
          (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
        exact ⟨((LinearEquiv.ofBijective _ ⟨hi, hs⟩).toAddEquiv.trans
          (homotopyEquivHomologyEquiv eW j).toAddEquiv).trans (unitSphereHomologyTopEquiv (2*n)).toAddEquiv⟩
      · let j := 2*k+1
        have hUj := uZero (j+1) (by omega)
        have hWj := wZero (j+1) (by omega) (by dsimp [j]; omega)
        have hi := (LinearMap.injective_iff_eq_zero_of_exact (atPair (j+1))).2
          (zero_from_subsingleton _)
        let e := (LinearEquiv.ofBijective _ ⟨hi, onto j (by dsimp [j]; omega)⟩).toAddEquiv
        let s := AddMonoidHom.snd (H U (j+1)) (H V (j+1))
        have hs : Function.Bijective s :=
          ⟨fun a b h ↦ Prod.ext (Subsingleton.elim _ _) h, fun b ↦ ⟨(0,b), rfl⟩⟩
        exact ⟨((e.symm.trans (AddEquiv.ofBijective s hs)).trans
          (homotopyEquivHomologyEquiv eV (j+1)).toAddEquiv).trans (ih.1 (k+1) (by omega)).some⟩
  · rintro (_ | j) hj
    · rcases hj with ⟨k, hk⟩ | h <;> omega
    · have hv := vZero (j+1) (hj.imp_right (by omega))
      have hu := uZero (j+1) (by omega)
      have ht : j ≠ 2*n+1 := by rcases hj with ⟨k, hk⟩ | h <;> omega
      exact (onto j ht).subsingleton

end
end Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

namespace Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology

open Mathoverflow1973.PeriodTorusHigherHomology
open scoped LinearAlgebra.Projectivization

/-- An integral generator in each even degree through the top dimension,
and vanishing in all other degrees. -/
public theorem complexProjectiveHomology (n : ℕ) : EvenHomology (ComplexProjective n) n := by
  induction n with
  | zero =>
    have := complexProjectiveZero_subsingleton
    have := complexProjective_connected 0
    constructor
    · intro k hk
      obtain rfl : k = 0 := by omega
      exact ⟨(connectedHomologyZeroEquiv _).toAddEquiv⟩
    · intro j hj
      exact contractible_homology_subsingleton _ j (by rcases hj with ⟨k, hk⟩ | h <;> omega)
  | succ n ih =>
    obtain ⟨U, V, hU, hV, hc, cU, hW, ⟨eV⟩, ⟨eW⟩⟩ := complexProjective_cover n
    have := complexProjective_connected (n + 1)
    exact evenHomology_of_charts n U V hU hV hc eV eW ih

/-- The even and odd homology groups through the top dimension in any
finite-dimensional complex normed model of projective space. -/
public theorem projectiveHomology_through_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (n : ℕ) (hn : Module.finrank ℂ E = n+1)
    (j : ℕ) (hj : j ≤ 2*n) :
    (Even j → Nonempty (H (ℙ ℂ E) j ≃+ ℤ)) ∧ (Odd j → Subsingleton (H (ℙ ℂ E) j)) := by
  let a : ℙ ℂ E ≃ₜ ComplexProjective n :=
    projectiveHomeo (LinearEquiv.ofFinrankEq _ _ (by simpa using hn)).toContinuousLinearEquiv
  let e := (homeomorphHomologyEquiv a j).toAddEquiv
  have h := complexProjectiveHomology n
  constructor
  · rintro ⟨k, hk⟩
    have hk' : j = 2*k := by omega
    clear hk
    subst j
    exact (h.1 k (by omega)).map fun g ↦ e.trans g
  · intro ho
    have := h.2 j (Or.inl ho)
    exact e.injective.subsingleton

end Submission.Obl.ProjectiveSpace__threeSpaceIntegralHomology
