import Submission.Lib.CellAttachment
import Submission.Lib.DiscreteChainTransport

noncomputable section

namespace Submission.Obl.dsol_m_finite_cw_chain_comparison_principle

open CategoryTheory CategoryTheory.Limits
open LightCondensed.Solid Submission.Lib.CellAttachment
open scoped Simplicial

variable {C : Type*} [Category* C] [Abelian C]

lemma quasiIso_app_of_maps {F G : TopCat ⥤ CochainComplex C ℤ} (b : F ⟶ G)
    {X Y : TopCat} (f : X ⟶ Y) (hF : QuasiIso (F.map f))
    (hG : QuasiIso (G.map f)) (hY : QuasiIso (b.app Y)) : QuasiIso (b.app X) := by
  have h : QuasiIso (F.map f ≫ b.app Y) := inferInstance
  rw [b.naturality] at h
  exact quasiIso_of_comp_right (b.app X) (G.map f)

lemma quasiIso_app_of_iso {F G : TopCat ⥤ CochainComplex C ℤ} (b : F ⟶ G)
    {X Y : TopCat} (e : X ≅ Y) (hX : QuasiIso (b.app X)) : QuasiIso (b.app Y) :=
  quasiIso_app_of_maps b e.inv (by infer_instance) (by infer_instance) hX

/-- The closed maximum-norm ball is the product of its coordinate intervals. -/
def diskHomeoLargeCube (n : ℕ) : disk n ≃ₜ (Fin n → Set.Icc (-1 : ℝ) 1) where
  toFun x i := ⟨x.1 i, by
    have hi := (dist_pi_le_iff (show (0 : ℝ) ≤ 1 by norm_num)).mp x.2 i
    simpa only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le, Set.mem_Icc] using hi⟩
  invFun x := ⟨fun i => (x i).1, by
    rw [Metric.mem_closedBall, dist_pi_le_iff (show (0 : ℝ) ≤ 1 by norm_num)]
    intro i
    simpa only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_le, Set.mem_Icc] using (x i).2⟩
  left_inv x := rfl
  right_inv x := rfl
  continuous_toFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    (continuous_apply i).subtype_val).subtype_mk _

def diskHomeoCube (n : ℕ) : disk n ≃ₜ cube n :=
  (diskHomeoLargeCube n).trans
    (Homeomorph.piCongrRight fun _ => iccHomeoI (-1 : ℝ) 1 (by norm_num))

lemma quasiIso_disk_projection (K : TopCat ⥤ CochainComplex LightCondAb ℤ)
    (hK : CubeInvariant K) (n : ℕ) : QuasiIso (K.map (projection (disk n))) := by
  let e := TopCat.isoOfHomeo (diskHomeoCube n)
  have he : e.hom ≫ projection (cube n) = projection (disk n) := by ext x
  have := hK n
  rw [← he, K.map_comp]
  infer_instance

/-- Singular chains send a topological homotopy equivalence to a chain homotopy equivalence. -/
def singularChainHomotopyEquiv {X Y : TopCat}
    (e : ContinuousMap.HomotopyEquiv X Y) :
    HomotopyEquiv
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of.{0} ℤ ℤ))).obj X)
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
        (ModuleCat.of.{0} ℤ ℤ))).obj Y) where
  hom := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of.{0} ℤ ℤ)).map (TopCat.ofHom e.toFun)
  inv := ((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
    (ModuleCat.of.{0} ℤ ℤ)).map (TopCat.ofHom e.invFun)
  homotopyHomInvId := by
    let h : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) :=
      e.left_inv.some
    let S := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of.{0} ℤ ℤ)
    have hs : Homotopy (S.map (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun))
        (S.map (𝟙 X)) := h.singularChainComplexFunctorObjMap (ModuleCat.of.{0} ℤ ℤ)
    rw [S.map_comp, S.map_id] at hs
    exact hs
  homotopyInvHomId := by
    let h : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) :=
      e.right_inv.some
    let S := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of.{0} ℤ ℤ)
    have hs : Homotopy (S.map (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun))
        (S.map (𝟙 Y)) := h.singularChainComplexFunctorObjMap (ModuleCat.of.{0} ℤ ℤ)
    rw [S.map_comp, S.map_id] at hs
    exact hs

lemma quasiIso_singular_projection (X : TopCat) [ContractibleSpace X] :
    QuasiIso (singularChainsLightCondAbComplexFunctor.map (projection X)) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv X point
  have he : TopCat.ofHom e.toFun = projection X := by ext x
  have : QuasiIso (singularChainHomotopyEquiv e).hom := inferInstance
  have h : QuasiIso (((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of.{0} ℤ ℤ)).map (projection X)) := by
    simpa only [singularChainHomotopyEquiv, he] using this
  exact Submission.Lib.DiscreteChainTransport.discreteCochain_map_quasiIso _

lemma quasiIso_disk (K : TopCat ⥤ CochainComplex LightCondAb ℤ)
    (b : singularChainsLightCondAbComplexFunctor ⟶ K) (hK : CubeInvariant K)
    (hp : QuasiIso (b.app point)) (n : ℕ) : QuasiIso (b.app (disk n)) := by
  letI : ContractibleSpace (disk n) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact quasiIso_app_of_maps b (projection (disk n))
    (quasiIso_singular_projection _) (quasiIso_disk_projection K hK n) hp

lemma isZero_singular_empty :
    IsZero (singularChainsLightCondAbComplexFunctor.obj empty) := by
  have hS : ¬ (TopCat.toSSet.obj empty).Nonempty := by
    rintro ⟨s⟩
    exact PEmpty.elim (TopCat.toSSetObj₀Equiv s)
  haveI := ((TopCat.toSSet.obj empty).notNonempty_iff_hasDimensionLT_zero).mp hS
  have h := (TopCat.toSSet.obj empty).isZero_chainComplex (ModuleCat.of.{0} ℤ ℤ)
  let D := LightCondensed.discrete (ModuleCat.{0} ℤ)
  letI : PreservesColimits D :=
    (LightCondensed.discreteUnderlyingAdj _).leftAdjoint_preservesColimits
  exact ((D.mapHomologicalComplex (.down ℕ)) ⋙
    ComplexShape.embeddingDownNat.extendFunctor LightCondAb).map_isZero h

lemma quasiIso_empty (K : TopCat ⥤ CochainComplex LightCondAb ℤ)
    (b : singularChainsLightCondAbComplexFunctor ⟶ K)
    (hK : IsZero (DerivedCategory.Q.obj (K.obj empty))) : QuasiIso (b.app empty) := by
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  exact (DerivedCategory.Q.map_isZero isZero_singular_empty).isIso hK _

end Submission.Obl.dsol_m_finite_cw_chain_comparison_principle
