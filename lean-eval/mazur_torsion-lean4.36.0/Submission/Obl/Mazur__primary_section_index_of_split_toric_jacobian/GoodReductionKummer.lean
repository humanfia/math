import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.GeometricKernel
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
/-- A group-scheme isomorphism transports the group of points with any fixed domain. -/
def groupPointIso {S : Scheme.{u}} {X Y : Grp (Over S)} (e : X ≅ Y) (D : Over S) :
    (D ⟶ X.X) ≃* (D ⟶ Y.X) where
  toFun x := x ≫ e.hom.hom.hom
  invFun y := y ≫ e.inv.hom.hom
  left_inv x := (Category.assoc ..).trans <|
    (congrArg (x ≫ ·) (congrArg (fun f : X ⟶ X ↦ f.hom.hom) e.hom_inv_id)).trans (Category.comp_id x)
  right_inv y := (Category.assoc ..).trans <|
    (congrArg (y ≫ ·) (congrArg (fun f : Y ⟶ Y ↦ f.hom.hom) e.inv_hom_id)).trans (Category.comp_id y)
  map_mul' _ _ := MonObj.mul_comp ..
variable {R K L : Type u} [CommRing R] [Field K] [Algebra R K] [Field L] [Algebra K L]
variable {A B : Over (Spec (.of K))} [GrpObj A] [GrpObj B] {h : A ⟶ B} [IsMonHom h]
variable (M : FiniteFlatModel h R)
variable {D E : Type u} [CommRing D] [Algebra K D] [CommRing E] [Algebra K E]
private theorem model_post (x : test K D ⟶ (generic K).obj M.source.X) :
    testGroupMap h D (groupPointIso M.sourceIso _ x) =
      groupPointIso M.targetIso _ (testGroupMap ((generic K).map M.isogeny.hom.hom) D x) :=
  (Category.assoc x _ _).trans ((congrArg (x ≫ ·) M.comm.symm).trans (Category.assoc x _ _).symm)
private def modelKernel (D : Type u) [CommRing D] [Algebra K D] :
    (testGroupMap ((generic K).map M.isogeny.hom.hom) D).ker ≃* (testGroupMap h D).ker where
  toFun x := ⟨groupPointIso M.sourceIso _ x.val, by
    exact ((model_post M x.val).trans (congrArg (groupPointIso M.targetIso _)
      (MonoidHom.mem_ker.mp x.prop))).trans ((groupPointIso M.targetIso _).map_one)⟩
  invFun y := ⟨(groupPointIso M.sourceIso _).symm y.val, by
    apply (groupPointIso M.targetIso (test K D)).injective
    refine (model_post M _).symm.trans ?_
    exact (congrArg (testGroupMap h D) ((groupPointIso M.sourceIso _).apply_symm_apply y.val)).trans
      ((MonoidHom.mem_ker.mp y.prop).trans (groupPointIso M.targetIso _).map_one.symm)⟩
  left_inv x := Subtype.ext ((groupPointIso M.sourceIso _).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((groupPointIso M.sourceIso _).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (groupPointIso M.sourceIso _) x.val y.val)
/-- The generic identification of the model on geometric kernel points. -/
def FiniteFlatModel.geometricKernel [Algebra R L] [IsScalarTower R K L] :
    (geometricMap h L).ker ≃* (testGroupMap M.isogeny.hom.hom L).ker :=
  ((geometricTestKernel h).trans (modelKernel M L).symm).trans (viewKernelTest (K := K) _ L)
/-- Transport across the integral model respects conjugation of geometric points. -/
theorem FiniteFlatModel.geometricKernel_conj [Algebra R L] [IsScalarTower R K L]
    (g : Gal(L/K)) (x : (geometricMap h L).ker) :
    (M.geometricKernel (onKernel h g x)).val =
      testMap (g.toAlgHom.restrictScalars R) ≫ (M.geometricKernel x).val := by
  let s : A ⟶ (generic K).obj M.source.X := M.sourceIso.inv.hom.hom
  change viewTest (K := K) _ L ((geometricTest A (conj g x.val)) ≫ s) =
    testMap _ ≫ viewTest (K := K) _ L ((geometricTest A x.val) ≫ s)
  rw [geometricTest_conj, Category.assoc, viewTest_natural]
omit [IsMonHom h] in
/-- The map of generic fibers is étale when the marked rational isogeny is étale. -/
theorem FiniteFlatModel.generic_etale [Etale h.left] : Etale ((generic K).map M.isogeny.hom.hom).left := by
  let q := (generic K).map M.isogeny.hom.hom
  let F := Grp.forget (Over (Spec (.of K))) ⋙ Over.forget _
  let i : ((generic K).obj M.source.X).left ≅ A.left := F.mapIso M.sourceIso
  let j : ((generic K).obj M.target.X).left ≅ B.left := F.mapIso M.targetIso
  have e : q.left ≫ j.hom = i.hom ≫ h.left := congrArg Over.Hom.left M.comm
  have eq : q.left = (i.hom ≫ h.left) ≫ j.inv := by rw [← e, Category.assoc, j.hom_inv_id, Category.comp_id]
  change Etale q.left
  rw [eq]
  infer_instance
variable {n : ℕ}
/-- Transport the generic group-scheme identification through the two
generic isomorphisms in a local model of the isogeny. -/
def FiniteFlatModel.genericKernel (κ : CyclotomicKernel h n) :
    CyclotomicKernel ((generic K).map M.isogeny.hom.hom) n where
  root D _ _ := (κ.root D).trans (modelKernel M D).symm
  natural f t := by
    change testMap f ≫ ((κ.root _ t).val ≫ M.sourceIso.inv.hom.hom) =
      (κ.root _ (restrictRootsOfUnity f n t)).val ≫ M.sourceIso.inv.hom.hom
    rw [← Category.assoc, κ.natural]
variable [IsCommMonObj A] [IsCommMonObj B] [NeZero n] [IsAlgClosed L] [IsGalois K L]
variable (χ : (geometricMap h L).ker ≃* rootsOfUnity n L) (hc : IsCyclotomic h χ)
omit [IsCommMonObj A] in
include hc in
/-- At a place of good reduction, every Kummer class of a rational point
has a unit representative. The character here is supplied on the geometric
points of the kernel, independently of the choice of the local model. -/
theorem FiniteFlatModel.unit_representative [CharZero K] [AlgebraicGeometry.IsFinite h.left]
    [Etale h.left] [Surjective h.left] {V : ValuationSubring K} (N : FiniteFlatModel h V)
    (b : Over.mk (𝟙 (Spec (.of K))) ⟶ B) :
    ∃ u : Vˣ, Represents h χ b (Units.map (algebraMap V K).toMonoidHom u) := by
  have := N.source_comm
  have := N.target_comm
  have := N.proper
  have := N.finite
  have := N.flat
  have := N.surjective
  obtain ⟨κ, -⟩ := exists_cyclotomicKernel χ hc
  let ψ := N.genericKernel κ
  exact N.unit_of_generic_units χ (ψ.character (L := L))
    (represents_unit_of_generic_kernel N.isogeny.hom.hom ψ) b
/-- A rational Kummer representative of a finite étale isogeny with
cyclotomic geometric character has valuation divisible by the kernel order
at every rational prime admitting a finite flat isogeny model with proper target. -/
theorem valuation_dvd_of_finiteFlatModel {A B : Over (Spec (.of ℚ))}
    [GrpObj A] [GrpObj B] [IsCommMonObj A] [IsCommMonObj B]
    (h : A ⟶ B) [IsMonHom h] [AlgebraicGeometry.IsFinite h.left] [Etale h.left] [Surjective h.left]
    {n : ℕ} [NeZero n] {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] [IsGalois ℚ L]
    (χ : (geometricMap h L).ker ≃* rootsOfUnity n L) (hc : IsCyclotomic h χ)
    (q : ℕ) [Fact q.Prime] (N : FiniteFlatModel h (primeLocalRing q))
    {b : Over.mk (𝟙 (Spec (.of ℚ))) ⟶ B} {a : ℚˣ} (ha : Represents h χ b a) :
    (n : ℤ) ∣ padicValRat q a.val :=
  valuation_dvd_of_unit_representative h χ hc q ha (N.unit_representative χ hc b)
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
