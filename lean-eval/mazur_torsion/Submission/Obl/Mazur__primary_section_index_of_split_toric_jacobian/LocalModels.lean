import Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.IntegralDescent
namespace Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
open AlgebraicGeometry CategoryTheory MonObj GrpObj
open scoped CategoryTheory.Obj
universe u
noncomputable section
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
variable {A B X Y : Over (Spec (.of K))} [GrpObj A] [GrpObj B] [GrpObj X] [GrpObj Y]
variable (h : A ⟶ B) [IsMonHom h] (k : X ⟶ Y) [IsMonHom k]
variable (s : X ⟶ A) [IsMonHom s] (t : Y ⟶ B) [IsMonHom t] (sq : k ≫ t = s ≫ h)
private def transportKernel : (geometricMap k L).ker →* (geometricMap h L).ker where
  toFun z := ⟨z.val ≫ s, by
    change (z.val ≫ s) ≫ h = 1
    rw [Category.assoc, ← sq, ← Category.assoc]
    have eq : z.val ≫ k = 1 := z.prop
    rw [eq]
    exact one_comp _⟩
  map_one' := Subtype.ext (one_comp _)
  map_mul' _ _ := Subtype.ext (MonObj.mul_comp ..)
private theorem cyclic_hom_power {G : Type*} [CommGroup G] [IsCyclic G] (f : G →* G) :
    ∃ j : ℤ, ∀ z, f z = z^j := by
  obtain ⟨a, ha⟩ := exists_zpow_surjective G
  obtain ⟨j, hj⟩ := ha (f a)
  refine ⟨j, fun z ↦ ?_⟩
  obtain ⟨i, rfl⟩ := ha z
  rw [map_zpow, ← hj, ← zpow_mul, ← zpow_mul, mul_comm]
variable {n : ℕ}
variable (χ : (geometricMap h L).ker ≃* rootsOfUnity n L)
variable (ψ : (geometricMap k L).ker ≃* rootsOfUnity n L)
include sq in
/-- Mapping a representative along a commutative square of isogenies
raises its Kummer class to a fixed integral power. -/
theorem map_representative [IsCommMonObj Y] [IsCommMonObj B] [NeZero n] :
    ∃ j : ℤ, ∀ (b : Over.mk (𝟙 (Spec (.of K))) ⟶ Y) (a : Kˣ),
      Represents k ψ b a → Represents h χ (b ≫ t) (a^j) := by
  let F := transportKernel (L := L) h k s t sq
  obtain ⟨j, hj⟩ := cyclic_hom_power (χ.toMonoidHom.comp (F.comp ψ.symm.toMonoidHom))
  have hk (q : (geometricMap k L).ker) : χ (F q) = (ψ q)^j := by
    have hh := hj (ψ q)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using hh
  refine ⟨j, fun b a r ↦ ?_⟩
  obtain ⟨x, ex, v, hv, hc⟩ := r
  have e : geometricMap h L (x ≫ s) = extend L (b ≫ t) := by
    change (x ≫ s) ≫ h = _
    rw [Category.assoc, ← sq, ← Category.assoc]
    change geometricMap k L x ≫ t = _
    rw [ex]
    exact Category.assoc _ _ _
  refine ⟨x ≫ s, e, v^j, ?_, fun g ↦ ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul, zpow_natCast, hv, map_zpow]
  · have eq : delta h e g = F (delta k ex g) := by
      apply Subtype.ext
      change conj g (x ≫ s) / (x ≫ s) = (conj g x / x) ≫ s
      rw [GrpObj.div_comp]
      exact congrArg (· / (x ≫ s)) (Category.assoc _ _ _).symm
    rw [eq, hk, Subgroup.coe_zpow, smul_zpow', ← div_zpow, hc]
variable (R : Type u) [CommRing R] [Algebra R K]
/-- A finite flat model of an isogeny with proper target and specified
identifications of both generic fibers. -/
structure FiniteFlatModel where
  source : Grp (Over (Spec (.of R)))
  target : Grp (Over (Spec (.of R)))
  source_comm : IsCommMonObj source.X
  target_comm : IsCommMonObj target.X
  isogeny : source ⟶ target
  proper : IsProper target.X.hom
  finite : AlgebraicGeometry.IsFinite isogeny.hom.hom.left
  flat : Flat isogeny.hom.hom.left
  surjective : Surjective isogeny.hom.hom.left
  sourceIso : (generic K).mapGrp.obj source ≅ Grp.mk A
  targetIso : (generic K).mapGrp.obj target ≅ Grp.mk B
  comm : (generic K).map isogeny.hom.hom ≫ targetIso.hom.hom.hom = sourceIso.hom.hom.hom ≫ h
structure LocalModel (n : ℕ) extends FiniteFlatModel h R where
  kernel : CyclotomicKernel isogeny.hom.hom n
variable {h R}
/-- Unit representatives pass from a finite flat model to the specified
rational isogeny, with any choice of geometric kernel character. -/
theorem FiniteFlatModel.unit_of_generic_units [IsCommMonObj B] [NeZero n]
    (M : FiniteFlatModel h R)
    (ψ : (geometricMap ((generic K).map M.isogeny.hom.hom) L).ker ≃* rootsOfUnity n L)
    (hu : letI := M.target_comm
      ∀ b, ∃ u : Rˣ, Represents ((generic K).map M.isogeny.hom.hom) ψ b
      (Units.map (algebraMap R K).toMonoidHom u))
    (b : Over.mk (𝟙 (Spec (.of K))) ⟶ B) :
    ∃ u : Rˣ, Represents h χ b (Units.map (algebraMap R K).toMonoidHom u) := by
  have := M.target_comm
  let s : (generic K).obj M.source.X ⟶ A := M.sourceIso.hom.hom.hom
  let t : (generic K).obj M.target.X ⟶ B := M.targetIso.hom.hom.hom
  have : IsMonHom s := M.sourceIso.hom.hom.isMonHom_hom
  have : IsMonHom t := M.targetIso.hom.hom.isMonHom_hom
  let b' := b ≫ M.targetIso.inv.hom.hom
  obtain ⟨u, hr⟩ := hu b'
  obtain ⟨j, hj⟩ := map_representative h ((generic K).map M.isogeny.hom.hom)
    s t M.comm χ ψ
  refine ⟨u^j, ?_⟩
  rw [map_zpow]
  have e : b' ≫ M.targetIso.hom.hom.hom = b := by
    change (b ≫ M.targetIso.inv.hom.hom) ≫ M.targetIso.hom.hom.hom = b
    rw [Category.assoc]
    exact (congrArg (b ≫ ·) (congrArg (fun f : Grp.mk B ⟶ Grp.mk B ↦ f.hom.hom) M.targetIso.inv_hom_id)).trans
      (Category.comp_id _)
  rw [← e]
  exact hj b' _ hr
theorem LocalModel.unit_representative [IsCommMonObj B] [NeZero n] [IsDomain R] [ValuationRing R]
    [IsFractionRing R K] [Algebra R L] [IsScalarTower R K L] [IsAlgClosed L]
    (M : LocalModel h R n) (b : Over.mk (𝟙 (Spec (.of K))) ⟶ B) :
    ∃ u : Rˣ, Represents h χ b (Units.map (algebraMap R K).toMonoidHom u) := by
  have := M.source_comm
  have := M.target_comm
  have := M.proper
  have := M.finite
  have := M.flat
  have := M.surjective
  exact M.toFiniteFlatModel.unit_of_generic_units χ M.kernel.genericCharacter
    (M.kernel.represents_unit (L := L)) b
/-- The localization of the rational integers at the prime q, as a valuation subring of ℚ. -/
abbrev primeLocalRing (q : ℕ) [Fact q.Prime] := (Rat.padicValuation q).valuationSubring
private theorem padicValRat_unit (q : ℕ) [Fact q.Prime] (u : (primeLocalRing q)ˣ) :
    padicValRat q (algebraMap (primeLocalRing q) ℚ u.val) = 0 := by
  let v := Rat.padicValuation q
  let k := v.valuationSubring.unitGroupMulEquiv.symm u
  have eq := (Valuation.mem_unitGroup_iff ℚ v k.val).mp k.prop
  change (if k.val.val = 0 then 0 else WithZero.exp (-padicValRat q k.val.val)) = 1 at eq
  simp only [k.val.ne_zero, ↓reduceIte, WithZero.exp_eq_one, neg_eq_zero] at eq
  have h : k.val.val = algebraMap (primeLocalRing q) ℚ u.val :=
    v.valuationSubring.coe_unitGroupMulEquiv_symm_apply u
  rwa [h] at eq
/-- Every representative of the global isogeny class has valuation divisible
by n whenever there is a unit representative at that prime. -/
theorem valuation_dvd_of_unit_representative {A B : Over (Spec (.of ℚ))}
    [GrpObj A] [GrpObj B] [IsCommMonObj A] [IsCommMonObj B]
    (h : A ⟶ B) [IsMonHom h] {n : ℕ} [NeZero n]
    {L : Type} [Field L] [Algebra ℚ L] [IsAlgClosed L] [IsGalois ℚ L]
    (χ : (geometricMap h L).ker ≃* rootsOfUnity n L) (hc : IsCyclotomic h χ)
    (q : ℕ) [Fact q.Prime]
    {b : Over.mk (𝟙 (Spec (.of ℚ))) ⟶ B} {a : ℚˣ} (ha : Represents h χ b a)
    (unit : ∃ u : (primeLocalRing q)ˣ, Represents h χ b (Units.map (algebraMap (primeLocalRing q) ℚ).toMonoidHom u)) :
    (n : ℤ) ∣ padicValRat q a.val := by
  let R := primeLocalRing q
  obtain ⟨u, hu⟩ := unit
  let d := Units.map (algebraMap R ℚ).toMonoidHom u
  obtain ⟨v, hv⟩ := QuotientGroup.eq_iff_div_mem.mp (class_unique h χ hc ha hu)
  refine ⟨padicValRat q v.val, ?_⟩
  rw [← padicValRat.pow]
  have eq : v.val^n = a.val / d.val := by
    change v^n = a / d at hv
    simpa only [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] using congrArg Units.val hv
  rw [eq, padicValRat.div a.ne_zero d.ne_zero, show padicValRat q d.val = 0 from padicValRat_unit q u,
    sub_zero]
end
end Submission.Obl.Mazur__primary_section_index_of_split_toric_jacobian.Kummer
