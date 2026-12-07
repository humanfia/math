import Submission.MatrixDescent
import Mathlib.LinearAlgebra.PerfectPairing.Restrict

namespace Submission.Helpers

open scoped MonoidAlgebra TensorProduct

noncomputable section

section RankOnePreliminaries

variable {K G V : Type} [Field K] [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]

/-- The endomorphism obtained from a coefficient function in an embedded
group algebra. -/
noncomputable def groupSpanOperator
    (fieldMap : K →+* ℂ) (rho : Representation ℂ G V) (a : G → K) :
    Module.End ℂ V :=
  ∑ g : G, fieldMap (a g) • rho g

/-- Regard a coefficient function on a finite group as an element of its
group algebra. -/
noncomputable def groupAlgebraElementOfFunction (a : G → K) : K[G] :=
  Finsupp.equivFunOnFinite.symm a

/-- The action on a complex representation of a group algebra whose
coefficients are embedded from `K`. -/
noncomputable def embeddedGroupAlgebraAction
    (fieldMap : K →+* ℂ) (rho : Representation ℂ G V) :
    K[G] →+* Module.End ℂ V :=
  MonoidAlgebra.liftNCRingHom
    ((algebraMap ℂ (Module.End ℂ V)).comp fieldMap) rho
    (fun c g => by
      apply LinearMap.ext
      intro x
      simp)

lemma embeddedGroupAlgebraAction_ofFunction
    (fieldMap : K →+* ℂ) (rho : Representation ℂ G V) (a : G → K) :
    embeddedGroupAlgebraAction fieldMap rho
        (groupAlgebraElementOfFunction a) =
      groupSpanOperator fieldMap rho a := by
  classical
  rw [groupAlgebraElementOfFunction,
    Finsupp.equivFunOnFinite_symm_eq_sum]
  change embeddedGroupAlgebraAction fieldMap rho
      (∑ g : G, Finsupp.single g (a g)) =
    ∑ g : G, fieldMap (a g) • rho g
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [embeddedGroupAlgebraAction,
    MonoidAlgebra.liftNCRingHom_single]
  rfl

/-- Coefficients for the product of two embedded group-span operators. -/
noncomputable def groupSpanMulCoefficient (a b : G → K) : G → K :=
  Finsupp.equivFunOnFinite
    (groupAlgebraElementOfFunction a * groupAlgebraElementOfFunction b)

lemma groupSpanOperator_mul
    (fieldMap : K →+* ℂ) (rho : Representation ℂ G V)
    (a b : G → K) :
    groupSpanOperator fieldMap rho (groupSpanMulCoefficient a b) =
      groupSpanOperator fieldMap rho a *
        groupSpanOperator fieldMap rho b := by
  rw [← embeddedGroupAlgebraAction_ofFunction,
    show groupAlgebraElementOfFunction (groupSpanMulCoefficient a b) =
      groupAlgebraElementOfFunction a * groupAlgebraElementOfFunction b by
        exact Finsupp.equivFunOnFinite.symm_apply_apply _,
    map_mul, embeddedGroupAlgebraAction_ofFunction,
    embeddedGroupAlgebraAction_ofFunction]

lemma trace_groupSpanOperator_comp_mem_fieldRange
    (fieldMap : K →+* ℂ) (rho : Representation ℂ G V)
    (hchar : ∀ g, rho.character g ∈ fieldMap.fieldRange)
    (a : G → K) (h : G) :
    LinearMap.trace ℂ V
        ((groupSpanOperator fieldMap rho a).comp (rho h)) ∈
      fieldMap.fieldRange := by
  have heq :
      LinearMap.trace ℂ V
          ((groupSpanOperator fieldMap rho a).comp (rho h)) =
        ∑ g : G, fieldMap (a g) * rho.character (g * h) := by
    have hcomp :
        (groupSpanOperator fieldMap rho a).comp (rho h) =
          ∑ g : G, fieldMap (a g) • ((rho g).comp (rho h)) := by
      apply LinearMap.ext
      intro x
      simp [groupSpanOperator]
    rw [hcomp, map_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [(LinearMap.trace ℂ V).map_smul]
    congr 1
    change LinearMap.trace ℂ V ((rho g) * (rho h)) =
      LinearMap.trace ℂ V (rho (g * h))
    exact congrArg (LinearMap.trace ℂ V) (rho.map_mul g h).symm
  rw [heq]
  exact fieldMap.fieldRange.sum_mem fun g _ =>
    fieldMap.fieldRange.mul_mem
      (RingHom.mem_fieldRange.mpr ⟨a g, rfl⟩) (hchar (g * h))

variable [FiniteDimensional ℂ V]

variable (p : Module.End ℂ V)

/-- An abstract coordinate on the one-dimensional range of a rank-one
endomorphism. -/
noncomputable def rankOneRangeEquiv
    (hrank : Module.finrank ℂ p.range = 1) :
    ℂ ≃ₗ[ℂ] p.range :=
  LinearEquiv.ofFinrankEq ℂ p.range (by simp [hrank])

/-- A nonzero vector spanning the range of a rank-one endomorphism. -/
noncomputable def rankOneVector
    (hrank : Module.finrank ℂ p.range = 1) : V :=
  (rankOneRangeEquiv p hrank 1 : p.range)

/-- The functional in the factorization of a rank-one endomorphism. -/
noncomputable def rankOneFunctional
    (hrank : Module.finrank ℂ p.range = 1) : Module.Dual ℂ V :=
  (rankOneRangeEquiv p hrank).symm.toLinearMap.comp p.rangeRestrict

lemma rankOneVector_ne_zero
    (hrank : Module.finrank ℂ p.range = 1) :
    rankOneVector p hrank ≠ 0 := by
  intro hzero
  have :
      rankOneRangeEquiv p hrank (1 : ℂ) = 0 := by
    apply Subtype.ext
    exact hzero
  have hone : (1 : ℂ) = 0 :=
    (rankOneRangeEquiv p hrank).injective (by
      rw [map_zero]
      exact this)
  exact one_ne_zero hone

lemma rankOne_factor
    (hrank : Module.finrank ℂ p.range = 1) (x : V) :
    p x =
      rankOneFunctional p hrank x • rankOneVector p hrank := by
  let er := rankOneRangeEquiv p hrank
  let ell := rankOneFunctional p hrank
  let u := rankOneVector p hrank
  have her : er (ell x) = p.rangeRestrict x := by
    exact er.apply_symm_apply _
  change p x = ell x • u
  change ((p.rangeRestrict x : p.range) : V) =
    ((ell x • er 1 : p.range) : V)
  apply congrArg Subtype.val
  rw [← her, ← er.map_smul]
  simp

lemma rankOneFunctional_ne_zero
    (hrank : Module.finrank ℂ p.range = 1) :
    rankOneFunctional p hrank ≠ 0 := by
  intro hell
  have hpzero : p = 0 := by
    apply LinearMap.ext
    intro x
    rw [rankOne_factor p hrank x, hell]
    simp
  have hrangezero : p.range = ⊥ := by simp [hpzero]
  have : Module.finrank ℂ p.range = 0 := by rw [hrangezero]; simp
  omega

end RankOnePreliminaries

section OrbitSpans

variable {G V : Type} [Group G]
variable [AddCommGroup V] [Module ℂ V]

/-- The orbit of a nonzero vector spans an irreducible representation. -/
lemma span_orbit_eq_top
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (u : V) (hu : u ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => rho g u) = ⊤ := by
  let S : Subrepresentation rho :=
    { toSubmodule := Submodule.span ℂ (Set.range fun g : G => rho g u)
      apply_mem_toSubmodule := by
        intro g x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
            obtain ⟨h, rfl⟩ := hx
            apply Submodule.subset_span
            exact ⟨g * h, by simp only [map_mul, Module.End.mul_apply]⟩
        | zero => simp
        | add x y _ _ hx hy => simpa using add_mem hx hy
        | smul c x _ hx => simpa using Submodule.smul_mem _ c hx }
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun hbot => by
    have huS : u ∈ S := by
      apply Submodule.subset_span
      exact ⟨1, by simp⟩
    rw [hbot] at huS
    exact hu ((Submodule.mem_bot ℂ).mp huS)
  exact congrArg Subrepresentation.toSubmodule hS

variable [FiniteDimensional ℂ V]

/-- Right translates of the functional in a rank-one factorization span the
dual of an irreducible representation. -/
lemma span_rankOneFunctional_orbit_eq_top
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (p : Module.End ℂ V) (hrank : Module.finrank ℂ p.range = 1) :
    Submodule.span ℂ
        (Set.range fun g : G =>
          (rankOneFunctional p hrank).comp (rho g)) =
      ⊤ := by
  let ell := rankOneFunctional p hrank
  let rows : G → Module.Dual ℂ V := fun g => ell.comp (rho g)
  apply top_unique
  intro q _
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro x hx
  have hrow : ∀ g, rows g x = 0 := by
    intro g
    have hxg : x ∈ LinearMap.ker (rows g) :=
      (Submodule.mem_iInf _).mp hx g
    exact hxg
  by_contra hqx
  have hxne : x ≠ 0 := by
    intro hxzero
    exact hqx (by simp [hxzero])
  have horbit := span_orbit_eq_top rho x hxne
  have hle :
      Submodule.span ℂ (Set.range fun g : G => rho g x) ≤
        LinearMap.ker p := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨g, rfl⟩ := hy
    change p (rho g x) = 0
    rw [rankOne_factor p hrank]
    change rows g x • rankOneVector p hrank = 0
    rw [hrow]
    simp
  rw [horbit] at hle
  have hpzero : p = 0 := LinearMap.ker_eq_top.mp (top_unique hle)
  have hrangezero : p.range = ⊥ := by simp [hpzero]
  have : Module.finrank ℂ p.range = 0 := by rw [hrangezero]; simp
  omega

end OrbitSpans

section RankOneCoefficient

variable {K G V : Type} [Field K] [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Matrix coefficients obtained from a rank-one element of the embedded
group-algebra span lie in the embedded field. -/
lemma rankOne_matrixCoefficient_mem_fieldRange
    (fieldMap : K →+* ℂ)
    (rho : Representation ℂ G V)
    (hchar : ∀ g, rho.character g ∈ fieldMap.fieldRange)
    (a : G → K)
    (hrank :
      Module.finrank ℂ (groupSpanOperator fieldMap rho a).range = 1)
    (h : G) :
    rankOneFunctional (groupSpanOperator fieldMap rho a) hrank
        (rho h (rankOneVector (groupSpanOperator fieldMap rho a) hrank)) ∈
      fieldMap.fieldRange := by
  let p := groupSpanOperator fieldMap rho a
  let ell := rankOneFunctional p hrank
  let u := rankOneVector p hrank
  have htrace :=
    trace_groupSpanOperator_comp_mem_fieldRange fieldMap rho hchar a h
  have hcomp :
      p.comp (rho h) = (ell.comp (rho h)).smulRight u := by
    apply LinearMap.ext
    intro x
    change p (rho h x) = ell (rho h x) • u
    exact rankOne_factor p hrank (rho h x)
  rw [show groupSpanOperator fieldMap rho a = p from rfl, hcomp,
    LinearMap.trace_smulRight] at htrace
  exact htrace

end RankOneCoefficient

section RankOneDescent

variable {K G V : Type} [Field K] [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An irreducible representation descends if its embedded group-algebra span
contains an operator of complex rank one. -/
theorem Descends.of_rankOne_groupSpan
    (fieldMap : K →+* ℂ)
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hchar : ∀ g, rho.character g ∈ fieldMap.fieldRange)
    (a : G → K)
    (hrank :
      Module.finrank ℂ (groupSpanOperator fieldMap rho a).range = 1) :
    Descends fieldMap rho := by
  letI : Algebra K ℂ := fieldMap.toAlgebra
  letI : Module K V := Module.compHom V fieldMap
  letI : IsScalarTower K ℂ V := IsScalarTower.of_compHom K ℂ V
  letI : Module K (Module.Dual ℂ V) :=
    Module.compHom (Module.Dual ℂ V) fieldMap
  letI : IsScalarTower K ℂ (Module.Dual ℂ V) :=
    IsScalarTower.of_compHom K ℂ (Module.Dual ℂ V)
  let p := groupSpanOperator fieldMap rho a
  let ell := rankOneFunctional p hrank
  let u := rankOneVector p hrank
  have hu : u ≠ 0 := rankOneVector_ne_zero p hrank
  let orbit : G → V := fun g => rho g u
  let rows : G → Module.Dual ℂ V := fun g => ell.comp (rho g)
  let M' : Submodule K V := Submodule.span K (Set.range orbit)
  let N' : Submodule K (Module.Dual ℂ V) :=
    Submodule.span K (Set.range rows)
  have hM : Submodule.span ℂ (M' : Set V) = ⊤ := by
    apply top_unique
    rw [← span_orbit_eq_top rho u hu]
    apply Submodule.span_mono
    intro x hx
    exact Submodule.subset_span hx
  have hN :
      Submodule.span ℂ (N' : Set (Module.Dual ℂ V)) = ⊤ := by
    apply top_unique
    rw [← span_rankOneFunctional_orbit_eq_top rho p hrank]
    apply Submodule.span_mono
    intro x hx
    exact Submodule.subset_span hx
  have hcoeff : ∀ g, ell (rho g u) ∈ fieldMap.fieldRange := by
    intro g
    exact rankOne_matrixCoefficient_mem_fieldRange
      fieldMap rho hchar a hrank g
  let pairing : V →ₗ[ℂ] Module.Dual ℂ V →ₗ[ℂ] ℂ :=
    Module.Dual.eval ℂ V
  let pairingK : V →ₗ[K] Module.Dual ℂ V →ₗ[K] ℂ :=
    (LinearMap.restrictScalarsₗ K ℂ _ _ _).comp
      (pairing.restrictScalars K)
  have hp :
      ∀ᵉ (x ∈ M') (y ∈ N'),
        pairing x y ∈ (algebraMap K ℂ).range := by
    intro x hx y hy
    apply LinearMap.BilinMap.apply_apply_mem_of_mem_span
      (LinearMap.range (Algebra.linearMap K ℂ))
      (Set.range orbit) (Set.range rows) pairingK
    · intro x hx y hy
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      change ell (rho h (rho g u)) ∈
        LinearMap.range (Algebra.linearMap K ℂ)
      rw [← Module.End.mul_apply, ← map_mul]
      simpa [RingHom.algebraMap_toAlgebra] using hcoeff (h * g)
    · exact hx
    · exact hy
  obtain ⟨n, b, bK, hb⟩ :=
    pairing.exists_basis_basis_of_span_eq_top_of_mem_algebraMap
      M' N' hM hN hp
  letI : FiniteDimensional K M' := bK.finiteDimensional_of_finite
  have hdimW : Module.finrank K M' = Module.finrank ℂ V := by
    rw [Module.finrank_eq_card_basis bK, Module.finrank_eq_card_basis b]
  have hstable (g : G) (x : V) (hx : x ∈ M') : rho g x ∈ M' := by
    change x ∈ Submodule.span K (Set.range orbit) at hx
    change rho g x ∈ Submodule.span K (Set.range orbit)
    induction hx using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨h, rfl⟩ := hx
        apply Submodule.subset_span
        exact ⟨g * h, by
          simp only [orbit, map_mul, Module.End.mul_apply]⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul c x _ hx =>
        change rho g (fieldMap c • x) ∈ _
        rw [map_smul]
        exact Submodule.smul_mem _ c hx
  let action (g : G) : M' →ₗ[K] M' :=
    { toFun := fun x => ⟨rho g (x : V), hstable g (x : V) x.2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        exact map_add (rho g) (x : V) (y : V)
      map_smul' := fun c x => by
        apply Subtype.ext
        change rho g (fieldMap c • (x : V)) =
          fieldMap c • rho g (x : V)
        exact map_smul (rho g) (fieldMap c) (x : V) }
  let sigma : Representation K G M' :=
    { toFun := action
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        simp [action]
      map_mul' := by
        intro g h
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        simp [action, map_mul, Module.End.mul_apply] }
  let inclusion : M' →ₗ[K] V := M'.subtype
  let scalarInclusion : ℂ →ₗ[ℂ] (M' →ₗ[K] V) :=
    { toFun := fun c => c • inclusion
      map_add' := fun c d => by
        apply LinearMap.ext
        intro x
        simp [add_smul]
      map_smul' := fun c d => by
        apply LinearMap.ext
        intro x
        simp [mul_smul] }
  let fLin : (ℂ ⊗[K] M') →ₗ[ℂ] V :=
    TensorProduct.AlgebraTensorModule.lift scalarInclusion
  have fLin_tmul (c : ℂ) (w : M') :
      fLin (c ⊗ₜ[K] w) = c • (w : V) := by
    rfl
  have fsurj : Function.Surjective fLin := by
    rw [← LinearMap.range_eq_top]
    apply top_unique
    rw [← hM]
    apply Submodule.span_le.mpr
    intro x hx
    exact ⟨1 ⊗ₜ[K] (⟨x, hx⟩ : M'), by simp [fLin_tmul]⟩
  letI : FiniteDimensional ℂ (ℂ ⊗[K] M') := by infer_instance
  have hdim :
      Module.finrank ℂ (ℂ ⊗[K] M') = Module.finrank ℂ V := by
    rw [Module.finrank_baseChange]
    exact hdimW
  have finj : Function.Injective fLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := fLin) hdim).mpr fsurj
  let f : (ℂ ⊗[K] M') ≃ₗ[ℂ] V :=
    LinearEquiv.ofBijective fLin ⟨finj, fsurj⟩
  refine ⟨M', inferInstance, inferInstance, sigma, f, ?_⟩
  intro g x
  change fLin ((sigma g).baseChange ℂ x) = rho g (fLin x)
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c w =>
      rw [LinearMap.baseChange_tmul, fLin_tmul, fLin_tmul]
      change c • rho g (w : V) = rho g (c • (w : V))
      rw [map_smul]
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy

end RankOneDescent

end

end Submission.Helpers
