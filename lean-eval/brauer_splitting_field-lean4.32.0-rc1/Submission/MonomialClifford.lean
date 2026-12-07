import Submission.ArtinInduction
import Submission.BrauerCertificate
import Mathlib.RepresentationTheory.Maschke
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection

namespace Submission.Helpers

open scoped MonoidAlgebra TensorProduct

noncomputable section

section CommutingImage

variable {H U : Type}
variable [Group H]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- An irreducible complex representation whose image consists of commuting
operators is one-dimensional, even when the source group itself is not
commutative. -/
theorem finrank_eq_one_of_commuting_image
    (eta : Representation ℂ H U) [Representation.IsIrreducible eta]
    (hcomm : ∀ g h, Commute (eta g) (eta h)) :
    Module.finrank ℂ U = 1 := by
  letI : Nontrivial eta.asModule :=
    IsSimpleModule.nontrivial ℂ[H] eta.asModule
  letI : Nontrivial U :=
    eta.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  let S : Subrepresentation eta :=
    { toSubmodule := Submodule.span ℂ {u}
      apply_mem_toSubmodule := by
        intro g x hx
        let fg : eta.IntertwiningMap eta :=
          { toLinearMap := eta g
            isIntertwining' := by
              intro h
              apply LinearMap.ext
              intro y
              change eta g (eta h y) = eta h (eta g y)
              simpa using
                congrArg (fun f : U →ₗ[ℂ] U => f y)
                  (hcomm g h).eq }
        let ident : eta.IntertwiningMap eta :=
          { toLinearMap := LinearMap.id
            isIntertwining' := by
              intro h
              rfl }
        have hident : ident ≠ 0 := by
          intro hzero
          have hu0 :=
            congrArg (fun f : eta.IntertwiningMap eta => f u) hzero
          apply hu
          simpa [ident] using hu0
        obtain ⟨c, hc⟩ :=
          (finrank_eq_one_iff_of_nonzero'
            ident hident).mp
              (Representation.IsIrreducible.finrank_intertwiningMap_self eta) fg
        have hcx :
            c • x = eta g x := by
          have hx' :=
            congrArg (fun f : eta.IntertwiningMap eta => f x) hc
          rw [Representation.IntertwiningMap.smul_apply] at hx'
          rw [show ident x = x by rfl] at hx'
          simpa [fg] using hx'
        rw [← hcx]
        exact (Submodule.span ℂ {u}).smul_mem c hx }
  obtain hS | hS := eq_bot_or_eq_top S
  · exfalso
    apply hu
    have huS : u ∈ S :=
      Submodule.mem_span_singleton_self u
    have huBot : u ∈ (⊥ : Subrepresentation eta) := by
      rw [← hS]
      exact huS
    change u ∈ (⊥ : Submodule ℂ U) at huBot
    exact (Submodule.mem_bot ℂ).mp huBot
  · apply (finrank_eq_one_iff_of_nonzero u hu).2
    apply top_unique
    intro x hx
    change x ∈ S
    rw [hS]
    trivial

end CommutingImage

section AbelianWeights

variable {A V : Type}
variable [Group A] [Fintype A]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- A nonzero finite-dimensional representation of a finite abelian group
has a nonzero common character-weight vector. -/
theorem exists_nonzero_characterWeightSpace_of_commuting_image
    (tau : Representation ℂ A V) [Nontrivial V]
    (hcomm : ∀ a b, Commute (tau a) (tau b)) :
    ∃ chi : A →* ℂ,
      ∃ v : characterWeightSpace chi tau, v.1 ≠ 0 := by
  letI : NeZero (Nat.card A : ℂ) := by
    rw [← @Fintype.card_eq_nat_card A inferInstance]
    exact NeZero.charZero
  letI : Nontrivial tau.asModule :=
    tau.asModuleEquiv.toEquiv.nontrivial
  obtain ⟨M, hM⟩ :=
    IsSemisimpleModule.exists_simple_submodule ℂ[A] tau.asModule
  let S : Subrepresentation tau :=
    Subrepresentation.ofSubmodule' M
  let eta := S.toRepresentation
  let eM : eta.asModule ≃ₗ[ℂ[A]] M := {
    toFun x := ⟨x.1, x.2⟩
    invFun x := ⟨x.1, x.2⟩
    left_inv x := by rfl
    right_inv x := by rfl
    map_add' x y := by rfl
    map_smul' r x := by
      ext
      change
        (r • x).1 =
          (r • (⟨x.1, x.2⟩ : M)).1
      induction r using MonoidAlgebra.induction_linear with
      | zero =>
          change (0 : V) = 0
          rfl
      | add r s hr hs =>
          simp only [add_smul]
          exact congrArg₂ (· + ·) hr hs
      | single g c =>
          have hl :=
            congrArg (fun y : S.toSubmodule => (y : V))
              (Representation.single_smul eta c g x)
          have hr :=
            Representation.single_smul tau c g
              ((⟨x.1, x.2⟩ : M).1)
          exact hl.trans hr.symm }
  letI : Representation.IsIrreducible eta := by
    rw [Representation.irreducible_iff_isSimpleModule_asModule]
    exact eM.isSimpleModule_iff.mpr hM
  let toV : S.toSubmodule →ₗ[ℂ] V :=
    S.toSubmodule.subtype
  have toV_injective : Function.Injective toV :=
    S.toSubmodule.injective_subtype
  have toV_intertwines (a : A) (x : S.toSubmodule) :
      toV (eta a x) = tau a (toV x) :=
    rfl
  have heta_comm (a b : A) : Commute (eta a) (eta b) := by
    change eta a * eta b = eta b * eta a
    apply LinearMap.ext
    intro x
    apply toV_injective
    change tau a (tau b (toV x)) =
      tau b (tau a (toV x))
    simpa using
      congrArg (fun f : V →ₗ[ℂ] V => f (toV x))
        (hcomm a b).eq
  have hdim : Module.finrank ℂ S.toSubmodule = 1 :=
    finrank_eq_one_of_commuting_image eta heta_comm
  let b : Module.Basis Unit ℂ S.toSubmodule :=
    Classical.choice ((finrank_eq_one_iff Unit).mp hdim)
  let e : ℂ ≃ₗ[ℂ] S.toSubmodule :=
    (LinearEquiv.funUnique Unit ℂ ℂ).symm.trans b.equivFun.symm
  let chi : A →* ℂ := characterOfLinearEquiv eta e
  let u : S.toSubmodule := e 1
  have hu : toV u ≠ 0 := by
    intro h
    have hu0 : u = 0 := toV_injective h
    change e 1 = 0 at hu0
    have he0 := congrArg e.symm hu0
    simp only [LinearEquiv.symm_apply_apply, map_zero] at he0
    exact one_ne_zero he0
  let v : characterWeightSpace chi tau :=
    ⟨toV u, fun a => by
      have hinter :=
        characterOfLinearEquiv_intertwines eta e a (1 : ℂ)
      calc
        tau a (toV u) = toV (eta a u) :=
          (toV_intertwines a u).symm
        _ = toV (e (scalarRepresentation chi a 1)) := by
          exact congrArg toV (by simpa [u, chi] using hinter.symm)
        _ = chi a • toV u := by
          change toV (e (chi a • (1 : ℂ))) = chi a • toV (e 1)
          rw [e.map_smul, map_smul]⟩
  exact ⟨chi, v, hu⟩

/-- A nonzero finite-dimensional representation of a finite abelian group
has a nonzero common character-weight vector. -/
theorem exists_nonzero_characterWeightSpace
    [IsMulCommutative A]
    (tau : Representation ℂ A V) [Nontrivial V] :
    ∃ chi : A →* ℂ,
      ∃ v : characterWeightSpace chi tau, v.1 ≠ 0 := by
  apply exists_nonzero_characterWeightSpace_of_commuting_image tau
  intro a b
  change tau a * tau b = tau b * tau a
  have hab : a * b = b * a :=
    isMulCommutative_iff.mp
      (inferInstance : IsMulCommutative A) a b
  calc
    tau a * tau b = tau (a * b) := (map_mul tau a b).symm
    _ = tau (b * a) := congrArg tau hab
    _ = tau b * tau a := map_mul tau b a

omit [Fintype A] in
/-- The common weight spaces belonging to distinct linear characters are
linearly independent. -/
theorem characterWeightSpaces_iSupIndep
    (tau : Representation ℂ A V) :
    iSupIndep (fun chi : A →* ℂ =>
      characterWeightSpace chi tau) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum chi hchi
  apply
    (Module.forall_dual_apply_eq_zero_iff ℂ (v chi)).mp
  intro f
  have hlinear :
      ∑ psi ∈ s, f (v psi) • (psi : A → ℂ) = 0 := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    calc
      ∑ psi ∈ s, f (v psi) * psi a =
          ∑ psi ∈ s, f (psi a • v psi) := by
            apply Finset.sum_congr rfl
            intro psi hpsi
            rw [map_smul]
            simp only [smul_eq_mul, mul_comm]
      _ = f (∑ psi ∈ s, psi a • v psi) := by
            rw [map_sum]
      _ = f (tau a (∑ psi ∈ s, v psi)) := by
            congr 1
            rw [map_sum]
            apply Finset.sum_congr rfl
            intro psi hpsi
            exact (hv psi hpsi a).symm
      _ = 0 := by rw [hsum, map_zero, map_zero]
  exact
    (linearIndependent_iff'.mp
      (linearIndependent_monoidHom A ℂ)
      s (fun psi => f (v psi)) hlinear chi hchi)

end AbelianWeights

section ConverseSchur

variable {H U : Type}
variable [Group H] [Fintype H]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

omit [FiniteDimensional ℂ U] in
/-- Over the complex numbers, Maschke semisimplicity gives the converse to
Schur's rank-one endomorphism statement. -/
theorem isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (eta : Representation ℂ H U)
    (hend :
      Module.finrank ℂ (eta.IntertwiningMap eta) = 1) :
    Representation.IsIrreducible eta := by
  letI : NeZero (Nat.card H : ℂ) := by
    rw [← @Fintype.card_eq_nat_card H inferInstance]
    exact NeZero.charZero
  let e :=
    Representation.IntertwiningMap.equivLinearMapAsModule eta eta
  have hend' :
      Module.finrank ℂ
        (eta.asModule →ₗ[ℂ[H]] eta.asModule) = 1 := by
    rw [← e.finrank_eq]
    exact hend
  letI : Nontrivial
      (eta.asModule →ₗ[ℂ[H]] eta.asModule) :=
    Module.nontrivial_of_finrank_pos (by rw [hend']; exact Nat.zero_lt_one)
  obtain ⟨f, hf⟩ :=
    exists_ne (0 : eta.asModule →ₗ[ℂ[H]] eta.asModule)
  have hU : Nontrivial eta.asModule := by
    have hex : ∃ x : eta.asModule, f x ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      apply hf
      ext x
      exact h x
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, 0, fun hx0 => hx (by rw [hx0, map_zero])⟩
  letI : Nontrivial eta.asModule := hU
  apply
    (Representation.irreducible_iff_isSimpleModule_asModule eta).2
  rw [isSimpleModule_iff]
  apply IsSimpleOrder.of_forall_eq_top
  intro N hN
  obtain ⟨Q, hNQ⟩ := exists_isCompl N
  let p : eta.asModule →ₗ[ℂ[H]] eta.asModule :=
    N.projection Q hNQ
  have hid :
      (LinearMap.id :
        eta.asModule →ₗ[ℂ[H]] eta.asModule) ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : eta.asModule)
    intro h
    have hx0 := LinearMap.congr_fun h x
    simp only [LinearMap.id_apply, LinearMap.zero_apply] at hx0
    exact hx hx0
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero'
      (LinearMap.id :
        eta.asModule →ₗ[ℂ[H]] eta.asModule) hid).mp hend' p
  by_cases hc0 : c = 0
  · exfalso
    apply hN
    rw [← Submodule.range_projection hNQ]
    have hp0 : p = 0 := by
      rw [← hc, hc0, zero_smul]
    change LinearMap.range p = ⊥
    rw [hp0, LinearMap.range_zero]
  · rw [← Submodule.range_projection hNQ]
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨c⁻¹ • y, ?_⟩
    change p (c⁻¹ • y) = y
    rw [← hc]
    simp [hc0]

end ConverseSchur

section IntertwiningSource

variable {K H U W Z : Type}
variable [Field K] [Group H]
variable [AddCommGroup U] [Module K U]
variable [AddCommGroup W] [Module K W]
variable [AddCommGroup Z] [Module K Z]

/-- Precomposition transports an intertwining space along an equivalence of
source representations. -/
noncomputable def cliffordIntertwiningMapSourceEquiv
    {eta : Representation K H U} {tau : Representation K H W}
    (rho : Representation K H Z) (e : eta.Equiv tau) :
    eta.IntertwiningMap rho ≃ₗ[K] tau.IntertwiningMap rho where
  toFun f := f.comp e.symm.toIntertwiningMap
  map_add' f g := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp
  map_smul' c f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp
  invFun f := f.comp e.toIntertwiningMap
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    simp

end IntertwiningSource

section CliffordWeightSpace

variable {G V : Type}
variable [Group G]
variable [AddCommGroup V] [Module ℂ V]

/-- Conjugation transports a character of a normal subgroup.  The inverse
conjugation convention makes this a left action in the ambient element. -/
def conjugateCharacter
    (A : Subgroup G) [A.Normal]
    (g : G) (chi : A →* ℂ) : A →* ℂ :=
  chi.comp (MulAut.conjNormal g).symm.toMonoidHom

@[simp]
theorem conjugateCharacter_apply
    (A : Subgroup G) [A.Normal]
    (g : G) (chi : A →* ℂ) (a : A) :
    conjugateCharacter A g chi a =
      chi ((MulAut.conjNormal g).symm a) :=
  rfl

@[simp]
theorem conjugateCharacter_one
    (A : Subgroup G) [A.Normal] (chi : A →* ℂ) :
    conjugateCharacter A 1 chi = chi := by
  ext a
  simp only [conjugateCharacter_apply]
  congr 1
  apply Subtype.ext
  rw [MulAut.conjNormal_symm_apply]
  simp

theorem conjugateCharacter_mul
    (A : Subgroup G) [A.Normal]
    (g h : G) (chi : A →* ℂ) :
    conjugateCharacter A (g * h) chi =
      conjugateCharacter A g (conjugateCharacter A h chi) := by
  ext a
  simp only [conjugateCharacter_apply]
  congr 1
  apply Subtype.ext
  simp only [MulAut.conjNormal_symm_apply]
  group

/-- The inertia subgroup of a character of a normal subgroup. -/
def characterInertia
    (A : Subgroup G) [A.Normal] (chi : A →* ℂ) :
    Subgroup G where
  carrier := {g | conjugateCharacter A g chi = chi}
  one_mem' := conjugateCharacter_one A chi
  mul_mem' {g h} hg hh := by
    change conjugateCharacter A g chi = chi at hg
    change conjugateCharacter A h chi = chi at hh
    change conjugateCharacter A (g * h) chi = chi
    rw [conjugateCharacter_mul, hh, hg]
  inv_mem' {g} hg := by
    change conjugateCharacter A g chi = chi at hg
    change conjugateCharacter A g⁻¹ chi = chi
    calc
      conjugateCharacter A g⁻¹ chi =
          conjugateCharacter A g⁻¹
            (conjugateCharacter A g chi) := by rw [hg]
      _ = conjugateCharacter A (g⁻¹ * g) chi :=
        (conjugateCharacter_mul A g⁻¹ g chi).symm
      _ = chi := by simp

@[simp]
theorem mem_characterInertia_iff
    (A : Subgroup G) [A.Normal] (chi : A →* ℂ) (g : G) :
    g ∈ characterInertia A chi ↔
      conjugateCharacter A g chi = chi :=
  Iff.rfl

/-- The normal subgroup itself fixes each of its linear characters under
conjugation. -/
theorem le_characterInertia
    (A : Subgroup G) [A.Normal] (chi : A →* ℂ) :
    A ≤ characterInertia A chi := by
  intro a ha
  rw [mem_characterInertia_iff]
  ext b
  simp only [conjugateCharacter_apply]
  let aA : A := ⟨a, ha⟩
  have hconj :
      (MulAut.conjNormal a).symm b = aA⁻¹ * b * aA := by
    apply Subtype.ext
    simp [aA, MulAut.conjNormal_symm_apply]
  rw [hconj]
  simp only [map_mul]
  have hchi : chi aA ≠ 0 := by
    intro hzero
    have hone : chi aA * chi aA⁻¹ = 1 := by
      rw [← map_mul]
      simp
    rw [hzero, zero_mul] at hone
    exact zero_ne_one hone
  simp [hchi, mul_comm]

/-- The chosen weight space is stable under its inertia subgroup. -/
def characterWeightSubrepresentation
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    Subrepresentation
      (rho.comp (characterInertia A chi).subtype) where
  toSubmodule :=
    characterWeightSpace chi (rho.comp A.subtype)
  apply_mem_toSubmodule g v hv := by
    intro a
    change rho (a : G) (rho (g : G) v) =
      chi a • rho (g : G) v
    have hg :
        conjugateCharacter A (g : G) chi = chi :=
      g.2
    have hga :
        chi ((MulAut.conjNormal (g : G)).symm a) = chi a := by
      exact DFunLike.congr_fun hg a
    calc
      rho (a : G) (rho (g : G) v) =
          rho ((a : G) * (g : G)) v := by
            rw [map_mul]
            rfl
      _ = rho ((g : G) *
          ((g : G)⁻¹ * (a : G) * (g : G))) v := by
            congr 2
            group
      _ = rho (g : G)
          (rho ((g : G)⁻¹ * (a : G) * (g : G)) v) := by
            rw [map_mul]
            rfl
      _ = rho (g : G)
          (chi ((MulAut.conjNormal (g : G)).symm a) • v) := by
            have hv' :=
              hv ((MulAut.conjNormal (g : G)).symm a)
            have hv'' :
                rho ((g : G)⁻¹ * (a : G) * (g : G)) v =
                  chi ((MulAut.conjNormal (g : G)).symm a) • v := by
              rw [← MulAut.conjNormal_symm_apply]
              simpa only [MonoidHom.comp_apply,
                Subgroup.subtype_apply] using hv'
            rw [hv'']
      _ = chi ((MulAut.conjNormal (g : G)).symm a) •
          rho (g : G) v := by rw [map_smul]
      _ = chi a • rho (g : G) v := by rw [hga]

/-- The inertia subgroup acts on its character weight space. -/
def characterWeightRepresentation
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    Representation ℂ (characterInertia A chi)
      (characterWeightSpace chi (rho.comp A.subtype)) :=
  (characterWeightSubrepresentation rho A chi).toRepresentation

/-- The weight space embeds equivariantly in the restriction of the ambient
representation to its inertia subgroup. -/
def characterWeightInclusion
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    (characterWeightRepresentation rho A chi).IntertwiningMap
      (rho.comp (characterInertia A chi).subtype) where
  toLinearMap :=
    (characterWeightSpace chi
      (rho.comp A.subtype)).subtype
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    rfl

/-- Intertwiners from the inertia weight representation into the restricted
ambient representation have image in that same weight space. -/
noncomputable def weightEndEquivRestrictedIntertwining
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    (characterWeightRepresentation rho A chi).IntertwiningMap
        (characterWeightRepresentation rho A chi) ≃ₗ[ℂ]
      (characterWeightRepresentation rho A chi).IntertwiningMap
        (rho.comp (characterInertia A chi).subtype) where
  toFun f := (characterWeightInclusion rho A chi).comp f
  map_add' f g := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl
  map_smul' c f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl
  invFun f :=
    { toLinearMap :=
        LinearMap.codRestrict
          (characterWeightSpace chi (rho.comp A.subtype))
          f.toLinearMap
          (fun x => by
            intro a
            let aI : characterInertia A chi :=
              ⟨a.1, le_characterInertia A chi a.2⟩
            have hf :=
              Representation.IntertwiningMap.isIntertwining
                (characterWeightRepresentation rho A chi)
                (rho.comp (characterInertia A chi).subtype)
                f aI x
            calc
              rho (a : G) (f x) =
                  (rho.comp (characterInertia A chi).subtype)
                    aI (f x) := rfl
              _ = f ((characterWeightRepresentation rho A chi)
                    aI x) := hf.symm
              _ = f (chi a • x) := by
                    congr 1
                    apply Subtype.ext
                    exact x.2 a
              _ = chi a • f x := by rw [map_smul])
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        exact
          Representation.IntertwiningMap.isIntertwining
            (characterWeightRepresentation rho A chi)
            (rho.comp (characterInertia A chi).subtype)
            f g x }
  left_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl
  right_inv f := by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl

/-- Frobenius reciprocity extends the weight-space inclusion to the canonical
map from its induced inertia representation to the ambient representation. -/
noncomputable def cliffordInducedMap
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    (Representation.ind (characterInertia A chi).subtype
        (characterWeightRepresentation rho A chi)).IntertwiningMap rho :=
  (indResIntertwiningEquiv
    (characterInertia A chi).subtype
    (characterWeightRepresentation rho A chi) rho).symm
      (characterWeightInclusion rho A chi)

@[simp]
theorem cliffordInducedMap_mk_one
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (w : characterWeightSpace chi (rho.comp A.subtype)) :
    cliffordInducedMap rho A chi
        (Representation.IndV.mk
          (characterInertia A chi).subtype
          (characterWeightRepresentation rho A chi) 1 w) =
      w.1 := by
  have h :=
    (indResIntertwiningEquiv
      (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi) rho).apply_symm_apply
        (characterWeightInclusion rho A chi)
  have hw := DFunLike.congr_fun h w
  change
    cliffordInducedMap rho A chi
        (Representation.IndV.mk
          (characterInertia A chi).subtype
          (characterWeightRepresentation rho A chi) 1 w) =
      w.1 at hw
  exact hw

theorem cliffordInducedMap_mk
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (g : G)
    (w : characterWeightSpace chi (rho.comp A.subtype)) :
    cliffordInducedMap rho A chi
        (Representation.IndV.mk
          (characterInertia A chi).subtype
          (characterWeightRepresentation rho A chi) g w) =
      rho g⁻¹ w.1 := by
  have hinter :=
    Representation.IntertwiningMap.isIntertwining
      (Representation.ind (characterInertia A chi).subtype
        (characterWeightRepresentation rho A chi))
      rho (cliffordInducedMap rho A chi) g⁻¹
      (Representation.IndV.mk
        (characterInertia A chi).subtype
        (characterWeightRepresentation rho A chi) 1 w)
  simpa only [Representation.ind_mk, one_mul, inv_inv,
    cliffordInducedMap_mk_one] using hinter

/-- Acting on a weight vector conjugates its character. -/
theorem rho_mem_conjugateWeightSpace
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (g : G)
    (w : characterWeightSpace chi (rho.comp A.subtype)) :
    rho g w.1 ∈
      characterWeightSpace (conjugateCharacter A g chi)
        (rho.comp A.subtype) := by
  intro a
  change rho (a : G) (rho g w.1) =
    conjugateCharacter A g chi a • rho g w.1
  calc
    rho (a : G) (rho g w.1) =
        rho ((a : G) * g) w.1 := by
          rw [map_mul]
          rfl
    _ = rho (g * (g⁻¹ * (a : G) * g)) w.1 := by
          congr 2
          group
    _ = rho g (rho (g⁻¹ * (a : G) * g) w.1) := by
          rw [map_mul]
          rfl
    _ = rho g
        (chi ((MulAut.conjNormal g).symm a) • w.1) := by
          have hw :=
            w.2 ((MulAut.conjNormal g).symm a)
          have hw' :
              rho (g⁻¹ * (a : G) * g) w.1 =
                chi ((MulAut.conjNormal g).symm a) • w.1 := by
            rw [← MulAut.conjNormal_symm_apply]
            simpa only [MonoidHom.comp_apply,
              Subgroup.subtype_apply] using hw
          rw [hw']
    _ = chi ((MulAut.conjNormal g).symm a) • rho g w.1 := by
          rw [map_smul]
    _ = conjugateCharacter A g chi a • rho g w.1 := by
          rfl

/-- A right inertia coset determines the character of the corresponding
conjugate weight space. -/
def rightCosetConjugateCharacter
    (A : Subgroup G) [A.Normal] (chi : A →* ℂ) :
    RightCoset (characterInertia A chi) → A →* ℂ :=
  fun q =>
    Quotient.liftOn' q
      (fun g => conjugateCharacter A g⁻¹ chi)
      (fun g h hrel => by
        rw [QuotientGroup.rightRel_apply] at hrel
        let s : characterInertia A chi :=
          ⟨h * g⁻¹, hrel⟩
        have hh : h = (s : G) * g := by
          dsimp [s]
          group
        have hs :
            conjugateCharacter A (s : G)⁻¹ chi = chi := by
          exact (characterInertia A chi).inv_mem s.2
        rw [hh, mul_inv_rev, conjugateCharacter_mul, hs])

@[simp]
theorem rightCosetConjugateCharacter_mk
    (A : Subgroup G) [A.Normal] (chi : A →* ℂ) (g : G) :
    rightCosetConjugateCharacter A chi
        (RightCoset.mk (characterInertia A chi) g) =
      conjugateCharacter A g⁻¹ chi :=
  rfl

theorem rightCosetConjugateCharacter_injective
    (A : Subgroup G) [A.Normal] (chi : A →* ℂ) :
    Function.Injective (rightCosetConjugateCharacter A chi) := by
  intro q r hqr
  induction q using Quotient.inductionOn' with
  | _ g =>
      induction r using Quotient.inductionOn' with
      | _ h =>
          change
            conjugateCharacter A g⁻¹ chi =
              conjugateCharacter A h⁻¹ chi at hqr
          apply Quotient.sound'
          rw [QuotientGroup.rightRel_apply]
          change
            conjugateCharacter A (h * g⁻¹) chi = chi
          calc
            conjugateCharacter A (h * g⁻¹) chi =
                conjugateCharacter A h
                  (conjugateCharacter A g⁻¹ chi) :=
              conjugateCharacter_mul A h g⁻¹ chi
            _ = conjugateCharacter A h
                  (conjugateCharacter A h⁻¹ chi) := by
              rw [hqr]
            _ = conjugateCharacter A (h * h⁻¹) chi :=
              (conjugateCharacter_mul A h h⁻¹ chi).symm
            _ = chi := by simp

/-- The conjugate weight spaces indexed by right inertia cosets remain an
independent family. -/
theorem rightCosetWeightSpaces_iSupIndep
    [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    iSupIndep (fun q : RightCoset (characterInertia A chi) =>
      characterWeightSpace
        (rightCosetConjugateCharacter A chi q)
        (rho.comp A.subtype)) :=
  (characterWeightSpaces_iSupIndep
    (rho.comp A.subtype)).comp
      (rightCosetConjugateCharacter_injective A chi)

section FiniteCliffordMap

variable [Fintype G] [FiniteDimensional ℂ V]

/-- The summand of the coinduction-to-induction map belonging to one right
inertia coset. -/
noncomputable def cliffordCosetTerm
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (f : Representation.coindV
      (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi))
    (q : RightCoset (characterInertia A chi)) :
    Representation.IndV
      (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi) :=
  Quotient.liftOn q
    (fun g =>
      Representation.IndV.mk
        (characterInertia A chi).subtype
        (characterWeightRepresentation rho A chi) g (f.1 g))
    (fun g₁ g₂ ⟨s, (hs : _ * _ = _)⟩ =>
      (Submodule.Quotient.eq _).2 <|
        Representation.Coinvariants.mem_ker_of_eq s
          (MonoidAlgebra.single g₂ 1 ⊗ₜ[ℂ] f.1 g₂) _ <| by
            have hf := f.2 s g₂
            simp_all)

omit [Fintype G] [FiniteDimensional ℂ V] in
@[simp]
theorem cliffordCosetTerm_mk
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (f : Representation.coindV
      (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi))
    (g : G) :
    cliffordCosetTerm rho A chi f
        (RightCoset.mk (characterInertia A chi) g) =
      Representation.IndV.mk
        (characterInertia A chi).subtype
        (characterWeightRepresentation rho A chi) g (f.1 g) :=
  rfl

/-- Induction and coinduction agree for the finite-index inertia subgroup. -/
noncomputable def cliffordIndCoindEquiv
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    (Representation.ind (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi)).Equiv
    (Representation.coind (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi)) := by
  classical
  exact
    Representation.equivOfIso
      (Rep.indCoindIso
        (Rep.of (characterWeightRepresentation rho A chi)))

omit [FiniteDimensional ℂ V] in
theorem sum_cliffordCosetTerm
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (f : Representation.coindV
      (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi)) :
    ∑ q : RightCoset (characterInertia A chi),
        cliffordCosetTerm rho A chi f q =
      (cliffordIndCoindEquiv rho A chi).symm f := by
  classical
  change
    ∑ q : RightCoset (characterInertia A chi),
        cliffordCosetTerm rho A chi f q =
      Rep.coindToInd
        (Rep.of (characterWeightRepresentation rho A chi)) f
  rw [Rep.coindToInd_apply]
  apply Finset.sum_congr (by ext q; simp)
  intro q _
  induction q using Quotient.inductionOn' with
  | _ g => rfl

omit [Fintype G] [FiniteDimensional ℂ V] in
theorem cliffordCosetTerm_image_mem
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (f : Representation.coindV
      (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi))
    (q : RightCoset (characterInertia A chi)) :
    cliffordInducedMap rho A chi
        (cliffordCosetTerm rho A chi f q) ∈
      characterWeightSpace
        (rightCosetConjugateCharacter A chi q)
        (rho.comp A.subtype) := by
  induction q using Quotient.inductionOn' with
  | _ g =>
      change
        cliffordInducedMap rho A chi
            (cliffordCosetTerm rho A chi f
              (RightCoset.mk (characterInertia A chi) g)) ∈
          characterWeightSpace
            (rightCosetConjugateCharacter A chi
              (RightCoset.mk (characterInertia A chi) g))
            (rho.comp A.subtype)
      rw [cliffordCosetTerm_mk, cliffordInducedMap_mk]
      exact rho_mem_conjugateWeightSpace rho A chi g⁻¹ (f.1 g)

/-- Distinct conjugate weight spaces force the canonical Clifford induction
map to be injective. -/
theorem cliffordInducedMap_injective
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ) :
    Function.Injective (cliffordInducedMap rho A chi) := by
  classical
  intro x y hxy
  suffices hzero :
      ∀ z, cliffordInducedMap rho A chi z = 0 → z = 0 by
    rw [← sub_eq_zero]
    apply hzero (x - y)
    rw [map_sub, hxy, sub_self]
  intro z hz
  let E :=
    cliffordIndCoindEquiv rho A chi
  let f := E z
  have hz_decomp :
      z = ∑ q : RightCoset (characterInertia A chi),
        cliffordCosetTerm rho A chi f q := by
    calc
      z = E.symm (E z) := (E.symm_apply_apply z).symm
      _ = ∑ q : RightCoset (characterInertia A chi),
          cliffordCosetTerm rho A chi f q :=
        (sum_cliffordCosetTerm rho A chi f).symm
  have hsum :
      ∑ q : RightCoset (characterInertia A chi),
          cliffordInducedMap rho A chi
            (cliffordCosetTerm rho A chi f q) = 0 := by
    rw [← map_sum, ← hz_decomp, hz]
  have hall :=
    (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero
      (fun q : RightCoset (characterInertia A chi) =>
        characterWeightSpace
          (rightCosetConjugateCharacter A chi q)
          (rho.comp A.subtype))).mp
      (rightCosetWeightSpaces_iSupIndep rho A chi)
      Finset.univ
      (fun q => cliffordInducedMap rho A chi
        (cliffordCosetTerm rho A chi f q))
      (fun q _ => cliffordCosetTerm_image_mem rho A chi f q)
      (by simpa using hsum)
  have hterm :
      ∀ q : RightCoset (characterInertia A chi),
        cliffordCosetTerm rho A chi f q = 0 := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ g =>
        change
          cliffordCosetTerm rho A chi f
            (RightCoset.mk (characterInertia A chi) g) = 0
        have hv0 :=
          hall (RightCoset.mk (characterInertia A chi) g)
            (Finset.mem_univ _)
        rw [cliffordCosetTerm_mk, cliffordInducedMap_mk] at hv0
        have hfg : f.1 g = 0 := by
          apply Subtype.ext
          apply (rho.apply_bijective g⁻¹).injective
          simpa using hv0
        rw [cliffordCosetTerm_mk, hfg, map_zero]
  rw [hz_decomp]
  exact Finset.sum_eq_zero fun q _ => hterm q

omit [Fintype G] [FiniteDimensional ℂ V] in
/-- A nonzero weight vector makes the canonical Clifford map nonzero. -/
theorem cliffordInducedMap_ne_zero
    (rho : Representation ℂ G V)
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (w : characterWeightSpace chi (rho.comp A.subtype))
    (hw : w.1 ≠ 0) :
    cliffordInducedMap rho A chi ≠ 0 := by
  intro hmap
  have hw0 :
      cliffordInducedMap rho A chi
          (Representation.IndV.mk
            (characterInertia A chi).subtype
            (characterWeightRepresentation rho A chi) 1 w) = 0 := by
    rw [hmap]
    rfl
  rw [cliffordInducedMap_mk_one] at hw0
  exact hw hw0

omit [Fintype G] [FiniteDimensional ℂ V] in
/-- If the ambient representation is irreducible, a nonzero Clifford map is
surjective. -/
theorem cliffordInducedMap_surjective
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (w : characterWeightSpace chi (rho.comp A.subtype))
    (hw : w.1 ≠ 0) :
    Function.Surjective (cliffordInducedMap rho A chi) := by
  let F :=
    Representation.IntertwiningMap.equivLinearMapAsModule
      (Representation.ind (characterInertia A chi).subtype
        (characterWeightRepresentation rho A chi))
      rho (cliffordInducedMap rho A chi)
  have hF : F ≠ 0 := by
    intro h
    apply cliffordInducedMap_ne_zero rho A chi w hw
    apply
      (Representation.IntertwiningMap.equivLinearMapAsModule
        (Representation.ind (characterInertia A chi).subtype
          (characterWeightRepresentation rho A chi))
        rho).injective
    simpa [F] using h
  have hsurj : Function.Surjective F :=
    LinearMap.surjective_of_ne_zero hF
  exact hsurj

/-- Clifford's induction equivalence for a nonzero normal-subgroup weight
space inside an irreducible finite-group representation. -/
noncomputable def cliffordInducedEquiv
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (w : characterWeightSpace chi (rho.comp A.subtype))
    (hw : w.1 ≠ 0) :
    (Representation.ind (characterInertia A chi).subtype
      (characterWeightRepresentation rho A chi)).Equiv rho :=
  (cliffordInducedMap rho A chi).ofBijective
    ⟨cliffordInducedMap_injective rho A chi,
      cliffordInducedMap_surjective rho A chi w hw⟩

/-- The inertia-group representation on a nonzero normal-subgroup weight
space of an irreducible representation is itself irreducible. -/
theorem characterWeightRepresentation_isIrreducible
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (A : Subgroup G) [A.Normal]
    (chi : A →* ℂ)
    (w : characterWeightSpace chi (rho.comp A.subtype))
    (hw : w.1 ≠ 0) :
    Representation.IsIrreducible
      (characterWeightRepresentation rho A chi) := by
  let eta := characterWeightRepresentation rho A chi
  let eind := cliffordInducedEquiv rho A chi w hw
  have hind :
      Module.finrank ℂ
          ((Representation.ind (characterInertia A chi).subtype eta
            ).IntertwiningMap rho) = 1 := by
    calc
      Module.finrank ℂ
          ((Representation.ind (characterInertia A chi).subtype eta
            ).IntertwiningMap rho) =
          Module.finrank ℂ (rho.IntertwiningMap rho) :=
        (cliffordIntertwiningMapSourceEquiv rho eind).finrank_eq
      _ = 1 :=
        Representation.IsIrreducible.finrank_intertwiningMap_self rho
  have hres :
      Module.finrank ℂ
          (eta.IntertwiningMap
            (rho.comp (characterInertia A chi).subtype)) = 1 := by
    rw [← finrank_ind_intertwining_eq_finrank_res
      (characterInertia A chi).subtype eta rho]
    exact hind
  letI : Fintype (characterInertia A chi) :=
    Fintype.ofFinite _
  apply
    isIrreducible_of_finrank_intertwiningMap_self_eq_one eta
  calc
    Module.finrank ℂ (eta.IntertwiningMap eta) =
        Module.finrank ℂ
          (eta.IntertwiningMap
            (rho.comp (characterInertia A chi).subtype)) :=
      (weightEndEquivRestrictedIntertwining rho A chi).finrank_eq
    _ = 1 := hres

end FiniteCliffordMap

end CliffordWeightSpace

end

end Submission.Helpers
