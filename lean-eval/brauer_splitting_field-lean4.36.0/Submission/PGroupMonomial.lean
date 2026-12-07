import Submission.MonomialClifford
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.CategoryTheory.Adjunction.Unique

namespace Submission.Helpers

open CategoryTheory
open scoped MonoidAlgebra

noncomputable section

section InductionTransitivity

variable {K H G U : Type}
variable [Group K] [Group H] [Group G]
variable [AddCommGroup U] [Module ℂ U]

/-- Induction along a composite group homomorphism agrees with iterated
induction.  This is the objectwise form of uniqueness of left adjoints. -/
noncomputable def indTransEquiv
    (inner : K →* H) (outer : H →* G)
    (sigma : Representation ℂ K U) :
    (Representation.ind (outer.comp inner) sigma).Equiv
      (Representation.ind outer (Representation.ind inner sigma)) := by
  let direct :=
    Rep.indResAdjunction ℂ (outer.comp inner)
  let iterated :=
    (Rep.indResAdjunction ℂ inner).comp
      (Rep.indResAdjunction ℂ outer)
  exact Representation.equivOfIso
    ((direct.leftAdjointUniq iterated).app (Rep.of sigma))

/-- Induction carries an equivalence of source representations to an
equivalence of induced representations. -/
noncomputable def indEquiv
    (outer : H →* G)
    {sigma : Representation ℂ H U}
    {T : Type} [AddCommGroup T] [Module ℂ T]
    {tau : Representation ℂ H T}
    (e : sigma.Equiv tau) :
    (Representation.ind outer sigma).Equiv
      (Representation.ind outer tau) :=
  Representation.equivOfIso
    ((Rep.indFunctor ℂ outer).mapIso (Rep.mkIso e))

set_option maxHeartbeats 800000 in
/-- Induction along a group equivalence merely transports the source
representation across that equivalence. -/
noncomputable def indMulEquiv
    (e : K ≃* H) (sigma : Representation ℂ K U) :
    (Representation.ind e.toMonoidHom sigma).Equiv
      (sigma.comp e.symm.toMonoidHom) := by
  let tau := sigma.comp e.symm.toMonoidHom
  let ident :
      sigma.IntertwiningMap (tau.comp e.toMonoidHom) := {
    toLinearMap := LinearMap.id
    isIntertwining' := by
      intro g
      apply LinearMap.ext
      intro x
      simp [tau] }
  let F :
      (Representation.ind e.toMonoidHom sigma).IntertwiningMap tau :=
    (indResIntertwiningEquiv e.toMonoidHom sigma tau).symm ident
  have hF_one (x : U) :
      F (Representation.IndV.mk e.toMonoidHom sigma 1 x) = x := by
    have h :=
      (indResIntertwiningEquiv e.toMonoidHom sigma tau).apply_symm_apply
        ident
    have hx := DFunLike.congr_fun h x
    change
      F (Representation.IndV.mk e.toMonoidHom sigma 1 x) = x at hx
    exact hx
  have hleft :
      (Representation.IndV.mk e.toMonoidHom sigma 1).comp
          F.toLinearMap =
        LinearMap.id := by
    apply Representation.IndV.hom_ext
    intro h
    apply LinearMap.ext
    intro x
    have hinter :=
      Representation.IntertwiningMap.isIntertwining
        (Representation.ind e.toMonoidHom sigma) tau F h⁻¹
        (Representation.IndV.mk e.toMonoidHom sigma 1 x)
    have hF_mk :
        F (Representation.IndV.mk e.toMonoidHom sigma h x) =
          sigma ((e.symm.toMonoidHom h)⁻¹) x := by
      simpa only [Representation.ind_mk, one_mul, inv_inv, hF_one,
        tau, MonoidHom.comp_apply, map_inv] using hinter
    change
      Representation.IndV.mk e.toMonoidHom sigma 1
          (F (Representation.IndV.mk e.toMonoidHom sigma h x)) =
        Representation.IndV.mk e.toMonoidHom sigma h x
    rw [hF_mk]
    change
      Representation.Coinvariants.mk
          (Representation.tprod
            ((Representation.leftRegular ℂ H).comp e.toMonoidHom) sigma)
          (MonoidAlgebra.single 1 1 ⊗ₜ[ℂ] sigma (e.symm h)⁻¹ x) =
        Representation.Coinvariants.mk
          (Representation.tprod
            ((Representation.leftRegular ℂ H).comp e.toMonoidHom) sigma)
          (MonoidAlgebra.single h 1 ⊗ₜ[ℂ] x)
    simpa using
      (Representation.Coinvariants.mk_inv_tmul
        ((Representation.leftRegular ℂ H).comp e.toMonoidHom)
        sigma (MonoidAlgebra.single 1 1) x (e.symm h)⁻¹).symm
  apply F.ofBijective
  constructor
  · intro x y hxy
    have hx := LinearMap.congr_fun hleft x
    have hy := LinearMap.congr_fun hleft y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    exact hx.symm.trans ((congrArg
      (Representation.IndV.mk e.toMonoidHom sigma 1) hxy).trans hy)
  · intro x
    exact ⟨Representation.IndV.mk e.toMonoidHom sigma 1 x,
      hF_one x⟩

end InductionTransitivity

section MonomialPresentations

variable {G V : Type}
variable [Group G]
variable [AddCommGroup V] [Module ℂ V]

/-- A representation is monomial when it is induced from a one-dimensional
representation along some injective group homomorphism.  Keeping the source
as an abstract group makes the property stable under iterated induction. -/
def Representation.IsMonomial
    (rho : Representation ℂ G V) : Prop :=
  ∃ (H : Type) (_ : Group H) (inclusion : H →* G)
    (chi : H →* ℂ),
    Function.Injective inclusion ∧
      Nonempty
        ((Representation.ind inclusion
          (scalarRepresentation chi)).Equiv rho)

variable [Fintype G] [FiniteDimensional ℂ V]

omit [Fintype G] [FiniteDimensional ℂ V] in
/-- An injective abstract monomial presentation can be replaced by the
literal image subgroup, producing a Brauer atom whose induced
representation is equivalent to the original representation. -/
theorem exists_brauerAtom_equiv_of_isMonomial
    (rho : Representation ℂ G V)
    (hmono : Representation.IsMonomial rho) :
    ∃ a : BrauerAtom G, Nonempty (a.representation.Equiv rho) := by
  classical
  rcases hmono with
    ⟨H, instGroupH, inclusion, chi, hinjective, ⟨epresentation⟩⟩
  letI : Group H := instGroupH
  let imageEquiv : H ≃* inclusion.range :=
    MulEquiv.ofBijective inclusion.rangeRestrict
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr hinjective,
        inclusion.rangeRestrict_surjective⟩
  let imageCharacter : inclusion.range →* ℂ :=
    chi.comp imageEquiv.symm.toMonoidHom
  let a : BrauerAtom G :=
    { subgroup := inclusion.range
      character := imageCharacter }
  have hfactor :
      inclusion.comp imageEquiv.symm.toMonoidHom =
        inclusion.range.subtype := by
    ext x
    obtain ⟨h, rfl⟩ := imageEquiv.surjective x
    change inclusion (imageEquiv.symm (imageEquiv h)) = inclusion h
    rw [imageEquiv.symm_apply_apply]
  let echar : Representation.Equiv
      ((scalarRepresentation imageCharacter).comp
        imageEquiv.toMonoidHom)
      (scalarRepresentation chi) := {
    __ := LinearEquiv.refl ℂ ℂ
    isIntertwining' := by
      intro h
      apply LinearMap.ext
      intro x
      change imageCharacter (imageEquiv h) * x = chi h * x
      rw [show imageCharacter (imageEquiv h) = chi h by
        simp [imageCharacter]] }
  let einner :
      (Representation.ind imageEquiv.symm.toMonoidHom
          (scalarRepresentation imageCharacter)).Equiv
        (scalarRepresentation chi) :=
    (indMulEquiv imageEquiv.symm
      (scalarRepresentation imageCharacter)).trans echar
  let etrans :=
    indTransEquiv imageEquiv.symm.toMonoidHom inclusion
      (scalarRepresentation imageCharacter)
  rw [hfactor] at etrans
  let einduced :=
    indEquiv inclusion einner
  refine ⟨a, ⟨?_⟩⟩
  exact etrans.trans (einduced.trans epresentation)

omit [Fintype G] in
/-- A monomial irreducible representation occurs with multiplicity one in
the Brauer atom supplied by its monomial presentation. -/
theorem exists_brauerAtom_multiplicity_eq_one_of_isMonomial
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hmono : Representation.IsMonomial rho) :
    ∃ a : BrauerAtom G, brauerMultiplicity rho a = 1 := by
  obtain ⟨a, ⟨e⟩⟩ :=
    exists_brauerAtom_equiv_of_isMonomial rho hmono
  refine ⟨a, ?_⟩
  unfold brauerMultiplicity
  calc
    Module.finrank ℂ (a.representation.IntertwiningMap rho) =
        Module.finrank ℂ (rho.IntertwiningMap rho) :=
      (cliffordIntertwiningMapSourceEquiv rho e).finrank_eq
    _ = 1 :=
      Representation.IsIrreducible.finrank_intertwiningMap_self rho

end MonomialPresentations

section CommutativeImageSubgroups

variable {G V : Type}
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]

/-- A subgroup has commutative image in a representation when the operators
coming from any two of its elements commute. -/
def Representation.IsCommutativeOn
    (rho : Representation ℂ G V) (A : Subgroup G) : Prop :=
  ∀ a b : A, Commute (rho a.1) (rho b.1)

/-- There is a maximal normal subgroup whose image in a fixed finite-group
representation is commutative. -/
theorem exists_maximal_normal_isCommutativeOn
    (rho : Representation ℂ G V) :
    ∃ A : Subgroup G,
      A.Normal ∧ Representation.IsCommutativeOn rho A ∧
        ∀ B : Subgroup G,
          A ≤ B → B.Normal →
            Representation.IsCommutativeOn rho B → B ≤ A := by
  classical
  let S : Set (Subgroup G) :=
    {A | A.Normal ∧ Representation.IsCommutativeOn rho A}
  have hSfinite : S.Finite :=
    Set.toFinite S
  have hSnonempty : S.Nonempty := by
    refine ⟨⊥, inferInstance, ?_⟩
    intro a b
    have hab : a = b := Subsingleton.elim _ _
    rw [hab]
  obtain ⟨A, hAmax⟩ :=
    hSfinite.exists_maximal hSnonempty
  refine ⟨A, hAmax.1.1, hAmax.1.2, ?_⟩
  intro B hAB hBnormal hBcomm
  exact hAmax.2 ⟨hBnormal, hBcomm⟩ hAB

variable {p : ℕ} [Fact p.Prime]

/-- In a finite p-group, a proper normal subgroup acting by scalars is
strictly contained in a larger normal subgroup whose image is commutative.
The larger subgroup is the inverse image of a nontrivial cyclic subgroup of
the center of the quotient. -/
theorem exists_larger_normal_isCommutativeOn
    (rho : Representation ℂ G V)
    (hG : IsPGroup p G)
    (A : Subgroup G) (hAnormal : A.Normal)
    (hAproper : A ≠ ⊤)
    (chi : A →* ℂ)
    (hscalar : ∀ (a : A) (v : V),
      rho a.1 v = chi a • v) :
    ∃ B : Subgroup G,
      A < B ∧ B.Normal ∧ Representation.IsCommutativeOn rho B := by
  classical
  letI : A.Normal := hAnormal
  let quotientMap : G →* G ⧸ A := QuotientGroup.mk' A
  obtain ⟨outside, houtside⟩ : ∃ g : G, g ∉ A := by
    by_contra h
    apply hAproper
    apply top_unique
    intro g _
    by_contra hg
    exact h ⟨g, hg⟩
  letI : Nontrivial (G ⧸ A) :=
    ⟨⟨quotientMap outside, 1, fun h => houtside <|
      (QuotientGroup.eq_one_iff outside).mp h⟩⟩
  have hquotientP : IsPGroup p (G ⧸ A) :=
    hG.to_quotient A
  letI : Nontrivial (Subgroup.center (G ⧸ A)) :=
    hquotientP.center_nontrivial
  obtain ⟨z, hz⟩ :=
    exists_ne (1 : Subgroup.center (G ⧸ A))
  obtain ⟨x, hx⟩ :=
    QuotientGroup.mk'_surjective A z.1
  let C : Subgroup (G ⧸ A) := Subgroup.zpowers z.1
  have hCcenter : C ≤ Subgroup.center (G ⧸ A) :=
    Subgroup.zpowers_le.mpr z.2
  have hCnormal : C.Normal := by
    constructor
    intro c hc q
    have hcentral := Subgroup.mem_center_iff.mp (hCcenter hc) q
    rw [show q * c * q⁻¹ = c by
      calc
        q * c * q⁻¹ = (c * q) * q⁻¹ := by rw [hcentral]
        _ = c := by simp]
    exact hc
  let B : Subgroup G := C.comap quotientMap
  have hBnormal : B.Normal :=
    hCnormal.comap quotientMap
  have hAB : A ≤ B := by
    intro a ha
    change quotientMap a ∈ C
    have hqa : quotientMap a = 1 := by
      dsimp [quotientMap]
      exact (QuotientGroup.eq_one_iff a).mpr ha
    rw [hqa]
    exact C.one_mem
  have hxB : x ∈ B := by
    change quotientMap x ∈ C
    rw [hx]
    exact Subgroup.mem_zpowers z.1
  have hxA : x ∉ A := by
    intro hxA
    have hxone : quotientMap x = 1 :=
      (QuotientGroup.eq_one_iff x).mpr hxA
    apply hz
    apply Subtype.ext
    exact hx.symm.trans hxone
  have hABlt : A < B :=
    lt_of_le_of_ne hAB fun hEq => hxA (hEq ▸ hxB)
  refine ⟨B, hABlt, hBnormal, ?_⟩
  intro b c
  obtain ⟨m, hm⟩ :=
    Subgroup.mem_zpowers_iff.mp b.2
  obtain ⟨n, hn⟩ :=
    Subgroup.mem_zpowers_iff.mp c.2
  let ab : G := b.1 * (x ^ m)⁻¹
  let ac : G := c.1 * (x ^ n)⁻¹
  have hab : ab ∈ A := by
    apply (QuotientGroup.eq_one_iff ab).mp
    change quotientMap ab = 1
    dsimp [ab]
    rw [map_mul, map_inv, map_zpow, hx, hm]
    simp
  have hac : ac ∈ A := by
    apply (QuotientGroup.eq_one_iff ac).mp
    change quotientMap ac = 1
    dsimp [ac]
    rw [map_mul, map_inv, map_zpow, hx, hn]
    simp
  let aA : A := ⟨ab, hab⟩
  let cA : A := ⟨ac, hac⟩
  have hb : (b : G) = ab * x ^ m := by
    dsimp [ab]
    group
  have hc : (c : G) = ac * x ^ n := by
    dsimp [ac]
    group
  have hpowers (v : V) :
      rho (x ^ m) (rho (x ^ n) v) =
        rho (x ^ n) (rho (x ^ m) v) := by
    calc
      rho (x ^ m) (rho (x ^ n) v) =
          rho (x ^ m * x ^ n) v := by
            rw [map_mul]
            rfl
      _ = rho (x ^ n * x ^ m) v := by
            congr 2
            group
      _ = rho (x ^ n) (rho (x ^ m) v) := by
            rw [map_mul]
            rfl
  change rho b.1 * rho c.1 = rho c.1 * rho b.1
  apply LinearMap.ext
  intro v
  change rho b.1 (rho c.1 v) = rho c.1 (rho b.1 v)
  rw [hb, hc]
  simp only [map_mul]
  calc
    rho ab (rho (x ^ m) (rho ac (rho (x ^ n) v))) =
        chi aA • rho (x ^ m) (rho ac (rho (x ^ n) v)) :=
      hscalar aA _
    _ = chi aA • rho (x ^ m) (chi cA • rho (x ^ n) v) := by
      rw [hscalar cA]
    _ = (chi aA * chi cA) •
        rho (x ^ m) (rho (x ^ n) v) := by
      rw [map_smul, smul_smul]
    _ = (chi aA * chi cA) •
        rho (x ^ n) (rho (x ^ m) v) := by
      rw [hpowers]
    _ = (chi cA * chi aA) •
        rho (x ^ n) (rho (x ^ m) v) := by
      rw [mul_comm]
    _ = chi cA • rho (x ^ n) (chi aA • rho (x ^ m) v) := by
      rw [map_smul, smul_smul]
    _ = rho ac (rho (x ^ n) (chi aA • rho (x ^ m) v)) := by
      rw [hscalar cA]
    _ = rho ac (rho (x ^ n) (rho ab (rho (x ^ m) v))) := by
      rw [hscalar aA]

end CommutativeImageSubgroups

section PGroupMonomiality

variable {p : ℕ} [Fact p.Prime]
variable {G V : Type}
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Every irreducible complex representation of a finite p-group is
monomial. -/
theorem isMonomial_of_isPGroup
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : IsPGroup p G) :
    Representation.IsMonomial rho := by
  classical
  induction hcard : Nat.card G using Nat.strong_induction_on
      generalizing G V with
  | ind n ih =>
      letI : Nontrivial rho.asModule :=
        IsSimpleModule.nontrivial ℂ[G] rho.asModule
      letI : Nontrivial V :=
        rho.asModuleEquiv.symm.toEquiv.nontrivial
      obtain ⟨A, hAnormal, hAcomm, hAmax⟩ :=
        exists_maximal_normal_isCommutativeOn rho
      letI : A.Normal := hAnormal
      obtain ⟨chi, w, hw⟩ :=
        exists_nonzero_characterWeightSpace_of_commuting_image
          (rho.comp A.subtype) hAcomm
      let I : Subgroup G := characterInertia A chi
      by_cases hItop : I = ⊤
      · let S : Subrepresentation rho := {
          toSubmodule :=
            characterWeightSpace chi (rho.comp A.subtype)
          apply_mem_toSubmodule := by
            intro g v hv
            have hgmem : g ∈ characterInertia A chi := by
              change g ∈ I
              rw [hItop]
              trivial
            have hgchar :
                conjugateCharacter A g chi = chi :=
              (mem_characterInertia_iff A chi g).mp hgmem
            have hgv :=
              rho_mem_conjugateWeightSpace rho A chi g
                ⟨v, hv⟩
            simpa only [hgchar] using hgv }
        have hSnonzero : S ≠ ⊥ := by
          intro hS
          apply hw
          have hwbot : w.1 ∈ (⊥ : Subrepresentation rho) := by
            rw [← hS]
            exact w.2
          change w.1 ∈ (⊥ : Submodule ℂ V) at hwbot
          exact (Submodule.mem_bot ℂ).mp hwbot
        have hStop : S = ⊤ :=
          (eq_bot_or_eq_top S).resolve_left hSnonzero
        have hscalar (a : A) (v : V) :
            rho a.1 v = chi a • v := by
          have hvS : v ∈ S := by
            rw [hStop]
            trivial
          exact hvS a
        have hAtop : A = ⊤ := by
          by_contra hAproper
          obtain ⟨B, hAB, hBnormal, hBcomm⟩ :=
            exists_larger_normal_isCommutativeOn
              rho hG A hAnormal hAproper chi hscalar
          exact (not_le_of_gt hAB)
            (hAmax B hAB.le hBnormal hBcomm)
        have hcomm (g h : G) :
            Commute (rho g) (rho h) := by
          let gA : A := ⟨g, by rw [hAtop]; trivial⟩
          let hA : A := ⟨h, by rw [hAtop]; trivial⟩
          exact hAcomm gA hA
        have hdim : Module.finrank ℂ V = 1 :=
          finrank_eq_one_of_commuting_image rho hcomm
        let basis : Module.Basis Unit ℂ V :=
          Classical.choice ((finrank_eq_one_iff Unit).mp hdim)
        let e : ℂ ≃ₗ[ℂ] V :=
          (LinearEquiv.funUnique Unit ℂ ℂ).symm.trans
            basis.equivFun.symm
        let chiG : G →* ℂ :=
          characterOfLinearEquiv rho e
        let escalar :
            (scalarRepresentation chiG).Equiv rho := {
          __ := e
          isIntertwining' := by
            intro g
            apply LinearMap.ext
            intro x
            exact characterOfLinearEquiv_intertwines rho e g x }
        refine ⟨G, inferInstance, MonoidHom.id G, chiG,
          Function.injective_id, ⟨?_⟩⟩
        exact
          (indMulEquiv (MulEquiv.refl G)
            (scalarRepresentation chiG)).trans escalar
      · let eta :=
          characterWeightRepresentation rho A chi
        letI : Fintype I :=
          Fintype.ofFinite I
        letI : FiniteDimensional ℂ
            (characterWeightSpace chi (rho.comp A.subtype)) :=
          by infer_instance
        letI : Representation.IsIrreducible eta :=
          characterWeightRepresentation_isIrreducible
            rho A chi w hw
        have hIP : IsPGroup p I :=
          hG.to_subgroup I
        have hIcard :
            Nat.card I < Nat.card G := by
          rw [← I.index_mul_card]
          exact
            lt_mul_of_one_lt_left Nat.card_pos
              (Subgroup.one_lt_index_of_ne_top hItop)
        have hIcardN :
            Nat.card I < n := by
          rw [← hcard]
          exact hIcard
        have hmonoEta :
            Representation.IsMonomial eta := by
          apply ih (Nat.card I) hIcardN
          · exact hIP
          · rfl
        rcases hmonoEta with
          ⟨H, instGroupH, inclusion, psi, hinclusion,
            ⟨epresentation⟩⟩
        letI : Group H := instGroupH
        refine ⟨H, instGroupH, I.subtype.comp inclusion, psi,
          I.subtype_injective.comp hinclusion, ⟨?_⟩⟩
        exact
          (indTransEquiv inclusion I.subtype
              (scalarRepresentation psi)).trans
            ((indEquiv I.subtype epresentation).trans
              (cliffordInducedEquiv rho A chi w hw))

/-- An irreducible representation of a finite p-group has a monomial
Brauer atom of multiplicity one. -/
theorem exists_brauerAtom_multiplicity_eq_one_of_isPGroup
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : IsPGroup p G) :
    ∃ a : BrauerAtom G, brauerMultiplicity rho a = 1 :=
  exists_brauerAtom_multiplicity_eq_one_of_isMonomial rho
    (isMonomial_of_isPGroup rho hG)

/-- The Brauer multiplicity gcd is one for irreducible representations of
finite p-groups. -/
theorem brauerMultiplicityGCD_eq_one_of_isPGroup
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : IsPGroup p G) :
    brauerMultiplicityGCD rho = 1 := by
  obtain ⟨a, ha⟩ :=
    exists_brauerAtom_multiplicity_eq_one_of_isPGroup rho hG
  apply Nat.dvd_one.mp
  rw [← ha]
  unfold brauerMultiplicityGCD
  exact Finset.gcd_dvd (Finset.mem_univ a)

end PGroupMonomiality

end

end Submission.Helpers
