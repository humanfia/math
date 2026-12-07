import Submission.PGroupMonomial

namespace Submission.Helpers

open scoped MonoidAlgebra

noncomputable section

section CyclicNormalSteps

variable {G V : Type}
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V]

/-- A fixed normal subgroup has a nontrivial cyclic normal subgroup in its
quotient. -/
def HasCyclicNormalQuotientStep
    (A : Subgroup G) [A.Normal] : Prop :=
  ∃ C : Subgroup (G ⧸ A), C.Normal ∧ IsCyclic C ∧ C ≠ ⊥

/-- Every nontrivial quotient has a nontrivial cyclic normal subgroup.
This is the exact group-theoretic input used by the monomial Clifford
argument. -/
def HasCyclicNormalQuotientSteps (G : Type) [Group G] : Prop :=
  ∀ (A : Subgroup G) (hA : A.Normal), A ≠ ⊤ →
    @HasCyclicNormalQuotientStep G _ A hA

/-- The hereditary form of `HasCyclicNormalQuotientSteps`, phrased using
injective homomorphisms so that it passes directly to inertia subgroups. -/
def HasHereditaryCyclicNormalQuotientSteps
    (G : Type) [Group G] : Prop :=
  ∀ (H : Type) [Group H] [Fintype H] (f : H →* G),
    Function.Injective f → HasCyclicNormalQuotientSteps H

omit [Fintype G] in
theorem HasHereditaryCyclicNormalQuotientSteps.of_injective
    (hG : HasHereditaryCyclicNormalQuotientSteps G)
    {H : Type} [Group H] [Fintype H]
    (f : H →* G) (hf : Function.Injective f) :
    HasHereditaryCyclicNormalQuotientSteps H := by
  intro K instGroupK instFintypeK g hg
  exact hG K (f.comp g) (hf.comp hg)

omit [Fintype G] in
/-- A cyclic normal subgroup of a quotient lifts a scalar-acting normal
subgroup to a strictly larger normal subgroup with commutative image. -/
theorem exists_larger_normal_isCommutativeOn_of_cyclic_step
    (rho : Representation ℂ G V)
    (A : Subgroup G) (hAnormal : A.Normal)
    (chi : A →* ℂ)
    (hscalar : ∀ (a : A) (v : V),
      rho a.1 v = chi a • v)
    (hstep : @HasCyclicNormalQuotientStep G _ A hAnormal) :
    ∃ B : Subgroup G,
      A < B ∧ B.Normal ∧ Representation.IsCommutativeOn rho B := by
  classical
  letI : A.Normal := hAnormal
  let quotientMap : G →* G ⧸ A := QuotientGroup.mk' A
  obtain ⟨C, hCnormal, hCcyclic, hCnontrivial⟩ := hstep
  letI : C.Normal := hCnormal
  letI : IsCyclic C := hCcyclic
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := C)
  have hz_ne_one : z ≠ 1 := by
    intro hz_one
    apply hCnontrivial
    ext c
    constructor
    · intro hc
      obtain ⟨m, hm⟩ :=
        Subgroup.mem_zpowers_iff.mp (hz ⟨c, hc⟩)
      have hsub : (⟨c, hc⟩ : C) = 1 := by
        rw [← hm, hz_one]
        simp
      exact congrArg Subtype.val hsub
    · intro hc
      have hc_one : c = 1 := by simpa using hc
      rw [hc_one]
      exact C.one_mem
  obtain ⟨x, hx⟩ :=
    QuotientGroup.mk'_surjective A z.1
  let B : Subgroup G := C.comap quotientMap
  have hBnormal : B.Normal :=
    hCnormal.comap quotientMap
  have hAB : A ≤ B := by
    intro a ha
    change quotientMap a ∈ C
    have hqa : quotientMap a = 1 :=
      (QuotientGroup.eq_one_iff a).mpr ha
    rw [hqa]
    exact C.one_mem
  have hxB : x ∈ B := by
    change quotientMap x ∈ C
    rw [hx]
    exact z.2
  have hxA : x ∉ A := by
    intro hxA
    have hxone : quotientMap x = 1 :=
      (QuotientGroup.eq_one_iff x).mpr hxA
    apply hz_ne_one
    apply Subtype.ext
    exact hx.symm.trans hxone
  have hABlt : A < B :=
    lt_of_le_of_ne hAB fun hEq => hxA (hEq ▸ hxB)
  refine ⟨B, hABlt, hBnormal, ?_⟩
  intro b c
  obtain ⟨m, hm⟩ :=
    Subgroup.mem_zpowers_iff.mp (hz ⟨quotientMap b.1, b.2⟩)
  obtain ⟨n, hn⟩ :=
    Subgroup.mem_zpowers_iff.mp (hz ⟨quotientMap c.1, c.2⟩)
  have hm' : quotientMap b.1 = quotientMap (x ^ m) := by
    calc
      quotientMap b.1 = z.1 ^ m :=
        congrArg Subtype.val hm.symm
      _ = (quotientMap x) ^ m := by rw [hx]
      _ = quotientMap (x ^ m) := (map_zpow quotientMap x m).symm
  have hn' : quotientMap c.1 = quotientMap (x ^ n) := by
    calc
      quotientMap c.1 = z.1 ^ n :=
        congrArg Subtype.val hn.symm
      _ = (quotientMap x) ^ n := by rw [hx]
      _ = quotientMap (x ^ n) := (map_zpow quotientMap x n).symm
  let ab : G := b.1 * (x ^ m)⁻¹
  let ac : G := c.1 * (x ^ n)⁻¹
  have hab : ab ∈ A := by
    apply (QuotientGroup.eq_one_iff ab).mp
    change quotientMap ab = 1
    dsimp [ab]
    rw [map_mul, map_inv, hm']
    simp
  have hac : ac ∈ A := by
    apply (QuotientGroup.eq_one_iff ac).mp
    change quotientMap ac = 1
    dsimp [ac]
    rw [map_mul, map_inv, hn']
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

end CyclicNormalSteps

section CyclicNormalMonomiality

variable {G V : Type}
variable [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- An irreducible representation is monomial when every subgroup of the
ambient group has a nontrivial cyclic normal step in each nontrivial
quotient. -/
theorem isMonomial_of_hereditary_cyclic_normal_steps
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : HasHereditaryCyclicNormalQuotientSteps G) :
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
          have hsteps : HasCyclicNormalQuotientSteps G :=
            hG G (MonoidHom.id G) Function.injective_id
          obtain ⟨B, hAB, hBnormal, hBcomm⟩ :=
            exists_larger_normal_isCommutativeOn_of_cyclic_step
              rho A hAnormal chi hscalar
                (hsteps A hAnormal hAproper)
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
          · exact
              hG.of_injective I.subtype
                I.subtype_injective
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

/-- The hereditary cyclic-normal-step condition gives a monomial atom of
multiplicity one. -/
theorem exists_brauerAtom_multiplicity_eq_one_of_hereditary_cyclic_normal_steps
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : HasHereditaryCyclicNormalQuotientSteps G) :
    ∃ a : BrauerAtom G, brauerMultiplicity rho a = 1 :=
  exists_brauerAtom_multiplicity_eq_one_of_isMonomial rho
    (isMonomial_of_hereditary_cyclic_normal_steps rho hG)

/-- The monomial multiplicity gcd is one under the hereditary
cyclic-normal-step condition. -/
theorem brauerMultiplicityGCD_eq_one_of_hereditary_cyclic_normal_steps
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : HasHereditaryCyclicNormalQuotientSteps G) :
    brauerMultiplicityGCD rho = 1 := by
  obtain ⟨a, ha⟩ :=
    exists_brauerAtom_multiplicity_eq_one_of_hereditary_cyclic_normal_steps
      rho hG
  apply Nat.dvd_one.mp
  rw [← ha]
  unfold brauerMultiplicityGCD
  exact Finset.gcd_dvd (Finset.mem_univ a)

end CyclicNormalMonomiality

section CyclicByP

variable (p : ℕ) (G : Type) [Group G]

/-- A cyclic-by-`p` presentation.  The usual `p`-hyperelementary groups are
special cases (with the cyclic kernel additionally of order prime to `p`). -/
structure CyclicByPWitness where
  cyclicSubgroup : Subgroup G
  normal : cyclicSubgroup.Normal
  cyclic : IsCyclic cyclicSubgroup
  quotient_isPGroup :
    @IsPGroup p (G ⧸ cyclicSubgroup)
      (@QuotientGroup.Quotient.group G _ cyclicSubgroup normal)

variable {p G}

/-- Every subgroup of a cyclic-by-`p` group has a cyclic-by-`p`
presentation, expressed only through powers so that no quotient isomorphism
bookkeeping is needed. -/
theorem CyclicByPWitness.hereditary_cyclic_normal_steps
    [Fact p.Prime] [Fintype G]
    (hG : CyclicByPWitness p G) :
    HasHereditaryCyclicNormalQuotientSteps G := by
  intro H instGroupH instFintypeH f hf A hAnormal hAproper
  letI : A.Normal := hAnormal
  let C : Subgroup G := hG.cyclicSubgroup
  let CH : Subgroup H := C.comap f
  letI : IsCyclic C := hG.cyclic
  have hCHnormal : CH.Normal :=
    hG.normal.comap f
  have hCHcyclic : IsCyclic CH := by
    apply isCyclic_of_injective (f.subgroupComap C)
    intro x y hxy
    apply Subtype.ext
    exact hf (congrArg Subtype.val hxy)
  let quotientMap : H →* H ⧸ A := QuotientGroup.mk' A
  let D : Subgroup (H ⧸ A) := CH.map quotientMap
  have hDnormal : D.Normal :=
    hCHnormal.map quotientMap (QuotientGroup.mk'_surjective A)
  have hDcyclic : IsCyclic D := by
    apply isCyclic_of_surjective (quotientMap.subgroupMap CH)
    exact MonoidHom.subgroupMap_surjective quotientMap CH
  by_cases hD : D = ⊥
  · have hquotientP : IsPGroup p (H ⧸ A) := by
      intro q
      obtain ⟨h, rfl⟩ :=
        QuotientGroup.mk'_surjective A q
      letI : hG.cyclicSubgroup.Normal := hG.normal
      obtain ⟨k, hk⟩ :=
        hG.quotient_isPGroup
          (QuotientGroup.mk' hG.cyclicSubgroup (f h))
      have hpowC : h ^ p ^ k ∈ CH := by
        change f (h ^ p ^ k) ∈ hG.cyclicSubgroup
        apply
          (QuotientGroup.eq_one_iff (f (h ^ p ^ k))).mp
        rw [map_pow]
        exact hk
      have hpowA : h ^ p ^ k ∈ A := by
        have hmemD :
            quotientMap (h ^ p ^ k) ∈ D := by
          exact ⟨h ^ p ^ k, hpowC, rfl⟩
        rw [hD] at hmemD
        exact
          (QuotientGroup.eq_one_iff (h ^ p ^ k)).mp
            ((Subgroup.mem_bot.mp hmemD))
      refine ⟨k, ?_⟩
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff (h ^ p ^ k)).mpr hpowA
    obtain ⟨outside, houtside⟩ : ∃ h : H, h ∉ A := by
      by_contra h
      apply hAproper
      apply top_unique
      intro g _
      by_contra hg
      exact h ⟨g, hg⟩
    letI : Nontrivial (H ⧸ A) :=
      ⟨⟨quotientMap outside, 1, fun heq => houtside <|
        (QuotientGroup.eq_one_iff outside).mp heq⟩⟩
    letI : Nontrivial (Subgroup.center (H ⧸ A)) :=
      hquotientP.center_nontrivial
    obtain ⟨z, hz⟩ :=
      exists_ne (1 : Subgroup.center (H ⧸ A))
    let Z : Subgroup (H ⧸ A) := Subgroup.zpowers z.1
    have hZcenter : Z ≤ Subgroup.center (H ⧸ A) :=
      Subgroup.zpowers_le.mpr z.2
    have hZnormal : Z.Normal := by
      constructor
      intro c hc q
      have hcentral := Subgroup.mem_center_iff.mp (hZcenter hc) q
      rw [show q * c * q⁻¹ = c by
        calc
          q * c * q⁻¹ = (c * q) * q⁻¹ := by rw [hcentral]
          _ = c := by simp]
      exact hc
    refine ⟨Z, hZnormal, inferInstance, ?_⟩
    intro hZbot
    apply hz
    apply Subtype.ext
    have hzmem : z.1 ∈ Z :=
      Subgroup.mem_zpowers z.1
    rw [hZbot] at hzmem
    exact Subgroup.mem_bot.mp hzmem
  · exact ⟨D, hDnormal, hDcyclic, hD⟩

/-- Irreducible representations of finite cyclic-by-`p` groups are
monomial. -/
theorem isMonomial_of_cyclicByP
    [Fact p.Prime] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : CyclicByPWitness p G) :
    Representation.IsMonomial rho :=
  isMonomial_of_hereditary_cyclic_normal_steps rho
    hG.hereditary_cyclic_normal_steps

/-- A finite cyclic-by-`p` group supplies a monomial atom of multiplicity
one for each irreducible representation. -/
theorem exists_brauerAtom_multiplicity_eq_one_of_cyclicByP
    [Fact p.Prime] [Fintype G]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hG : CyclicByPWitness p G) :
    ∃ a : BrauerAtom G, brauerMultiplicity rho a = 1 :=
  exists_brauerAtom_multiplicity_eq_one_of_isMonomial rho
    (isMonomial_of_cyclicByP rho hG)

end CyclicByP

end

end Submission.Helpers
