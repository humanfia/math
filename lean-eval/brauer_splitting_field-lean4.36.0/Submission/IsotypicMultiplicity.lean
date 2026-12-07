import Submission.MultiplicityDescent

namespace Submission.Helpers

noncomputable section

section IntertwiningSource

variable {K G A B V : Type}
variable [Field K] [Group G]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]
variable [AddCommGroup V] [Module K V]

/-- Precomposition transports an intertwining space along an equivalence of
source representations. -/
noncomputable def intertwiningMapSourceEquiv
    {tau : Representation K G A} {upsilon : Representation K G B}
    (rho : Representation K G V) (e : tau.Equiv upsilon) :
    tau.IntertwiningMap rho ≃ₗ[K] upsilon.IntertwiningMap rho where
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

/-- Intertwining out of a product is the product of the two source
intertwining spaces. -/
noncomputable def intertwiningMapSourceProdEquiv
    (tau : Representation K G A) (upsilon : Representation K G B)
    (rho : Representation K G V) :
    (tau.prod upsilon).IntertwiningMap rho ≃ₗ[K]
      (tau.IntertwiningMap rho × upsilon.IntertwiningMap rho) := by
  let inlI : tau.IntertwiningMap (tau.prod upsilon) :=
    { toLinearMap := LinearMap.inl K A B
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro a
        simp }
  let inrI : upsilon.IntertwiningMap (tau.prod upsilon) :=
    { toLinearMap := LinearMap.inr K A B
      isIntertwining' := by
        intro g
        apply LinearMap.ext
        intro b
        simp }
  let combine :
      (tau.IntertwiningMap rho × upsilon.IntertwiningMap rho) →
        (tau.prod upsilon).IntertwiningMap rho :=
    fun p =>
      { toLinearMap := LinearMap.coprod p.1.toLinearMap p.2.toLinearMap
        isIntertwining' := by
          intro g
          apply LinearMap.ext
          rintro ⟨a, b⟩
          change p.1 (tau g a) + p.2 (upsilon g b) =
            rho g (p.1 a + p.2 b)
          rw [map_add,
            Representation.IntertwiningMap.isIntertwining tau rho p.1,
            Representation.IntertwiningMap.isIntertwining upsilon rho p.2] }
  exact
    { toFun := fun f => (f.comp inlI, f.comp inrI)
      map_add' := fun f g => by
        apply Prod.ext <;>
          apply Representation.IntertwiningMap.ext <;>
          apply LinearMap.ext <;>
          intro x <;>
          simp
      map_smul' := fun c f => by
        apply Prod.ext <;>
          apply Representation.IntertwiningMap.ext <;>
          apply LinearMap.ext <;>
          intro x <;>
          simp
      invFun := combine
      left_inv := fun f => by
        apply Representation.IntertwiningMap.ext
        apply LinearMap.ext
        rintro ⟨a, b⟩
        simp [combine, inlI, inrI]
      right_inv := fun p => by
        apply Prod.ext <;>
          apply Representation.IntertwiningMap.ext <;>
          apply LinearMap.ext <;>
          intro x <;>
          simp [combine, inlI, inrI] }

end IntertwiningSource

section ProductRanges

variable {K G A B : Type}
variable [Field K] [Group G]
variable [AddCommGroup A] [Module K A]
variable [AddCommGroup B] [Module K B]

/-- The range of a product endomorphism is linearly equivalent to the product
of its two ranges. -/
noncomputable def rangeProdMapLinearEquiv
    (f : Module.End K A) (g : Module.End K B) :
    LinearMap.range (f.prodMap g) ≃ₗ[K]
      LinearMap.range f × LinearMap.range g where
  toFun x := by
    have hx : x.1 ∈ (LinearMap.range f).prod (LinearMap.range g) := by
      rw [← LinearMap.range_prodMap]
      exact x.2
    exact (⟨x.1.1, hx.1⟩, ⟨x.1.2, hx.2⟩)
  map_add' x y := rfl
  map_smul' c x := rfl
  invFun x := by
    refine ⟨(x.1.1, x.2.1), ?_⟩
    rw [LinearMap.range_prodMap]
    exact ⟨x.1.2, x.2.2⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv x := rfl

/-- Taking invariant ranges commutes with product representations. -/
theorem prodMap_commutes
    (tau : Representation K G A) (upsilon : Representation K G B)
    (f : Module.End K A) (g : Module.End K B)
    (hf : ∀ h, (tau h).comp f = f.comp (tau h))
    (hg : ∀ h, (upsilon h).comp g = g.comp (upsilon h)) :
    ∀ h, ((tau.prod upsilon) h).comp (f.prodMap g) =
      (f.prodMap g).comp ((tau.prod upsilon) h) := by
  intro h
  apply LinearMap.ext
  rintro ⟨a, b⟩
  apply Prod.ext
  · exact LinearMap.congr_fun (hf h) a
  · exact LinearMap.congr_fun (hg h) b

/-- Taking invariant ranges commutes with product representations. -/
noncomputable def rangeRepresentationProdEquiv
    (tau : Representation K G A) (upsilon : Representation K G B)
    (f : Module.End K A) (g : Module.End K B)
    (hf : ∀ h, (tau h).comp f = f.comp (tau h))
    (hg : ∀ h, (upsilon h).comp g = g.comp (upsilon h)) :
    (rangeRepresentation (tau.prod upsilon) (f.prodMap g)
      (prodMap_commutes tau upsilon f g hf hg)).Equiv
      ((rangeRepresentation tau f hf).prod
        (rangeRepresentation upsilon g hg)) := by
  apply Representation.Equiv.mk (rangeProdMapLinearEquiv f g)
  intro h
  apply LinearMap.ext
  intro x
  rfl

/-- The character of an invariant range, with its carrier instances pinned
explicitly.  This avoids additive-instance diamonds for locally named
endomorphisms. -/
noncomputable def rangeRepresentationCharacter
    {T : Type} [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    (tau : Representation K G T) (f : Module.End K T)
    (hf : ∀ h, (tau h).comp f = f.comp (tau h)) : G → K :=
  fun h => LinearMap.trace K (LinearMap.range f)
    ((rangeRepresentation tau f hf) h)

/-- Equivariantly equivalent invariant ranges have the same explicitly
pinned range character. -/
theorem rangeRepresentationCharacter_eq_of_equiv
    {T T' : Type}
    [AddCommGroup T] [Module K T] [FiniteDimensional K T]
    [AddCommGroup T'] [Module K T'] [FiniteDimensional K T']
    (tau : Representation K G T) (upsilon : Representation K G T')
    (f : Module.End K T) (g : Module.End K T')
    (hf : ∀ h, (tau h).comp f = f.comp (tau h))
    (hg : ∀ h, (upsilon h).comp g = g.comp (upsilon h))
    (e : (rangeRepresentation tau f hf).Equiv
      (rangeRepresentation upsilon g hg)) :
    rangeRepresentationCharacter tau f hf =
      rangeRepresentationCharacter upsilon g hg := by
  funext h
  let source := rangeRepresentation tau f hf
  let target := rangeRepresentation upsilon g hg
  have hconj :
      e.toLinearEquiv.conj (source h) = target h := by
    apply LinearMap.ext
    intro y
    change e (source h (e.symm y)) = target h y
    simpa using
      Representation.IntertwiningMap.isIntertwining
        source target e.toIntertwiningMap h (e.symm y)
  calc
    LinearMap.trace K (LinearMap.range f) (source h) =
        LinearMap.trace K (LinearMap.range g)
          (e.toLinearEquiv.conj (source h)) :=
      (LinearMap.trace_conj' (source h) e.toLinearEquiv).symm
    _ = LinearMap.trace K (LinearMap.range g) (target h) := by rw [hconj]

/-- The explicitly pinned range character is additive for product
endomorphisms. -/
theorem rangeRepresentationCharacter_prod
    (tau : Representation K G A) (upsilon : Representation K G B)
    (f : Module.End K A) (g : Module.End K B)
    (hf : ∀ h, (tau h).comp f = f.comp (tau h))
    (hg : ∀ h, (upsilon h).comp g = g.comp (upsilon h))
    [FiniteDimensional K A] [FiniteDimensional K B] :
    rangeRepresentationCharacter (tau.prod upsilon) (f.prodMap g)
        (prodMap_commutes tau upsilon f g hf hg) =
      rangeRepresentationCharacter tau f hf +
        rangeRepresentationCharacter upsilon g hg := by
  funext h
  let source :=
    rangeRepresentation (tau.prod upsilon) (f.prodMap g)
      (prodMap_commutes tau upsilon f g hf hg)
  let target :=
    (rangeRepresentation tau f hf).prod
      (rangeRepresentation upsilon g hg)
  let e :=
    rangeRepresentationProdEquiv tau upsilon f g hf hg
  have hconj :
      e.toLinearEquiv.conj (source h) = target h := by
    apply LinearMap.ext
    intro y
    change e (source h (e.symm y)) = target h y
    simpa using
      Representation.IntertwiningMap.isIntertwining
        source target e.toIntertwiningMap h (e.symm y)
  calc
    LinearMap.trace K (LinearMap.range (f.prodMap g)) (source h) =
        LinearMap.trace K
          (LinearMap.range f × LinearMap.range g)
          (e.toLinearEquiv.conj (source h)) :=
      (LinearMap.trace_conj' (source h) e.toLinearEquiv).symm
    _ = LinearMap.trace K
          (LinearMap.range f × LinearMap.range g) (target h) := by rw [hconj]
    _ = LinearMap.trace K (LinearMap.range f)
          ((rangeRepresentation tau f hf) h) +
        LinearMap.trace K (LinearMap.range g)
          ((rangeRepresentation upsilon g hg) h) :=
      LinearMap.trace_prodMap' _ _

end ProductRanges

section IrreducibleRange

variable {G V U : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- On an irreducible target, the character projector has either full range
or zero range, according as that target is or is not equivalent to `rho`. -/
theorem character_complexCharacterRange_irreducible
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (tau : Representation ℂ G U) [Representation.IsIrreducible tau] :
    (rangeRepresentation tau (complexCharacterOperator rho tau)
        (complexCharacterOperator_commutes rho tau)).character =
      Module.finrank ℂ (tau.IntertwiningMap rho) • rho.character := by
  classical
  by_cases hiso : Nonempty (tau.Equiv rho)
  · obtain ⟨e⟩ := hiso
    let q := complexCharacterOperator rho tau
    have hqbij : Function.Bijective q :=
      complexCharacterOperator_bijective_of_equiv rho tau ⟨e⟩
    let inclusion : LinearMap.range q →ₗ[ℂ] U :=
      (LinearMap.range q).subtype
    have hinclusion : Function.Bijective inclusion := by
      constructor
      · exact (LinearMap.range q).injective_subtype
      · intro u
        obtain ⟨x, hx⟩ := hqbij.2 u
        exact ⟨⟨u, ⟨x, hx⟩⟩, rfl⟩
    let erange :
        (rangeRepresentation tau q
          (complexCharacterOperator_commutes rho tau)).Equiv tau := by
      apply Representation.Equiv.mk
        (LinearEquiv.ofBijective inclusion hinclusion)
      intro g
      apply LinearMap.ext
      intro x
      rfl
    have hfin :
        Module.finrank ℂ (tau.IntertwiningMap rho) = 1 := by
      rw [← (intertwiningMapTargetEquiv tau e).finrank_eq]
      exact Representation.IsIrreducible.finrank_intertwiningMap_self tau
    rw [hfin, one_nsmul]
    exact (Representation.char_iso erange).trans
      (Representation.char_iso e)
  · letI : IsEmpty (tau.Equiv rho) :=
      ⟨fun e => hiso ⟨e⟩⟩
    have hfin :
        Module.finrank ℂ (tau.IntertwiningMap rho) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hfin, zero_nsmul]
    let q := complexCharacterOperator rho tau
    have hq : q = 0 :=
      complexCharacterOperator_eq_zero_of_not_equiv rho tau hiso
    have hrange : LinearMap.range q = ⊥ := by
      rw [hq, LinearMap.range_zero]
    letI : Subsingleton (LinearMap.range q) :=
      Submodule.subsingleton_iff_eq_bot.mpr hrange
    funext g
    change LinearMap.trace ℂ (LinearMap.range q)
      ((rangeRepresentation tau q
        (complexCharacterOperator_commutes rho tau)) g) = 0
    rw [show
      (rangeRepresentation tau q
        (complexCharacterOperator_commutes rho tau)) g = 0 from
          Subsingleton.elim _ _]
    exact LinearMap.map_zero (LinearMap.trace ℂ (LinearMap.range q))

end IrreducibleRange

section GeneralRange

open scoped MonoidAlgebra

variable {G V U : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The range of the irreducible character projector on an arbitrary
semisimple complex representation has character equal to the multiplicity of
`rho` times the character of `rho`. -/
theorem character_complexCharacterRange
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (tau : Representation ℂ G U) :
    (rangeRepresentation tau (complexCharacterOperator rho tau)
        (complexCharacterOperator_commutes rho tau)).character =
      Module.finrank ℂ (tau.IntertwiningMap rho) • rho.character := by
  classical
  induction hUdim : Module.finrank ℂ U using Nat.strong_induction_on
      generalizing U with
  | ind n ih =>
      by_cases hn : n = 0
      · have hUzero : Module.finrank ℂ U = 0 := hUdim.trans hn
        letI : Subsingleton U := Module.finrank_zero_iff.mp hUzero
        letI : Subsingleton (tau.IntertwiningMap rho) :=
          ⟨fun f g => by
            apply Representation.IntertwiningMap.ext
            apply LinearMap.ext
            intro x
            rw [show x = 0 from Subsingleton.elim _ _]
            simp⟩
        have hhom :
            Module.finrank ℂ (tau.IntertwiningMap rho) = 0 :=
          Module.finrank_zero_of_subsingleton
        rw [hhom, zero_nsmul]
        let q := complexCharacterOperator rho tau
        letI : Subsingleton (LinearMap.range q) := inferInstance
        funext g
        change LinearMap.trace ℂ (LinearMap.range q)
          ((rangeRepresentation tau q
            (complexCharacterOperator_commutes rho tau)) g) = 0
        rw [show
          (rangeRepresentation tau q
            (complexCharacterOperator_commutes rho tau)) g = 0 from
              Subsingleton.elim _ _]
        exact LinearMap.map_zero (LinearMap.trace ℂ (LinearMap.range q))
      · have hUpos : 0 < Module.finrank ℂ U := by
          rw [hUdim]
          omega
        letI : Nontrivial U := Module.finrank_pos_iff.mp hUpos
        letI : NeZero (Nat.card G : ℂ) :=
          ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        letI : tau.IsSemisimpleRepresentation := by infer_instance
        letI : IsSemisimpleModule ℂ[G] tau.asModule :=
          (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule
            tau).mp inferInstance
        letI : Nontrivial tau.asModule :=
          tau.asModuleEquiv.toEquiv.nontrivial
        obtain ⟨S, hS⟩ :=
          IsSemisimpleModule.exists_simple_submodule ℂ[G] tau.asModule
        letI : IsSimpleModule ℂ[G] S := hS
        let eta : Representation ℂ G S := Representation.ofModule' S
        letI : eta.IsIrreducible := by
          rw [Representation.irreducible_iff_isSimpleModule_asModule]
          let e : eta.asModule ≃ₗ[ℂ[G]] S :=
            { toFun := eta.asModuleEquiv
              invFun := eta.asModuleEquiv.symm
              left_inv := eta.asModuleEquiv.symm_apply_apply
              right_inv := eta.asModuleEquiv.apply_symm_apply
              map_add' := eta.asModuleEquiv.map_add
              map_smul' := by
                intro r x
                rw [eta.asModuleEquiv_map_smul]
                change eta.asAlgebraHom r (eta.asModuleEquiv x) =
                  r • eta.asModuleEquiv x
                simp [eta, Representation.asAlgebraHom,
                  Representation.ofModule'] }
          exact IsSimpleModule.congr e
        letI : Nontrivial S := IsSimpleModule.nontrivial ℂ[G] S
        let incl : Representation.IntertwiningMap eta tau :=
          { toLinearMap :=
              tau.asModuleEquiv.toLinearMap.comp
                (S.subtype.restrictScalars ℂ)
            isIntertwining' g := by
              ext v
              change tau.asModuleEquiv (S.subtype (eta g v)) =
                tau g (tau.asModuleEquiv (S.subtype v))
              change tau.asModuleEquiv
                (S.subtype ((MonoidAlgebra.of ℂ G g) • v)) = _
              rw [S.subtype.map_smul, tau.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_of] }
        have hincl_injective : Function.Injective incl := by
          intro x y hxy
          apply S.injective_subtype
          apply tau.asModuleEquiv.injective
          simpa [incl] using hxy
        letI : FiniteDimensional ℂ S :=
          FiniteDimensional.of_injective incl.toLinearMap hincl_injective
        obtain ⟨RT, hRT⟩ := exists_isCompl incl.range
        let etaRangeEquiv : eta.Equiv incl.range.toRepresentation :=
          Representation.IntertwiningMap.equivRange incl hincl_injective
        let eProd : (eta.prod RT.toRepresentation).Equiv tau :=
          (prodRepresentationEquiv etaRangeEquiv
            (Representation.Equiv.refl RT.toRepresentation)).trans
              (Subrepresentation.prodEquivOfIsCompl incl.range RT hRT)
        have hdimRange :
            Module.finrank ℂ S =
              Module.finrank ℂ incl.range.toSubmodule :=
          etaRangeEquiv.toLinearEquiv.finrank_eq
        have hdimTau :
            Module.finrank ℂ incl.range.toSubmodule +
                Module.finrank ℂ RT.toSubmodule =
              Module.finrank ℂ U :=
          Subrepresentation.finrank_add_finrank_eq incl.range RT hRT
        have hmeasure : Module.finrank ℂ RT.toSubmodule < n := by
          have hSpos : 0 < Module.finrank ℂ S :=
            Module.finrank_pos_iff.mpr inferInstance
          omega
        have hcharRT :=
          ih (Module.finrank ℂ RT.toSubmodule) hmeasure
            RT.toRepresentation rfl
        have hcharEta :=
          character_complexCharacterRange_irreducible rho eta
        let qEta := complexCharacterOperator rho eta
        let qRT := complexCharacterOperator rho RT.toRepresentation
        let qProd := qEta.prodMap qRT
        let qTau := complexCharacterOperator rho tau
        have hqProd :
            complexCharacterOperator rho (eta.prod RT.toRepresentation) =
              qProd := by
          apply LinearMap.ext
          intro x
          exact complexCharacterOperator_prod_apply
            rho eta RT.toRepresentation x
        have hqProdComm :
            ∀ g, ((eta.prod RT.toRepresentation) g).comp qProd =
              qProd.comp ((eta.prod RT.toRepresentation) g) :=
          prodMap_commutes eta RT.toRepresentation qEta qRT
            (complexCharacterOperator_commutes rho eta)
            (complexCharacterOperator_commutes rho RT.toRepresentation)
        have hcharEta' := hcharEta
        change rangeRepresentationCharacter eta qEta _ =
          Module.finrank ℂ (eta.IntertwiningMap rho) •
            rho.character at hcharEta'
        have hcharRT' := hcharRT
        change rangeRepresentationCharacter RT.toRepresentation qRT _ =
          Module.finrank ℂ (RT.toRepresentation.IntertwiningMap rho) •
            rho.character at hcharRT'
        have hcharProd :
            rangeRepresentationCharacter
                (eta.prod RT.toRepresentation) qProd hqProdComm =
              Module.finrank ℂ (eta.IntertwiningMap rho) • rho.character +
                Module.finrank ℂ
                  (RT.toRepresentation.IntertwiningMap rho) •
                    rho.character := by
          calc
            rangeRepresentationCharacter
                (eta.prod RT.toRepresentation) qProd hqProdComm =
              rangeRepresentationCharacter eta qEta
                  (complexCharacterOperator_commutes rho eta) +
                rangeRepresentationCharacter RT.toRepresentation qRT
                  (complexCharacterOperator_commutes rho
                    RT.toRepresentation) :=
              rangeRepresentationCharacter_prod
                eta RT.toRepresentation qEta qRT
                  (complexCharacterOperator_commutes rho eta)
                  (complexCharacterOperator_commutes rho
                    RT.toRepresentation)
            _ = _ := by rw [hcharEta', hcharRT']
        let erangeTau :
            (rangeRepresentation (eta.prod RT.toRepresentation) qProd
                hqProdComm).Equiv
              (rangeRepresentation tau qTau
                (complexCharacterOperator_commutes rho tau)) :=
          rangeRepresentationEquivOfEquiv
            (eta.prod RT.toRepresentation) tau qProd qTau
            hqProdComm
            (complexCharacterOperator_commutes rho tau)
            eProd (fun x => by
              rw [← hqProd]
              exact complexCharacterOperator_equiv_apply rho
                (eta.prod RT.toRepresentation) tau eProd x)
        have hcharTransport :=
          rangeRepresentationCharacter_eq_of_equiv
            (eta.prod RT.toRepresentation) tau qProd qTau hqProdComm
              (complexCharacterOperator_commutes rho tau) erangeTau
        have hfinProd :
            Module.finrank ℂ
                ((eta.prod RT.toRepresentation).IntertwiningMap rho) =
              Module.finrank ℂ (eta.IntertwiningMap rho) +
                Module.finrank ℂ
                  (RT.toRepresentation.IntertwiningMap rho) := by
          rw [LinearEquiv.finrank_eq
            (intertwiningMapSourceProdEquiv eta RT.toRepresentation rho),
            Module.finrank_prod]
        have hfinEquiv :
            Module.finrank ℂ (tau.IntertwiningMap rho) =
              Module.finrank ℂ
                ((eta.prod RT.toRepresentation).IntertwiningMap rho) :=
          (intertwiningMapSourceEquiv rho eProd).finrank_eq.symm
        change rangeRepresentationCharacter tau qTau _ =
          Module.finrank ℂ (tau.IntertwiningMap rho) • rho.character
        calc
          rangeRepresentationCharacter tau qTau _ =
              rangeRepresentationCharacter
                (eta.prod RT.toRepresentation) qProd _ :=
            hcharTransport.symm
          _ = Module.finrank ℂ (eta.IntertwiningMap rho) • rho.character +
                Module.finrank ℂ
                  (RT.toRepresentation.IntertwiningMap rho) •
                    rho.character := hcharProd
          _ = (Module.finrank ℂ (eta.IntertwiningMap rho) +
                Module.finrank ℂ
                  (RT.toRepresentation.IntertwiningMap rho)) •
                    rho.character := (add_nsmul _ _ _).symm
          _ = Module.finrank ℂ
                ((eta.prod RT.toRepresentation).IntertwiningMap rho) •
                  rho.character := by rw [hfinProd]
          _ = Module.finrank ℂ (tau.IntertwiningMap rho) •
                rho.character := by rw [hfinEquiv]

end GeneralRange

section IsotypicMultiplicityDescent

variable {G V U : Type} [Group G] [Fintype G]
variable [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The `rho`-isotypic part of a descended representation is itself realized
by a descended representation, including its full multiplicity. -/
theorem isDescendedCharacter_isotypicMultiplicity
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (tau : Representation ℂ G U)
    (htau : Descends (cyclotomicEmbedding G) tau) :
    IsDescendedCharacter
      (Module.finrank ℂ (tau.IntertwiningMap rho) • rho.character) := by
  classical
  rcases htau with
    ⟨W, instAddW, instModuleW, sigma, e, he⟩
  letI : AddCommGroup W := instAddW
  letI : Module (CyclotomicField (Monoid.exponent G) ℚ) W :=
    instModuleW
  let fieldMap := cyclotomicEmbedding G
  letI : Algebra (CyclotomicField (Monoid.exponent G) ℚ) ℂ :=
    fieldMap.toAlgebra
  let tauBase :=
    baseChangeRepresentation
      (K := CyclotomicField (Monoid.exponent G) ℚ) (L := ℂ) sigma
  let eRep : tauBase.Equiv tau :=
    Representation.Equiv.mk e fun g => by
      ext x
      exact he g x
  let p := cyclotomicCharacterOperator rho sigma
  let hp := cyclotomicCharacterOperator_commutes rho sigma
  let pL := p.baseChange ℂ
  let q := complexCharacterOperator rho tau
  let hq := complexCharacterOperator_commutes rho tau
  have hpL :
      ∀ g, (tauBase g).comp pL = pL.comp (tauBase g) := by
    intro g
    simpa only [tauBase, pL, baseChangeRepresentation_apply,
      LinearMap.baseChange_comp] using
      congrArg
        (fun f :
          Module.End (CyclotomicField (Monoid.exponent G) ℚ) W =>
            f.baseChange ℂ)
        (hp g)
  have hbase :
      pL = complexCharacterOperator rho tauBase := by
    exact cyclotomicCharacterOperator_baseChange rho sigma
  have heop : ∀ x, e (pL x) = q (e x) := by
    intro x
    rw [hbase]
    exact complexCharacterOperator_equiv_apply
      rho tauBase tau eRep x
  let erange :
      (baseChangeRangeRepresentation (L := ℂ) sigma p hp).Equiv
        (rangeRepresentation tau q hq) := by
    apply Representation.Equiv.mk
      (rangeLinearEquivOfEquiv pL q e heop)
    intro g
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun
      (eRep.toIntertwiningMap.isIntertwining' g) x.1
  have hdescRange :
      Descends fieldMap
        (baseChangeRangeRepresentation (L := ℂ) sigma p hp) :=
    baseChangeRangeRepresentation_descends fieldMap sigma p hp
  have hdescTarget :
      Descends fieldMap (rangeRepresentation tau q hq) :=
    Descends.of_equiv fieldMap
      (baseChangeRangeRepresentation (L := ℂ) sigma p hp)
      (rangeRepresentation tau q hq) erange.toLinearEquiv
      (fun g x =>
        LinearMap.congr_fun
          (erange.toIntertwiningMap.isIntertwining' g) x)
      hdescRange
  refine ⟨LinearMap.range q, inferInstance, inferInstance, inferInstance,
    rangeRepresentation tau q hq, hdescTarget, ?_⟩
  exact character_complexCharacterRange rho tau

/-- Every monomial Brauer atom realizes its full `rho`-multiplicity by a
descended isotypic representation. -/
theorem BrauerAtom.isDescendedCharacter_multiplicity
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (a : BrauerAtom G) :
    IsDescendedCharacter
      (brauerMultiplicity rho a • rho.character) := by
  exact isDescendedCharacter_isotypicMultiplicity
    rho a.representation a.descends

/-- Gcd one for the monomial multiplicities is sufficient for cyclotomic
descent; the required isotypic blocks are supplied automatically by the
monomial representations themselves. -/
theorem irreducible_descends_of_brauerMultiplicityGCD_eq_one
    (rho : Representation ℂ G V) [Representation.IsIrreducible rho]
    (hgcd : brauerMultiplicityGCD rho = 1) :
    Descends (cyclotomicEmbedding G) rho :=
  Descends.of_brauerMultiplicityGCD_eq_one rho hgcd
    (BrauerAtom.isDescendedCharacter_multiplicity rho)

end IsotypicMultiplicityDescent

end

end Submission.Helpers
