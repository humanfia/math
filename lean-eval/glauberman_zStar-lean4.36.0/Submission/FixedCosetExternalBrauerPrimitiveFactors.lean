import Submission.FixedCosetExternalBrauerBlockSupport

namespace Submission

noncomputable section

noncomputable def centralIdempotentRightIdeal
    {G : Type*} [Group G]
    (e : MonoidAlgebra BrauerField G) :
    Submodule BrauerField (MonoidAlgebra BrauerField G) :=
  LinearMap.range (LinearMap.mulRight BrauerField e)

theorem centralIdempotentRightIdeal_lt_of_subidempotent
    {G : Type*} [Group G]
    {e f : MonoidAlgebra BrauerField G}
    (hf : IsIdempotentElem f)
    (hfe : f * e = f) (hef : e * f = f) (hne : f ≠ e) :
    centralIdempotentRightIdeal f < centralIdempotentRightIdeal e := by
  have hle : centralIdempotentRightIdeal f ≤
      centralIdempotentRightIdeal e := by
    rintro y ⟨x, rfl⟩
    refine ⟨x * f, ?_⟩
    change (x * f) * e = x * f
    rw [mul_assoc, hfe]
  apply lt_of_le_of_ne hle
  intro heq
  apply hne
  have he_mem : e ∈ centralIdempotentRightIdeal e := by
    refine ⟨1, ?_⟩
    simp
  have he_mem_f : e ∈ centralIdempotentRightIdeal f := heq.symm ▸ he_mem
  obtain ⟨x, hx⟩ := he_mem_f
  change x * f = e at hx
  calc
    f = e * f := hef.symm
    _ = (x * f) * f := by rw [hx]
    _ = x * (f * f) := by rw [mul_assoc]
    _ = x * f := by rw [hf.eq]
    _ = e := hx

theorem exists_primitiveCentralIdempotent_mul_eq_self
    {G : Type*} [Group G] [Finite G]
    (e : MonoidAlgebra BrauerField G)
    (heidem : IsIdempotentElem e)
    (hecentral : ∀ z, e * z = z * e) (hene : e ≠ 0) :
    ∃ f : MonoidAlgebra BrauerField G,
      IsPrimitiveCentralIdempotent f ∧ f * e = f := by
  classical
  let rankRightIdeal (f : MonoidAlgebra BrauerField G) : ℕ :=
    Module.finrank BrauerField (centralIdempotentRightIdeal f)
  let IsNonzeroCentralSubidempotent
      (f : MonoidAlgebra BrauerField G) : Prop :=
    IsIdempotentElem f ∧ (∀ z, f * z = z * f) ∧ f ≠ 0 ∧ f * e = f
  have hexists : ∃ n : ℕ, ∃ f : MonoidAlgebra BrauerField G,
      IsNonzeroCentralSubidempotent f ∧ rankRightIdeal f = n := by
    exact ⟨rankRightIdeal e, e, ⟨heidem, hecentral, hene, heidem.eq⟩, rfl⟩
  obtain ⟨f, hf, hfrank⟩ := Nat.find_spec hexists
  rcases hf with ⟨hfidem, hfcentral, hfne, hfe⟩
  have hminimal {d : MonoidAlgebra BrauerField G}
      (hd : IsNonzeroCentralSubidempotent d) :
      rankRightIdeal f ≤ rankRightIdeal d := by
    calc
      rankRightIdeal f = Nat.find hexists := hfrank
      _ ≤ rankRightIdeal d :=
        Nat.find_min' hexists ⟨d, hd, rfl⟩
  refine ⟨f, ⟨hfidem, hfcentral, hfne, ?_⟩, hfe⟩
  intro d hdidem hdcentral hdf
  by_cases hdzero : d = 0
  · exact Or.inl hdzero
  by_cases hdfeq : d = f
  · exact Or.inr hdfeq
  have hde : d * e = d := by
    calc
      d * e = (d * f) * e := congrArg (· * e) hdf.symm
      _ = d * (f * e) := mul_assoc _ _ _
      _ = d * f := by rw [hfe]
      _ = d := hdf
  have hfd : f * d = d := by
    calc
      f * d = d * f := (hdcentral f).symm
      _ = d := hdf
  have hlt := centralIdempotentRightIdeal_lt_of_subidempotent
    hdidem hdf hfd hdfeq
  have hfinranklt : rankRightIdeal d < rankRightIdeal f :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hmin := hminimal ⟨hdidem, hdcentral, hdzero, hde⟩
  omega

theorem factorOrbitLargerCentralizerTraceTerm_isIdempotent
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G))) :
    IsIdempotentElem
      (factorOrbitLargerCentralizerTraceTerm Q hQ B x q) := by
  have horbit := brauerImageFactorOrbitSum_isIdempotent Q hQ B x
  have hconjugated : IsIdempotentElem
      (fixedNormalizerCosetConjugatedFactorOrbitSum Q hQ B x q) :=
    horbit.map (fixedNormalizerCosetCentralizerGroupAlgebraConjugation Q q)
  have hfixed : IsIdempotentElem
      (fixedNormalizerCosetConjugatedFactorOrbitFixed Q hQ B x q) := by
    apply Subtype.ext
    exact hconjugated.eq
  have hmapped := hfixed.map
    (fixedNormalizerCosetExternalBrauerHomomorphism Q hQ q)
  rw [fixedNormalizerCosetExternalBrauerHomomorphism_conjugatedFactorOrbitFixed]
    at hmapped
  exact hmapped

theorem exists_largerTraceTerm_brauerImagePrimitiveFactor
    {G : Type} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 2 Q) (B : BrauerBlock G)
    (x : BrauerImagePrimitiveFactor Q hQ B)
    (q : MulAction.fixedPoints Q
      (G ⧸ Subgroup.normalizer (Q : Set G)))
    (hS : IsPGroup 2 (fixedNormalizerCosetTraceSupportTwoSubgroup Q q))
    (hne : factorOrbitLargerCentralizerTraceTerm Q hQ B x q ≠ 0) :
    ∃ y : BrauerImagePrimitiveFactor
        (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS B,
      y.1 * factorOrbitLargerCentralizerTraceTerm Q hQ B x q = y.1 := by
  let term := factorOrbitLargerCentralizerTraceTerm Q hQ B x q
  let image := brauerHomomorphism
    (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) hS
    (blockIdempotentFixed
      (fixedNormalizerCosetTraceSupportTwoSubgroup Q q) B)
  have htermIdempotent : IsIdempotentElem term :=
    factorOrbitLargerCentralizerTraceTerm_isIdempotent Q hQ B x q
  have htermCentral : ∀ z, term * z = z * term := by
    intro z
    exact (Subalgebra.mem_center_iff.mp
      (factorOrbitLargerCentralizerTraceTerm_mem_center Q hQ B x q) z).symm
  obtain ⟨f, hf, hfterm⟩ :=
    exists_primitiveCentralIdempotent_mul_eq_self
      term htermIdempotent htermCentral hne
  have himageTerm : image * term = term :=
    brauerImage_mul_factorOrbitLargerCentralizerTraceTerm Q hQ B x q hS
  have htermImage : term * image = term :=
    (htermCentral image).trans himageTerm
  have himageF : image * f = f := by
    calc
      image * f = f * image := (hf.2.1 image).symm
      _ = (f * term) * image := by rw [hfterm]
      _ = f * (term * image) := mul_assoc _ _ _
      _ = f * term := by rw [htermImage]
      _ = f := hfterm
  refine ⟨⟨f, hf, ?_⟩, hfterm⟩
  rw [himageF]
  exact hf.2.2.1

end

end Submission
