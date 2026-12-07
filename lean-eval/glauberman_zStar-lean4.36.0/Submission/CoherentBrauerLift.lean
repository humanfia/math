import Submission.BrauerLiftBase
import Mathlib.Order.KonigLemma

namespace Submission

def rootsOfUnityInclusion
    {K : Type*} [CommMonoid K] {m n : ℕ} (hmn : m ∣ n) :
    rootsOfUnity m K →* rootsOfUnity n K :=
  Subgroup.inclusion (rootsOfUnity_le_of_dvd hmn)

private noncomputable def restrictRootsEquiv
    {m n : ℕ} (hmn : m ∣ n)
    (e : rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ) :
    rootsOfUnity m BrauerField ≃* rootsOfUnity m ℂ where
  toFun ζ := ⟨e (rootsOfUnityInclusion hmn ζ), by
    apply (mem_rootsOfUnity m _).mpr
    have hζ : (rootsOfUnityInclusion hmn ζ) ^ m = 1 := by
      apply Subtype.ext
      exact ζ.prop
    simpa only [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one] using
      congrArg Subtype.val (congrArg e hζ)⟩
  invFun ζ := ⟨e.symm (rootsOfUnityInclusion hmn ζ), by
    apply (mem_rootsOfUnity m _).mpr
    have hζ : (rootsOfUnityInclusion hmn ζ) ^ m = 1 := by
      apply Subtype.ext
      exact ζ.prop
    simpa only [map_pow, map_one, Subgroup.coe_pow, Subgroup.coe_one] using
      congrArg Subtype.val (congrArg e.symm hζ)⟩
  left_inv ζ := by
    apply Subtype.ext
    exact congrArg
      (fun x : rootsOfUnity n BrauerField ↦ (x : BrauerFieldˣ))
      (e.symm_apply_apply (rootsOfUnityInclusion hmn ζ))
  right_inv ζ := by
    apply Subtype.ext
    exact congrArg (fun x : rootsOfUnity n ℂ ↦ (x : ℂˣ))
      (e.apply_symm_apply (rootsOfUnityInclusion hmn ζ))
  map_mul' ζ η := by
    apply Subtype.ext
    simp

@[simp]
private theorem restrictRootsEquiv_apply_coe
    {m n : ℕ} (hmn : m ∣ n)
    (e : rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ)
    (ζ : rootsOfUnity m BrauerField) :
    ((restrictRootsEquiv hmn e ζ : rootsOfUnity m ℂ) : ℂˣ) =
      (e (rootsOfUnityInclusion hmn ζ) : rootsOfUnity n ℂ) :=
  rfl

private theorem restrictRootsEquiv_refl
    {n : ℕ} (e : rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ) :
    restrictRootsEquiv (dvd_refl n) e = e := by
  ext ζ
  rfl

private theorem restrictRootsEquiv_trans
    {l m n : ℕ} (hlm : l ∣ m) (hmn : m ∣ n)
    (e : rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ) :
    restrictRootsEquiv hlm (restrictRootsEquiv hmn e) =
      restrictRootsEquiv (hlm.trans hmn) e := by
  ext ζ
  rfl

private theorem restrictRootsEquiv_compatible
    {l m n : ℕ} (hlm : l ∣ m) (hmn : m ∣ n)
    (e : rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ)
    (ζ : rootsOfUnity l BrauerField) :
    rootsOfUnityInclusion hlm
        (restrictRootsEquiv (hlm.trans hmn) e ζ) =
      restrictRootsEquiv hmn e (rootsOfUnityInclusion hlm ζ) := by
  rfl

private def oddRootModulus (i : ℕ) : ℕ :=
  ordCompl[2] (i + 1).factorial

private theorem odd_oddRootModulus (i : ℕ) : Odd (oddRootModulus i) := by
  rw [← Nat.coprime_two_left]
  exact Nat.coprime_ordCompl Nat.prime_two (Nat.factorial_ne_zero (i + 1))

private theorem oddRootModulus_dvd_of_le {i j : ℕ} (hij : i ≤ j) :
    oddRootModulus i ∣ oddRootModulus j := by
  apply Nat.ordCompl_dvd_ordCompl_of_dvd
  exact Nat.factorial_dvd_factorial (Nat.add_le_add_right hij 1)

private theorem odd_dvd_oddRootModulus (n : ℕ) (hn : Odd n) :
    n ∣ oddRootModulus n := by
  apply Nat.dvd_ordCompl_of_dvd_not_dvd
  · exact Nat.dvd_factorial (Odd.pos hn) (Nat.le_add_right n 1)
  · exact hn.not_two_dvd_nat

private abbrev RootEquivAt (i : ℕ) :=
  rootsOfUnity (oddRootModulus i) BrauerField ≃*
    rootsOfUnity (oddRootModulus i) ℂ

private noncomputable def rootEquivProjection
    {i j : ℕ} (hij : i ≤ j) : RootEquivAt j → RootEquivAt i :=
  restrictRootsEquiv (oddRootModulus_dvd_of_le hij)

private theorem rootEquivProjection_refl
    {i : ℕ} (e : RootEquivAt i) :
    rootEquivProjection (i := i) (j := i) le_rfl e = e :=
  restrictRootsEquiv_refl e

private theorem rootEquivProjection_trans
    {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (e : RootEquivAt k) :
    rootEquivProjection hij (rootEquivProjection hjk e) =
      rootEquivProjection (hij.trans hjk) e := by
  exact restrictRootsEquiv_trans
    (oddRootModulus_dvd_of_le hij)
    (oddRootModulus_dvd_of_le hjk) e

private noncomputable instance rootEquivAtNonempty (i : ℕ) :
    Nonempty (RootEquivAt i) :=
  exists_oddRootsEquiv (oddRootModulus i) (odd_oddRootModulus i)

private noncomputable instance rootEquivAtFinite (i : ℕ) :
    Finite (RootEquivAt i) := by
  letI : NeZero (oddRootModulus i) :=
    ⟨(Odd.pos (odd_oddRootModulus i)).ne'⟩
  letI : Fintype (rootsOfUnity (oddRootModulus i) BrauerField) :=
    Fintype.ofFinite _
  letI : Fintype (rootsOfUnity (oddRootModulus i) ℂ) :=
    Fintype.ofFinite _
  letI : DecidableEq (rootsOfUnity (oddRootModulus i) BrauerField) :=
    Classical.decEq _
  letI : DecidableEq (rootsOfUnity (oddRootModulus i) ℂ) :=
    Classical.decEq _
  exact Finite.of_fintype _

private theorem exists_coherentRootEquivSequence :
    ∃ f : (i : ℕ) → RootEquivAt i,
      ∀ ⦃i j : ℕ⦄ (hij : i ≤ j), rootEquivProjection hij (f j) = f i := by
  exact exists_seq_forall_proj_of_forall_finite
    (π := fun hij ↦ rootEquivProjection hij)
    (fun {i} (e : RootEquivAt i) ↦ rootEquivProjection_refl e)
    (fun {i j k} hij hjk (e : RootEquivAt k) ↦
      rootEquivProjection_trans (i := i) (j := j) hij hjk e)
    (fun _ _ ↦ Set.toFinite _)

private noncomputable def coherentRootEquivSequence :
    (i : ℕ) → RootEquivAt i :=
  Classical.choose exists_coherentRootEquivSequence

private theorem coherentRootEquivSequence_compatible
    {i j : ℕ} (hij : i ≤ j) :
    rootEquivProjection hij (coherentRootEquivSequence j) =
      coherentRootEquivSequence i :=
  Classical.choose_spec exists_coherentRootEquivSequence hij

structure CoherentOddRootsEquiv where
  equiv : ∀ n : ℕ, Odd n →
    rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ
  compatible : ∀ {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hmn : m ∣ n) (ζ : rootsOfUnity m BrauerField),
    rootsOfUnityInclusion hmn (equiv m hm ζ) =
      equiv n hn (rootsOfUnityInclusion hmn ζ)

private noncomputable def coherentOddRootsEquiv : CoherentOddRootsEquiv where
  equiv n hn :=
    restrictRootsEquiv (odd_dvd_oddRootModulus n hn)
      (coherentRootEquivSequence n)
  compatible := by
    intro m n hm hn hmn ζ
    have hmn_le : m ≤ n := Nat.le_of_dvd (Odd.pos hn) hmn
    have hsequence := coherentRootEquivSequence_compatible hmn_le
    have hequiv :
        restrictRootsEquiv (odd_dvd_oddRootModulus m hm)
            (coherentRootEquivSequence m) =
          restrictRootsEquiv
            (hmn.trans (odd_dvd_oddRootModulus n hn))
            (coherentRootEquivSequence n) := by
      rw [← hsequence]
      exact restrictRootsEquiv_trans
        (odd_dvd_oddRootModulus m hm)
        (oddRootModulus_dvd_of_le hmn_le)
        (coherentRootEquivSequence n)
    rw [hequiv]
    exact restrictRootsEquiv_compatible hmn
      (odd_dvd_oddRootModulus n hn) (coherentRootEquivSequence n) ζ

theorem exists_coherentOddRootsEquiv : Nonempty CoherentOddRootsEquiv :=
  ⟨coherentOddRootsEquiv⟩

namespace CoherentOddRootsEquiv

noncomputable def lift (L : CoherentOddRootsEquiv) (n : ℕ) (hn : Odd n) :
    rootsOfUnity n BrauerField →* ℂˣ :=
  (rootsOfUnity n ℂ).subtype.comp (L.equiv n hn).toMonoidHom

theorem lift_injective (L : CoherentOddRootsEquiv) (n : ℕ) (hn : Odd n) :
    Function.Injective (L.lift n hn) :=
  (rootsOfUnity n ℂ).subtype_injective.comp (L.equiv n hn).injective

@[simp]
theorem lift_one (L : CoherentOddRootsEquiv) (n : ℕ) (hn : Odd n) :
    L.lift n hn 1 = 1 :=
  map_one (L.lift n hn)

theorem lift_mul (L : CoherentOddRootsEquiv) (n : ℕ) (hn : Odd n)
    (ζ η : rootsOfUnity n BrauerField) :
    L.lift n hn (ζ * η) = L.lift n hn ζ * L.lift n hn η :=
  map_mul (L.lift n hn) ζ η

theorem lift_compatible (L : CoherentOddRootsEquiv)
    {m n : ℕ} (hm : Odd m) (hn : Odd n) (hmn : m ∣ n)
    (ζ : rootsOfUnity m BrauerField) :
    L.lift m hm ζ = L.lift n hn (rootsOfUnityInclusion hmn ζ) := by
  change ((L.equiv m hm ζ : rootsOfUnity m ℂ) : ℂˣ) =
    ((L.equiv n hn (rootsOfUnityInclusion hmn ζ) :
      rootsOfUnity n ℂ) : ℂˣ)
  exact congrArg Subtype.val (L.compatible hm hn hmn ζ)

end CoherentOddRootsEquiv

end Submission
