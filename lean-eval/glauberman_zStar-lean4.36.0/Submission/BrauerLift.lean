import Submission.ComplexWittEmbedding

namespace Submission

private noncomputable def chosenCoherentOddRootsEquiv : CoherentOddRootsEquiv :=
  coherentWittOddRootsEquiv

noncomputable def oddRootsEquiv (n : ℕ) (hn : Odd n) :
    rootsOfUnity n BrauerField ≃* rootsOfUnity n ℂ :=
  chosenCoherentOddRootsEquiv.equiv n hn

theorem oddRootsEquiv_compatible {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hmn : m ∣ n) (ζ : rootsOfUnity m BrauerField) :
    rootsOfUnityInclusion hmn (oddRootsEquiv m hm ζ) =
      oddRootsEquiv n hn (rootsOfUnityInclusion hmn ζ) :=
  chosenCoherentOddRootsEquiv.compatible hm hn hmn ζ

theorem oddRootsEquiv_injective (n : ℕ) (hn : Odd n) :
    Function.Injective (oddRootsEquiv n hn) :=
  (oddRootsEquiv n hn).injective

noncomputable def brauerLift (n : ℕ) (hn : Odd n) :
    rootsOfUnity n BrauerField →* ℂˣ :=
  (rootsOfUnity n ℂ).subtype.comp (oddRootsEquiv n hn).toMonoidHom

theorem brauerLift_injective (n : ℕ) (hn : Odd n) :
    Function.Injective (brauerLift n hn) :=
  (rootsOfUnity n ℂ).subtype_injective.comp (oddRootsEquiv n hn).injective

@[simp]
theorem brauerLift_one (n : ℕ) (hn : Odd n) : brauerLift n hn 1 = 1 :=
  map_one (brauerLift n hn)

theorem brauerLift_mul (n : ℕ) (hn : Odd n) (ζ η : rootsOfUnity n BrauerField) :
    brauerLift n hn (ζ * η) = brauerLift n hn ζ * brauerLift n hn η :=
  map_mul (brauerLift n hn) ζ η

theorem brauerLift_compatible {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (hmn : m ∣ n) (ζ : rootsOfUnity m BrauerField) :
    brauerLift m hm ζ = brauerLift n hn (rootsOfUnityInclusion hmn ζ) :=
  chosenCoherentOddRootsEquiv.lift_compatible hm hn hmn ζ

theorem brauerLift_eq_wittRootLift (n : ℕ) (hn : Odd n)
    (ζ : rootsOfUnity n BrauerField) :
    brauerLift n hn ζ = brauerWittRootLift n ζ :=
  rfl

abbrev OddOrder := {n : ℕ // Odd n}

noncomputable def brauerLiftOdd (n : OddOrder) :
    rootsOfUnity n.1 BrauerField →* ℂˣ :=
  brauerLift n.1 n.2

end Submission
