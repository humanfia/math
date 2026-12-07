import Submission.SphereDegreeHom

noncomputable section

namespace Submission.SphereBijective

open Submission.SphereDegreeIntegral
open Submission.SphereFineApprox
open Submission.SphereRegularApprox

variable {m : ℕ}

local instance : Nonempty (Fin (m + 1)) :=
  ⟨⟨0, Nat.zero_lt_succ m⟩⟩

abbrev CanonicalGroup (m : ℕ) :=
  HomotopyGroup.Pi (m + 1) (UnitSphere m)
    (SphereGenerator.canonicalBasepoint m)

private def loopClass
    (r : GenLoop (Fin (m + 1)) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m)) :
    HomotopyGroup.Pi (m + 1) (UnitSphere m)
      (SphereGenerator.canonicalBasepoint m) :=
  Quotient.mk' r

theorem classDegree_mul (g h : CanonicalGroup m) :
    SphereDegreeInvariant.classDegree (g * h) =
      SphereDegreeInvariant.classDegree g +
        SphereDegreeInvariant.classDegree h := by
  induction g using Quotient.inductionOn with
  | _ p =>
      induction h using Quotient.inductionOn with
      | _ q =>
          let a := chosenApproximation p
          let b := chosenApproximation q
          let j := SphereDegreeMul.joinedGenLoop a b
          have hj :
              loopClass j = loopClass p * loopClass q :=
            SphereDegreeMul.joinedGenLoop_class a b
          have ht :
              loopClass j =
                loopClass (SphereDegreeHom.transitionGenLoop j) :=
            Quotient.sound (SphereDegreeHom.homotopic_transition j)
          calc
            SphereDegreeInvariant.classDegree
                  (loopClass p * loopClass q) =
                SphereDegreeInvariant.classDegree
                  (loopClass
                    (SphereDegreeHom.transitionGenLoop j)) :=
              congrArg SphereDegreeInvariant.classDegree
                (hj.symm.trans ht)
            _ =
                degree
                  (chosenApproximation
                    (SphereDegreeHom.transitionGenLoop j)) :=
              SphereDegreeInvariant.classDegree_mk _
            _ =
                degree (SphereDegreeHom.joinedApproximation a b) :=
              SphereDegreeClose.degree_eq_of_same_loop _ _
            _ =
                mapDegree (SphereDegreeMul.joinedMap a b) :=
              SphereDegreeHom.degree_joinedApproximation a b
            _ = degree a + degree b :=
              SphereDegreeAdditivity.mapDegree_joinedMap a b
            _ =
                SphereDegreeInvariant.classDegree
                    (loopClass p) +
                  SphereDegreeInvariant.classDegree
                    (loopClass q) :=
              rfl

def classDegreeHom :
    CanonicalGroup m →* Multiplicative ℝ where
  toFun := SphereDegreeInvariant.classDegree
  map_one' := SphereDegreeNormalization.classDegree_one
  map_mul' := classDegree_mul

theorem classDegree_zpow
    (g : CanonicalGroup m) (z : ℤ) :
    SphereDegreeInvariant.classDegree (g ^ z) =
      z • SphereDegreeInvariant.classDegree g := by
  have h := congrArg Multiplicative.toAdd
    (map_zpow (classDegreeHom (m := m)) g z)
  change
    SphereDegreeInvariant.classDegree (g ^ z) =
      ((classDegreeHom (m := m) g) ^ z).toAdd at h
  rw [toAdd_zpow] at h
  change
    SphereDegreeInvariant.classDegree (g ^ z) =
      z • SphereDegreeInvariant.classDegree g at h
  exact h

theorem canonicalGeneratorZPowersHom_injective :
    Function.Injective
      (zpowersHom (CanonicalGroup m)
        (SphereGenerator.canonicalGeneratorClass m)) := by
  intro a b hab
  have hdegree := congrArg SphereDegreeInvariant.classDegree hab
  rw [zpowersHom_apply, zpowersHom_apply,
    classDegree_zpow, classDegree_zpow] at hdegree
  let d : ℝ :=
    SphereDegreeInvariant.classDegree
      (SphereGenerator.canonicalGeneratorClass m)
  have hd : d ≠ 0 :=
    SpherePolynomialDegree.classDegree_canonicalGeneratorClass_ne_zero
  have hmul :
      (((a.toAdd : ℤ) : ℝ) - ((b.toAdd : ℤ) : ℝ)) * d = 0 := by
    calc
      (((a.toAdd : ℤ) : ℝ) - ((b.toAdd : ℤ) : ℝ)) * d =
          ((a.toAdd : ℤ) : ℝ) * d -
            ((b.toAdd : ℤ) : ℝ) * d := by ring
      _ = 0 := by
        simpa only [d, zsmul_eq_mul] using sub_eq_zero.mpr hdegree
  have hcast :
      ((a.toAdd : ℤ) : ℝ) = ((b.toAdd : ℤ) : ℝ) := by
    have hzero :=
      (mul_eq_zero.mp hmul).resolve_right hd
    linarith
  have hint : a.toAdd = b.toAdd := by
    exact_mod_cast hcast
  exact Multiplicative.ext hint

theorem canonicalGeneratorZPowersHom_bijective :
    Function.Bijective
      (zpowersHom (CanonicalGroup m)
        (SphereGenerator.canonicalGeneratorClass m)) :=
  ⟨canonicalGeneratorZPowersHom_injective,
    SphereSurjective.canonicalGeneratorZPowersHom_surjective⟩

theorem generatorZPowersHomAt_bijective
    (x : UnitSphere m) :
    Function.Bijective
      (SphereGenerator.generatorZPowersHomAt m x) :=
  SphereGeneratorTransport.generatorZPowersHomAt_bijective
    m x canonicalGeneratorZPowersHom_bijective

end Submission.SphereBijective
