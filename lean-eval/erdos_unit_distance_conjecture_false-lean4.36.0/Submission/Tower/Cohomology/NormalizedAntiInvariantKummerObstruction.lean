import Submission.Tower.Cohomology.AntiInvariantKummerDivisor
import Submission.Tower.Cohomology.ChosenLocalCubeTransport
import Submission.Tower.Cohomology.KummerEverywhereUnramified

/-!
# Normalized anti-invariant Kummer obstruction

An invariant-modulo-cubes radicand is first normalized by its descended ideal
class and then made exactly anti-invariant by applying `a ↦ a / τ(a)` twice.
This file packages its chosen local cube colors and proves the key collision
statement: equal ideal and local colors make the quotient radicand satisfy the
exact local conditions for an everywhere-unramified cubic Kummer extension.
-/

open scoped NumberField nonZeroDivisors
open NumberField IsDedekindDomain

namespace Submission.Tower.Cohomology

open AlgebraicNumberTheory.Valuations
open LocalClassFieldTheory

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

noncomputable section

variable (K E : Type) [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra K E]
  [FiniteDimensional K E] [IsGalois K E]

local instance : MulDistribMulAction Gal(E/K) Eˣ :=
  galoisGroupFieldUnitsMulDistribMulAction K E

noncomputable def twiceAntiInvariantNormalizedRadicand
    (tau : E ≃+* E) (a : Eˣ) : Eˣ :=
  antiInvariantElement (Units.mapEquiv tau.toMulEquiv)
    (antiInvariantElement (Units.mapEquiv tau.toMulEquiv)
      (unramifiedKummerClassNormalizedRadicand K E a))

def twiceAntiInvariantCochain
    (tau : E ≃+* E) (b : Gal(E/K) → Eˣ) : Gal(E/K) → Eˣ :=
  antiInvariantPart (Units.mapEquiv tau.toMulEquiv)
    (antiInvariantPart (Units.mapEquiv tau.toMulEquiv) b)

/-- The twice anti-invariant normalization is still exactly inverted by the
involution. -/
theorem twiceAntiInvariantNormalizedRadicand_map
    (tau : E ≃+* E) (htau : ∀ x : Eˣ,
      Units.mapEquiv tau.toMulEquiv
          (Units.mapEquiv tau.toMulEquiv x) = x)
    (a : Eˣ) :
    Units.mapEquiv tau.toMulEquiv
        (twiceAntiInvariantNormalizedRadicand K E tau a) =
      (twiceAntiInvariantNormalizedRadicand K E tau a)⁻¹ := by
  exact antiInvariantElement_map
    (Units.mapEquiv tau.toMulEquiv) htau _

/-- The cochain obtained by applying the anti-invariant operation twice is
exactly inverted by the involution. -/
theorem twiceAntiInvariantCochain_map
    (tau : E ≃+* E) (htau : ∀ x : Eˣ,
      Units.mapEquiv tau.toMulEquiv
          (Units.mapEquiv tau.toMulEquiv x) = x)
    (b : Gal(E/K) → Eˣ) (g : Gal(E/K)) :
    Units.mapEquiv tau.toMulEquiv
        (twiceAntiInvariantCochain K E tau b g) =
      (twiceAntiInvariantCochain K E tau b g)⁻¹ := by
  exact antiInvariantPart_map
    (Units.mapEquiv tau.toMulEquiv) htau _ g

/-- Applying the anti-invariant operation twice preserves a cubic-torsion
multiplicative two-coboundary. -/
theorem twiceAntiInvariantCochain_mulCoboundary
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (b : Gal(E/K) → Eˣ) (c : Gal(E/K) × Gal(E/K) → Eˣ)
    (hb : ∀ g h, g • b h / b (g * h) * b g = c (g, h))
    (htauc : ∀ g h,
      Units.mapEquiv tau.toMulEquiv (c (g, h)) = (c (g, h))⁻¹)
    (hc : ∀ g h, c (g, h) ^ 3 = 1)
    (g h : Gal(E/K)) :
    g • twiceAntiInvariantCochain K E tau b h /
          twiceAntiInvariantCochain K E tau b (g * h) *
        twiceAntiInvariantCochain K E tau b g = c (g, h) := by
  exact twiceAntiInvariantPart_mulCoboundary
    (Units.mapEquiv tau.toMulEquiv) htauComm hb htauc hc g h

theorem classNormalizedRadicand_power
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (ha : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (g : Gal(E/K)) :
    Units.map g.toMonoidHom
          (unramifiedKummerClassNormalizedRadicand K E a) /
        unramifiedKummerClassNormalizedRadicand K E a = b g ^ 3 := by
  let x := unramifiedKummerNormalizingUnit K E a
  let xE := Units.map (algebraMap K E).toMonoidHom x
  have hxfix : Units.map g.toMonoidHom xE = xE := by
    apply Units.ext
    exact g.commutes (x : K)
  change Units.map g.toMonoidHom (a / xE) / (a / xE) = b g ^ 3
  rw [map_div, hxfix]
  simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using ha g

theorem twiceAntiInvariantNormalized_power
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (ha : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (g : Gal(E/K)) :
    Units.map g.toMonoidHom
          (twiceAntiInvariantNormalizedRadicand K E tau a) /
        twiceAntiInvariantNormalizedRadicand K E tau a =
      twiceAntiInvariantCochain K E tau b g ^ 3 := by
  let tauU := Units.mapEquiv tau.toMulEquiv
  let u := unramifiedKummerClassNormalizedRadicand K E a
  have hu : ∀ g : Gal(E/K), g • u / u = b g ^ 3 := by
    intro h
    exact classNormalizedRadicand_power K E a b ha h
  have hfirst : ∀ g : Gal(E/K),
      g • antiInvariantElement tauU u /
          antiInvariantElement tauU u =
        antiInvariantPart tauU b g ^ 3 := by
    intro h
    exact action_antiInvariantElement_div tauU htauComm u b hu h
  exact action_antiInvariantElement_div tauU htauComm
    (antiInvariantElement tauU u) (antiInvariantPart tauU b) hfirst g

theorem antiInvariantElement_div
    (tau : E ≃+* E) (a b : Eˣ) :
    antiInvariantElement (Units.mapEquiv tau.toMulEquiv) (a / b) =
      antiInvariantElement (Units.mapEquiv tau.toMulEquiv) a /
        antiInvariantElement (Units.mapEquiv tau.toMulEquiv) b := by
  simp only [antiInvariantElement, map_div]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  simp only [mul_assoc, mul_left_comm, mul_comm]

theorem twiceAntiInvariantNormalized_div
    (tau : E ≃+* E) (a b : Eˣ) :
    twiceAntiInvariantNormalizedRadicand K E tau a /
        twiceAntiInvariantNormalizedRadicand K E tau b =
      antiInvariantElement (Units.mapEquiv tau.toMulEquiv)
        (antiInvariantElement (Units.mapEquiv tau.toMulEquiv)
          (unramifiedKummerClassNormalizedRadicand K E a /
            unramifiedKummerClassNormalizedRadicand K E b)) := by
  unfold twiceAntiInvariantNormalizedRadicand
  rw [antiInvariantElement_div E tau
      (unramifiedKummerClassNormalizedRadicand K E a)
      (unramifiedKummerClassNormalizedRadicand K E b),
    antiInvariantElement_div E tau]

theorem div_power_of_power
    (g : Gal(E/K)) (a₁ a₂ c₁ c₂ : Eˣ)
    (h₁ : Units.map g.toMonoidHom a₁ / a₁ = c₁ ^ 3)
    (h₂ : Units.map g.toMonoidHom a₂ / a₂ = c₂ ^ 3) :
    Units.map g.toMonoidHom (a₁ / a₂) / (a₁ / a₂) =
      (c₁ / c₂) ^ 3 := by
  rw [map_div]
  calc
    (Units.map g.toMonoidHom a₁ / Units.map g.toMonoidHom a₂) /
          (a₁ / a₂) =
        (Units.map g.toMonoidHom a₁ / a₁) /
          (Units.map g.toMonoidHom a₂ / a₂) := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ = c₁ ^ 3 / c₂ ^ 3 := by rw [h₁, h₂]
    _ = (c₁ / c₂) ^ 3 := (div_pow c₁ c₂ 3).symm

theorem twiceAntiInvariantNormalized_div_power
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (a₁ a₂ : Eˣ) (b₁ b₂ : Gal(E/K) → Eˣ)
    (ha₁ : ∀ g, Units.map g.toMonoidHom a₁ / a₁ = b₁ g ^ 3)
    (ha₂ : ∀ g, Units.map g.toMonoidHom a₂ / a₂ = b₂ g ^ 3)
    (g : Gal(E/K)) :
    Units.map g.toMonoidHom
          (twiceAntiInvariantNormalizedRadicand K E tau a₁ /
            twiceAntiInvariantNormalizedRadicand K E tau a₂) /
        (twiceAntiInvariantNormalizedRadicand K E tau a₁ /
          twiceAntiInvariantNormalizedRadicand K E tau a₂) =
      (twiceAntiInvariantCochain K E tau b₁ g /
        twiceAntiInvariantCochain K E tau b₂ g) ^ 3 := by
  exact div_power_of_power K E g _ _ _ _
    (twiceAntiInvariantNormalized_power
      K E tau htauComm a₁ b₁ ha₁ g)
    (twiceAntiInvariantNormalized_power
      K E tau htauComm a₂ b₂ ha₂ g)

noncomputable def normalizedLocalCubeColor
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (ha : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K)) :
    ChosenFinitePlaceInvariantCubeClass K E hunram v :=
  chosenFinitePlaceInvariantCubeColor K E hunram
    (twiceAntiInvariantNormalizedRadicand K E tau a)
    (fun g => ⟨twiceAntiInvariantCochain K E tau b g,
      twiceAntiInvariantNormalized_power
        K E tau htauComm a b ha g⟩) v

theorem normalizedLocalCubeColor_eq_implies_div_localCube
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (a₁ a₂ : Eˣ) (b₁ b₂ : Gal(E/K) → Eˣ)
    (ha₁ : ∀ g, Units.map g.toMonoidHom a₁ / a₁ = b₁ g ^ 3)
    (ha₂ : ∀ g, Units.map g.toMonoidHom a₂ / a₂ = b₂ g ^ 3)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (heq : normalizedLocalCubeColor K E hunram tau htauComm
        a₁ b₁ ha₁ v =
      normalizedLocalCubeColor K E hunram tau htauComm
        a₂ b₂ ha₂ v) :
    chosenFinitePlaceLocalizationUnitMap K E v
        (twiceAntiInvariantNormalizedRadicand K E tau a₁ /
          twiceAntiInvariantNormalizedRadicand K E tau a₂) ∈
      chosenFinitePlaceCubePowerSubgroup K E v := by
  exact chosenFinitePlaceInvariantCubeColor_eq_implies_div_mem_cubePower
    K E hunram _ _ _ _ v heq

theorem twiceAntiInvariantNormalized_div_spanSingleton_is_cube
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (tau : E ≃+* E)
    (a₁ a₂ : Eˣ) (b₁ b₂ : Gal(E/K) → Eˣ)
    (ha₁ : ∀ g, Units.map g.toMonoidHom a₁ / a₁ = b₁ g ^ 3)
    (ha₂ : ∀ g, Units.map g.toMonoidHom a₂ / a₂ = b₂ g ^ 3)
    (hclass : unramifiedKummerBaseIdealClass K E a₁ =
      unramifiedKummerBaseIdealClass K E a₂) :
    ∃ J : FractionalIdeal (NumberField.RingOfIntegers E)⁰ E,
      J ≠ 0 ∧ J ^ 3 = FractionalIdeal.spanSingleton
        (NumberField.RingOfIntegers E)⁰
        ((twiceAntiInvariantNormalizedRadicand K E tau a₁ /
          twiceAntiInvariantNormalizedRadicand K E tau a₂ : Eˣ) : E) := by
  let u₁ := unramifiedKummerClassNormalizedRadicand K E a₁
  let u₂ := unramifiedKummerClassNormalizedRadicand K E a₂
  have hu₁ : ∀ g : Gal(E/K), Units.map g.toMonoidHom u₁ / u₁ = b₁ g ^ 3 :=
    classNormalizedRadicand_power K E a₁ b₁ ha₁
  have hu₂ : ∀ g : Gal(E/K), Units.map g.toMonoidHom u₂ / u₂ = b₂ g ^ 3 :=
    classNormalizedRadicand_power K E a₂ b₂ ha₂
  have hu : ∀ g : Gal(E/K), ∃ c : Eˣ,
      Units.map g.toMonoidHom (u₁ / u₂) / (u₁ / u₂) = c ^ 3 := by
    intro g
    exact ⟨b₁ g / b₂ g,
      div_power_of_power K E g u₁ u₂ (b₁ g) (b₂ g)
        (hu₁ g) (hu₂ g)⟩
  have hbase : unramifiedKummerBaseIdealHom K E (u₁ / u₂) = 1 := by
    exact unramifiedKummerClassNormalizedRadicand_div_baseIdeal_eq_one
      K E hunram a₁ a₂ hclass
  have hcube :=
    twiceAntiInvariantElement_spanSingleton_is_cube_of_baseIdeal_eq_one
      E K hunram tau (u₁ / u₂) hu hbase
  rw [twiceAntiInvariantNormalized_div K E tau a₁ a₂]
  exact hcube

theorem finitePlaceBelow_mem_support_of_valuation_ne_one
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hS : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.asIdeal ∣ Ideal.span {((3 : ℕ) : NumberField.RingOfIntegers K)} →
        v ∈ S)
    (W : HeightOneSpectrum (NumberField.RingOfIntegers E))
    (hthree : W.valuation E (3 : E) ≠ 1) :
    finitePlaceBelow (K := K) W ∈ S := by
  let v := finitePlaceBelow (K := K) W
  apply hS v
  by_contra hdvd
  let threeO : NumberField.RingOfIntegers K := (3 : ℕ)
  have hthreeO : (threeO : K) = (3 : K) := by
    change algebraMap (NumberField.RingOfIntegers K) K
      ((3 : ℕ) : NumberField.RingOfIntegers K) = (3 : K)
    exact map_natCast (algebraMap (NumberField.RingOfIntegers K) K) 3
  have hvalThree : v.valuation K (threeO : K) =
      v.valuation K (3 : K) := congrArg (v.valuation K) hthreeO
  have hnlt : ¬ v.valuation K (3 : K) < 1 := by
    intro hlt
    apply hdvd
    have hd := (v.valuation_lt_one_iff_dvd (K := K)
      threeO).mp (by
        exact hvalThree.symm ▸ hlt)
    simpa [threeO] using hd
  have hvone : v.valuation K (3 : K) = 1 := by
    have hle : v.valuation K (3 : K) ≤ 1 := by
      have hle' := v.valuation_le_one (K := K)
        threeO
      exact hvalThree ▸ hle'
    exact le_antisymm hle (le_of_not_gt hnlt)
  letI : W.asIdeal.LiesOver v.asIdeal :=
    ⟨by simp only [v, finitePlaceBelow_asIdeal]⟩
  have hlies := HeightOneSpectrum.valuation_liesOver E v W (3 : K)
  rw [hvone, one_pow] at hlies
  apply hthree
  have hmapThree : algebraMap K E (3 : K) = (3 : E) := by
    exact map_natCast (algebraMap K E) 3
  rw [hmapThree] at hlies
  exact hlies.symm

theorem equal_normalized_colors_imply_localConditions
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hS : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.asIdeal ∣ Ideal.span {((3 : ℕ) : NumberField.RingOfIntegers K)} →
        v ∈ S)
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (a₁ a₂ : Eˣ) (b₁ b₂ : Gal(E/K) → Eˣ)
    (ha₁ : ∀ g, Units.map g.toMonoidHom a₁ / a₁ = b₁ g ^ 3)
    (ha₂ : ∀ g, Units.map g.toMonoidHom a₂ / a₂ = b₂ g ^ 3)
    (hclass : unramifiedKummerBaseIdealClass K E a₁ =
      unramifiedKummerBaseIdealClass K E a₂)
    (hlocal : ∀ v : ↥S,
      normalizedLocalCubeColor K E hunram tau htauComm
          a₁ b₁ ha₁ v.1 =
        normalizedLocalCubeColor K E hunram tau htauComm
          a₂ b₂ ha₂ v.1) :
    CubicKummerLocalConditions E
      (twiceAntiInvariantNormalizedRadicand K E tau a₁ /
        twiceAntiInvariantNormalizedRadicand K E tau a₂) := by
  let r := twiceAntiInvariantNormalizedRadicand K E tau a₁ /
    twiceAntiInvariantNormalizedRadicand K E tau a₂
  have hcube :=
    twiceAntiInvariantNormalized_div_spanSingleton_is_cube
      K E hunram tau a₁ a₂ b₁ b₂ ha₁ ha₂ hclass
  constructor
  · intro W _haway
    exact three_dvd_count_of_spanSingleton_is_cube E r hcube W
  · intro W hthree
    let v := finitePlaceBelow (K := K) W
    have hvS : v ∈ S :=
      finitePlaceBelow_mem_support_of_valuation_ne_one
        K E S hS W hthree
    let vS : ↥S := ⟨v, hvS⟩
    have hchosen : chosenFinitePlaceLocalizationUnitMap K E v r ∈
        chosenFinitePlaceCubePowerSubgroup K E v := by
      exact normalizedLocalCubeColor_eq_implies_div_localCube
        K E hunram tau htauComm a₁ a₂ b₁ b₂ ha₁ ha₂ v
          (by simpa [vS] using hlocal vS)
    have hinv : ∀ g : Gal(E/K), ∃ c : Eˣ,
        Units.map g.toMonoidHom r / r = c ^ 3 := by
      intro g
      exact ⟨twiceAntiInvariantCochain K E tau b₁ g /
          twiceAntiInvariantCochain K E tau b₂ g,
        twiceAntiInvariantNormalized_div_power
          K E tau htauComm a₁ a₂ b₁ b₂ ha₁ ha₂ g⟩
    exact chosenFinitePlace_localCube_implies_all_above_localCube
      K E r hinv v hchosen W rfl

/-- The finite obstruction space: one descended ideal class and one
invariant local cube class at every place in the chosen support. -/
abbrev NormalizedKummerObstructionColorSpace
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) :=
  ClassGroup (NumberField.RingOfIntegers K) ×
    (∀ v : ↥S, ChosenFinitePlaceInvariantCubeClass K E hunram v.1)

/-- The actual obstruction color of invariant Kummer data. -/
noncomputable def normalizedKummerObstructionColor
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (a : Eˣ) (b : Gal(E/K) → Eˣ)
    (ha : ∀ g, Units.map g.toMonoidHom a / a = b g ^ 3) :
    NormalizedKummerObstructionColorSpace K E hunram S :=
  (unramifiedKummerBaseIdealClass K E a,
    fun v => normalizedLocalCubeColor
      K E hunram tau htauComm a b ha v.1)

/-- Equality of actual obstruction colors gives the exact Kummer local
conditions for the quotient of the normalized radicands. -/
theorem normalizedKummerObstructionColor_eq_implies_localConditions
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K)))
    (hS : ∀ v : HeightOneSpectrum (NumberField.RingOfIntegers K),
      v.asIdeal ∣ Ideal.span {((3 : ℕ) : NumberField.RingOfIntegers K)} →
        v ∈ S)
    (tau : E ≃+* E)
    (htauComm : ∀ (g : Gal(E/K)) (x : Eˣ),
      Units.mapEquiv tau.toMulEquiv (g • x) =
        g • Units.mapEquiv tau.toMulEquiv x)
    (a₁ a₂ : Eˣ) (b₁ b₂ : Gal(E/K) → Eˣ)
    (ha₁ : ∀ g, Units.map g.toMonoidHom a₁ / a₁ = b₁ g ^ 3)
    (ha₂ : ∀ g, Units.map g.toMonoidHom a₂ / a₂ = b₂ g ^ 3)
    (heq : normalizedKummerObstructionColor
        K E hunram S tau htauComm a₁ b₁ ha₁ =
      normalizedKummerObstructionColor
        K E hunram S tau htauComm a₂ b₂ ha₂) :
    CubicKummerLocalConditions E
      (twiceAntiInvariantNormalizedRadicand K E tau a₁ /
        twiceAntiInvariantNormalizedRadicand K E tau a₂) := by
  apply equal_normalized_colors_imply_localConditions
    K E hunram S hS tau htauComm a₁ a₂ b₁ b₂ ha₁ ha₂
  · exact congrArg Prod.fst heq
  · intro v
    exact congrFun (congrArg Prod.snd heq) v

/-- The obstruction color space is genuinely finite. -/
noncomputable instance finite_normalizedKummerObstructionColorSpace
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    Finite (NormalizedKummerObstructionColorSpace K E hunram S) := by
  dsimp only [NormalizedKummerObstructionColorSpace]
  infer_instance

/-- Exact cardinality of the obstruction color space. -/
theorem normalizedKummerObstructionColorSpace_natCard
    (hunram : Submission.Tower.IsEverywhereUnramified K E)
    (S : Finset (HeightOneSpectrum (NumberField.RingOfIntegers K))) :
    Nat.card (NormalizedKummerObstructionColorSpace K E hunram S) =
      NumberField.classNumber K *
        ∏ v : ↥S, chosenFinitePlaceInvariantCubeClassIndex
          K E hunram v.1 := by
  rw [Nat.card_prod, Nat.card_pi]
  simp_rw [chosenFinitePlaceInvariantCubeClass_natCard_eq_index K E hunram]
  rw [NumberField.classNumber, Nat.card_eq_fintype_card]

end

end Submission.Tower.Cohomology

