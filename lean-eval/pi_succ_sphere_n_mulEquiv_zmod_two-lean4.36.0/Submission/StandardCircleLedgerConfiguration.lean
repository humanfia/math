import Mathlib
import Submission.FlatConfigurationLedgerAssembly
import Submission.CompactTubeConfiguration
import Submission.CompactHopfPairFrameLedger
import Submission.CodomainEquivDelta
import Submission.ConcreteConfigurationConfigure
import Submission.ConcreteConfigurationMorseReduction

/-!
# Standard circle configurations realizing prescribed frame ledgers

For any pair of abstract Morse ledgers `(P, N)` with equal `delta` (the mod
two number of class-zero entries agrees, which is exactly the invariant
carried by both sheets of a bridge fiber), this file constructs a spatially
flat signed configuration on the common compact background whose positive
frame ledger is `P` and whose negative frame ledger is `N`, both up to the
permutation of the classical component enumeration.

The construction is one round circle per ledger entry, juxtaposed along the
standard axis by `FlatSignedConfiguration.assemble`:

* class-one entries are compactified round tube circles
  (`CompactTubeConfiguration`), positively or negatively labelled;
* class-zero entries are the two coordinate circles of the compact Hopf pair
  (`CompactHopfPairConfiguration`), which realize the ledgers `[0, 0]`
  all-positively, all-negatively, or split one-and-one by the separating
  quadratic `componentSign`.

All pieces are transported to the common compact-birth background by the
codomain automorphism `backgroundEquiv`; the frame ledger is preserved by
`backgroundDeltaTransport`.  Class-zero circles occur in pairs (all-positive,
all-negative, or mixed), which is why the parity hypothesis
`P.delta = N.delta` is needed — a single standalone class-zero circle is a
Hopf presentation, outside the scope of this development.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission

open Set Function Metric

variable {n : ℕ}

/-! ## Background transport preserves the enumerated ledger -/

namespace FiberSign

/-- The positive frame ledger is preserved by background harmonization, up to
permutation. -/
theorem positiveFrameLedger_backgroundTransport_perm
    {X : FramedLevelSet n} (S : FiberSign X) (V : TamedField X)
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    (S.positiveFrameLedger V).Perm
      ((S.codomainEquiv (backgroundEquiv c₁ c₂ h₁ h₂)).positiveFrameLedger
        (V.backgroundTransport c₁ c₂ h₁ h₂)) := by
  apply TamedField.SelectedDeltaTransport.selectedFrameLedger_perm V
    (V.backgroundTransport c₁ c₂ h₁ h₂)
  refine TamedField.SelectedDeltaTransport.ofDeltaTransport
    (V.backgroundDeltaTransport c₁ c₂ h₁ h₂) ?_
  intro O
  change ((O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ S.positivePart) ↔
    (((V.backgroundDeltaTransport c₁ c₂ h₁ h₂).orbitEquiv O :
      (V.backgroundTransport c₁ c₂ h₁ h₂).OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (S.codomainEquiv (backgroundEquiv c₁ c₂ h₁ h₂)).positivePart
  rw [V.backgroundDeltaTransport_orbitEquiv_coe,
    S.positivePart_codomainEquiv]

/-- The negative frame ledger is preserved by background harmonization, up to
permutation. -/
theorem negativeFrameLedger_backgroundTransport_perm
    {X : FramedLevelSet n} (S : FiberSign X) (V : TamedField X)
    (c₁ c₂ : EuclideanSpace ℝ (Fin n)) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    (S.neg.positiveFrameLedger V).Perm
      ((S.codomainEquiv (backgroundEquiv c₁ c₂ h₁ h₂)).neg.positiveFrameLedger
        (V.backgroundTransport c₁ c₂ h₁ h₂)) := by
  rw [S.codomainEquiv_neg (backgroundEquiv c₁ c₂ h₁ h₂)]
  exact S.neg.positiveFrameLedger_backgroundTransport_perm V c₁ c₂ h₁ h₂

end FiberSign

/-! ## Background harmonization of a flat signed configuration -/

namespace FlatSignedConfiguration

variable {c₁ c₂ : EuclideanSpace ℝ (Fin n)}

/-- Transport a flat signed configuration to a different nonzero background
value by the codomain automorphism `backgroundEquiv`.  The fiber, the sign,
the center, and the radius are unchanged. -/
def harmonize (A : FlatSignedConfiguration n c₁)
    (c₂ : EuclideanSpace ℝ (Fin n)) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    FlatSignedConfiguration n c₂ where
  X := A.X.codomainEquiv (backgroundEquiv c₁ c₂ h₁ h₂)
  sign := A.sign.codomainEquiv (backgroundEquiv c₁ c₂ h₁ h₂)
  center := A.center
  radius := A.radius
  radius_nonneg := A.radius_nonneg
  flatOutside := by
    have h := A.flatOutside.codomainEquiv (backgroundEquiv c₁ c₂ h₁ h₂)
    rwa [backgroundEquiv_apply c₁ c₂ h₁ h₂] at h

@[simp] theorem harmonize_center (A : FlatSignedConfiguration n c₁)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    (A.harmonize c₂ h₁ h₂).center = A.center := rfl

@[simp] theorem harmonize_radius (A : FlatSignedConfiguration n c₁)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    (A.harmonize c₂ h₁ h₂).radius = A.radius := rfl

/-- Harmonization preserves the positive ledger up to permutation. -/
theorem harmonize_positiveLedger (A : FlatSignedConfiguration n c₁)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    ((A.harmonize c₂ h₁ h₂).positiveLedger).Perm A.positiveLedger := by
  have h1 : ((A.harmonize c₂ h₁ h₂).positiveLedger).Perm
      ((A.sign.codomainEquiv
          (backgroundEquiv c₁ c₂ h₁ h₂)).positiveFrameLedger
        ((A.X.exists_tamedField.some).backgroundTransport c₁ c₂ h₁ h₂)) :=
    (A.sign.codomainEquiv
      (backgroundEquiv c₁ c₂ h₁ h₂)).positiveFrameLedger_perm_of_tamedField
      _ _
  have h2 := A.sign.positiveFrameLedger_backgroundTransport_perm
    A.X.exists_tamedField.some c₁ c₂ h₁ h₂
  exact h1.trans h2.symm

/-- Harmonization preserves the negative ledger up to permutation. -/
theorem harmonize_negativeLedger (A : FlatSignedConfiguration n c₁)
    (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    ((A.harmonize c₂ h₁ h₂).negativeLedger).Perm A.negativeLedger := by
  have h1 : ((A.harmonize c₂ h₁ h₂).negativeLedger).Perm
      ((A.sign.codomainEquiv
          (backgroundEquiv c₁ c₂ h₁ h₂)).neg.positiveFrameLedger
        ((A.X.exists_tamedField.some).backgroundTransport c₁ c₂ h₁ h₂)) :=
    (A.sign.codomainEquiv
      (backgroundEquiv c₁ c₂ h₁ h₂)).neg.positiveFrameLedger_perm_of_tamedField
      _ _
  have h2 := A.sign.negativeFrameLedger_backgroundTransport_perm
    A.X.exists_tamedField.some c₁ c₂ h₁ h₂
  exact h1.trans h2.symm

end FlatSignedConfiguration

/-! ## Consumer vocabulary -/

/-- The configuration ledger is literally the ledger consumed by the concrete
configuration reduction. -/
theorem FlatSignedConfiguration.positiveLedger_eq_configure {m : ℕ}
    {c : EuclideanSpace ℝ (Fin (m + 2))}
    (A : FlatSignedConfiguration (m + 2) c) :
    A.positiveLedger = ConcreteConfigurationConfigure.positiveLedger m A.sign :=
  rfl

/-- The negative configuration ledger is literally the negative ledger
consumed by the concrete configuration reduction. -/
theorem FlatSignedConfiguration.negativeLedger_eq_configure {m : ℕ}
    {c : EuclideanSpace ℝ (Fin (m + 2))}
    (A : FlatSignedConfiguration (m + 2) c) :
    A.negativeLedger = ConcreteConfigurationConfigure.negativeLedger m A.sign :=
  rfl

/-! ## Sign-sheet emptiness helpers -/

namespace FiberSign

/-- The negation of the all-positive sign has empty positive sheet. -/
theorem allPositive_neg_positivePart_eq_empty (Y : FramedLevelSet n) :
    (allPositive Y).neg.positivePart = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨-, hpos⟩
  rw [neg_apply, allPositive_apply] at hpos
  norm_num at hpos

end FiberSign

/-! ## The class-one tube circle pieces -/

namespace StandardCircleLedgerConfiguration

open ConcreteConfigurationMorseReduction

variable (m : ℕ)

/-- The positively labelled class-one circle on the compact background. -/
def onePos : FlatSignedConfiguration (m + 2) (compactBackground m) :=
  (CompactTubeConfiguration.positiveFlat m).harmonize (compactBackground m)
    (CompactTubeConfiguration.background_ne_zero m)
    (CompactBirth.background_ne_zero (m + 1))

/-- The negatively labelled class-one circle on the compact background. -/
def oneNeg : FlatSignedConfiguration (m + 2) (compactBackground m) :=
  (CompactTubeConfiguration.negativeFlat m).harmonize (compactBackground m)
    (CompactTubeConfiguration.background_ne_zero m)
    (CompactBirth.background_ne_zero (m + 1))

theorem positiveFlat_positiveLedger :
    (CompactTubeConfiguration.positiveFlat m).positiveLedger =
      [(1 : ZMod 2)] :=
  CompactTubeConfiguration.positiveFrameLedger_eq_single_one m

theorem positiveFlat_negativeLedger :
    (CompactTubeConfiguration.positiveFlat m).negativeLedger = [] := by
  apply FiberSign.positiveFrameLedger_eq_nil_of_positivePart_eq_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨-, hpos⟩
  rw [FiberSign.neg_apply] at hpos
  have hval : (CompactTubeConfiguration.positiveFlat m).sign.toFun x =
      (1 : ℝ) := rfl
  rw [hval] at hpos
  norm_num at hpos

theorem negativeFlat_positiveLedger :
    (CompactTubeConfiguration.negativeFlat m).positiveLedger = [] := by
  apply FiberSign.positiveFrameLedger_eq_nil_of_positivePart_eq_empty
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨-, hpos⟩
  have hval : (CompactTubeConfiguration.negativeFlat m).sign.toFun x =
      (-1 : ℝ) := rfl
  rw [hval] at hpos
  norm_num at hpos

theorem negativeSign_neg :
    (CompactTubeConfiguration.negativeSign m).neg =
      CompactTubeConfiguration.positiveSign m := by
  apply FiberSign.eq_of_toFun_eq
  funext x
  norm_num [CompactTubeConfiguration.negativeSign,
    CompactTubeConfiguration.positiveSign, FiberSign.neg]

theorem negativeFlat_negativeLedger :
    (CompactTubeConfiguration.negativeFlat m).negativeLedger =
      [(1 : ZMod 2)] := by
  show (CompactTubeConfiguration.negativeSign m).neg.positiveFrameLedger _ = _
  rw [negativeSign_neg m]
  exact CompactTubeConfiguration.positiveFrameLedger_eq_single_one m

@[simp] theorem onePos_positiveLedger :
    (onePos m).positiveLedger = [(1 : ZMod 2)] :=
  List.perm_singleton.mp
    (((CompactTubeConfiguration.positiveFlat m).harmonize_positiveLedger
      _ _).trans (List.Perm.of_eq (positiveFlat_positiveLedger m)))

@[simp] theorem onePos_negativeLedger :
    (onePos m).negativeLedger = [] :=
  List.Perm.eq_nil
    (((CompactTubeConfiguration.positiveFlat m).harmonize_negativeLedger
      _ _).trans (List.Perm.of_eq (positiveFlat_negativeLedger m)))

@[simp] theorem oneNeg_positiveLedger :
    (oneNeg m).positiveLedger = [] :=
  List.Perm.eq_nil
    (((CompactTubeConfiguration.negativeFlat m).harmonize_positiveLedger
      _ _).trans (List.Perm.of_eq (negativeFlat_positiveLedger m)))

@[simp] theorem oneNeg_negativeLedger :
    (oneNeg m).negativeLedger = [(1 : ZMod 2)] :=
  List.perm_singleton.mp
    (((CompactTubeConfiguration.negativeFlat m).harmonize_negativeLedger
      _ _).trans (List.Perm.of_eq (negativeFlat_negativeLedger m)))

end StandardCircleLedgerConfiguration

/-! ## The class-zero Hopf pair pieces -/

namespace CompactHopfPairConfiguration

variable (k : ℕ)

/-- A point of an orbit component. -/
private theorem orbitPoint_mem_self {Y : FramedLevelSet n}
    (V : TamedField Y) (O : V.OrbitIndex) :
    V.orbitPoint O ∈ (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (V.orbitPoint_orbit O).symm.subset (V.mem_orbit_self _)

/-- The canonical point of the first component lies on the standard
circle. -/
theorem orbitPoint_firstOrbitIndex_mem
    (V : TamedField (X (k + 1) (Nat.succ_pos k))) :
    V.orbitPoint (firstOrbitIndex k V) ∈
      (standardCircle : Set (EuclideanSpace ℝ (Fin (k + 4)))) := by
  have h := orbitPoint_mem_self V (firstOrbitIndex k V)
  rw [firstOrbitIndex_coe, first_orbit_eq_standardCircle k V] at h
  exact h

/-- The canonical point of the second component lies on the second
circle. -/
theorem orbitPoint_secondOrbitIndex_mem
    (V : TamedField (X (k + 1) (Nat.succ_pos k))) :
    V.orbitPoint (secondOrbitIndex k V) ∈
      secondCircle (k + 1) (Nat.succ_pos k) := by
  have h := orbitPoint_mem_self V (secondOrbitIndex k V)
  rw [secondOrbitIndex_coe, second_orbit_eq_secondCircle k V] at h
  exact h

/-- The separating sign selects exactly the first component. -/
theorem componentSign_mem_positiveOrbitCollection_iff
    (V : TamedField (X (k + 1) (Nat.succ_pos k))) (O : V.OrbitIndex) :
    ((O : Set (EuclideanSpace ℝ (Fin (k + 4)))) ∈
        (componentSign k).positiveOrbitCollection V) ↔
      O = firstOrbitIndex k V := by
  rw [(componentSign k).mem_positiveOrbitCollection_iff V O]
  constructor
  · intro hpos
    rcases orbitIndex_eq_first_or_second k V O with h | h
    · exact h
    · exfalso
      rw [h] at hpos
      obtain ⟨theta, htheta⟩ := orbitPoint_secondOrbitIndex_mem k V
      rw [← htheta, componentSign_second] at hpos
      norm_num at hpos
  · intro h
    rw [h]
    obtain ⟨theta, htheta⟩ := orbitPoint_firstOrbitIndex_mem k V
    rw [← htheta, componentSign_first]
    norm_num

/-- The negated separating sign selects exactly the second component. -/
theorem componentSign_neg_mem_positiveOrbitCollection_iff
    (V : TamedField (X (k + 1) (Nat.succ_pos k))) (O : V.OrbitIndex) :
    ((O : Set (EuclideanSpace ℝ (Fin (k + 4)))) ∈
        (componentSign k).neg.positiveOrbitCollection V) ↔
      O = secondOrbitIndex k V := by
  rw [(componentSign k).neg.mem_positiveOrbitCollection_iff V O]
  constructor
  · intro hpos
    rcases orbitIndex_eq_first_or_second k V O with h | h
    · exfalso
      rw [h] at hpos
      obtain ⟨theta, htheta⟩ := orbitPoint_firstOrbitIndex_mem k V
      rw [← htheta, FiberSign.neg_apply, componentSign_first] at hpos
      norm_num at hpos
    · exact h
  · intro h
    rw [h]
    obtain ⟨theta, htheta⟩ := orbitPoint_secondOrbitIndex_mem k V
    rw [← htheta, FiberSign.neg_apply, componentSign_second]
    norm_num

/-- The positive ledger of the separating sign is the single class-zero
entry. -/
theorem componentSign_positiveFrameLedger
    (V : TamedField (X (k + 1) (Nat.succ_pos k))) :
    (componentSign k).positiveFrameLedger V = [(0 : ZMod 2)] := by
  classical
  let A := (componentSign k).positiveOrbitCollection V
  have hcard : Fintype.card (V.SelectedOrbitIndex A) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨firstOrbitIndex k V,
      (componentSign_mem_positiveOrbitCollection_iff k V _).mpr rfl⟩, ?_⟩
    intro Q
    apply Subtype.ext
    exact (componentSign_mem_positiveOrbitCollection_iff k V Q.1).mp Q.2
  let L := V.selectedFrameLedger A
  have hlength : L.length = 1 := by
    simp [L, TamedField.selectedFrameLedger, hcard]
  have hall : ∀ beta ∈ L, beta = (0 : ZMod 2) := by
    intro beta hbeta
    simp only [L, TamedField.selectedFrameLedger, List.mem_ofFn] at hbeta
    obtain ⟨i, rfl⟩ := hbeta
    exact orbitFrameClass_eq_zero k V _
  change L = [(0 : ZMod 2)]
  rw [L.eq_cons_of_length_one hlength]
  congr
  exact hall _ (by simp)

/-- The negative ledger of the separating sign is the single class-zero
entry. -/
theorem componentSign_neg_positiveFrameLedger
    (V : TamedField (X (k + 1) (Nat.succ_pos k))) :
    (componentSign k).neg.positiveFrameLedger V = [(0 : ZMod 2)] := by
  classical
  let A := (componentSign k).neg.positiveOrbitCollection V
  have hcard : Fintype.card (V.SelectedOrbitIndex A) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨secondOrbitIndex k V,
      (componentSign_neg_mem_positiveOrbitCollection_iff k V _).mpr rfl⟩, ?_⟩
    intro Q
    apply Subtype.ext
    exact (componentSign_neg_mem_positiveOrbitCollection_iff k V Q.1).mp Q.2
  let L := V.selectedFrameLedger A
  have hlength : L.length = 1 := by
    simp [L, TamedField.selectedFrameLedger, hcard]
  have hall : ∀ beta ∈ L, beta = (0 : ZMod 2) := by
    intro beta hbeta
    simp only [L, TamedField.selectedFrameLedger, List.mem_ofFn] at hbeta
    obtain ⟨i, rfl⟩ := hbeta
    exact orbitFrameClass_eq_zero k V _
  change L = [(0 : ZMod 2)]
  rw [L.eq_cons_of_length_one hlength]
  congr
  exact hall _ (by simp)

end CompactHopfPairConfiguration

namespace StandardCircleLedgerConfiguration

open ConcreteConfigurationMorseReduction

variable (k : ℕ)

/-- Package a sign on the compact Hopf pair as a flat configuration on its
native background. -/
def hopfFlat (S : FiberSign
    (CompactHopfPairConfiguration.X (k + 1) (Nat.succ_pos k))) :
    FlatSignedConfiguration (k + 3)
      (CompactHopfPairConfiguration.background (k + 1) (Nat.succ_pos k)) where
  X := CompactHopfPairConfiguration.X (k + 1) (Nat.succ_pos k)
  sign := S
  center := 0
  radius := 2
  radius_nonneg := by norm_num
  flatOutside := CompactHopfPairConfiguration.flatOutside (k + 1) (Nat.succ_pos k)

/-- The all-positive class-zero pair on the compact background. -/
def zeroPairPos : FlatSignedConfiguration (k + 3) (compactBackground (k + 1)) :=
  (hopfFlat k (FiberSign.allPositive _)).harmonize (compactBackground (k + 1))
    (CompactHopfPairConfiguration.background_ne_zero (k + 1) (Nat.succ_pos k))
    (CompactBirth.background_ne_zero (k + 2))

/-- The all-negative class-zero pair on the compact background. -/
def zeroPairNeg : FlatSignedConfiguration (k + 3) (compactBackground (k + 1)) :=
  (hopfFlat k (FiberSign.allPositive _).neg).harmonize
    (compactBackground (k + 1))
    (CompactHopfPairConfiguration.background_ne_zero (k + 1) (Nat.succ_pos k))
    (CompactBirth.background_ne_zero (k + 2))

/-- The mixed class-zero pair (one positive, one negative circle) on the
compact background. -/
def zeroSplit : FlatSignedConfiguration (k + 3) (compactBackground (k + 1)) :=
  (hopfFlat k (CompactHopfPairConfiguration.componentSign k)).harmonize
    (compactBackground (k + 1))
    (CompactHopfPairConfiguration.background_ne_zero (k + 1) (Nat.succ_pos k))
    (CompactBirth.background_ne_zero (k + 2))

@[simp] theorem zeroPairPos_positiveLedger :
    (zeroPairPos k).positiveLedger = [(0 : ZMod 2), 0] := by
  have hbase : (hopfFlat k (FiberSign.allPositive _)).positiveLedger =
      [(0 : ZMod 2), 0] :=
    CompactHopfPairConfiguration.positiveFrameLedger_eq_pair_zero k _
  have hperm := ((hopfFlat k
    (FiberSign.allPositive _)).harmonize_positiveLedger
      (CompactHopfPairConfiguration.background_ne_zero (k + 1)
        (Nat.succ_pos k))
      (CompactBirth.background_ne_zero (k + 2))).trans
    (List.Perm.of_eq hbase)
  have hperm2 : ((zeroPairPos k).positiveLedger).Perm
      (List.replicate 2 (0 : ZMod 2)) := hperm
  exact List.perm_replicate.mp hperm2

@[simp] theorem zeroPairPos_negativeLedger :
    (zeroPairPos k).negativeLedger = [] := by
  have hbase : (hopfFlat k (FiberSign.allPositive _)).negativeLedger = [] :=
    FiberSign.positiveFrameLedger_eq_nil_of_positivePart_eq_empty _ _
      (FiberSign.allPositive_neg_positivePart_eq_empty _)
  exact List.Perm.eq_nil (((hopfFlat k
    (FiberSign.allPositive _)).harmonize_negativeLedger _ _).trans
      (List.Perm.of_eq hbase))

@[simp] theorem zeroPairNeg_positiveLedger :
    (zeroPairNeg k).positiveLedger = [] := by
  have hbase : (hopfFlat k (FiberSign.allPositive _).neg).positiveLedger =
      [] :=
    FiberSign.positiveFrameLedger_eq_nil_of_positivePart_eq_empty _ _
      (FiberSign.allPositive_neg_positivePart_eq_empty _)
  exact List.Perm.eq_nil (((hopfFlat k
    (FiberSign.allPositive _).neg).harmonize_positiveLedger _ _).trans
      (List.Perm.of_eq hbase))

@[simp] theorem zeroPairNeg_negativeLedger :
    (zeroPairNeg k).negativeLedger = [(0 : ZMod 2), 0] := by
  have hbase : (hopfFlat k (FiberSign.allPositive _).neg).negativeLedger =
      [(0 : ZMod 2), 0] := by
    show (FiberSign.allPositive _).neg.neg.positiveFrameLedger _ = _
    rw [FiberSign.neg_neg]
    exact CompactHopfPairConfiguration.positiveFrameLedger_eq_pair_zero k _
  have hperm := ((hopfFlat k
    (FiberSign.allPositive _).neg).harmonize_negativeLedger
      (CompactHopfPairConfiguration.background_ne_zero (k + 1)
        (Nat.succ_pos k))
      (CompactBirth.background_ne_zero (k + 2))).trans
    (List.Perm.of_eq hbase)
  have hperm2 : ((zeroPairNeg k).negativeLedger).Perm
      (List.replicate 2 (0 : ZMod 2)) := hperm
  exact List.perm_replicate.mp hperm2

@[simp] theorem zeroSplit_positiveLedger :
    (zeroSplit k).positiveLedger = [(0 : ZMod 2)] := by
  have hbase : (hopfFlat k
      (CompactHopfPairConfiguration.componentSign k)).positiveLedger =
      [(0 : ZMod 2)] :=
    CompactHopfPairConfiguration.componentSign_positiveFrameLedger k _
  exact List.perm_singleton.mp (((hopfFlat k
    (CompactHopfPairConfiguration.componentSign k)).harmonize_positiveLedger
      _ _).trans (List.Perm.of_eq hbase))

@[simp] theorem zeroSplit_negativeLedger :
    (zeroSplit k).negativeLedger = [(0 : ZMod 2)] := by
  have hbase : (hopfFlat k
      (CompactHopfPairConfiguration.componentSign k)).negativeLedger =
      [(0 : ZMod 2)] :=
    CompactHopfPairConfiguration.componentSign_neg_positiveFrameLedger k _
  exact List.perm_singleton.mp (((hopfFlat k
    (CompactHopfPairConfiguration.componentSign k)).harmonize_negativeLedger
      _ _).trans (List.Perm.of_eq hbase))

/-! ## Ledger counting -/

private theorem zmod_two_cases : ∀ beta : ZMod 2, beta = 0 ∨ beta = 1 := by
  decide

/-- The ledger invariant counts the class-zero entries mod two. -/
theorem delta_eq_count_zero (L : MorseLedger) :
    L.delta = ((L.count (0 : ZMod 2) : ℕ) : ZMod 2) := by
  induction L with
  | nil => simp [MorseLedger.delta]
  | cons beta L ih =>
      rcases zmod_two_cases beta with rfl | rfl
      · rw [MorseLedger.delta_cons, ih, List.count_cons_self]
        push_cast
        ring
      · rw [MorseLedger.delta_cons, ih,
          List.count_cons_of_ne (by decide : (1 : ZMod 2) ≠ 0)]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h11, zero_add]

private theorem count_flatten_replicate {α : Type*} [DecidableEq α]
    (a : α) (N : ℕ) (l : List α) :
    ((List.replicate N l).flatten).count a = N * l.count a := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, ih,
        Nat.succ_mul]
      ring

private theorem perm_of_count_zero_one {L R : List (ZMod 2)}
    (h0 : L.count 0 = R.count 0) (h1 : L.count 1 = R.count 1) :
    L.Perm R := by
  rw [List.perm_iff_count]
  intro a
  rcases zmod_two_cases a with rfl | rfl
  · exact h0
  · exact h1

/-! ## The assembled configuration -/

/-- One flat standard piece per ledger entry: class-one circles for the ones,
Hopf pairs (paired, or split across the two sheets) for the zeros. -/
def pieces (P N : MorseLedger) :
    List (FlatSignedConfiguration (k + 3) (compactBackground (k + 1))) :=
  List.replicate (P.count 1) (onePos (k + 1)) ++
    List.replicate (N.count 1) (oneNeg (k + 1)) ++
      List.replicate (P.count 0 / 2) (zeroPairPos k) ++
        List.replicate (N.count 0 / 2) (zeroPairNeg k) ++
          List.replicate (P.count 0 % 2) (zeroSplit k)

/-- **The standard circle configuration of a prescribed ledger pair.**  One
round circle per ledger entry, spatially separated along the standard
axis. -/
def flatConfigOfLedgersSucc (P N : MorseLedger) :
    FlatSignedConfiguration (k + 3) (compactBackground (k + 1)) :=
  FlatSignedConfiguration.assemble (compactBackground (k + 1))
    (CompactBirth.background_ne_zero (k + 2)) (pieces k P N)


/-- The parity carried by `delta` equality: the two sheets have the same
number of class-zero circles mod two. -/
theorem count_zero_mod_two_eq {P N : MorseLedger} (hdelta : P.delta = N.delta) :
    P.count 0 % 2 = N.count 0 % 2 := by
  have hcast : ((P.count (0 : ZMod 2) : ℕ) : ZMod 2) =
      ((N.count (0 : ZMod 2) : ℕ) : ZMod 2) := by
    rw [← delta_eq_count_zero, ← delta_eq_count_zero]
    exact hdelta
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  exact this

private theorem count_lists :
    ([(1 : ZMod 2)]).count 0 = 0 ∧ ([(1 : ZMod 2)]).count 1 = 1 ∧
      ([(0 : ZMod 2), 0]).count 0 = 2 ∧ ([(0 : ZMod 2), 0]).count 1 = 0 ∧
        ([(0 : ZMod 2)]).count 0 = 1 ∧ ([(0 : ZMod 2)]).count 1 = 0 := by
  decide

/-- **Positive ledger computation.**  The standard circle configuration has
positive frame ledger `P`, up to permutation of the classical component
enumeration. -/
theorem flatConfigOfLedgersSucc_positiveLedger (P N : MorseLedger) :
    ((flatConfigOfLedgersSucc k P N).positiveLedger).Perm P := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := count_lists
  refine (FlatSignedConfiguration.positiveLedger_assemble
    (CompactBirth.background_ne_zero (k + 2)) (pieces k P N)).trans ?_
  apply perm_of_count_zero_one
  · simp only [pieces, List.map_append, List.map_replicate,
      List.flatten_append, List.count_append, count_flatten_replicate,
      onePos_positiveLedger, oneNeg_positiveLedger,
      zeroPairPos_positiveLedger, zeroPairNeg_positiveLedger,
      zeroSplit_positiveLedger, List.count_nil, c1, c3, c5]
    omega
  · simp only [pieces, List.map_append, List.map_replicate,
      List.flatten_append, List.count_append, count_flatten_replicate,
      onePos_positiveLedger, oneNeg_positiveLedger,
      zeroPairPos_positiveLedger, zeroPairNeg_positiveLedger,
      zeroSplit_positiveLedger, List.count_nil, c2, c4, c6]
    omega

/-- **Negative ledger computation.**  Under the delta parity hypothesis the
standard circle configuration has negative frame ledger `N`, up to
permutation. -/
theorem flatConfigOfLedgersSucc_negativeLedger (P N : MorseLedger)
    (hdelta : P.delta = N.delta) :
    ((flatConfigOfLedgersSucc k P N).negativeLedger).Perm N := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := count_lists
  have hmod := count_zero_mod_two_eq hdelta
  refine (FlatSignedConfiguration.negativeLedger_assemble
    (CompactBirth.background_ne_zero (k + 2)) (pieces k P N)).trans ?_
  apply perm_of_count_zero_one
  · simp only [pieces, List.map_append, List.map_replicate,
      List.flatten_append, List.count_append, count_flatten_replicate,
      onePos_negativeLedger, oneNeg_negativeLedger,
      zeroPairPos_negativeLedger, zeroPairNeg_negativeLedger,
      zeroSplit_negativeLedger, List.count_nil, c1, c3, c5]
    omega
  · simp only [pieces, List.map_append, List.map_replicate,
      List.flatten_append, List.count_append, count_flatten_replicate,
      onePos_negativeLedger, oneNeg_negativeLedger,
      zeroPairPos_negativeLedger, zeroPairNeg_negativeLedger,
      zeroSplit_negativeLedger, List.count_nil, c2, c4, c6]
    omega

/-! ## The dimension-generic wrapper -/

variable (m : ℕ)

/-- `flatConfigOfLedgersSucc`, repackaged for an arbitrary positive
codimension parameter. -/
def flatConfigOfLedgers (hm : 0 < m) (P N : MorseLedger) :
    FlatSignedConfiguration (m + 2) (compactBackground m) :=
  match m, hm with
  | (k + 1), _ => flatConfigOfLedgersSucc k P N

/-- The generic wrapper computes the prescribed positive ledger. -/
theorem flatConfigOfLedgers_positiveLedger (hm : 0 < m) (P N : MorseLedger) :
    ((flatConfigOfLedgers m hm P N).positiveLedger).Perm P := by
  match m, hm with
  | (k + 1), _ => exact flatConfigOfLedgersSucc_positiveLedger k P N

/-- The generic wrapper computes the prescribed negative ledger. -/
theorem flatConfigOfLedgers_negativeLedger (hm : 0 < m) (P N : MorseLedger)
    (hdelta : P.delta = N.delta) :
    ((flatConfigOfLedgers m hm P N).negativeLedger).Perm N := by
  match m, hm with
  | (k + 1), _ => exact flatConfigOfLedgersSucc_negativeLedger k P N hdelta

/-! ## Consumer-vocabulary corollaries -/

/-- The configure-stage positive ledger of the standard configuration is `P`
up to permutation. -/
theorem flatConfigOfLedgers_configure_positiveLedger (hm : 0 < m)
    (P N : MorseLedger) :
    (ConcreteConfigurationConfigure.positiveLedger m
      (flatConfigOfLedgers m hm P N).sign).Perm P := by
  rw [← FlatSignedConfiguration.positiveLedger_eq_configure]
  exact flatConfigOfLedgers_positiveLedger m hm P N

/-- The configure-stage negative ledger of the standard configuration is `N`
up to permutation. -/
theorem flatConfigOfLedgers_configure_negativeLedger (hm : 0 < m)
    (P N : MorseLedger) (hdelta : P.delta = N.delta) :
    (ConcreteConfigurationConfigure.negativeLedger m
      (flatConfigOfLedgers m hm P N).sign).Perm N := by
  rw [← FlatSignedConfiguration.negativeLedger_eq_configure]
  exact flatConfigOfLedgers_negativeLedger m hm P N hdelta

/-- The standard configuration has the prescribed positive invariant. -/
theorem flatConfigOfLedgers_positiveDelta (hm : 0 < m) (P N : MorseLedger) :
    (flatConfigOfLedgers m hm P N).sign.positiveDelta = P.delta := by
  rw [ConcreteConfigurationConfigure.positiveDelta_eq_positiveLedger_delta]
  exact MorseLedger.delta_eq_of_perm
    (flatConfigOfLedgers_configure_positiveLedger m hm P N)

/-- The standard configuration has the prescribed negative invariant. -/
theorem flatConfigOfLedgers_negativeDelta (hm : 0 < m) (P N : MorseLedger)
    (hdelta : P.delta = N.delta) :
    (flatConfigOfLedgers m hm P N).sign.negativeDelta = N.delta := by
  rw [ConcreteConfigurationConfigure.negativeDelta_eq_negativeLedger_delta]
  exact MorseLedger.delta_eq_of_perm
    (flatConfigOfLedgers_configure_negativeLedger m hm P N hdelta)

end StandardCircleLedgerConfiguration

end Submission
