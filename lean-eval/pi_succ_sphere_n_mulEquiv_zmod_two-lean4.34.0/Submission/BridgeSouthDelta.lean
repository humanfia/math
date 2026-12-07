import Mathlib
import Submission.TubeChosenValues

/-!
# The southern bridge sheet has the northern mod-two delta

The full horizontal bridge fiber is framed null-cobordant: move its regular
horizontal value to a point of norm `2`, outside the horizontal projection of
the unit sphere.  Giving this cobordism the constant positive label shows that
the *total* framed delta of the bridge fiber is zero.  The canonical bridge
label partitions that total delta into its northern and southern summands, so
the two summands agree over `ZMod 2`.

This argument consumes the same global signed-cobordism invariance datum already
needed to transport the explicit tube values.  It therefore removes
`south_matches` as an independent geometric input.
-/

noncomputable section

namespace Submission

open Set Function

variable {n : ℕ}

namespace FiberSign

variable {X : FramedLevelSet n}

/-- The constant positive label, selecting every component of a framed fiber. -/
def allPositive (X : FramedLevelSet n) : FiberSign X where
  toFun := fun _ => 1
  continuous := continuous_const
  nonzero := fun _ _ => one_ne_zero

@[simp] theorem allPositive_apply (X : FramedLevelSet n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) : allPositive X x = 1 :=
  rfl

/-- Selecting every orbit gives the total framed invariant. -/
theorem allPositive_positiveFramedDelta (V : TamedField X) :
    (allPositive X).positiveFramedDelta V = V.framedDelta := by
  classical
  unfold positiveFramedDelta TamedField.deltaOn TamedField.framedDelta
  apply Finset.sum_congr rfl
  intro O _
  have hmem : (O : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∈
      (allPositive X).positiveOrbitCollection V := by
    rw [(allPositive X).mem_positiveOrbitCollection_iff V O]
    simp
  rw [ite_eq_left hmem]

/-- The positive and negative sheet sums partition the total orbit sum. -/
theorem positiveFramedDelta_add_neg (S : FiberSign X) (V : TamedField X) :
    S.positiveFramedDelta V + S.neg.positiveFramedDelta V = V.framedDelta := by
  classical
  unfold positiveFramedDelta TamedField.deltaOn TamedField.framedDelta
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro O _
  let p := V.orbitPoint O
  have hp : p ∈ X.fiber := V.orbitPoint_mem_fiber O
  have hne : S p ≠ 0 := S.nonzero p hp
  rw [S.mem_positiveOrbitCollection_iff V O,
    S.neg.mem_positiveOrbitCollection_iff V O, S.neg_apply]
  by_cases hpos : 0 < S p
  · have hnpos : ¬0 < -S p := by linarith
    simp [p, hpos, hnpos]
  · have hneg : S p < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hne
    have hnpos : 0 < -S p := neg_pos.mpr hneg
    simp [p, hpos, hnpos]

end FiberSign

namespace BridgeData

variable {z : StableSpherePi n}

/-- A horizontal value outside the unit ball, in the distinguished positive
coordinate used by the bridge value-change construction. -/
def farValue (_B : BridgeData n z) (hn : 0 < n) :
    EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (⟨0, hn⟩ : Fin n) 2

@[simp] theorem farValue_apply_axis (B : BridgeData n z) (hn : 0 < n) :
    B.farValue hn ⟨0, hn⟩ = 2 := by
  simp [farValue]

@[simp] theorem norm_farValue (B : BridgeData n z) (hn : 0 < n) :
    ‖B.farValue hn‖ = 2 := by
  rw [farValue, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

theorem farValue_ne_zero (B : BridgeData n z) (hn : 0 < n) :
    B.farValue hn ≠ 0 := by
  intro h
  have := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y ⟨0, hn⟩) h
  norm_num [farValue] at this

/-- The horizontal projection of a unit-sphere-valued map never reaches the
chosen norm-two value. -/
theorem bridgeHMapE_ne_farValue (B : BridgeData n z) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    bridgeHMapE B.approx x ≠ B.farValue hn := by
  intro h
  have hsplit := norm_sq_split (nprep B.approx (WithLp.ofLp x))
  have hinit : initCLM n (nprep B.approx (WithLp.ofLp x)) = B.farValue hn := h
  rw [norm_nprep, hinit, B.norm_farValue hn] at hsplit
  nlinarith [sq_nonneg (vertC (nprep B.approx (WithLp.ofLp x)))]

/-- The norm-two value is regular vacuously. -/
theorem farValue_regular (B : BridgeData n z) (hn : 0 < n) :
    IsRegularValue (bridgeHMapE B.approx) (B.farValue hn) := by
  intro x hx
  exact (B.bridgeHMapE_ne_farValue hn x hx).elim

/-- The bridge framed level set at the norm-two value is empty. -/
theorem farFLS_fiber_eq_empty (B : BridgeData n z) (hn : 0 < n) :
    (bridgeFLS B.approx (B.farValue hn) (B.farValue_ne_zero hn)
      (B.farValue_regular hn)).fiber = ∅ := by
  ext x
  constructor
  · intro hx
    have hfar : bridgeHMapE B.approx x = B.farValue hn := sub_eq_zero.mp hx
    exact (B.bridgeHMapE_ne_farValue hn x hfar).elim
  · simp

/-- Moving the bridge value outside the unit ball gives a signed cobordism from
the all-positive full bridge fiber to an empty all-positive fiber. -/
theorem exists_allPositive_cobordism_to_far (B : BridgeData n z) (hn : 0 < n) :
    Nonempty (SignedFramedLevelCobordism (FiberSign.allPositive B.fls)
      (FiberSign.allPositive
        (bridgeFLS B.approx (B.farValue hn) (B.farValue_ne_zero hn)
          (B.farValue_regular hn)))) := by
  let i : Fin n := ⟨0, hn⟩
  obtain ⟨C, hC0, hC1⟩ := exists_valueChange_cobordism hn B.approx i
    (B.axis_pos hn) (by simp [i]) B.y_ne_zero (B.farValue_ne_zero hn)
    B.regular_y (B.farValue_regular hn)
  refine ⟨{
    cobordism := C
    source_eq := ?_
    target_eq := hC1
    toFun := fun _ => 1
    continuous := continuous_const
    nonzero := fun _ _ => one_ne_zero
    collar_zero := by intros; rfl
    collar_one := by intros; rfl
  }⟩
  exact hC0

end BridgeData

namespace SignedCobordismDeltaInvariant

/-- The full framed delta of a bridge fiber vanishes. -/
theorem bridge_allPositive_delta_eq_zero (I : SignedCobordismDeltaInvariant n)
    {z : StableSpherePi n} (B : BridgeData n z) (hn : 0 < n) :
    (FiberSign.allPositive B.fls).positiveDelta = 0 := by
  let Y := bridgeFLS B.approx (B.farValue hn) (B.farValue_ne_zero hn)
    (B.farValue_regular hn)
  let T := FiberSign.allPositive Y
  have hcob : Nonempty (SignedFramedLevelCobordism
      (FiberSign.allPositive B.fls) T) :=
    B.exists_allPositive_cobordism_to_far hn
  calc
    (FiberSign.allPositive B.fls).positiveDelta = T.positiveDelta :=
      I.eq_of_nonempty _ _ hcob
    _ = 0 := FiberSign.positiveDelta_eq_zero_of_fiber_eq_empty T
      (B.farFLS_fiber_eq_empty hn)

/-- For every positive-dimensional bridge, the southern and northern mod-two
framed invariants coincide. -/
theorem bridge_southDelta_eq_northDelta (I : SignedCobordismDeltaInvariant n)
    {z : StableSpherePi n} (B : BridgeData n z) (hn : 0 < n) :
    B.southDelta = B.northDelta := by
  let V := B.canonicalTamedField
  let S := B.fiberSign
  have htotal : V.framedDelta = 0 := by
    rw [← FiberSign.allPositive_positiveFramedDelta V,
      ← (FiberSign.allPositive B.fls).positiveDelta_eq V]
    exact I.bridge_allPositive_delta_eq_zero B hn
  have hpartition :
      S.positiveFramedDelta V + S.neg.positiveFramedDelta V = 0 := by
    rw [FiberSign.positiveFramedDelta_add_neg S V, htotal]
  have heq : S.neg.positiveFramedDelta V = S.positiveFramedDelta V := by
    exact (show ∀ a b : ZMod 2, a + b = 0 → b = a by decide)
      (S.positiveFramedDelta V) (S.neg.positiveFramedDelta V) hpartition
  rw [BridgeData.southDelta, FiberSign.negativeDelta_eq S V,
    B.northDelta_eq_positiveDelta, S.positiveDelta_eq V]
  exact heq

/-- Equality of northern bridge values automatically implies equality of the
southern values; no separate `south_matches` hypothesis is needed. -/
theorem bridge_south_matches (I : SignedCobordismDeltaInvariant n) (hn : 0 < n) :
    ∀ {z z' : StableSpherePi n} (B : BridgeData n z) (B' : BridgeData n z'),
      B.northDelta = B'.northDelta → B.southDelta = B'.southDelta := by
  intro z z' B B' h
  rw [I.bridge_southDelta_eq_northDelta B hn,
    I.bridge_southDelta_eq_northDelta B' hn]
  exact h

/-- Final assembly with southern matching discharged internally.  The only
remaining geometric inputs are global signed-delta invariance and the
two-sheet normalization theorem. -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant_and_normalization
    (I : SignedCobordismDeltaInvariant n)
    (G : SignedDeltaNormalizationData n)
    (hn : 0 < n) (h2 : 2 ≤ n)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (n + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  I.pi_succ_sphere_n_mulEquiv_zmod_two_of_geometric_kernels G
    (I.bridge_south_matches hn) hn h2 x

end SignedCobordismDeltaInvariant

end Submission
