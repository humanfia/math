import Submission.ProductionMorseSaddleSuppliesFinal

/-!
# The saddle band residual with the branch fields made pointwise

`ProductionMorseSaddleSuppliesFinal` reduces the whole saddle side to
`ProductionMorseSaddleBandAvoidInputs a`, whose only remaining content is

* four cut parameters of the intrinsic after parametrization together with the
  two chart-avoidance clauses — already *constructed* by
  `saddlePositiveCommonOrbit_exists_avoidCuts` /
  `saddleNegativeCommonOrbit_exists_avoidCuts`;
* the two `branch` fields, and one `FullChartWindingLoop` on the band
  boundary.

This file removes the last non-geometric feature of the two `branch` fields.
As stated they speak about `Vbefore.orbitPoint Oᵢ`, a `Classical.choose`
representative of the before component, and about the *initial point* `q = 0`
of the transported arc.  Both are artefacts:

* `TamedField.mem_orbit_of_preconnected` — orbits are relatively open in the
  fiber and partition it, so a continuous family of fiber points lies on a
  single orbit.  Applied to the transported subarc this says: whichever before
  component one of its points lands on, *all* of them land on it, and the
  `orbitPoint` formulation follows from membership at *any* parameter.

Consequently `SaddleChartAvoidBand.branch₁`/`branch₂` are equivalent to the
purely geometric statements

`∃ q, transportedSubarc … cut₀ cut₁ (dbefore - dafter) q ∈ (O₁ : Set _)`

and the residual can be restated with those (`SaddleChartHitBand`,
`ProductionMorseSaddleBandHitInputs`).  This is the form in which the
endpoint-capture machinery of `ProductionMorseSaddleOrbitArcRecoveryExistence`
produces branch information: `exists_chronologicalSaddleRecoveryCapture` takes
*one* point of a flowed arc close to a marked critical end and returns a chart
parameter with both quadrant signs, and
`orbitPoint_saddleNegativeBranch_mem_orbit` turns such a chart parameter into
membership of the prescribed branch component.

## Where the remaining content sits, and why it is not `_hcover`

A warning for the next pass, recorded here because it is a *structural*
feature of `ProductionMorseSaddleBandAvoidInputs` and not a gap in a proof.

The radius `eps` plays two incompatible roles in that residual.  On the one
hand `_hcover` identifies chart points only *inside* the ball of radius `eps`
about the event centre.  On the other hand the very cuts which
`saddlePositiveCommonOrbit_exists_avoidCuts` supplies are the ones which
`SaddleChartAvoidBand.far_of_avoid` places at distance `≥ eps` from the centre
— that is what makes them flow into the compact core at radius `eps / 2`.  The
marked after subarcs are therefore, by construction, exactly the part of the
after slice which `_hcover` says nothing about, and the same is true of their
flow images, which `_hflow` moves by less than `eps`.

So the two `branch` fields cannot be discharged from `_hcover`: the chart
information they need is *local at the four chart-boundary ends*, not local at
the centre.  The object which supplies precisely that is the unconditional
`ValueSeparatedSignedMorsePackage.chronologicalSaddleEndpointLocalFiberCover`,
used by `exists_chronologicalSaddleRecoveryCapture`; it lives one level up, at
the chronological package, and reaching it means instantiating the band at a
scale small enough for the capture margin — which
`ProductionMorseSaddleBandScale` does not do, since its `_hcover` ball is
centred at the event centre.  `ProductionMorseSaddleBandHitInputs` is stated so
that this is exactly the shape of what has to be supplied.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped unitInterval

namespace Submission

/-! ## A connected family of fiber points lies on one orbit -/

namespace TamedField

variable {n : ℕ} {X : FramedLevelSet n}

/-- **A connected family of fiber points lies on a single orbit.**  Orbits are
relatively open in the fiber (`orbit_isOpen_in_fiber`) and partition it, so the
set of parameters landing on a fixed orbit is clopen. -/
theorem mem_orbit_of_preconnected (V : TamedField X) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A]
    {γ : A → EuclideanSpace ℝ (Fin (n + 1))} (hcont : Continuous γ)
    (hmem : ∀ a, γ a ∈ X.fiber) (a b : A) : γ b ∈ V.orbit (γ a) := by
  classical
  set S : Set A := {c | γ c ∈ V.orbit (γ a)} with hS
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro c hc
    obtain ⟨r, hr, hsub⟩ := V.orbit_isOpen_in_fiber (hmem a) hc
    have hball : γ ⁻¹' (Metric.ball (γ c) r) ∈ nhds c :=
      hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    filter_upwards [hball] with d hd
    exact hsub ⟨hmem d, hd⟩
  have hclosed : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro c hc
    obtain ⟨r, hr, hsub⟩ :=
      V.orbit_isOpen_in_fiber (hmem c) (V.mem_orbit_self (γ c))
    have hball : γ ⁻¹' (Metric.ball (γ c) r) ∈ nhds c :=
      hcont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    filter_upwards [hball] with d hd
    intro hdS
    apply hc
    have hd' : γ d ∈ V.orbit (γ c) := hsub ⟨hmem d, hd⟩
    have h1 : V.orbit (γ d) = V.orbit (γ c) := V.orbit_eq_of_mem hd'
    have h2 : V.orbit (γ d) = V.orbit (γ a) := V.orbit_eq_of_mem hdS
    show γ c ∈ V.orbit (γ a)
    rw [← h2, h1]
    exact V.mem_orbit_self _
  have hclopen : IsClopen S := ⟨isOpen_compl_iff.mp hclosed, hopen⟩
  have ha : a ∈ S := V.mem_orbit_self (γ a)
  rcases isClopen_iff.mp hclopen with h | h
  · rw [h] at ha
    simp at ha
  · have hb : b ∈ S := h ▸ Set.mem_univ b
    exact hb

/-- **The `orbitPoint` formulation of component membership, from membership at
one parameter.**  If some point of a continuous family of fiber points lies on
the component `O`, then the chosen representative of `O` lies on the orbit of
*every* point of the family. -/
theorem orbitPoint_mem_orbit_of_preconnected (V : TamedField X) {A : Type*}
    [TopologicalSpace A] [PreconnectedSpace A]
    {γ : A → EuclideanSpace ℝ (Fin (n + 1))} (hcont : Continuous γ)
    (hmem : ∀ a, γ a ∈ X.fiber) {O : V.OrbitIndex} {a b : A}
    (hhit : γ b ∈ (O : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    V.orbitPoint O ∈ V.orbit (γ a) := by
  have hab : γ b ∈ V.orbit (γ a) :=
    V.mem_orbit_of_preconnected hcont hmem a b
  rw [V.orbitPoint_orbit O] at hhit
  have h1 : V.orbit (γ b) = V.orbit (V.orbitPoint O) := V.orbit_eq_of_mem hhit
  have h2 : V.orbit (γ b) = V.orbit (γ a) := V.orbit_eq_of_mem hab
  rw [← h2, h1]
  exact V.mem_orbit_self _

end TamedField

/-! ## Time control along the transported subarc -/

section Transport

variable {n : ℕ} {C : LevelCobordismData n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))} {r : ℝ}
variable {R : CompactTimeTamedField C
  (criticalSliceExteriorCore C center (tcoord center) r)}

/-- **The two-step flow across the slab.**  Flowing by `dbefore - dafter` is
flowing by `-dafter` into the compact core and then by `dbefore` out of it. -/
theorem flow_sub_eq_flow_flow (x : EuclideanSpace ℝ (Fin (n + 2)))
    (dbefore dafter : ℝ) :
    R.base.flow x (dbefore - dafter) =
      R.base.flow (R.base.flow x (-dafter)) dbefore := by
  rw [congrFun (R.base.flow_shift x (-dafter)) dbefore]
  congr 1
  ring

/-- **The transported arc lands on the before slice.**  Once the backward flow
of a point sits in the compact critical core, flowing it out by `dbefore` moves
ambient time at unit speed, and the core sits at the critical time. -/
theorem tcoord_flow_sub_of_core {x : EuclideanSpace ℝ (Fin (n + 2))}
    {dbefore dafter tbefore : ℝ}
    (hcore : R.base.flow x (-dafter) ∈
      criticalSliceExteriorCore C center (tcoord center) r)
    (hdbefore : |dbefore| ≤ R.safeTime)
    (htbefore : tbefore = tcoord center + dbefore) :
    tcoord (R.base.flow x (dbefore - dafter)) = tbefore := by
  rw [flow_sub_eq_flow_flow x dbefore dafter, R.tcoord_flow hcore hdbefore]
  rw [mem_criticalSliceExteriorCore] at hcore
  rw [hcore.2.1, htbefore]

end Transport

/-! ## The branch fields from a single chart hit -/

namespace SaddleChartAvoidBand

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}
variable {ρ eps dbefore dafter : ℝ}
variable {R : CompactTimeTamedField C.toLevelCobordismData
  (criticalSliceExteriorCore C.toLevelCobordismData center
    (tcoord center) (eps / 2))}
variable {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore} {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
variable {Vafter : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
variable {Ohat : Vafter.OrbitIndex}

/-- **The whole marked after subarc is far from the centre.**  Standalone form
of `SaddleChartAvoidBand.far_of_avoid`, so that it can be used *before* the
record is built. -/
theorem far_of_avoid_aux (hindex : M.index = .saddle) (hρM : ρ < M.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (hflow : ((R.base.bound : ℝ)) * |dafter| < eps / 2)
    (htafter : tafter = tcoord center + dafter) {c₀ c₁ : I}
    (havoid : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
      morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
      spacePart (M.param u) ≠
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
          (Set.Icc.convexComb c₀ c₁ q)) (q : I) :
    eps / 2 + (R.base.bound : ℝ) * |dafter| ≤
      dist ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
        c₀ c₁ q) center := by
  set x := (Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
    c₀ c₁ q with hx
  have hfib : C.G x = 0 :=
    sliceAmbientSubarc_mem_fiber
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c₀ c₁ q
  have hx' : x = cobSpaceTime
      ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb c₀ c₁ q)) tafter := by
    rw [hx]
    rfl
  have htime : tcoord x = tcoord center + dafter := by
    calc
      tcoord x = tcoord (cobSpaceTime
          ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
            (Set.Icc.convexComb c₀ c₁ q)) tafter) := congrArg tcoord hx'
      _ = tafter := tcoord_spaceTime _ _
      _ = tcoord center + dafter := htafter
  have hspace : spacePart x =
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb c₀ c₁ q) := by
    calc
      spacePart x = spacePart (cobSpaceTime
          ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
            (Set.Icc.convexComb c₀ c₁ q)) tafter) := congrArg spacePart hx'
      _ = _ := spacePart_spaceTime _ _
  have hdist : eps ≤ dist x center := by
    refine le_dist_center_of_saddleChart_avoid hindex hρM hcover hfib htime ?_
    intro u hquad hnorm
    rw [hspace]
    exact havoid q u hquad hnorm
  linarith

/-- **Time control along the whole transported marked subarc.** -/
theorem tcoord_transported_aux (hindex : M.index = .saddle) (hρM : ρ < M.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (hflow : ((R.base.bound : ℝ)) * |dafter| < eps / 2)
    (htbefore : tbefore = tcoord center + dbefore)
    (htafter : tafter = tcoord center + dafter)
    (hdbefore : |dbefore| ≤ R.safeTime) (hdafter : |dafter| ≤ R.safeTime)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tafter → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    {c₀ c₁ : I}
    (havoid : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
      morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
      spacePart (M.param u) ≠
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
          (Set.Icc.convexComb c₀ c₁ q)) (q : I) :
    tcoord (R.base.flow
      ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
        c₀ c₁ q) (dbefore - dafter)) = tbefore := by
  set x := (Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
    c₀ c₁ q with hx
  have hfib : C.G x = 0 :=
    sliceAmbientSubarc_mem_fiber
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c₀ c₁ q
  have hx' : x = cobSpaceTime
      ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb c₀ c₁ q)) tafter := by
    rw [hx]
    rfl
  have htime : tcoord x = tcoord center + dafter := by
    calc
      tcoord x = tcoord (cobSpaceTime
          ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
            (Set.Icc.convexComb c₀ c₁ q)) tafter) := congrArg tcoord hx'
      _ = tafter := tcoord_spaceTime _ _
      _ = tcoord center + dafter := htafter
  have hfar : eps / 2 + (R.base.bound : ℝ) * |dafter| ≤ dist x center :=
    far_of_avoid_aux hindex hρM hcover hflow htafter havoid q
  have hbnn : (0 : ℝ) ≤ (R.base.bound : ℝ) * |dafter| :=
    mul_nonneg R.base.bound.coe_nonneg (abs_nonneg _)
  have hhalf : eps / 2 ≤ dist x center := by linarith
  have hneg : |(-dafter : ℝ)| ≤ R.safeTime := by rwa [abs_neg]
  have hunit' : tcoord (R.base.flow x (-dafter)) = tcoord x + -dafter :=
    hunit x hfib (by rw [htime, htafter]) hhalf (-dafter) hneg
  have hcore := flow_mem_criticalSliceExteriorCore_of_far R hfib htime hunit'
    hfar
  exact tcoord_flow_sub_of_core hcore hdbefore htbefore

/-- **The `branch` field of `SaddleChartAvoidBand` from a single hit.**

The transported marked subarc is a continuous family of points of the before
slice fiber, so it lies on a single component
(`TamedField.mem_orbit_of_preconnected`).  Therefore one membership, at *any*
parameter, gives the `orbitPoint` statement at the parameter `0` which the
record asks for. -/
theorem branch_of_hit (hindex : M.index = .saddle) (hρM : ρ < M.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (hflow : ((R.base.bound : ℝ)) * |dafter| < eps / 2)
    (htbefore : tbefore = tcoord center + dbefore)
    (htafter : tafter = tcoord center + dafter)
    (hdbefore : |dbefore| ≤ R.safeTime) (hdafter : |dafter| ≤ R.safeTime)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tafter → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    {c₀ c₁ : I}
    (havoid : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
      morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
      spacePart (M.param u) ≠
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
          (Set.Icc.convexComb c₀ c₁ q))
    {O : Vbefore.OrbitIndex}
    (hhit : ∃ q : I,
      transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
        c₀ c₁ (dbefore - dafter) q ∈
      (O : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    Vbefore.orbitPoint O ∈ Vbefore.orbit
      (transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
        c₀ c₁ (dbefore - dafter) 0) := by
  obtain ⟨q₁, hq₁⟩ := hhit
  have htime : ∀ q : I, tcoord (R.base.flow
      ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
        c₀ c₁ q) (dbefore - dafter)) = tbefore := fun q =>
    tcoord_transported_aux hindex hρM hcover hflow htbefore htafter hdbefore
      hdafter hunit havoid q
  have hmem : ∀ q : I,
      transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
        c₀ c₁ (dbefore - dafter) q ∈
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore).fiber :=
    fun q => transportedSubarc_mem_fiber R
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c₀ c₁ (dbefore - dafter)
      hbefore q (htime q)
  exact Vbefore.orbitPoint_mem_orbit_of_preconnected
    (transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
      c₀ c₁ (dbefore - dafter)).continuous hmem hq₁

end SaddleChartAvoidBand

/-! ## The band datum with pointwise branch hits -/

/-- **Cut-and-hit data for one saddle band.**

`SaddleChartAvoidBand` with the two `branch` fields — statements about the
`Classical.choose` representative `Vbefore.orbitPoint Oᵢ` and about the
*initial* point of the transported arc — replaced by the geometric statements
that *some* point of each transported marked subarc lies on the prescribed
before component.  `SaddleChartHitBand.toAvoid` shows the two forms are
interchangeable. -/
structure SaddleChartHitBand {n : ℕ} {C : FramedLevelCobordism n}
    {center : EuclideanSpace ℝ (Fin (n + 2))}
    (M : StandardMorseEventAt (n := n) C center)
    (ρ eps dbefore dafter : ℝ)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    {tbefore tafter : ℝ}
    (hbefore : sliceRegular C.G tbefore) (hafter : sliceRegular C.G tafter)
    (Vbefore : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore))
    (Vafter : TamedField
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter))
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  cut₀ : I
  cut₁ : I
  cut₂ : I
  cut₃ : I
  cut₀_ne : cut₀ ≠ cut₁
  cut₀_ne_ends : ¬(cut₀ = 0 ∧ cut₁ = 1)
  cut₁_ne_ends : ¬(cut₀ = 1 ∧ cut₁ = 0)
  cut₂_ne : cut₂ ≠ cut₃
  cut₂_ne_ends : ¬(cut₂ = 0 ∧ cut₃ = 1)
  cut₃_ne_ends : ¬(cut₂ = 1 ∧ cut₃ = 0)
  /-- The first marked after subarc avoids every open chart point of its
  level. -/
  avoid₁ : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
    morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
    spacePart (M.param u) ≠
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb cut₀ cut₁ q)
  /-- The second marked after subarc avoids every open chart point of its
  level. -/
  avoid₂ : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
    morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
    spacePart (M.param u) ≠
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
        (Set.Icc.convexComb cut₂ cut₃ q)
  /-- Some point of the first transported subarc lies on the first before
  component. -/
  hit₁ : ∃ q : I,
    transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
      cut₀ cut₁ (dbefore - dafter) q ∈
    (O₁ : Set (EuclideanSpace ℝ (Fin (n + 1))))
  /-- Some point of the second transported subarc lies on the second before
  component. -/
  hit₂ : ∃ q : I,
    transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
      cut₂ cut₃ (dbefore - dafter) q ∈
    (O₂ : Set (EuclideanSpace ℝ (Fin (n + 1))))
  -- context supplied by the point of use
  hindex : M.index = .saddle
  hρM : ρ < M.radius
  htbefore : tbefore = tcoord center + dbefore
  htafter : tafter = tcoord center + dafter
  hdbefore : |dbefore| ≤ R.safeTime
  hdafter : |dafter| ≤ R.safeTime
  hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
    dist v center < eps → C.G v = 0 →
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v
  hflow : ((R.base.bound : ℝ)) * |dafter| < eps / 2
  hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
    tcoord x = tafter → eps / 2 ≤ dist x center →
    ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d

namespace SaddleChartHitBand

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}
variable {ρ eps dbefore dafter : ℝ}
variable {R : CompactTimeTamedField C.toLevelCobordismData
  (criticalSliceExteriorCore C.toLevelCobordismData center
    (tcoord center) (eps / 2))}
variable {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore} {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
variable {Vafter : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **A cut-and-hit datum is a chart-avoidance band datum.**  The two `branch`
fields are recovered from the two hits by `SaddleChartAvoidBand.branch_of_hit`;
every other field is copied verbatim. -/
def toAvoid
    (B : SaddleChartHitBand M ρ eps dbefore dafter R hbefore hafter
      Vbefore Vafter O₁ O₂ Ohat) :
    SaddleChartAvoidBand M ρ eps dbefore dafter R hbefore hafter
      Vbefore Vafter O₁ O₂ Ohat where
  cut₀ := B.cut₀
  cut₁ := B.cut₁
  cut₂ := B.cut₂
  cut₃ := B.cut₃
  cut₀_ne := B.cut₀_ne
  cut₀_ne_ends := B.cut₀_ne_ends
  cut₁_ne_ends := B.cut₁_ne_ends
  cut₂_ne := B.cut₂_ne
  cut₂_ne_ends := B.cut₂_ne_ends
  cut₃_ne_ends := B.cut₃_ne_ends
  avoid₁ := B.avoid₁
  avoid₂ := B.avoid₂
  branch₁ :=
    SaddleChartAvoidBand.branch_of_hit B.hindex B.hρM B.hcover B.hflow
      B.htbefore B.htafter B.hdbefore B.hdafter B.hunit B.avoid₁ B.hit₁
  branch₂ :=
    SaddleChartAvoidBand.branch_of_hit B.hindex B.hρM B.hcover B.hflow
      B.htbefore B.htafter B.hdbefore B.hdafter B.hunit B.avoid₂ B.hit₂
  hindex := B.hindex
  hρM := B.hρM
  htbefore := B.htbefore
  htafter := B.htafter
  hdbefore := B.hdbefore
  hdafter := B.hdafter
  hcover := B.hcover
  hflow := B.hflow
  hunit := B.hunit

/-- The band transport datum of a cut-and-hit band. -/
def toTransport
    (B : SaddleChartHitBand M ρ eps dbefore dafter R hbefore hafter
      Vbefore Vafter O₁ O₂ Ohat) :
    SaddleBandTransport R hbefore hafter Vbefore Vafter O₁ O₂ Ohat :=
  B.toAvoid.toTransport

end SaddleChartHitBand

/-! ## The hits from chart parameters

The two `hit` fields ask for one point of each transported arc on a prescribed
before component.  The following two lemmas turn a *chart parameter* on the
prescribed hyperbola branch into such a membership; combined with
`SaddleChartHitBand`, the whole residual then speaks only about chart
parameters, which is exactly the output format of
`exists_chronologicalSaddleRecoveryCapture`. -/

namespace StandardMorseEventAt.EmbeddedShrink

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}

/-- **A chart point of the lower slice on the branch `b` lies on the branch
component `b`.**  This is the set-level content of
`orbitPoint_saddleNegativeBranch_mem_orbit`. -/
theorem mem_saddleNegativeBranchOrbit_of_chartParam (T : M.EmbeddedShrink)
    (Hs : M.FullRadiusSmooth) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ s : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hquad : morseQuadratic .saddle (u 0, u 1) = -(s ^ 2))
    (hsign : 0 < signedBranch b (u 1))
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hu : ‖u‖ < M.radius)
    (hreg : sliceRegular C.G (tcoord center - s ^ 2))
    (V : TamedField (T.saddleNegativeSlice s hreg))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x = spacePart (M.param u)) :
    x ∈ ((T.saddleNegativeBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V :
      V.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [hx, T.saddleNegativeBranchOrbitIndex_coe]
  exact T.saddleNegativeParam_mem_branch_orbit_full Hs hindex b ρ s u hquad
    hsign hρ hs hu (hρrad.trans_le T.radius_le) hreg V

/-- The upper-slice analogue: there the branch is read off the *first* chart
coordinate. -/
theorem mem_saddlePositiveBranchOrbit_of_chartParam (T : M.EmbeddedShrink)
    (Hs : M.FullRadiusSmooth) (hindex : M.index = .saddle)
    (b : SaddleBranch) (ρ s : ℝ) (u : EuclideanSpace ℝ (Fin 2))
    (hquad : morseQuadratic .saddle (u 0, u 1) = s ^ 2)
    (hsign : 0 < signedBranch b (u 0))
    (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (hu : ‖u‖ < M.radius)
    (hreg : sliceRegular C.G (tcoord center + s ^ 2))
    (V : TamedField (T.saddlePositiveSlice s hreg))
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x = spacePart (M.param u)) :
    x ∈ ((T.saddlePositiveBranchOrbitIndex hindex b ρ s hρ hs hρrad hreg V :
      V.OrbitIndex) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [hx, T.saddlePositiveBranchOrbitIndex_coe]
  exact T.saddlePositiveParam_mem_branch_orbit_full Hs hindex b ρ s u hquad
    hsign hρ hs hu (hρrad.trans_le T.radius_le) hreg V

end StandardMorseEventAt.EmbeddedShrink

/-! ## Two hits on one transported arc must agree

The exclusion which makes the *labelling* of the two marked exterior arcs
automatic.  The two marked subarcs of the merge side run between chart-boundary
ends; the capture argument identifies the before component at each of their two
endpoints separately, by the quadrant label of the critical end it is close to.
Because a transported subarc is connected, the two answers must agree — so the
combinatorial case in which one marked arc would run from a `negative` before
end to a `positive` before end is *refuted*, and the two marked arcs are forced
to carry the two distinct before components in the two possible orders. -/

namespace SaddleChartAvoidBand

variable {n : ℕ} {C : FramedLevelCobordism n}
variable {center : EuclideanSpace ℝ (Fin (n + 2))}
variable {M : StandardMorseEventAt (n := n) C center}
variable {ρ eps dbefore dafter : ℝ}
variable {R : CompactTimeTamedField C.toLevelCobordismData
  (criticalSliceExteriorCore C.toLevelCobordismData center
    (tcoord center) (eps / 2))}
variable {tbefore tafter : ℝ}
variable {hbefore : sliceRegular C.G tbefore} {hafter : sliceRegular C.G tafter}
variable {Vbefore : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore)}
variable {Vafter : TamedField
  (SlabTamedField.sliceFLSAt C.toLevelCobordismData tafter hafter)}
variable {Ohat : Vafter.OrbitIndex}

/-- **Two hits on the same transported arc land on the same component.** -/
theorem eq_of_two_hits (hindex : M.index = .saddle) (hρM : ρ < M.radius)
    (hcover : ∀ v : EuclideanSpace ℝ (Fin (n + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (hflow : ((R.base.bound : ℝ)) * |dafter| < eps / 2)
    (htbefore : tbefore = tcoord center + dbefore)
    (htafter : tafter = tcoord center + dafter)
    (hdbefore : |dbefore| ≤ R.safeTime) (hdafter : |dafter| ≤ R.safeTime)
    (hunit : ∀ x : EuclideanSpace ℝ (Fin (n + 2)), C.G x = 0 →
      tcoord x = tafter → eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime → tcoord (R.base.flow x d) = tcoord x + d)
    {c₀ c₁ : I}
    (havoid : ∀ (q : I) (u : EuclideanSpace ℝ (Fin 2)),
      morseQuadratic .saddle (u 0, u 1) = dafter → ‖u‖ < ρ →
      spacePart (M.param u) ≠
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat).curve
          (Set.Icc.convexComb c₀ c₁ q))
    {O O' : Vbefore.OrbitIndex} {q q' : I}
    (hhit : transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
      c₀ c₁ (dbefore - dafter) q ∈
      (O : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hhit' : transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
      c₀ c₁ (dbefore - dafter) q' ∈
      (O' : Set (EuclideanSpace ℝ (Fin (n + 1))))) : O = O' := by
  have htime : ∀ p : I, tcoord (R.base.flow
      ((Vafter.intrinsicSimpleClosedOrbitParam Ohat).sliceAmbientSubarc
        c₀ c₁ p) (dbefore - dafter)) = tbefore := fun p =>
    tcoord_transported_aux hindex hρM hcover hflow htbefore htafter hdbefore
      hdafter hunit havoid p
  have hmem : ∀ p : I,
      transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
        c₀ c₁ (dbefore - dafter) p ∈
      (SlabTamedField.sliceFLSAt C.toLevelCobordismData tbefore hbefore).fiber :=
    fun p => transportedSubarc_mem_fiber R
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c₀ c₁ (dbefore - dafter)
      hbefore p (htime p)
  have hsame : transportedSubarc R
      (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c₀ c₁ (dbefore - dafter) q'
      ∈ Vbefore.orbit (transportedSubarc R
        (Vafter.intrinsicSimpleClosedOrbitParam Ohat) c₀ c₁
        (dbefore - dafter) q) :=
    Vbefore.mem_orbit_of_preconnected
      (transportedSubarc R (Vafter.intrinsicSimpleClosedOrbitParam Ohat)
        c₀ c₁ (dbefore - dafter)).continuous hmem q q'
  apply Subtype.ext
  rw [Vbefore.orbitPoint_orbit O] at hhit
  rw [Vbefore.orbitPoint_orbit O'] at hhit'
  rw [Vbefore.orbitPoint_orbit O, Vbefore.orbitPoint_orbit O',
    ← Vbefore.orbit_eq_of_mem hhit, ← Vbefore.orbit_eq_of_mem hhit',
    Vbefore.orbit_eq_of_mem hsame]

end SaddleChartAvoidBand

/-! ## The residual in cut-and-hit form -/

/-- **The saddle residual with the branch fields made pointwise.**

Identical to `ProductionMorseSaddleBandAvoidInputs a` except that
`SaddleChartAvoidBand` has become `SaddleChartHitBand`: the two statements
about the chosen representatives `Vbefore.orbitPoint Oᵢ` at the initial
parameter of the transported arcs have become the statements that *some* point
of each transported arc lies on the prescribed before component. -/
abbrev ProductionMorseSaddleBandHitInputs (a : ℕ) :=
  ∀ {C : FramedLevelCobordism (a + 2)}
    {center : EuclideanSpace ℝ (Fin (a + 2 + 2))}
    {M : StandardMorseEventAt C center}
    (T : M.EmbeddedShrink) (hindex : M.index = .saddle)
    (_hfull : M.FullRadiusSmooth)
    (ρ s : ℝ) (hρ : 0 < ρ) (hs : s ^ 2 < ρ ^ 2) (hρrad : ρ < T.radius)
    (_hs0 : 0 < s)
    (hregneg : sliceRegular C.G (tcoord center - s ^ 2))
    (hregpos : sliceRegular C.G (tcoord center + s ^ 2))
    (Vneg : TamedField (T.saddleNegativeSlice s hregneg))
    (Vpos : TamedField (T.saddlePositiveSlice s hregpos))
    (eps : ℝ) (_heps : 0 < eps)
    (R : CompactTimeTamedField C.toLevelCobordismData
      (criticalSliceExteriorCore C.toLevelCobordismData center
        (tcoord center) (eps / 2)))
    (_hsafe : s ^ 2 ≤ R.safeTime)
    (_hflow : ((R.base.bound : ℝ)) * s ^ 2 < eps / 2)
    (_hcover : ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      dist v center < eps → C.G v = 0 →
      ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ < ρ ∧ M.param u = v)
    (_hunit : ∀ x : EuclideanSpace ℝ (Fin (a + 2 + 2)), C.G x = 0 →
      (tcoord x = tcoord center - s ^ 2 ∨ tcoord x = tcoord center + s ^ 2) →
      eps / 2 ≤ dist x center →
      ∀ d : ℝ, |d| ≤ R.safeTime →
        tcoord (R.base.flow x d) = tcoord x + d)
    (_hisol : ∀ v : EuclideanSpace ℝ (Fin (a + 2 + 2)),
      v ∈ timeCritical C.G → tcoord v = tcoord center → v = center),
    (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg ≠
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos =
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      ∃ B : SaddleChartHitBand M ρ eps (-(s ^ 2)) (s ^ 2) R
            hregneg hregpos Vneg Vpos
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregneg Vneg)
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos),
        Nonempty
          (FullChartWindingLoop M B.toTransport.marking.ambientBandCurve)) ∧
    (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregpos Vpos ≠
        T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregpos Vpos →
      T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs hρrad
          hregneg Vneg =
        T.saddleNegativeBranchOrbitIndex hindex .positive ρ s hρ hs hρrad
          hregneg Vneg →
      ∃ B : SaddleChartHitBand M ρ eps (s ^ 2) (-(s ^ 2)) R
            hregpos hregneg Vpos Vneg
            (T.saddlePositiveBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddlePositiveBranchOrbitIndex hindex .positive ρ s hρ hs
              hρrad hregpos Vpos)
            (T.saddleNegativeBranchOrbitIndex hindex .negative ρ s hρ hs
              hρrad hregneg Vneg),
        Nonempty
          (FullChartWindingLoop M B.toTransport.marking.ambientBandCurve))

/-- **The cut-and-hit residual is the chart-avoidance residual.** -/
theorem productionMorseSaddleBandAvoidInputs_of_hit {a : ℕ}
    (KB : ProductionMorseSaddleBandHitInputs a) :
    ProductionMorseSaddleBandAvoidInputs a := by
  intro C center M T hindex hfull ρ s hρ hs hρrad hs0 hregneg hregpos
    Vneg Vpos eps heps R hsafe hflow hcover hunit hisol
  obtain ⟨hmerge, hsplit⟩ := KB T hindex hfull ρ s hρ hs hρrad hs0
    hregneg hregpos Vneg Vpos eps heps R hsafe hflow hcover hunit hisol
  constructor
  · intro hne heq
    obtain ⟨B, hW⟩ := hmerge hne heq
    exact ⟨B.toAvoid, hW⟩
  · intro hne heq
    obtain ⟨B, hW⟩ := hsplit hne heq
    exact ⟨B.toAvoid, hW⟩

/-- **The whole saddle side from cut-and-hit band data.** -/
theorem productionMorseSaddleSupplies_of_bandHit {a : ℕ}
    (KB : ProductionMorseSaddleBandHitInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_bandAvoid
    (productionMorseSaddleBandAvoidInputs_of_hit KB)

/-! ## Satisfiability of `ProductionMorseSaddleBandHitInputs`

### The cut and avoidance fields are constructed, not assumed

`saddlePositiveCommonOrbit_exists_avoidCuts` and
`saddleNegativeCommonOrbit_exists_avoidCuts` produce four cut parameters of the
intrinsic after parametrization together with the six cut conditions and both
`avoid` clauses, verbatim in the shape `SaddleChartHitBand` asks for.  Every
`h…` context field is one of the residual's own hypotheses or a one-line
computation, exactly as in `productionMorseSaddleBandScaleInputs_of_avoid`.  So
the residual asks only for `hit₁`, `hit₂` and the `FullChartWindingLoop`.

### The two hits: the argument which discharges them, and what it needs

`StandardMorseEventAt.EmbeddedShrink.mem_saddleNegativeBranchOrbit_of_chartParam`
reduces each hit to a chart parameter: one point of the transported arc which
is `spacePart (M.param u)` for a `u` of quadratic value `-(s ^ 2)`, norm below
`M.radius`, with `0 < signedBranch b (u 1)`.  Such a `u` is exactly what
`exists_chronologicalSaddleRecoveryCapture` returns: it takes a point whose
distance to a marked critical end, plus the flow displacement `bound * s ^ 2`,
is below `chronologicalSaddleRecoveryMargin`, and hands back a chart parameter
inside both quadrant cones of that end.

The marked subarcs of the merge side are cyclic cuts of
`saddlePositiveCommonOrbitCyclicMarking`, so their two endpoints are two of the
four chart-boundary ends `M.saddlePositiveBoundaryEnd p.1 p.2 ρ s`; by
`continuousAt_saddlePositiveBoundaryEnd_scale` these converge to the four
critical ends `M.saddleCriticalBoundaryEnd p ρ` as the level scale tends to
`0`.  Hence at a small enough scale both endpoints of both marked arcs are
captured, and each is identified with the before component whose branch label
is the *second* coordinate `p.2` of the critical end it is near — the label
swap built into `saddleNegativeCommonOrbitCyclicMarking`.

`SaddleChartAvoidBand.eq_of_two_hits` then closes the combinatorics without any
further geometry.  A transported subarc is connected, so its two endpoints give
the *same* before component; consequently the case in which a marked arc runs
from a `p.2 = negative` end to a `p.2 = positive` end is refuted outright by
the merge hypothesis `O₁ ≠ O₂`.  The two marked arcs therefore carry the two
distinct before components, which is `hit₁` and `hit₂`.

### Why this cannot be run inside the present residual

The argument needs chart information *local at the four chart-boundary ends*.
`_hcover` is local at the *centre*, and by the design of the band the marked
arcs are precisely at distance `≥ eps` from the centre — see the note at the
head of this file.  The object which supplies endpoint-local chart information
is the unconditional
`ValueSeparatedSignedMorsePackage.chronologicalSaddleEndpointLocalFiberCover`,
and the scale has to be small enough for
`chronologicalSaddleRecoveryMargin`.  Both live at the chronological package,
one level above `ProductionMorseSaddleBandScaleInputs`, whose scale is
`bandScale` — chosen for the safe time and the flow displacement only.  Closing
`hit₁`/`hit₂` therefore means re-instantiating
`productionMorseSaddleTopologyFrameSupplies_of_bandScale` at
`min (bandScale) (a capture scale)`, carrying the endpoint-local cover into the
residual.  Nothing in that programme is refutable; it is a change of
instantiation, not new geometry.

### The winding loop

`exists_fullChart_param_of_mem_bandScaleCore` records that the compact-core
chart point demanded by `chartWindingLoop_forces_core_chart_point` is exactly
what `_hcover` supplies at the band's own scale, so
`not_chartWindingLoop_of_chart_inside_ball` does not apply and the demand is not
refutable.  Concretely the band boundary
(`SaddleFlowBandMarking.ambientBandCurve`) is the closed circuit

* the two complementary arcs of the two before loops,
* the two complementary arcs of the after loop,
* the four connector flow lines through the four marked cuts,

and a `FullChartWindingLoop` is a chart reading of all seven pieces with total
angle increment `2 π`.  The four after/connector pieces are chart-local: the
after complementary arcs are the two local branch segments, literal `M.param`
images of parameter norm `ρ < M.radius`, and each connector stays within
`bound * 2 * s ^ 2` of a chart-boundary end, hence inside the chart at small
scale by the same capture estimate as above.  The remaining input is that the
two *before* complementary arcs are likewise chart-local, i.e. that the slab
flow carries the marked after exterior arcs onto the before exterior arcs; that
is the one genuinely Morse-theoretic statement still outstanding on the saddle
side. -/

end Submission
