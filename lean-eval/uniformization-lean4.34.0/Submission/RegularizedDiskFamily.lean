import Submission.SurfaceGeneralPosition

open LeanEval.Geometry
open scoped Manifold ContDiff Topology

namespace Submission

open Set

namespace ComplexCoordinateDisk

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

theorem frontier_coordinateDiskFamilyCarrier_subset [T2Space X]
    {n : ℕ} (E : Fin n → ComplexCoordinateDisk X) :
    frontier (coordinateDiskFamilyCarrier E) ⊆
      ⋃ i, (E i).boundaryCarrier := by
  intro p hp
  have hclosed : IsClosed (coordinateDiskFamilyCarrier E) :=
    (coordinateDiskFamilyCarrier_isCompact E).isClosed
  have hpCarrier : p ∈ coordinateDiskFamilyCarrier E :=
    hclosed.frontier_subset hp
  have hpNotInterior : p ∉ interior (coordinateDiskFamilyCarrier E) :=
    (mem_frontier_iff_notMem_interior hpCarrier).mp hp
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hpCarrier
  rw [(E i).carrier_eq_openCarrier_union_boundaryCarrier] at hpi
  rcases hpi with hpOpen | hpBoundary
  · exfalso
    apply hpNotInterior
    apply interior_maximal
      ((E i).openCarrier_subset_carrier.trans
        (subset_iUnion (fun j => (E j).carrier) i))
      (E i).isOpen_openCarrier
    exact hpOpen
  · exact Set.mem_iUnion_of_mem i hpBoundary

/-- All double points of an ordered finite coordinate-circle family. -/
noncomputable def oldDoublePoints {n : ℕ}
    (E : Fin n → ComplexCoordinateDisk X) : Set X :=
  ⋃ ij : {ij : Fin n × Fin n // ij.1 < ij.2},
    (E ij.1.1).boundaryIntersection (E ij.1.2)

theorem oldDoublePoints_finite {n : ℕ}
    (E : Fin n → ComplexCoordinateDisk X)
    (hfinite : ∀ i j, i < j →
      ((E i).boundaryIntersection (E j)).Finite) :
    (oldDoublePoints E).Finite := by
  apply Set.finite_iUnion
  intro ij
  exact hfinite ij.1.1 ij.1.2 ij.2

/-- Squared radial values, in a new template chart, of every old double point. -/
noncomputable def oldDoublePointValues {n : ℕ}
    (E : Fin n → ComplexCoordinateDisk X) (T : ComplexCoordinateDisk X)
    (hfinite : ∀ i j, i < j →
      ((E i).boundaryIntersection (E j)).Finite) : Finset ℝ :=
  (oldDoublePoints_finite E hfinite).toFinset.image fun p =>
    Complex.normSq (T.chart p - T.chart T.center)

theorem mem_oldDoublePointValues {n : ℕ}
    (E : Fin n → ComplexCoordinateDisk X) (T : ComplexCoordinateDisk X)
    (hfinite : ∀ i j, i < j →
      ((E i).boundaryIntersection (E j)).Finite)
    {p : X} (hp : p ∈ oldDoublePoints E) :
    Complex.normSq (T.chart p - T.chart T.center) ∈
      oldDoublePointValues E T hfinite := by
  unfold oldDoublePointValues
  rw [Finset.mem_image]
  refine ⟨p, ?_, rfl⟩
  exact (oldDoublePoints_finite E hfinite).mem_toFinset.mpr hp

theorem normSq_chart_eq_radius_sq_of_mem_boundaryCarrier
    (T E : ComplexCoordinateDisk X) (hc : E.center = T.center)
    {p : X} (hp : p ∈ E.boundaryCarrier) :
    Complex.normSq (T.chart p - T.chart T.center) = E.radius ^ 2 := by
  rcases hp with ⟨w, hw, hwp⟩
  have hwTarget : w ∈ E.chart.target := E.sphere_subset_target hw
  change Complex.normSq
      ((chartAt ℂ T.center) p - (chartAt ℂ T.center) T.center) = _
  rw [← hwp]
  rw [← hc]
  rw [(chartAt ℂ E.center).right_inv hwTarget]
  rw [Complex.normSq_eq_norm_sq]
  rw [Metric.mem_sphere, dist_eq_norm] at hw
  exact congrArg (fun r : ℝ => r ^ 2) hw

/-- A sequentially perturbed finite family.  Every chosen disk remains between its prescribed
inner disk and buffer disk; each later boundary is a regular level relative to every earlier
boundary; and no three ordered boundaries meet. -/
structure RegularizedFamily {n : ℕ}
    (D Dplus : Fin n → ComplexCoordinateDisk X) where
  chosen : Fin n → ComplexCoordinateDisk X
  center_eq : ∀ i, (chosen i).center = (D i).center
  inner_radius_lt : ∀ i, (D i).radius < (chosen i).radius
  outer_radius_lt : ∀ i, (chosen i).radius < (Dplus i).radius
  regular : ∀ i j, i < j → ∀ t,
    t ∈ (chosen i).transitionDomain (Dplus j) →
    (chosen i).squaredRadialTransition (Dplus j) t = (chosen j).radius ^ 2 →
    (fderivWithin ℝ ((chosen i).squaredRadialTransition (Dplus j))
      ((chosen i).transitionDomain (Dplus j)) t).det ≠ 0
  no_triple : ∀ i j k, i < j → j < k →
    (chosen i).boundaryCarrier ∩ (chosen j).boundaryCarrier ∩
      (chosen k).boundaryCarrier = ∅

namespace RegularizedFamily

variable {n : ℕ} {D Dplus : Fin n → ComplexCoordinateDisk X}

theorem chosen_center_eq_buffer (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center) (i : Fin n) :
    (R.chosen i).center = (Dplus i).center :=
  (R.center_eq i).trans (hcenter i)

theorem boundaryIntersection_finite [T2Space X] [IsManifold mℂ 1 X]
    (R : RegularizedFamily D Dplus)
    (hcenter : ∀ i, (D i).center = (Dplus i).center)
    {i j : Fin n} (hij : i < j) :
    ((R.chosen i).boundaryIntersection (R.chosen j)).Finite :=
  (R.chosen i).boundaryIntersection_finite_of_regular
    (Dplus j) (R.chosen j) (R.chosen_center_eq_buffer hcenter j)
      (R.outer_radius_lt j) (R.regular i j hij)

theorem not_mem_three_boundaries (R : RegularizedFamily D Dplus)
    {p : X} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : p ∈ (R.chosen i).boundaryCarrier)
    (hj : p ∈ (R.chosen j).boundaryCarrier)
    (hk : p ∈ (R.chosen k).boundaryCarrier) : False := by
  rcases lt_or_gt_of_ne hij with hijlt | hjilt
  · rcases lt_or_gt_of_ne hjk with hjklt | hkjlt
    · have hp : p ∈ (R.chosen i).boundaryCarrier ∩
          (R.chosen j).boundaryCarrier ∩ (R.chosen k).boundaryCarrier :=
        ⟨⟨hi, hj⟩, hk⟩
      rw [R.no_triple i j k hijlt hjklt] at hp
      exact hp
    · rcases lt_or_gt_of_ne hik with hiklt | hkilt
      · have hp : p ∈ (R.chosen i).boundaryCarrier ∩
            (R.chosen k).boundaryCarrier ∩ (R.chosen j).boundaryCarrier :=
          ⟨⟨hi, hk⟩, hj⟩
        rw [R.no_triple i k j hiklt hkjlt] at hp
        exact hp
      · have hp : p ∈ (R.chosen k).boundaryCarrier ∩
            (R.chosen i).boundaryCarrier ∩ (R.chosen j).boundaryCarrier :=
          ⟨⟨hk, hi⟩, hj⟩
        rw [R.no_triple k i j hkilt hijlt] at hp
        exact hp
  · rcases lt_or_gt_of_ne hik with hiklt | hkilt
    · have hp : p ∈ (R.chosen j).boundaryCarrier ∩
          (R.chosen i).boundaryCarrier ∩ (R.chosen k).boundaryCarrier :=
        ⟨⟨hj, hi⟩, hk⟩
      rw [R.no_triple j i k hjilt hiklt] at hp
      exact hp
    · rcases lt_or_gt_of_ne hjk with hjklt | hkjlt
      · have hp : p ∈ (R.chosen j).boundaryCarrier ∩
            (R.chosen k).boundaryCarrier ∩ (R.chosen i).boundaryCarrier :=
          ⟨⟨hj, hk⟩, hi⟩
        rw [R.no_triple j k i hjklt hkilt] at hp
        exact hp
      · have hp : p ∈ (R.chosen k).boundaryCarrier ∩
            (R.chosen j).boundaryCarrier ∩ (R.chosen i).boundaryCarrier :=
          ⟨⟨hk, hj⟩, hi⟩
        rw [R.no_triple k j i hkjlt hjilt] at hp
        exact hp

/-- The indices of selected boundary circles passing through a point. -/
noncomputable def activeBoundaryIndices (R : RegularizedFamily D Dplus) (p : X) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => p ∈ (R.chosen i).boundaryCarrier

@[simp]
theorem mem_activeBoundaryIndices (R : RegularizedFamily D Dplus) (p : X) (i : Fin n) :
    i ∈ R.activeBoundaryIndices p ↔ p ∈ (R.chosen i).boundaryCarrier := by
  classical
  simp [activeBoundaryIndices]

theorem card_activeBoundaryIndices_le_two (R : RegularizedFamily D Dplus) (p : X) :
    (R.activeBoundaryIndices p).card ≤ 2 := by
  apply Nat.le_of_not_gt
  intro hcard
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ :=
    Finset.two_lt_card_iff.mp hcard
  exact R.not_mem_three_boundaries hij hik hjk
    ((R.mem_activeBoundaryIndices p i).mp hi)
    ((R.mem_activeBoundaryIndices p j).mp hj)
    ((R.mem_activeBoundaryIndices p k).mp hk)

theorem activeBoundaryIndices_nonempty_of_mem_frontier
    [T2Space X] (R : RegularizedFamily D Dplus) {p : X}
    (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen)) :
    (R.activeBoundaryIndices p).Nonempty := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp
    (frontier_coordinateDiskFamilyCarrier_subset R.chosen hp)
  exact ⟨i, (R.mem_activeBoundaryIndices p i).mpr hi⟩

theorem not_mem_carrier_of_inactive_at_frontier
    [T2Space X] (R : RegularizedFamily D Dplus) {p : X}
    (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen))
    {i : Fin n} (hi : i ∉ R.activeBoundaryIndices p) :
    p ∉ (R.chosen i).carrier := by
  intro hpCarrier
  rw [(R.chosen i).carrier_eq_openCarrier_union_boundaryCarrier] at hpCarrier
  rcases hpCarrier with hpOpen | hpBoundary
  · have hpFamily : p ∈ coordinateDiskFamilyCarrier R.chosen :=
      (coordinateDiskFamilyCarrier_isCompact R.chosen).isClosed.frontier_subset hp
    have hpNotInterior : p ∉ interior (coordinateDiskFamilyCarrier R.chosen) :=
      (mem_frontier_iff_notMem_interior hpFamily).mp hp
    apply hpNotInterior
    apply interior_maximal
      ((R.chosen i).openCarrier_subset_carrier.trans
        (subset_iUnion (fun j => (R.chosen j).carrier) i))
      (R.chosen i).isOpen_openCarrier
    exact hpOpen
  · exact hi ((R.mem_activeBoundaryIndices p i).mpr hpBoundary)

/-- An open neighborhood of a frontier point which avoids every inactive disk. -/
noncomputable def inactiveAvoidanceNeighborhood
    (R : RegularizedFamily D Dplus) (p : X) : Set X :=
  ⋂ i : {i : Fin n // i ∉ R.activeBoundaryIndices p},
    (R.chosen i.1).carrierᶜ

theorem isOpen_inactiveAvoidanceNeighborhood [T2Space X]
    (R : RegularizedFamily D Dplus) (p : X) :
    IsOpen (R.inactiveAvoidanceNeighborhood p) := by
  apply isOpen_iInter_of_finite
  intro i
  exact (R.chosen i.1).isCompact_carrier.isClosed.isOpen_compl

theorem mem_inactiveAvoidanceNeighborhood_of_mem_frontier [T2Space X]
    (R : RegularizedFamily D Dplus) {p : X}
    (hp : p ∈ frontier (coordinateDiskFamilyCarrier R.chosen)) :
    p ∈ R.inactiveAvoidanceNeighborhood p := by
  rw [inactiveAvoidanceNeighborhood, Set.mem_iInter]
  intro i
  exact R.not_mem_carrier_of_inactive_at_frontier hp i.2

/-- The union of the carriers whose boundary is active at `p`. -/
noncomputable def activeCarrier (R : RegularizedFamily D Dplus) (p : X) : Set X :=
  ⋃ i ∈ R.activeBoundaryIndices p, (R.chosen i).carrier

theorem inactiveAvoidance_inter_familyCarrier
    (R : RegularizedFamily D Dplus) (p : X) :
    R.inactiveAvoidanceNeighborhood p ∩ coordinateDiskFamilyCarrier R.chosen =
      R.inactiveAvoidanceNeighborhood p ∩ R.activeCarrier p := by
  apply Set.Subset.antisymm
  · intro q hq
    obtain ⟨i, hqi⟩ := Set.mem_iUnion.mp hq.2
    have hiActive : i ∈ R.activeBoundaryIndices p := by
      by_contra hi
      have havoid := Set.mem_iInter.mp hq.1 ⟨i, hi⟩
      exact havoid hqi
    exact ⟨hq.1, Set.mem_iUnion₂_of_mem hiActive hqi⟩
  · intro q hq
    obtain ⟨i, hi, hqi⟩ := Set.mem_iUnion₂.mp hq.2
    exact ⟨hq.1, Set.mem_iUnion_of_mem i hqi⟩

end RegularizedFamily

/-- Successive Sard-regular perturbations of a finite buffered disk family.  At the last step,
the finite forbidden set consists of the radial values of all earlier double points, which is
why the resulting family has no triple point. -/
theorem exists_regularizedFamily [T2Space X] [IsManifold mℂ 1 X] : ∀ {n : ℕ}
    (D Dplus : Fin n → ComplexCoordinateDisk X),
    (∀ i, (D i).center = (Dplus i).center) →
    (∀ i, (D i).radius < (Dplus i).radius) →
    Nonempty (RegularizedFamily D Dplus) := by
  intro n
  induction n with
  | zero =>
      intro D Dplus hcenter hradius
      refine ⟨{
        chosen := fun i => Fin.elim0 i
        center_eq := ?_
        inner_radius_lt := ?_
        outer_radius_lt := ?_
        regular := ?_
        no_triple := ?_ }⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | succ n ih =>
      intro D Dplus hcenter hradius
      let D0 : Fin n → ComplexCoordinateDisk X := fun i => D i.castSucc
      let Dplus0 : Fin n → ComplexCoordinateDisk X := fun i => Dplus i.castSucc
      obtain ⟨R⟩ := ih D0 Dplus0
        (fun i => hcenter i.castSucc) (fun i => hradius i.castSucc)
      have hfinite : ∀ i j, i < j →
          ((R.chosen i).boundaryIntersection (R.chosen j)).Finite := by
        intro i j hij
        exact R.boundaryIntersection_finite (fun k => hcenter k.castSucc) hij
      let forbidden : Finset ℝ :=
        oldDoublePointValues R.chosen (Dplus (Fin.last n)) hfinite
      obtain ⟨E, hEcenter, hEinner, hEouter, hEavoid, hEregular⟩ :=
        exists_regular_perturbation R.chosen (D (Fin.last n))
          (Dplus (Fin.last n)) (hcenter (Fin.last n))
          (hradius (Fin.last n)) forbidden
      let chosen : Fin (n + 1) → ComplexCoordinateDisk X := Fin.snoc R.chosen E
      refine ⟨{
        chosen := chosen
        center_eq := ?_
        inner_radius_lt := ?_
        outer_radius_lt := ?_
        regular := ?_
        no_triple := ?_ }⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [chosen, Fin.snoc_last] using hEcenter
        · simpa only [chosen, Fin.snoc_castSucc, D0] using R.center_eq j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [chosen, Fin.snoc_last] using hEinner
        · simpa only [chosen, Fin.snoc_castSucc, D0] using R.inner_radius_lt j
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [chosen, Fin.snoc_last] using hEouter
        · simpa only [chosen, Fin.snoc_castSucc, Dplus0] using R.outer_radius_lt j
      · intro i j hij t ht hvalue
        cases i using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
        | cast i =>
          cases j using Fin.lastCases with
          | last =>
              have ht' : t ∈ (R.chosen i).transitionDomain (Dplus (Fin.last n)) := by
                simpa only [chosen, Fin.snoc_castSucc] using ht
              have hvalue' :
                  (R.chosen i).squaredRadialTransition (Dplus (Fin.last n)) t =
                    E.radius ^ 2 := by
                simpa only [chosen, Fin.snoc_castSucc, Fin.snoc_last] using hvalue
              simpa only [chosen, Fin.snoc_castSucc, Fin.snoc_last] using
                hEregular i t ht' hvalue'
          | cast j =>
              have hij0 : i < j := by simpa using hij
              have ht' : t ∈ (R.chosen i).transitionDomain (Dplus0 j) := by
                simpa only [chosen, Fin.snoc_castSucc, Dplus0] using ht
              have hvalue' :
                  (R.chosen i).squaredRadialTransition (Dplus0 j) t =
                    (R.chosen j).radius ^ 2 := by
                simpa only [chosen, Fin.snoc_castSucc, Dplus0] using hvalue
              simpa only [chosen, Fin.snoc_castSucc, Dplus0] using
                R.regular i j hij0 t ht' hvalue'
      · intro i j k hij hjk
        cases i using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
        | cast i =>
          cases j using Fin.lastCases with
          | last => exact (not_lt_of_ge (Fin.le_last k) hjk).elim
          | cast j =>
            cases k using Fin.lastCases with
            | cast k =>
                have hij0 : i < j := by simpa using hij
                have hjk0 : j < k := by simpa using hjk
                simpa only [chosen, Fin.snoc_castSucc] using
                  R.no_triple i j k hij0 hjk0
            | last =>
                apply Set.eq_empty_iff_forall_notMem.mpr
                intro p hp
                have hij0 : i < j := by simpa using hij
                have hp' : p ∈
                    (R.chosen i).boundaryCarrier ∩
                      (R.chosen j).boundaryCarrier ∩ E.boundaryCarrier := by
                  simpa only [chosen, Fin.snoc_castSucc, Fin.snoc_last] using hp
                have hpOld : p ∈ oldDoublePoints R.chosen := by
                  exact Set.mem_iUnion_of_mem ⟨(i, j), hij0⟩ hp'.1
                have hpValue := mem_oldDoublePointValues R.chosen
                  (Dplus (Fin.last n)) hfinite hpOld
                have hEq : Complex.normSq
                    ((Dplus (Fin.last n)).chart p -
                      (Dplus (Fin.last n)).chart (Dplus (Fin.last n)).center) =
                    E.radius ^ 2 := by
                  apply normSq_chart_eq_radius_sq_of_mem_boundaryCarrier
                    (Dplus (Fin.last n)) E
                  · exact hEcenter.trans (hcenter (Fin.last n))
                  · exact hp'.2
                rw [hEq] at hpValue
                exact hEavoid hpValue

end ComplexCoordinateDisk

open ComplexCoordinateDisk

/-- A compact set and a chosen point lie in the interior of a compact connected finite disk
union whose boundary circles have been put in the regular, no-triple configuration above. -/
theorem exists_finite_regularized_coordinateDisk_union
    {X : Type*} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace ℂ X] [IsManifold mℂ 1 X]
    {A : Set X} (hA : IsCompact A) (y : X) :
    ∃ (n : ℕ) (D Dplus : Fin n → ComplexCoordinateDisk X)
      (R : ComplexCoordinateDisk.RegularizedFamily D Dplus),
      0 < n ∧
      (∀ i, (D i).center = (Dplus i).center) ∧
      (∀ i, (D i).radius < (Dplus i).radius) ∧
      (∀ i, (D i).carrier ⊆ interior (Dplus i).carrier) ∧
      IsCompact (coordinateDiskFamilyCarrier R.chosen) ∧
      IsConnected (coordinateDiskFamilyCarrier R.chosen) ∧
      A ∪ {y} ⊆ interior (coordinateDiskFamilyCarrier R.chosen) := by
  obtain ⟨n, D, Dplus, hn, hcenter, hradius, hbuffer,
      hDcompact, hDconnected, hcover⟩ :=
    exists_finite_buffered_coordinateDisk_union hA y
  obtain ⟨R⟩ := ComplexCoordinateDisk.exists_regularizedFamily D Dplus hcenter hradius
  have hDChosenOpen : coordinateDiskFamilyCarrier D ⊆
      coordinateDiskFamilyOpenCarrier R.chosen := by
    intro p hp
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    apply Set.mem_iUnion_of_mem i
    exact (D i).carrier_subset_openCarrier_of_center_eq (R.chosen i)
      (R.center_eq i).symm (R.inner_radius_lt i) hpi
  have hDChosen : coordinateDiskFamilyCarrier D ⊆
      coordinateDiskFamilyCarrier R.chosen :=
    hDChosenOpen.trans (coordinateDiskFamilyOpenCarrier_subset R.chosen)
  have hChosenInterior : coordinateDiskFamilyOpenCarrier R.chosen ⊆
      interior (coordinateDiskFamilyCarrier R.chosen) :=
    interior_maximal (coordinateDiskFamilyOpenCarrier_subset R.chosen)
      (coordinateDiskFamilyOpenCarrier_isOpen R.chosen)
  have hyD : y ∈ coordinateDiskFamilyCarrier D :=
    interior_subset (hcover (Or.inr (Set.mem_singleton y)))
  have hyChosen : y ∈ coordinateDiskFamilyCarrier R.chosen := hDChosen hyD
  have hChosenPreconnected :
      IsPreconnected (coordinateDiskFamilyCarrier R.chosen) := by
    apply isPreconnected_of_forall y
    intro p hp
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.mp hp
    let c : X := (D i).center
    have hcD : c ∈ (D i).carrier := by
      exact interior_subset (D i).center_mem_interior
    have hcCore : c ∈ coordinateDiskFamilyCarrier D :=
      Set.mem_iUnion_of_mem i hcD
    have hcChosen : c ∈ (R.chosen i).carrier := by
      dsimp [c]
      rw [← R.center_eq i]
      exact interior_subset (R.chosen i).center_mem_interior
    have hUnionConnected :
        IsConnected ((R.chosen i).carrier ∪ coordinateDiskFamilyCarrier D) := by
      apply IsConnected.union
      · exact ⟨c, hcChosen, hcCore⟩
      · exact (R.chosen i).isConnected_carrier
      · exact hDconnected
    refine ⟨(R.chosen i).carrier ∪ coordinateDiskFamilyCarrier D, ?_,
      Or.inr hyD, Or.inl hpi, hUnionConnected.isPreconnected⟩
    exact union_subset
      (subset_iUnion (fun j => (R.chosen j).carrier) i) hDChosen
  refine ⟨n, D, Dplus, R, hn, hcenter, hradius, hbuffer,
    coordinateDiskFamilyCarrier_isCompact R.chosen,
    ⟨⟨y, hyChosen⟩, hChosenPreconnected⟩, ?_⟩
  exact hcover.trans interior_subset |>.trans hDChosenOpen |>.trans hChosenInterior

end Submission
