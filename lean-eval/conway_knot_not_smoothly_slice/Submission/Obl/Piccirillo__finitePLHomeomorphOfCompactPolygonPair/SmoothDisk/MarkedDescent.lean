import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.O308.NormalCrossings

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk

open Set Function Metric Source.Obl.hs_double_cover_embedded_disk_descent

/-- The parameter circle on the unit disk. -/
def diskRim : Set Disk := {z | ‖(z : ℂ)‖ = 1}

/-- A disk with at most double points and smooth local half-sheet charts.
Its rim is the entire inverse image of the physical zero level. -/
def NeatImmersion {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ)
    (d : C(Disk,Y)) : Prop :=
  AtMostDouble d ∧ (∀ z : Disk, ρ (q (d z)) = 0 ↔ z ∈ diskRim) ∧ ImmersedCharts q ρ d

/-- Every double point is interior if the original rim has singleton fibers there.
Hence any component needed for surgery can be taken in the interior. -/
theorem interior_collisions_of_marked_rim {Y : Type*} [TopologicalSpace Y]
    {q : Y → E} {ρ : E → ℝ} {d : C(Disk,Y)} (hd : NeatImmersion q ρ d)
    (rim : InjOn d diskRim) (multiple : ¬Injective d) :
    ∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.val.1 : ℂ)‖ < 1 := by
  classical
  obtain ⟨z,w,eq,ne⟩ : ∃ z w, d z = d w ∧ z ≠ w := by
    by_contra none
    apply multiple
    intro x y same
    by_contra ne
    exact none ⟨x,y,same,ne⟩
  refine ⟨⟨(z,w),ne,eq⟩,fun v _ => ?_⟩
  obtain ⟨hne,hpair⟩ := v.property
  have eq' : d v.val.1 = d v.val.2 := hpair
  refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp v.val.1.property) ?_
  intro hv
  have hz := (hd.2.1 v.val.1).mpr hv
  rw [eq'] at hz
  exact hne (rim hv ((hd.2.1 v.val.2).mp hz) eq')

/-- Any disk property preserved by an interior surgery is retained by the
embedded replacement with the same prescribed rim. -/
theorem marked_disk_of_circle_reductions_with {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → E} {ρ : E → ℝ} (hq : IsLocalHomeomorph q) {j : Disk → Y} (rim : InjOn j diskRim)
    (d₀ : C(Disk,Y)) (geom : NeatImmersion q ρ d₀) (normal : NormalCrossings q ρ d₀)
    (marked : EqOn d₀ j diskRim)
    {P : C(Disk,Y) → Prop} (initial : P d₀)
    (surgery : ∀ d : C(Disk,Y), NeatImmersion q ρ d → NormalCrossings q ρ d → P d →
      (∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.val.1 : ℂ)‖ < 1) →
      ∃ e : C(Disk,Y), NeatImmersion q ρ e ∧ NormalCrossings q ρ e ∧
        EqOn e d diskRim ∧ diagramComplexity e < diagramComplexity d ∧ P e) :
    ∃ e : C(Disk,Y), Injective e ∧ EqOn e j diskRim ∧
      (∀ z : Disk, ρ (q (e z)) = 0 ↔ z ∈ diskRim) ∧ NeatCharts q ρ e ∧ P e := by
  generalize hc : diagramComplexity d₀ = n
  induction n using Nat.strong_induction_on generalizing d₀ with
  | ind n ih =>
    by_cases inj : Injective d₀
    · exact ⟨d₀,inj,marked,geom.2.1,geom.2.2.to_neatCharts hq inj,initial⟩
    have irim : InjOn d₀ diskRim := fun x hx y hy eq =>
      rim hx hy ((marked hx).symm.trans (eq.trans (marked hy)))
    obtain ⟨e,ge,ne,me,small,pe⟩ := surgery d₀ geom normal initial (interior_collisions_of_marked_rim geom irim inj)
    exact ih (diagramComplexity e) (hc ▸ small) e ge ne (me.trans marked) pe rfl

/-- Starting at a normal disk with a specified rim, a strictly decreasing
circle surgery suffices to produce a neat embedding with that exact marking. -/
theorem marked_disk_of_circle_reductions {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : Y → E} {ρ : E → ℝ} (hq : IsLocalHomeomorph q) {j : Disk → Y} (rim : InjOn j diskRim)
    (d₀ : C(Disk,Y)) (geom : NeatImmersion q ρ d₀) (normal : NormalCrossings q ρ d₀)
    (marked : EqOn d₀ j diskRim)
    (surgery : ∀ d : C(Disk,Y), NeatImmersion q ρ d → NormalCrossings q ρ d →
      (∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.val.1 : ℂ)‖ < 1) →
      ∃ e : C(Disk,Y), NeatImmersion q ρ e ∧ NormalCrossings q ρ e ∧
        EqOn e d diskRim ∧ diagramComplexity e < diagramComplexity d) :
    ∃ e : C(Disk,Y), Injective e ∧ EqOn e j diskRim ∧
      (∀ z : Disk, ρ (q (e z)) = 0 ↔ z ∈ diskRim) ∧ NeatCharts q ρ e := by
  obtain ⟨e,inj,fixed,level,charts,_⟩ := marked_disk_of_circle_reductions_with
    hq rim d₀ geom normal marked (P := fun _ => True) trivial (fun d hd hn _ hc => by
      obtain ⟨f,hf,nf,eq,less⟩ := surgery d hd hn hc
      exact ⟨f,hf,nf,eq,less,trivial⟩)
  exact ⟨e,inj,fixed,level,charts⟩

/-- The two operations for descending a disk whose physical rim is prescribed. -/
structure MarkedDiskOperations {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ) : Prop where
  position : ∀ d : C(Disk,Y), NeatImmersion q ρ d → InjOn d diskRim →
    ∃ e : C(Disk,Y), NeatImmersion q ρ e ∧ NormalCrossings q ρ e ∧ EqOn e d diskRim
  circle : ∀ d : C(Disk,Y), NeatImmersion q ρ d → NormalCrossings q ρ d →
    (∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.val.1 : ℂ)‖ < 1) →
    ∃ e : C(Disk,Y), NeatImmersion q ρ e ∧ NormalCrossings q ρ e ∧
      EqOn e d diskRim ∧ diagramComplexity e < diagramComplexity d

/-- An embedded disk upstairs descends with pointwise prescribed rim whenever
the projected rim is injective and the two relative disk operations hold. -/
theorem MarkedDiskOperations.descend {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {p : X → Y} {q : Y → E} {ρ : E → ℝ} (ops : MarkedDiskOperations q ρ)
    (hp : IsCoveringMapOn p (range p)) (hc : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2)
    (hq : IsLocalHomeomorph q) {d : C(Disk,X)} (hi : Injective d)
    (level : ∀ z : Disk, ρ (q (p (d z))) = 0 ↔ z ∈ diskRim)
    (charts : NeatCharts (q ∘ p) ρ d) (rim : InjOn (p ∘ d) diskRim) :
    ∃ e : C(Disk,Y), Injective e ∧ EqOn e (p ∘ d) diskRim ∧
      (∀ z : Disk, ρ (q (e z)) = 0 ↔ z ∈ diskRim) ∧ NeatCharts q ρ e := by
  let g := (⟨p,(localHomeomorph_of_covering_range hp).continuous⟩ : C(X,Y)).comp d
  have geom : NeatImmersion q ρ g := by
    refine ⟨?_,level,charts.project (localHomeomorph_of_covering_range hp) hi⟩
    intro z w u zw zu
    by_cases a : z = w
    · exact Or.inl a
    by_cases b : z = u
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (no_triple_points hc hi ⟨a,zw⟩ ⟨b,zu⟩))
  obtain ⟨e,ge,ne,fixed⟩ := ops.position g geom rim
  exact marked_disk_of_circle_reductions hq rim e ge ne fixed ops.circle

/-- A neat embedded disk over a specified physical boundary loop. -/
def MarkedLevelDisk {Y : Type*} [TopologicalSpace Y] (q : Y → E) (ρ : E → ℝ) (j : Disk → E) : Prop :=
  ∃ d : C(Disk,Y), Injective d ∧ EqOn (q ∘ d) j diskRim ∧
    (∀ z : Disk, ρ (q (d z)) = 0 ↔ z ∈ diskRim) ∧ NeatCharts q ρ d

/-- A single step of a covering tower retains the physical parametrization. -/
theorem MarkedDiskOperations.descend_level {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {p : X → Y} {q : Y → E} {ρ : E → ℝ} {j : Disk → E}
    (ops : MarkedDiskOperations q ρ) (hq : IsLocalHomeomorph q)
    (hp : IsCoveringMapOn p (range p)) (hc : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2)
    (rim : InjOn j diskRim) (up : MarkedLevelDisk (q ∘ p) ρ j) : MarkedLevelDisk q ρ j := by
  obtain ⟨d,inj,mark,level,charts⟩ := up
  have projected : InjOn (p ∘ d) diskRim := fun x hx y hy eq =>
    rim hx hy ((mark hx).symm.trans ((congrArg q eq).trans (mark hy)))
  obtain ⟨e,ie,edge,lev,chart⟩ := ops.descend hp hc hq inj level charts projected
  exact ⟨e,ie,fun x hx => (congrArg q (edge hx)).trans (mark hx),lev,chart⟩

/-- Iterating double-cover descent yields a neat embedded disk downstairs with
the original parametrization of its physical rim, at any finite tower height. -/
theorem descend_marked_tower {X : ℕ → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    (q : (i : ℕ) → X i → E) (p : (i : ℕ) → X (i+1) → X i) {ρ : E → ℝ} {j : Disk → E}
    (rim : InjOn j diskRim) (n : ℕ)
    (step : ∀ i < n, q (i+1) = q i ∘ p i ∧ MarkedDiskOperations (q i) ρ ∧
      IsLocalHomeomorph (q i) ∧ IsCoveringMapOn (p i) (range (p i)) ∧
      ∀ y ∈ range (p i), Nat.card ↥((p i) ⁻¹' {y}) = 2)
    (up : MarkedLevelDisk (q n) ρ j) : MarkedLevelDisk (q 0) ρ j := by
  induction n with
  | zero => exact up
  | succ n ih =>
    obtain ⟨eq,ops,localQ,cover,two⟩ := step n (Nat.lt_succ_self n)
    apply ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    exact ops.descend_level localQ cover two rim (eq ▸ up)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk
