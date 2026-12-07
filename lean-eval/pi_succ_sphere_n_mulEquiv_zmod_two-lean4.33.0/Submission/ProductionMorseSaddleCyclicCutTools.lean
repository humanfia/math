import Submission.ProductionMorseSaddlePuncturedArcFlow

/-!
# Generic tools for uniformly indexed cyclic cuts

Four groups of general lemmas about `SimpleClosedOrbitParam.CyclicMarking`
prepared for the oriented cut-order parity argument:

* a finite closed-cover selector for preconnected sets;
* the comparison of the once-around parametrization with the intrinsic flow
  (`flowSign`, `curve_eq_flow_forwardPhaseLift`) and the resulting
  *directional* membership of short flows from a cut's source and target
  marks in that same cut;
* coverage of the whole orbit by the uniform cyclic-cut enumeration;
* endpoint-pair injectivity for the four cuts of a four-marked orbit.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function Metric
open scoped RealInnerProductSpace Topology unitInterval

namespace Submission

/-! ## Preconnected sets in finite closed covers -/

/-- A nonempty preconnected set covered by finitely many closed sets which
pairwise meet the set only trivially is contained in a single cover
element. -/
theorem IsPreconnected.subset_of_finite_closed_cover
    {α : Type*} [TopologicalSpace α] {s : Set α} {m : ℕ}
    (hs : IsPreconnected s) (F : Fin m → Set α)
    (hF : ∀ i, IsClosed (F i))
    (hcover : s ⊆ ⋃ i, F i)
    (hdisj : ∀ i j, i ≠ j → s ∩ (F i ∩ F j) = ∅)
    (hne : s.Nonempty) :
    ∃ i, s ⊆ F i := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i₀, hxi₀⟩ := Set.mem_iUnion.mp (hcover hx)
  refine ⟨i₀, ?_⟩
  have ht'closed : IsClosed (⋃ j ∈ ({j | j ≠ i₀} : Set (Fin m)), F j) := by
    apply Set.Finite.isClosed_biUnion (Set.toFinite _)
    intro j _
    exact hF j
  have hcover' : s ⊆ F i₀ ∪ ⋃ j ∈ ({j | j ≠ i₀} : Set (Fin m)), F j := by
    intro y hy
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp (hcover hy)
    by_cases hj : j = i₀
    · exact Or.inl (hj ▸ hyj)
    · exact Or.inr (Set.mem_biUnion hj hyj)
  have hempty : s ∩ (⋃ j ∈ ({j | j ≠ i₀} : Set (Fin m)), F j) = ∅ := by
    by_contra hcontra
    obtain ⟨y, hys, hyt⟩ := Set.nonempty_iff_ne_empty.mpr hcontra
    have hinter := (isPreconnected_closed_iff.mp hs) (F i₀)
      (⋃ j ∈ ({j | j ≠ i₀} : Set (Fin m)), F j)
      (hF i₀) ht'closed hcover' ⟨x, hx, hxi₀⟩ ⟨y, hys, hyt⟩
    obtain ⟨z, hzs, hzi₀, hzt⟩ := hinter
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hzt
    have hd := hdisj i₀ j (Ne.symm hj)
    have hzmem : z ∈ s ∩ (F i₀ ∩ F j) := ⟨hzs, hzi₀, hzj⟩
    rw [hd] at hzmem
    exact Set.notMem_empty z hzmem
  intro y hy
  rcases hcover' hy with h | h
  · exact h
  · have hymem : y ∈ s ∩ ⋃ j ∈ ({j | j ≠ i₀} : Set (Fin m)), F j := ⟨hy, h⟩
    rw [hempty] at hymem
    exact absurd hymem (Set.notMem_empty y)

variable {n : ℕ}
variable {X : FramedLevelSet n} {V : TamedField X}

namespace SimpleClosedOrbitParam

/-! ## The flow orientation of a once-around parametrization -/

variable (P : SimpleClosedOrbitParam X V)

/-- `1` when the once-around curve runs with the intrinsic flow, `-1` when it
runs against it. -/
def flowSign : ℝ :=
  if P.phaseLift 1 = V.fundamentalPeriod P.hp then 1 else -1

theorem flowSign_mul_self : P.flowSign * P.flowSign = 1 := by
  rw [flowSign]
  split_ifs <;> norm_num

theorem flowSign_ne_zero : P.flowSign ≠ 0 := by
  rw [flowSign]
  split_ifs <;> norm_num

theorem flowSign_eq_one_or_neg_one :
    P.flowSign = 1 ∨ P.flowSign = -1 := by
  rw [flowSign]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem phaseLift_eq_flowSign_mul_forward (w : I) :
    P.phaseLift w = P.flowSign * P.forwardPhaseLift w := by
  rw [flowSign, forwardPhaseLift]
  split_ifs
  · rw [one_mul]
  · simp

/-- The explicit once-around curve is the intrinsic flow evaluated at the
signed forward lift. -/
theorem curve_eq_flow_forwardPhaseLift (w : I) :
    P.curve w = V.flow P.p (P.flowSign * P.forwardPhaseLift w) := by
  have hphase : P.phase w = ((P.phaseLift w : ℝ) :
      AddCircle (V.fundamentalPeriod P.hp)) := (P.phaseLift_coe w).symm
  have h := P.orbitCircleHomeomorph_phase w
  rw [hphase] at h
  have hcoe := congrArg Subtype.val h
  rw [V.orbitCircleHomeomorph_coe P.hp (P.phaseLift w)] at hcoe
  have hcurve : P.curve w = V.flow P.p (P.phaseLift w) := hcoe.symm
  rw [hcurve, P.phaseLift_eq_flowSign_mul_forward w]

/-- Every orbit point is on the once-around curve. -/
theorem mem_range_curve_of_mem_orbit {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ V.orbit P.p) : x ∈ Set.range P.curve := by
  obtain ⟨u, hu⟩ := P.exists_curve_eq_of_mem_orbit hx
  exact ⟨u, hu⟩

namespace CyclicMarking

variable {P}
variable {k : ℕ}

/-! ## Coverage of the orbit by the uniform cut enumeration -/

/-- Every orbit point lies in some uniformly indexed cyclic cut. -/
theorem exists_mem_cyclicCutRange (A : P.CyclicMarking k)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ V.orbit P.p) :
    ∃ i : Fin (k + 1), x ∈ A.cyclicCutRange i := by
  classical
  obtain ⟨u, hu⟩ := P.exists_curve_eq_of_mem_orbit hx
  by_cases hlow : u ≤ A.sortedMark 0
  · refine ⟨Fin.last k, ?_⟩
    rw [A.cyclicCutRange_last, A.range_wrapSubpath]
    exact ⟨u, Or.inr ⟨u.property.1, hlow⟩, hu⟩
  by_cases hhigh : A.sortedMark (Fin.last k) ≤ u
  · refine ⟨Fin.last k, ?_⟩
    rw [A.cyclicCutRange_last, A.range_wrapSubpath]
    exact ⟨u, Or.inl ⟨hhigh, u.property.2⟩, hu⟩
  push_neg at hlow hhigh
  -- find the greatest sorted index whose mark is at most `u`
  let Q : ℕ → Prop := fun m => ∃ h : m < k + 1, A.sortedMark ⟨m, h⟩ ≤ u
  have hQ0 : Q 0 := ⟨Nat.succ_pos k, hlow.le⟩
  have hm₀le : Nat.findGreatest Q k ≤ k := Nat.findGreatest_le (P := Q) k
  have hm₀Q : Q (Nat.findGreatest Q k) :=
    Nat.findGreatest_spec (Nat.zero_le k) hQ0
  obtain ⟨hm₀lt, hm₀mark⟩ := hm₀Q
  have hm₀ne : Nat.findGreatest Q k ≠ k := by
    intro heq
    apply absurd hm₀mark
    push_neg
    have hlast : (⟨Nat.findGreatest Q k, hm₀lt⟩ : Fin (k + 1)) =
        Fin.last k := by
      apply Fin.ext
      simpa using heq
    rw [hlast]
    exact hhigh
  have hm₀ltk : Nat.findGreatest Q k < k := lt_of_le_of_ne hm₀le hm₀ne
  have hnext : ¬ Q (Nat.findGreatest Q k + 1) := by
    intro hQnext
    have hle := Nat.le_findGreatest (Nat.succ_le_of_lt hm₀ltk) hQnext
    omega
  have hunext : u ≤ A.sortedMark
      (⟨Nat.findGreatest Q k, hm₀ltk⟩ : Fin k).succ := by
    by_contra hcon
    push_neg at hcon
    exact hnext ⟨Nat.succ_lt_succ hm₀ltk, hcon.le⟩
  refine ⟨(⟨Nat.findGreatest Q k, hm₀ltk⟩ : Fin k).castSucc, ?_⟩
  rw [A.cyclicCutRange_castSucc, A.range_adjacentSubpath]
  exact ⟨u, ⟨hm₀mark, hunext⟩, hu⟩

/-! ## Marked points inside a cut are its endpoints -/

/-- A marked point on a uniformly indexed cut is one of the two endpoint
labels of that cut. -/
theorem point_mem_cyclicCutRange_cases (A : P.CyclicMarking k)
    {l : Fin (k + 1)} {i : Fin (k + 1)}
    (h : A.point l ∈ A.cyclicCutRange i) :
    l = A.cyclicCutSourceLabel i ∨ l = A.cyclicCutTargetLabel i := by
  induction i using Fin.lastCases with
  | last =>
      rw [A.cyclicCutRange_last] at h
      have hcase := A.point_mem_range_wrapSubpath l h
      rcases hcase with hcase | hcase
      · left
        rw [cyclicCutSourceLabel, Fin.lastCases_last]
        exact hcase
      · right
        rw [cyclicCutTargetLabel, Fin.lastCases_last]
        exact hcase
  | cast r =>
      rw [A.cyclicCutRange_castSucc] at h
      have hcase := A.point_mem_range_adjacentSubpath r l h
      rcases hcase with hcase | hcase
      · left
        rw [cyclicCutSourceLabel, Fin.lastCases_castSucc]
        exact hcase
      · right
        rw [cyclicCutTargetLabel, Fin.lastCases_castSucc]
        exact hcase

/-! ## Endpoint-pair injectivity on a four-marked orbit -/

theorem cyclicCutSourceLabel_eq_sortedLabel
    (A : P.CyclicMarking k) (i : Fin (k + 1)) :
    A.cyclicCutSourceLabel i = A.sortedLabel i := by
  induction i using Fin.lastCases with
  | last => rw [cyclicCutSourceLabel, Fin.lastCases_last]
  | cast r => rw [cyclicCutSourceLabel, Fin.lastCases_castSucc]

theorem cyclicCutTargetLabel_eq_sortedLabel
    (A : P.CyclicMarking k) (i : Fin (k + 1)) :
    A.cyclicCutTargetLabel i =
      A.sortedLabel (Fin.lastCases 0 (fun j : Fin k => j.succ) i) := by
  induction i using Fin.lastCases with
  | last => rw [cyclicCutTargetLabel, Fin.lastCases_last, Fin.lastCases_last]
  | cast r =>
      rw [cyclicCutTargetLabel, Fin.lastCases_castSucc, Fin.lastCases_castSucc]

theorem targetIndex_val (A : P.CyclicMarking k) (i : Fin (k + 1)) :
    ((Fin.lastCases 0 (fun j : Fin k => j.succ) i : Fin (k + 1)) : ℕ) =
      ((i : ℕ) + 1) % (k + 1) := by
  induction i using Fin.lastCases with
  | last =>
      rw [Fin.lastCases_last]
      simp [Nat.mod_self]
  | cast r =>
      rw [Fin.lastCases_castSucc]
      have hlt : (r : ℕ) + 1 < k + 1 := Nat.succ_lt_succ r.isLt
      simp [Nat.mod_eq_of_lt hlt]

/-- On a four-marked orbit, two cuts with the same unordered endpoint-label
pair coincide. -/
theorem cyclicCut_eq_of_endpointPair_eq (A : P.CyclicMarking 3)
    {i j : Fin 4}
    (h : (A.cyclicCutSourceLabel i = A.cyclicCutSourceLabel j ∧
        A.cyclicCutTargetLabel i = A.cyclicCutTargetLabel j) ∨
      (A.cyclicCutSourceLabel i = A.cyclicCutTargetLabel j ∧
        A.cyclicCutTargetLabel i = A.cyclicCutSourceLabel j)) :
    i = j := by
  rcases h with ⟨h₁, _⟩ | ⟨h₁, h₂⟩
  · rw [A.cyclicCutSourceLabel_eq_sortedLabel i,
      A.cyclicCutSourceLabel_eq_sortedLabel j] at h₁
    exact A.sortedLabel.injective h₁
  · rw [A.cyclicCutSourceLabel_eq_sortedLabel i,
      A.cyclicCutTargetLabel_eq_sortedLabel j] at h₁
    rw [A.cyclicCutTargetLabel_eq_sortedLabel i,
      A.cyclicCutSourceLabel_eq_sortedLabel j] at h₂
    have e₁ : (i : ℕ) = ((j : ℕ) + 1) % 4 := by
      have hval := congrArg (fun x : Fin 4 => (x : ℕ))
        (A.sortedLabel.injective h₁)
      simpa [A.targetIndex_val j] using hval
    have e₂ : ((i : ℕ) + 1) % 4 = (j : ℕ) := by
      have hval := congrArg (fun x : Fin 4 => (x : ℕ))
        (A.sortedLabel.injective h₂)
      simpa [A.targetIndex_val i] using hval
    have hi := i.isLt
    have hj := j.isLt
    apply Fin.ext
    omega

/-- The uniform source-label enumeration is injective. -/
theorem cyclicCutSourceLabel_injective (A : P.CyclicMarking k) :
    Injective A.cyclicCutSourceLabel := by
  intro i j hij
  rw [A.cyclicCutSourceLabel_eq_sortedLabel i,
    A.cyclicCutSourceLabel_eq_sortedLabel j] at hij
  exact A.sortedLabel.injective hij

/-- The uniform target-label enumeration on a four-marked orbit is
injective. -/
theorem cyclicCutTargetLabel_injective (A : P.CyclicMarking 3) :
    Injective A.cyclicCutTargetLabel := by
  intro i j hij
  rw [A.cyclicCutTargetLabel_eq_sortedLabel i,
    A.cyclicCutTargetLabel_eq_sortedLabel j] at hij
  have hval := congrArg (fun x : Fin 4 => (x : ℕ))
    (A.sortedLabel.injective hij)
  simp only [A.targetIndex_val] at hval
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  omega

/-! ## Directional flow membership at the two ends of a cut -/

/-- **Directional flow membership.**  Flowing forward (with the curve's
orientation sign) from a cut's source mark stays inside that cut for a
positive time margin, and likewise flowing backward from its target mark. -/
theorem exists_flow_mem_cyclicCutRange (A : P.CyclicMarking k)
    (i : Fin (k + 1)) :
    ∃ δ > 0, ∀ d : ℝ, 0 < d → d < δ →
      V.flow (A.point (A.cyclicCutSourceLabel i)) (P.flowSign * d) ∈
        A.cyclicCutRange i ∧
      V.flow (A.point (A.cyclicCutTargetLabel i)) (-(P.flowSign * d)) ∈
        A.cyclicCutRange i := by
  classical
  have hT : 0 < V.fundamentalPeriod P.hp := V.fundamentalPeriod_pos P.hp
  have hflowshift : ∀ (w : I) (d : ℝ),
      V.flow (P.curve w) d =
        V.flow P.p (P.flowSign * P.forwardPhaseLift w + d) := by
    intro w d
    rw [P.curve_eq_flow_forwardPhaseLift w]
    exact congrFun (V.flow_shift P.p (P.flowSign * P.forwardPhaseLift w)) d
  have hrealize : ∀ (a b : I), a ≤ b → ∀ ℓ : ℝ,
      P.forwardPhaseLift a ≤ ℓ → ℓ ≤ P.forwardPhaseLift b →
      ∃ w : I, w ∈ Set.Icc a b ∧ P.forwardPhaseLift w = ℓ := by
    intro a b hab ℓ hla hlb
    have hIV := intermediate_value_Icc hab
      (P.forwardPhaseLift.continuous.continuousOn (s := Set.Icc a b))
    obtain ⟨w, hw, hwl⟩ := hIV ⟨hla, hlb⟩
    exact ⟨w, hw, hwl⟩
  have hcurve_flow : ∀ ℓ : ℝ, ∀ w : I, P.forwardPhaseLift w = ℓ →
      V.flow P.p (P.flowSign * ℓ) = P.curve w := by
    intro ℓ w hw
    rw [P.curve_eq_flow_forwardPhaseLift w, hw]
  induction i using Fin.lastCases with
  | last =>
      have hLperiod : P.forwardPhaseLift (A.sortedMark (Fin.last k)) <
          V.fundamentalPeriod P.hp :=
        A.forwardSortedMark_lt_period (Fin.last k)
      have h0nonneg : 0 ≤ P.forwardPhaseLift (A.sortedMark 0) :=
        A.forwardSortedMark_nonneg 0
      refine ⟨V.fundamentalPeriod P.hp -
        P.forwardPhaseLift (A.sortedMark (Fin.last k)), by linarith, ?_⟩
      intro d hd hdlt
      constructor
      · -- source side of the wrap cut
        have hsrc : A.point (A.cyclicCutSourceLabel (Fin.last k)) =
            P.curve (A.sortedMark (Fin.last k)) := by
          rw [A.cyclicCutSourceLabel_eq_sortedLabel]
          exact (A.curve_mark _).symm
        rw [hsrc, hflowshift]
        have hmul : P.flowSign * P.forwardPhaseLift
              (A.sortedMark (Fin.last k)) + P.flowSign * d =
            P.flowSign * (P.forwardPhaseLift
              (A.sortedMark (Fin.last k)) + d) := by ring
        rw [hmul]
        obtain ⟨w, hwmem, hwl⟩ := hrealize (A.sortedMark (Fin.last k)) 1
          (show A.sortedMark (Fin.last k) ≤ (1 : I) from
            (A.sortedMark (Fin.last k)).property.2)
          (P.forwardPhaseLift (A.sortedMark (Fin.last k)) + d)
          (by linarith)
          (by rw [P.forwardPhaseLift_one]; linarith)
        rw [hcurve_flow _ w hwl]
        rw [A.cyclicCutRange_last, A.range_wrapSubpath]
        exact ⟨w, Or.inl hwmem, rfl⟩
      · -- target side of the wrap cut
        have htgt : A.point (A.cyclicCutTargetLabel (Fin.last k)) =
            P.curve (A.sortedMark 0) := by
          rw [cyclicCutTargetLabel, Fin.lastCases_last]
          exact (A.curve_mark _).symm
        rw [htgt, hflowshift]
        by_cases hcase : d ≤ P.forwardPhaseLift (A.sortedMark 0)
        · have hmul : P.flowSign * P.forwardPhaseLift (A.sortedMark 0) +
              -(P.flowSign * d) =
              P.flowSign * (P.forwardPhaseLift (A.sortedMark 0) - d) := by
            ring
          rw [hmul]
          obtain ⟨w, hwmem, hwl⟩ := hrealize 0 (A.sortedMark 0)
            (show (0 : I) ≤ A.sortedMark 0 from (A.sortedMark 0).property.1)
            (P.forwardPhaseLift (A.sortedMark 0) - d)
            (by rw [P.forwardPhaseLift_zero]; linarith)
            (by linarith)
          rw [hcurve_flow _ w hwl]
          rw [A.cyclicCutRange_last, A.range_wrapSubpath]
          exact ⟨w, Or.inr hwmem, rfl⟩
        · push_neg at hcase
          have hper : ∀ s : ℝ, V.flow P.p
              (s - P.flowSign * V.fundamentalPeriod P.hp) =
              V.flow P.p s := by
            intro s
            rcases P.flowSign_eq_one_or_neg_one with hsgn | hsgn
            · rw [hsgn, one_mul]
              exact (V.fundamentalPeriod_periodic P.hp).sub_eq s
            · rw [hsgn]
              have h := V.fundamentalPeriod_periodic P.hp s
              simpa [sub_neg_eq_add, neg_mul, one_mul] using h
          have hmul : P.flowSign * P.forwardPhaseLift (A.sortedMark 0) +
              -(P.flowSign * d) =
              P.flowSign * (V.fundamentalPeriod P.hp +
                P.forwardPhaseLift (A.sortedMark 0) - d) -
                P.flowSign * V.fundamentalPeriod P.hp := by
            ring
          rw [hmul, hper]
          obtain ⟨w, hwmem, hwl⟩ := hrealize (A.sortedMark (Fin.last k)) 1
            (show A.sortedMark (Fin.last k) ≤ (1 : I) from
              (A.sortedMark (Fin.last k)).property.2)
            (V.fundamentalPeriod P.hp +
              P.forwardPhaseLift (A.sortedMark 0) - d)
            (by linarith)
            (by rw [P.forwardPhaseLift_one]; linarith)
          rw [hcurve_flow _ w hwl]
          rw [A.cyclicCutRange_last, A.range_wrapSubpath]
          exact ⟨w, Or.inl hwmem, rfl⟩
  | cast r =>
      have hablt : A.sortedMark r.castSucc < A.sortedMark r.succ :=
        A.sortedMark_strictMono Fin.castSucc_lt_succ
      have hliftlt : P.forwardPhaseLift (A.sortedMark r.castSucc) <
          P.forwardPhaseLift (A.sortedMark r.succ) :=
        P.forwardPhaseLift_strictMono hablt
      refine ⟨P.forwardPhaseLift (A.sortedMark r.succ) -
        P.forwardPhaseLift (A.sortedMark r.castSucc), by linarith, ?_⟩
      intro d hd hdlt
      constructor
      · have hsrc : A.point (A.cyclicCutSourceLabel r.castSucc) =
            P.curve (A.sortedMark r.castSucc) := by
          rw [A.cyclicCutSourceLabel_eq_sortedLabel]
          exact (A.curve_mark _).symm
        rw [hsrc, hflowshift]
        have hmul : P.flowSign * P.forwardPhaseLift
              (A.sortedMark r.castSucc) + P.flowSign * d =
            P.flowSign * (P.forwardPhaseLift
              (A.sortedMark r.castSucc) + d) := by ring
        rw [hmul]
        obtain ⟨w, hwmem, hwl⟩ := hrealize (A.sortedMark r.castSucc)
          (A.sortedMark r.succ) hablt.le
          (P.forwardPhaseLift (A.sortedMark r.castSucc) + d)
          (by linarith) (by linarith)
        rw [hcurve_flow _ w hwl]
        rw [A.cyclicCutRange_castSucc, A.range_adjacentSubpath]
        exact ⟨w, hwmem, rfl⟩
      · have htgt : A.point (A.cyclicCutTargetLabel r.castSucc) =
            P.curve (A.sortedMark r.succ) := by
          rw [cyclicCutTargetLabel, Fin.lastCases_castSucc]
          exact (A.curve_mark _).symm
        rw [htgt, hflowshift]
        have hmul : P.flowSign * P.forwardPhaseLift (A.sortedMark r.succ) +
            -(P.flowSign * d) =
            P.flowSign * (P.forwardPhaseLift (A.sortedMark r.succ) - d) := by
          ring
        rw [hmul]
        obtain ⟨w, hwmem, hwl⟩ := hrealize (A.sortedMark r.castSucc)
          (A.sortedMark r.succ) hablt.le
          (P.forwardPhaseLift (A.sortedMark r.succ) - d)
          (by linarith) (by linarith)
        rw [hcurve_flow _ w hwl]
        rw [A.cyclicCutRange_castSucc, A.range_adjacentSubpath]
        exact ⟨w, hwmem, rfl⟩

end CyclicMarking

end SimpleClosedOrbitParam

end Submission
