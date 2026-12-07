import Submission.JordanSignedDistance

namespace Submission.JordanLoops

open Set

variable {X : Type*} [TopologicalSpace X] {x y : X}

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

/-- Traverse `p` from `x` to `y` on `[0, 1]`, then traverse `q` backwards
from `y` to `x` on `[1, 2]`.  Outside this interval the path extensions make
the definition harmless. -/
noncomputable def twoPathLine (p q : Path x y) (t : ℝ) : X :=
  if t ≤ 1 then p.extend t else q.extend (2 - t)

lemma continuous_twoPathLine (p q : Path x y) :
    Continuous (twoPathLine p q) := by
  unfold twoPathLine
  exact Continuous.if_le p.continuous_extend
    (q.continuous_extend.comp (continuous_const.sub continuous_id))
    continuous_id continuous_const (by norm_num)

lemma twoPathLine_mem_range_union (p q : Path x y) (t : ℝ) :
    twoPathLine p q t ∈ Set.range p ∪ Set.range q := by
  by_cases ht : t ≤ 1
  · apply Set.mem_union_left
    rw [twoPathLine, if_pos ht, ← p.extend_range]
    exact ⟨t, rfl⟩
  · apply Set.mem_union_right
    rw [twoPathLine, if_neg ht, ← q.extend_range]
    exact ⟨2 - t, rfl⟩

@[simp]
lemma twoPathLine_zero (p q : Path x y) :
    twoPathLine p q 0 = x := by
  simp [twoPathLine]

@[simp]
lemma twoPathLine_two (p q : Path x y) :
    twoPathLine p q 2 = x := by
  simp [twoPathLine]

/-- On a half-open period, the two-path parametrization is injective when
the paths themselves are injective and their closed carriers meet only at
their common endpoints. -/
lemma injOn_twoPathLine_Ico
    (p q : Path x y) (hp : Function.Injective p)
    (hq : Function.Injective q)
    (hinter : Set.range p ∩ Set.range q ⊆ {x, y}) :
    Set.InjOn (twoPathLine p q) (Set.Ico 0 2) := by
  have hcross :
      ∀ {t s : ℝ}, t ∈ Set.Ico (0 : ℝ) 2 →
        s ∈ Set.Ico (0 : ℝ) 2 → t ≤ 1 → ¬s ≤ 1 →
        twoPathLine p q t ≠ twoPathLine p q s := by
    intro t s ht hs htone hsone hts
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, htone⟩
    have hsI : 2 - s ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> linarith [hs.2, lt_of_not_ge hsone]
    simp only [twoPathLine, if_pos htone, if_neg hsone,
      Path.extend_apply p htI, Path.extend_apply q hsI] at hts
    let tp : unitInterval := ⟨t, htI⟩
    let qs : unitInterval := ⟨2 - s, hsI⟩
    have hmeet : p tp ∈ Set.range p ∩ Set.range q := by
      refine ⟨⟨tp, rfl⟩, qs, ?_⟩
      simpa [tp, qs] using hts.symm
    have hend := hinter hmeet
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hend
    rcases hend with hend | hend
    · have hqzero : qs = 0 := by
        apply hq
        have : q qs = x := by
          simpa [tp, qs] using hts.symm.trans hend
        simpa using this
      have hreal : 2 - s = 0 :=
        congrArg (fun z : unitInterval => (z : ℝ)) hqzero
      linarith [hs.2]
    · have hqone : qs = 1 := by
        apply hq
        have : q qs = y := by
          simpa [tp, qs] using hts.symm.trans hend
        simpa using this
      have hreal : 2 - s = 1 :=
        congrArg (fun z : unitInterval => (z : ℝ)) hqone
      linarith [lt_of_not_ge hsone]
  intro t ht s hs hts
  by_cases htone : t ≤ 1
  · by_cases hsone : s ≤ 1
    · have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, htone⟩
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hsone⟩
      simp only [twoPathLine, if_pos htone, if_pos hsone,
        Path.extend_apply p htI, Path.extend_apply p hsI] at hts
      have heq :
          (⟨t, htI⟩ : unitInterval) = ⟨s, hsI⟩ :=
        hp hts
      exact congrArg (fun z : unitInterval => (z : ℝ)) heq
    · exact (hcross ht hs htone hsone hts).elim
  · by_cases hsone : s ≤ 1
    · exact (hcross hs ht hsone htone hts.symm).elim
    · have htI : 2 - t ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [ht.2, lt_of_not_ge htone]
      have hsI : 2 - s ∈ Set.Icc (0 : ℝ) 1 := by
        constructor <;> linarith [hs.2, lt_of_not_ge hsone]
      simp only [twoPathLine, if_neg htone, if_neg hsone,
        Path.extend_apply q htI, Path.extend_apply q hsI] at hts
      have heq :
          (⟨2 - t, htI⟩ : unitInterval) =
            ⟨2 - s, hsI⟩ :=
        hq hts
      have hreal :
          2 - t = 2 - s :=
        congrArg (fun z : unitInterval => (z : ℝ)) heq
      linarith

/-- The preceding line parametrization, descended through the endpoint
identification of a circle of period `2`. -/
noncomputable def twoPathLoopAddCircle (p q : Path x y) :
    AddCircle (2 : ℝ) → X :=
  AddCircle.liftIco 2 0 (twoPathLine p q)

lemma continuous_twoPathLoopAddCircle (p q : Path x y) :
    Continuous (twoPathLoopAddCircle p q) := by
  apply AddCircle.liftIco_zero_continuous
  · simp
  · exact (continuous_twoPathLine p q).continuousOn

lemma twoPathLoopAddCircle_injective
    (p q : Path x y) (hp : Function.Injective p)
    (hq : Function.Injective q)
    (hinter : Set.range p ∩ Set.range q ⊆ {x, y}) :
    Function.Injective (twoPathLoopAddCircle p q) := by
  intro z w hzw
  let ez := AddCircle.equivIco (2 : ℝ) 0 z
  let ew := AddCircle.equivIco (2 : ℝ) 0 w
  have hez : (ez : AddCircle (2 : ℝ)) = z := by
    exact AddCircle.coe_equivIco
  have hew : (ew : AddCircle (2 : ℝ)) = w := by
    exact AddCircle.coe_equivIco
  have hline :
      twoPathLine p q (ez : ℝ) =
        twoPathLine p q (ew : ℝ) := by
    calc
      twoPathLine p q (ez : ℝ) =
          twoPathLoopAddCircle p q (ez : AddCircle (2 : ℝ)) := by
            symm
            exact AddCircle.liftIco_coe_apply ez.2
      _ = twoPathLoopAddCircle p q z := by rw [hez]
      _ = twoPathLoopAddCircle p q w := hzw
      _ = twoPathLoopAddCircle p q (ew : AddCircle (2 : ℝ)) := by
        rw [hew]
      _ = twoPathLine p q (ew : ℝ) :=
        AddCircle.liftIco_coe_apply ew.2
  apply (AddCircle.equivIco (2 : ℝ) 0).injective
  apply Subtype.ext
  exact injOn_twoPathLine_Ico p q hp hq hinter
    (by simpa only [ez, zero_add] using ez.2)
    (by simpa only [ew, zero_add] using ew.2) hline

/-- A Jordan-loop parametrization on Mathlib's standard complex circle. -/
noncomputable def twoPathLoop (p q : Path x y) : Circle → X :=
  twoPathLoopAddCircle p q ∘
    (AddCircle.homeomorphCircle (T := (2 : ℝ)) (by norm_num)).symm

lemma continuous_twoPathLoop (p q : Path x y) :
    Continuous (twoPathLoop p q) :=
  (continuous_twoPathLoopAddCircle p q).comp
    (AddCircle.homeomorphCircle (T := (2 : ℝ))
      (by norm_num)).symm.continuous

/-- The closed loop obtained from two paths uses no points outside their
two carriers. -/
lemma range_twoPathLoop_subset (p q : Path x y) :
    Set.range (twoPathLoop p q) ⊆ Set.range p ∪ Set.range q := by
  rintro _ ⟨z, rfl⟩
  let w : AddCircle (2 : ℝ) :=
    (AddCircle.homeomorphCircle (T := (2 : ℝ)) (by norm_num)).symm z
  let t := AddCircle.equivIco (2 : ℝ) 0 w
  have htw : (t : AddCircle (2 : ℝ)) = w :=
    AddCircle.coe_equivIco
  have hvalue :
      twoPathLoop p q z = twoPathLine p q (t : ℝ) := by
    calc
      twoPathLoop p q z = twoPathLoopAddCircle p q w := by
        rfl
      _ = twoPathLoopAddCircle p q (t : AddCircle (2 : ℝ)) := by
        rw [htw]
      _ = twoPathLine p q (t : ℝ) :=
        AddCircle.liftIco_coe_apply t.2
  rw [hvalue]
  exact twoPathLine_mem_range_union p q (t : ℝ)

/-- The two-path Jordan parametrization has exactly the union of the two
path carriers as its range. -/
lemma range_twoPathLoop (p q : Path x y) :
    Set.range (twoPathLoop p q) = Set.range p ∪ Set.range q := by
  apply Set.Subset.antisymm (range_twoPathLoop_subset p q)
  have hpSubset :
      Set.range p ⊆ Set.range (twoPathLoop p q) := by
    rintro _ ⟨t, rfl⟩
    let s : ℝ := t
    have hsIco : s ∈ Set.Ico (0 : ℝ) 2 := by
      exact ⟨t.2.1, t.2.2.trans_lt (by norm_num)⟩
    let w : AddCircle (2 : ℝ) := (s : AddCircle (2 : ℝ))
    let z : Circle :=
      AddCircle.homeomorphCircle (T := (2 : ℝ)) (by norm_num) w
    refine ⟨z, ?_⟩
    change
      twoPathLoopAddCircle p q
          ((AddCircle.homeomorphCircle
            (T := (2 : ℝ)) (by norm_num)).symm z) =
        p t
    rw [show
      (AddCircle.homeomorphCircle
        (T := (2 : ℝ)) (by norm_num)).symm z = w by
          simp [z]]
    change AddCircle.liftIco 2 0 (twoPathLine p q) w = p t
    rw [show w = (s : AddCircle (2 : ℝ)) by rfl,
      AddCircle.liftIco_coe_apply
        (by simpa only [zero_add] using hsIco)]
    rw [twoPathLine, if_pos t.2.2,
      Path.extend_apply p t.2]
  intro z hz
  rcases hz with hp | hq
  · exact hpSubset hp
  · obtain ⟨t, rfl⟩ := hq
    by_cases ht0 : t = 0
    · subst t
      rw [show q 0 = p 0 by simp]
      exact hpSubset ⟨0, rfl⟩
    by_cases ht1 : t = 1
    · subst t
      rw [show q 1 = p 1 by simp]
      exact hpSubset ⟨1, rfl⟩
    have htPos : 0 < (t : ℝ) :=
      t.2.1.lt_of_ne (fun h => ht0 (Subtype.ext h.symm))
    have htLt : (t : ℝ) < 1 :=
      t.2.2.lt_of_ne (fun h => ht1 (Subtype.ext h))
    let s : ℝ := 2 - (t : ℝ)
    have hsIco : s ∈ Set.Ico (0 : ℝ) 2 := by
      constructor <;> dsimp [s] <;> linarith
    have hsOne : ¬s ≤ 1 := by
      dsimp [s]
      linarith
    let w : AddCircle (2 : ℝ) := (s : AddCircle (2 : ℝ))
    let z : Circle :=
      AddCircle.homeomorphCircle (T := (2 : ℝ)) (by norm_num) w
    refine ⟨z, ?_⟩
    change
      twoPathLoopAddCircle p q
          ((AddCircle.homeomorphCircle
            (T := (2 : ℝ)) (by norm_num)).symm z) =
        q t
    rw [show
      (AddCircle.homeomorphCircle
        (T := (2 : ℝ)) (by norm_num)).symm z = w by
          simp [z]]
    change AddCircle.liftIco 2 0 (twoPathLine p q) w = q t
    rw [show w = (s : AddCircle (2 : ℝ)) by rfl,
      AddCircle.liftIco_coe_apply
        (by simpa only [zero_add] using hsIco)]
    rw [twoPathLine, if_neg hsOne]
    have hparam : 2 - s = (t : ℝ) := by
      dsimp [s]
      ring
    rw [hparam, Path.extend_apply q t.2]

lemma twoPathLoop_injective
    (p q : Path x y) (hp : Function.Injective p)
    (hq : Function.Injective q)
    (hinter : Set.range p ∩ Set.range q ⊆ {x, y}) :
    Function.Injective (twoPathLoop p q) :=
  (twoPathLoopAddCircle_injective p q hp hq hinter).comp
    (AddCircle.homeomorphCircle (T := (2 : ℝ))
      (by norm_num)).symm.injective

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A path whose endpoints have opposite signed distances from a Jordan
curve meets the curve.  This is the intermediate-value step used in the
noninterlacing argument. -/
lemma path_intersects_jordan_of_signedDistance_neg_pos
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hr : Continuous r)
    {a b : Plane} (p : Path a b)
    (ha : Submission.JordanSignedDistance.signedDistance r a < 0)
    (hb : 0 < Submission.JordanSignedDistance.signedDistance r b) :
    (Set.range p ∩ Set.range r).Nonempty := by
  let f : unitInterval → ℝ :=
    fun t => Submission.JordanSignedDistance.signedDistance r (p t)
  have hf : Continuous f :=
    (Submission.JordanSignedDistance.continuous_signedDistance r hr).comp
      p.continuous
  have hzero :
      0 ∈ Set.Icc (f (0 : unitInterval)) (f (1 : unitInterval)) := by
    simpa [f] using And.intro ha.le hb.le
  obtain ⟨t, _ht, hft⟩ :=
    (intermediate_value_Icc
      (show (0 : unitInterval) ≤ 1 by simp) hf.continuousOn) hzero
  refine ⟨p t, ⟨⟨t, rfl⟩, ?_⟩⟩
  apply
    (Submission.JordanSignedDistance.signedDistance_eq_zero_iff
      r hr (p t)).1
  simpa [f] using hft

/-- A path disjoint from a closed Jordan carrier cannot move between its
bounded and unbounded complementary sides. -/
lemma path_endpoints_same_boundedSide_of_disjoint
    (r : Metric.sphere (0 : Plane) 1 → Plane) (hr : Continuous r)
    {a b : Plane} (p : Path a b)
    (hdisj : Disjoint (Set.range p) (Set.range r)) :
    a ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) ↔
      b ∈ Submission.JordanSignedDistance.boundedSide (Set.range r) := by
  have haNotRange : a ∉ Set.range r := by
    intro ha
    exact Set.disjoint_left.1 hdisj ⟨0, by simp⟩ ha
  have hbNotRange : b ∉ Set.range r := by
    intro hb
    exact Set.disjoint_left.1 hdisj ⟨1, by simp⟩ hb
  have haNe :
      Submission.JordanSignedDistance.signedDistance r a ≠ 0 := by
    exact fun h =>
      haNotRange
        ((Submission.JordanSignedDistance.signedDistance_eq_zero_iff
          r hr a).1 h)
  have hbNe :
      Submission.JordanSignedDistance.signedDistance r b ≠ 0 := by
    exact fun h =>
      hbNotRange
        ((Submission.JordanSignedDistance.signedDistance_eq_zero_iff
          r hr b).1 h)
  constructor
  · intro ha
    have haNeg :
        Submission.JordanSignedDistance.signedDistance r a < 0 :=
      (Submission.JordanSignedDistance.signedDistance_neg_iff
        r hr a).2 ha
    by_contra hb
    have hbNonneg :
        0 ≤ Submission.JordanSignedDistance.signedDistance r b :=
      le_of_not_gt fun h =>
        hb ((Submission.JordanSignedDistance.signedDistance_neg_iff
          r hr b).1 h)
    have hbPos :
        0 < Submission.JordanSignedDistance.signedDistance r b :=
      hbNonneg.lt_of_ne hbNe.symm
    obtain ⟨z, hzPath, hzCurve⟩ :=
      path_intersects_jordan_of_signedDistance_neg_pos
        r hr p haNeg hbPos
    exact Set.disjoint_left.1 hdisj hzPath hzCurve
  · intro hb
    have hbNeg :
        Submission.JordanSignedDistance.signedDistance r b < 0 :=
      (Submission.JordanSignedDistance.signedDistance_neg_iff
        r hr b).2 hb
    by_contra ha
    have haNonneg :
        0 ≤ Submission.JordanSignedDistance.signedDistance r a :=
      le_of_not_gt fun h =>
        ha ((Submission.JordanSignedDistance.signedDistance_neg_iff
          r hr a).1 h)
    have haPos :
        0 < Submission.JordanSignedDistance.signedDistance r a :=
      haNonneg.lt_of_ne haNe.symm
    obtain ⟨z, hzPath, hzCurve⟩ :=
      path_intersects_jordan_of_signedDistance_neg_pos
        r hr p.symm hbNeg haPos
    have hzPath' : z ∈ Set.range p := by
      obtain ⟨t, rfl⟩ := hzPath
      exact ⟨unitInterval.symm t, by simp⟩
    exact Set.disjoint_left.1 hdisj hzPath' hzCurve

end Submission.JordanLoops
