-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/ClippedLine.lean.
-- Adapted from o150/x0392 at 715ed45, ClippedLine.lean.
import Mathlib

open Set Filter Topology Metric

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- At the end of a feasible interval, some active inequality strictly decreases in
the outward direction. -/
private theorem outward_constraint {ι : Type*} [Finite ι] (m c : ι → ℝ) (a d : ℝ)
    (here : ∀ i, 0 ≤ m i * a + c i)
    (outside : ∀ t : ℝ, 0 < t → ¬ ∀ i, 0 ≤ m i * (a+t*d) + c i) :
    ∃ i, m i * a + c i = 0 ∧ m i * d < 0 := by
  classical
  have near : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < m i*a+c i → 0 < m i*(a+t*d)+c i := by
    apply eventually_all.mpr
    intro i
    by_cases h : 0 < m i*a+c i
    · have ct : Continuous (fun t : ℝ => m i*(a+t*d)+c i) := by fun_prop
      have ht : ∀ᶠ t : ℝ in 𝓝 0, 0 < m i*(a+t*d)+c i :=
        (isOpen_lt continuous_const ct).mem_nhds (by simpa using h)
      exact ht.mono (fun _ h' _ => h')
    · exact Eventually.of_forall fun _ hi => (h hi).elim
  obtain ⟨ε,pos,good⟩ := Metric.mem_nhds_iff.mp near
  have tpos : 0 < ε/2 := half_pos pos
  have allpos := good (show ε/2 ∈ ball (0:ℝ) ε by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos tpos]
    exact half_lt_self pos)
  have bad := outside (ε/2) tpos
  push Not at bad
  obtain ⟨i,hi⟩ := bad
  have zero : m i*a+c i = 0 := le_antisymm (not_lt.mp fun h => (hi.not_ge (allpos i h).le)) (here i)
  refine ⟨i,zero,?_⟩
  apply lt_of_not_ge
  intro h
  have := mul_nonneg tpos.le h
  nlinarith only [this,zero,hi]

/-- Finitely many affine half-line conditions with no simultaneous active pair cut
a nonempty compact interval with two distinct endpoints. Exactly one inequality is
active at each endpoint and all inequalities are strict in the interior. -/
theorem regular_clip {ι : Type*} [Finite ι] (A : ι → ℝ →ᵃ[ℝ] ℝ)
    (T : Set ℝ) (memT : ∀ x, x ∈ T ↔ ∀ i, 0 ≤ A i x) (ct : IsCompact T) (ne : T.Nonempty)
    (simple : ∀ x ∈ T, ∀ i j, A i x = 0 → A j x = 0 → i = j) :
    ∃ a b : ℝ, a < b ∧ T = Icc a b ∧
      (∃! i, A i a = 0) ∧ (∃! i, A i b = 0) ∧
      ∀ x ∈ Ioo a b, ∀ i, 0 < A i x := by
  classical
  let m (i : ι) := A i 1 - A i 0
  let c (i : ι) := A i 0
  have form (i : ι) (x : ℝ) : A i x = m i*x+c i := by
    have eq := (A i).apply_lineMap 0 1 x
    simp only [AffineMap.lineMap_apply_module,smul_eq_mul,mul_zero,mul_one,zero_add] at eq
    rw [eq]
    dsimp only [m,c]
    ring
  have mem (x : ℝ) : x ∈ T ↔ ∀ i, 0 ≤ m i*x+c i := by simpa only [← form] using memT x
  obtain ⟨a,ha,least⟩ := ct.exists_isLeast ne
  obtain ⟨b,hb,greatest⟩ := ct.exists_isGreatest ne
  obtain ⟨i,hi,mi⟩ := outward_constraint m c a (-1) ((mem a).mp ha) (by
    intro t pos h
    have := least ((mem _).mpr h)
    linarith)
  obtain ⟨j,hj,mj⟩ := outward_constraint m c b 1 ((mem b).mp hb) (by
    intro t pos h
    have := greatest ((mem _).mpr h)
    linarith)
  have zA : A i a = 0 := (form ..).trans hi
  have zB : A j b = 0 := (form ..).trans hj
  have ab : a < b := lt_of_le_of_ne (least hb) fun eq => by
    subst b
    have same := simple a ha i j zA zB
    subst j
    linarith
  refine ⟨a,b,ab,?_,⟨i,zA,fun k h => simple a ha k i h zA⟩,
    ⟨j,zB,fun k h => simple b hb k j h zB⟩,?_⟩
  · refine Set.Subset.antisymm (fun x hx => (show x ∈ Icc a b from ⟨least hx,greatest hx⟩)) ?_
    intro x hx
    apply (mem x).mpr
    intro k
    by_cases sign : 0 ≤ m k
    · linarith [(mem a).mp ha k,mul_le_mul_of_nonneg_left hx.1 sign]
    · linarith [(mem b).mp hb k,mul_le_mul_of_nonpos_left hx.2 (le_of_not_ge sign)]
  · intro x hx k
    rw [form]
    rcases lt_trichotomy (m k) 0 with neg | zero | pos
    · linarith [(mem b).mp hb k,mul_lt_mul_of_neg_left hx.2 neg]
    · have ge := (mem a).mp ha k
      rw [zero,zero_mul,zero_add] at ge ⊢
      exact lt_of_le_of_ne ge fun eq => by
        have zk : A k a = 0 := by rw [form,zero,zero_mul,zero_add,eq]
        have same := simple a ha k i zk zA
        subst k
        linarith
    · linarith [(mem a).mp ha k,mul_lt_mul_of_pos_left hx.1 pos]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
