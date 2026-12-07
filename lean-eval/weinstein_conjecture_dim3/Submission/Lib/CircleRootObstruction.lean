import Submission.Lib.CircleRootObstruction.Branches

-- Adapted from: here:o017

/-! # Finite mod-two obstruction to taking a root of a circle cocycle -/

namespace Submission.Lib.CircleRootObstruction

open Set Filter Submission.Lib.TangentCircle
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {c : CircleCocycle I M}

namespace RootCharts

variable (A : RootCharts c)

/-- Restrict the chosen branches to a finite refinement. -/
def refine {n : ℕ} (U : Fin n → Set M) (ho : ∀ i, IsOpen (U i)) (hu : ∀ x, ∃ i, x ∈ U i)
    (r : Fin n → Fin A.size) (hs : ∀ i, U i ⊆ A.U (r i)) : RootCharts c where
  size := n
  U := U
  isOpen := ho
  cover := hu
  parent i := A.parent (r i)
  subset i := (hs i).trans (A.subset _)
  root i j := A.root (r i) (r j)
  smooth i j := (A.smooth _ _).mono (inter_subset_inter (hs i) (hs j))
  square i j x hx := A.square _ _ x ⟨hs i hx.1, hs j hx.2⟩
  self i x hx := A.self _ x (hs i hx)

include A in
/-- Refinement makes each locally constant sign a single constant on its whole triple overlap. -/
theorem exists_constant_defects [CompactSpace M] [T2Space M] :
    ∃ B : RootCharts c, ∀ i j k, ∃ z : ℂ, ∀ x ∈ B.U i ∩ B.U j ∩ B.U k, B.defect i j k x = z := by
  classical
  obtain ⟨V, hcov, hopen, hsub⟩ := exists_iUnion_eq_closure_subset A.isOpen
    (fun _ => Set.toFinite _) (iUnion_eq_univ_iff.mpr A.cover)
  choose r hr using iUnion_eq_univ_iff.mp hcov
  have nearClosed (x : M) (i : Fin A.size) :
      ∀ᶠ y in 𝓝 x, y ∈ V i → x ∈ closure (V i) := by
    by_cases h : x ∈ closure (V i)
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem h] with y hy hmem
      exact (hy (subset_closure hmem)).elim
  have nearSign (x : M) (i j k : Fin A.size) : ∀ᶠ y in 𝓝 x, x ∈ A.U i ∩ A.U j ∩ A.U k →
      A.defect i j k y = A.defect i j k x := by
    by_cases hx : x ∈ A.U i ∩ A.U j ∩ A.U k
    · exact (A.defect_locally_constant i j k x hx).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hx h).elim
  have neighborhoods (x : M) : ∃ W : Set M, (∀ y ∈ W, y ∈ V (r x) ∧
      ∀ i j k, y ∈ V i ∩ V j ∩ V k → A.defect i j k y = A.defect i j k x) ∧ IsOpen W ∧ x ∈ W := by
    apply eventually_nhds_iff.mp
    have h₁ := eventually_all.mpr (nearClosed x)
    have h₂ := eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr (nearSign x i j)
    filter_upwards [(hopen (r x)).eventually_mem (hr x), h₁, h₂] with y hy hcl hsign
    exact ⟨hy, fun i j k h =>
      hsign i j k ⟨⟨hsub i (hcl i h.1.1), hsub j (hcl j h.1.2)⟩, hsub k (hcl k h.2)⟩⟩
  choose W hW ho hxW using neighborhoods
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W ho (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  let e := (Fintype.equivFin s).symm
  let p (i : Fin (Fintype.card s)) : M := e i
  have cover : ∀ x, ∃ i, x ∈ W (p i) := by
    intro x
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨e.symm ⟨j, hj⟩, by simpa [p] using hx⟩
  have vm (i : Fin (Fintype.card s)) (x : M) (hx : x ∈ W (p i)) := (hW (p i) x hx).1
  refine ⟨A.refine (fun i => W (p i)) (fun i => ho (p i)) cover (fun i => r (p i))
    (fun i _ h => hsub _ (subset_closure (vm i _ h))), ?_⟩
  intro i j k
  exact ⟨A.defect (r (p i)) (r (p j)) (r (p k)) (p i), fun x hx =>
    (hW (p i) x hx.1.1).2 _ _ _ ⟨⟨vm i x hx.1.1, vm j x hx.1.2⟩, vm k x hx.2⟩⟩

/-- A triangle of the ordered Čech nerve, including repeated indices. -/
abbrev Triangle := {t : Fin A.size × Fin A.size × Fin A.size //
  (A.U t.1 ∩ A.U t.2.1 ∩ A.U t.2.2).Nonempty}

abbrev Edge := Fin A.size × Fin A.size

/-- The mod-two coboundary of an assignment to ordered edges. -/
def coboundary : (A.Edge → ZMod 2) →ₗ[ZMod 2] (A.Triangle → ZMod 2) where
  toFun b t := b (t.val.2.1, t.val.2.2) + b (t.val.1, t.val.2.1) + b (t.val.1, t.val.2.2)
  map_add' _ _ := by ext; simp only [Pi.add_apply]; abel
  map_smul' _ _ := by ext; simp [mul_add]

/-- Write an element of the field with two elements as a multiplicative sign. -/
def paritySign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private theorem zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  rcases zero_or_one a with rfl | rfl <;> rcases zero_or_one b with rfl | rfl <;>
    simp [paritySign, CharTwo.add_self_eq_zero]

theorem paritySign_sq (a : ZMod 2) : paritySign a ^ 2 = 1 := by
  by_cases ha : a = 0 <;> simp [paritySign, ha]

/-- On each chosen triangle, its mod-two coefficient records the sign of the multiplicative error. -/
def RepresentsDefect (w : A.Triangle → ZMod 2) : Prop :=
  ∀ t : A.Triangle, ∀ x ∈ A.U t.val.1 ∩ A.U t.val.2.1 ∩ A.U t.val.2.2,
    A.defect t.val.1 t.val.2.1 t.val.2.2 x = paritySign (w t)

theorem hasSquareRoot_of_coboundary (w : A.Triangle → ZMod 2) (hw : A.RepresentsDefect w)
    (he : w ∈ LinearMap.range A.coboundary) : c.HasSquareRootOver I (id : M → M) := by
  obtain ⟨b, rfl⟩ := he
  apply A.hasSquareRoot_of_signs (fun i j _ => paritySign (b (i, j)))
    (fun _ _ _ _ => Eventually.of_forall fun _ => rfl) (fun i j _ _ => paritySign_sq (b (i, j)))
  intro i j k x hx
  let t : A.Triangle := ⟨(i, j, k), x, hx⟩
  rw [show A.defect i j k x = _ from hw t x hx]
  change paritySign (b (j, k)) * paritySign (b (i, j)) *
    paritySign (b (j, k) + b (i, j) + b (i, k)) = paritySign (b (i, k))
  rw [paritySign_add, paritySign_add]
  calc
    _ = paritySign (b (j, k)) ^ 2 * paritySign (b (i, j)) ^ 2 * paritySign (b (i, k)) := by ring
    _ = _ := by rw [paritySign_sq, paritySign_sq, one_mul, one_mul]

private theorem finite_dual_sum {T : Type*} [Finite T] (L : (T → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ S : Finset T, ∀ v, L v = ∑ t ∈ S, v t := by
  classical
  let := Fintype.ofFinite T
  let b (t : T) : T → ZMod 2 := Pi.single t 1
  refine ⟨Finset.univ.filter (fun t => L (b t) ≠ 0), fun v => ?_⟩
  have hv : (∑ t, v t • b t) = v := by
    ext t
    simp [b, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  calc
    L v = L (∑ t, v t • b t) := congrArg L hv.symm
    _ = ∑ t, v t * L (b t) := by simp [map_sum, smul_eq_mul]
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      rcases zero_or_one (L (b t)) with h | h <;> simp [h]

/-- If the signs cannot be corrected on this cover, a finite mod-two cycle pairs oddly
with the obstruction. Its boundary condition tests every assignment to the edges. -/
theorem root_or_detecting_cycle (w : A.Triangle → ZMod 2) (hw : A.RepresentsDefect w) :
    c.HasSquareRootOver I (id : M → M) ∨
      ∃ T : Finset A.Triangle, (∀ b, ∑ t ∈ T, A.coboundary b t = 0) ∧ ∑ t ∈ T, w t = 1 := by
  classical
  by_cases h : w ∈ LinearMap.range A.coboundary
  · exact Or.inl (A.hasSquareRoot_of_coboundary w hw h)
  · obtain ⟨L, hwL, hker⟩ := Submodule.exists_le_ker_of_notMem h
    obtain ⟨T, hT⟩ := finite_dual_sum L
    refine Or.inr ⟨T, fun b => ?_, ?_⟩
    · rw [← hT]
      exact hker ⟨b, rfl⟩
    · rw [← hT]
      exact (zero_or_one _).resolve_left hwL

end RootCharts

open RootCharts

/-- A circle cocycle without a square root has, on a finite refinement, an explicit finite
mod-two cycle in the ordered nerve on which its square-root obstruction sums to one. -/
theorem exists_detecting_cycle [T2Space M] [CompactSpace M] (c : CircleCocycle I M)
    (hr : ¬ c.HasSquareRootOver I (id : M → M)) :
    ∃ (A : RootCharts c) (w : A.Triangle → ZMod 2) (T : Finset A.Triangle),
      A.RepresentsDefect w ∧ (∀ b, ∑ t ∈ T, A.coboundary b t = 0) ∧ ∑ t ∈ T, w t = 1 := by
  classical
  obtain ⟨A⟩ := exists_rootCharts c
  obtain ⟨B, h⟩ := A.exists_constant_defects
  choose z hz using h
  let w (t : B.Triangle) : ZMod 2 := if z t.val.1 t.val.2.1 t.val.2.2 = 1 then 0 else 1
  have hw : B.RepresentsDefect w := by
    rintro ⟨⟨i, j, k⟩, ht⟩ x hx
    have hv := hz i j k x hx
    rcases sq_eq_one_iff.mp (B.defect_sq i j k x hx) with hp | hn
    · simp [w, paritySign, hp, hv.symm.trans hp]
    · simp [w, paritySign, hn, hv.symm.trans hn]
  obtain ⟨T, hb, hT⟩ := (B.root_or_detecting_cycle w hw).resolve_left hr
  exact ⟨B, w, T, hw, hb, hT⟩

end Submission.Lib.CircleRootObstruction
