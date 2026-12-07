import Submission.Lib.TangentCircle

-- Adapted from: here:o017

/-! # Pairwise square roots of circle transitions on finite refinements -/

namespace Submission.Lib.CircleRootObstruction

open Set Filter Submission.Lib.TangentCircle
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Individual smooth branches on the overlaps of a finite refinement. -/
structure RootCharts (c : CircleCocycle I M) where
  size : ℕ
  U : Fin size → Set M
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ x, ∃ i, x ∈ U i
  parent : Fin size → Fin c.size
  subset : ∀ i, U i ⊆ c.baseSet (parent i)
  root : Fin size → Fin size → M → ℂ
  smooth : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (root i j) (U i ∩ U j)
  square : ∀ i j, ∀ y ∈ U i ∩ U j, root i j y ^ 2 = c.change (parent i) (parent j) y
  self : ∀ i, ∀ y ∈ U i, root i i y = 1

private theorem analytic_sqrt_branch {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : ℂ => v ^ (2 : ℂ)⁻¹) z := by
  have h : AnalyticAt ℂ (fun v : ℂ => v ^ (2 : ℂ)⁻¹) z :=
    analyticAt_id.cpow analyticAt_const hz
  exact h.restrictScalars.contDiffAt.contMDiffAt

/-- On a finite refinement, every transition function admits a smooth square root on its
whole overlap. The root on each diagonal overlap can be taken to be one. -/
theorem exists_rootCharts [T2Space M] [CompactSpace M] (c : CircleCocycle I M) :
    Nonempty (RootCharts c) := by
  classical
  obtain ⟨V, hcov, hopen, hsub⟩ := exists_iUnion_eq_closure_subset c.isOpen_baseSet
    (fun _ => Set.toFinite _) (iUnion_eq_univ_iff.mpr c.cover)
  choose r hr using iUnion_eq_univ_iff.mp hcov
  have near (x : M) (i j : Fin c.size) : ∀ᶠ y in 𝓝 x, y ∈ V i ∩ V j →
      c.change i j x ≠ 0 ∧ c.change i j y / c.change i j x ∈ Complex.slitPlane := by
    by_cases hi : x ∈ closure (V i)
    · by_cases hj : x ∈ closure (V j)
      · have hx : x ∈ c.baseSet i ∩ c.baseSet j := ⟨hsub i hi, hsub j hj⟩
        have hz : c.change i j x ≠ 0 := norm_ne_zero_iff.mp (by rw [c.norm_change i j x hx]; exact one_ne_zero)
        have hc := (c.smooth_change i j).continuousOn.continuousAt
          (((c.isOpen_baseSet i).inter (c.isOpen_baseSet j)).mem_nhds hx)
        have hmem : c.change i j x / c.change i j x ∈ Complex.slitPlane := by simp [hz]
        have ht : ∀ᶠ y in 𝓝 x, c.change i j y / c.change i j x ∈ Complex.slitPlane :=
          (hc.div_const (c.change i j x)).tendsto (Complex.isOpen_slitPlane.mem_nhds hmem)
        exact ht.mono fun y hy _ => ⟨hz, hy⟩
      · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hj] with y hy h
        exact (hy (subset_closure h.2)).elim
    · filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hi] with y hy h
      exact (hy (subset_closure h.1)).elim
  have neighborhoods (x : M) : ∃ W : Set M, (∀ y ∈ W, y ∈ V (r x) ∧
      ∀ i j, y ∈ V i ∩ V j → c.change i j x ≠ 0 ∧
        c.change i j y / c.change i j x ∈ Complex.slitPlane) ∧ IsOpen W ∧ x ∈ W := by
    apply eventually_nhds_iff.mp
    exact ((hopen (r x)).eventually_mem (hr x)).and
      (eventually_all.mpr fun i => eventually_all.mpr fun j => near x i j)
  choose W hW ho hxW using neighborhoods
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover W ho
    (fun x _ => mem_iUnion.mpr ⟨x, hxW x⟩)
  let e := (Fintype.equivFin s).symm
  let p (i : Fin (Fintype.card s)) : M := e i
  let g (i j : Fin (Fintype.card s)) := c.change (r (p i)) (r (p j))
  let z (i j : Fin (Fintype.card s)) := g i j (p i)
  have Vmem (i : Fin (Fintype.card s)) {y : M} (hy : y ∈ W (p i)) : y ∈ V (r (p i)) :=
    (hW (p i) y hy).1
  have sub (i : Fin (Fintype.card s)) : W (p i) ⊆ c.baseSet (r (p i)) :=
    fun _ hy => hsub _ (subset_closure (Vmem i hy))
  have branch (i j : Fin (Fintype.card s)) (y : M) (hy : y ∈ W (p i) ∩ W (p j)) :
      z i j ≠ 0 ∧ g i j y / z i j ∈ Complex.slitPlane :=
    (hW (p i) y hy.1).2 _ _ ⟨Vmem i hy.1, Vmem j hy.2⟩
  refine ⟨⟨_, fun i => W (p i), fun i => ho (p i), ?_, fun i => r (p i), sub,
    fun i j y => (z i j ^ (2 : ℂ)⁻¹) * ((g i j y / z i j) ^ (2 : ℂ)⁻¹), ?_, ?_, ?_⟩⟩
  · intro x
    obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    refine ⟨e.symm ⟨j, hj⟩, ?_⟩
    simpa [p] using hx
  · intro i j y hy
    obtain ⟨hne, hz⟩ := branch i j y hy
    have hg := (c.smooth_change (r (p i)) (r (p j))).mono (inter_subset_inter (sub i) (sub j)) y hy
    have hd : ContDiff ℝ ∞ (fun v : ℂ => v / z i j) := contDiff_id.div_const _
    have hm : ContDiff ℝ ∞ (fun v : ℂ => z i j ^ (2 : ℂ)⁻¹ * v) := contDiff_const.mul contDiff_id
    exact hm.contMDiff.contMDiffAt.comp_contMDiffWithinAt y
      ((analytic_sqrt_branch hz).comp_contMDiffWithinAt y
        (hd.contMDiff.contMDiffAt.comp_contMDiffWithinAt y hg))
  · intro i j y hy
    rw [mul_pow, Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow]
    change z i j * (g i j y / z i j) = g i j y
    field_simp [(branch i j y hy).1]
  · intro i y hy
    have hz : z i i = 1 := c.change_self _ _ (sub i (hxW (p i)))
    have hg : g i i y = 1 := c.change_self _ _ (sub i hy)
    simp [hz, hg]

namespace RootCharts

variable {c : CircleCocycle I M} (A : RootCharts c)

theorem norm_root (i j : Fin A.size) (x : M) (hx : x ∈ A.U i ∩ A.U j) :
    ‖A.root i j x‖ = 1 := by
  have h : ‖A.root i j x‖ ^ 2 = 1 := by
    rw [← norm_pow, A.square i j x hx, c.norm_change _ _ x ⟨A.subset i hx.1, A.subset j hx.2⟩]
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (A.root i j x)])

theorem root_ne_zero (i j : Fin A.size) (x : M) (hx : x ∈ A.U i ∩ A.U j) :
    A.root i j x ≠ 0 := norm_ne_zero_iff.mp (by rw [A.norm_root i j x hx]; exact one_ne_zero)

/-- The multiplicative error of the branches on triple overlaps. -/
noncomputable def defect (i j k : Fin A.size) (x : M) : ℂ := A.root j k x * A.root i j x / A.root i k x

theorem defect_sq (i j k : Fin A.size) (x : M) (hx : x ∈ A.U i ∩ A.U j ∩ A.U k) :
    A.defect i j k x ^ 2 = 1 := by
  have hik : x ∈ A.U i ∩ A.U k := ⟨hx.1.1, hx.2⟩
  rw [defect, div_pow, mul_pow, A.square j k x ⟨hx.1.2, hx.2⟩,
    A.square i j x hx.1, A.square i k x hik,
    c.change_comp _ _ _ x ⟨⟨A.subset _ hx.1.1, A.subset _ hx.1.2⟩, A.subset _ hx.2⟩,
    div_self (by rw [← A.square i k x hik]; exact pow_ne_zero _ (A.root_ne_zero i k x hik))]

/-- The errors satisfy the multiplicative Čech 2-cocycle identity on fourfold overlaps. -/
theorem defect_cocycle (i j k l : Fin A.size) (x : M)
    (hi : x ∈ A.U i) (hj : x ∈ A.U j) (hk : x ∈ A.U k) (hl : x ∈ A.U l) :
    A.defect j k l x * A.defect i j l x = A.defect i j k x * A.defect i k l x := by
  dsimp [defect]
  field_simp [A.root_ne_zero j l x ⟨hj, hl⟩, A.root_ne_zero i l x ⟨hi, hl⟩,
    A.root_ne_zero i k x ⟨hi, hk⟩]

theorem defect_locally_constant (i j k : Fin A.size) (x : M) (hx : x ∈ A.U i ∩ A.U j ∩ A.U k) :
    ∀ᶠ y in 𝓝 x, A.defect i j k y = A.defect i j k x := by
  let S := A.U i ∩ A.U j ∩ A.U k
  have ho : IsOpen S := ((A.isOpen i).inter (A.isOpen j)).inter (A.isOpen k)
  have hc (a b : Fin A.size) (hab : S ⊆ A.U a ∩ A.U b) : ContinuousAt (A.root a b) x :=
    ((A.smooth a b).continuousOn.mono hab).continuousAt (ho.mem_nhds hx)
  have hd : ContinuousAt (A.defect i j k) x :=
    ((hc j k (fun _ h => ⟨h.1.2, h.2⟩)).mul (hc i j (fun _ h => h.1))).div
      (hc i k (fun _ h => ⟨h.1.1, h.2⟩)) (A.root_ne_zero _ _ _ ⟨hx.1.1, hx.2⟩)
  rcases sq_eq_one_iff.mp (A.defect_sq i j k x hx) with h | h
  · have hn : A.defect i j k x ≠ -1 := by rw [h]; norm_num
    filter_upwards [ho.eventually_mem hx, hd.eventually_ne hn] with y hy hne
    exact ((sq_eq_one_iff.mp (A.defect_sq i j k y hy)).resolve_right hne).trans h.symm
  · have hn : A.defect i j k x ≠ 1 := by rw [h]; norm_num
    filter_upwards [ho.eventually_mem hx, hd.eventually_ne hn] with y hy hne
    exact ((sq_eq_one_iff.mp (A.defect_sq i j k y hy)).resolve_left hne).trans h.symm

/-- Locally constant sign corrections with the prescribed coboundary produce a genuine root. -/
theorem hasSquareRoot_of_signs (d : Fin A.size → Fin A.size → M → ℂ)
    (hd : ∀ i j, ∀ x ∈ A.U i ∩ A.U j, ∀ᶠ y in 𝓝 x, d i j y = d i j x)
    (hsq : ∀ i j, ∀ x ∈ A.U i ∩ A.U j, d i j x ^ 2 = 1)
    (hc : ∀ i j k, ∀ x ∈ A.U i ∩ A.U j ∩ A.U k,
      d j k x * d i j x * A.defect i j k x = d i k x) : c.HasSquareRootOver I (id : M → M) := by
  let g (i j : Fin A.size) (x : M) := d i j x * A.root i j x
  have square (i j : Fin A.size) (x : M) (hx : x ∈ A.U i ∩ A.U j) :
      g i j x ^ 2 = c.change (A.parent i) (A.parent j) x := by
    dsimp only [g]
    rw [mul_pow, hsq i j x hx, one_mul, A.square i j x hx]
  have nonzero (i j : Fin A.size) (x : M) (hx : x ∈ A.U i ∩ A.U j) : g i j x ≠ 0 :=
    mul_ne_zero (fun h => by simpa [h] using hsq i j x hx) (A.root_ne_zero i j x hx)
  have comp (i j k : Fin A.size) (x : M) (hx : x ∈ A.U i ∩ A.U j ∩ A.U k) :
      g j k x * g i j x = g i k x := by
    have h := hc i j k x hx
    rw [defect, ← mul_div_assoc, div_eq_iff (A.root_ne_zero _ _ _ ⟨hx.1.1, hx.2⟩)] at h
    dsimp [g]
    linear_combination h
  refine ⟨⟨A.size, A.U, A.isOpen, A.cover, g, ?_, ?_, ?_, comp⟩, A.parent, A.subset, square⟩
  · intro i j x hx
    have m : ContDiff ℝ ∞ (fun z : ℂ => d i j x * z) := contDiff_const.mul contDiff_id
    apply ((m.contMDiff.contMDiffAt.comp_contMDiffWithinAt x (A.smooth i j x hx))).congr_of_eventuallyEq
    filter_upwards [(hd i j x hx).filter_mono nhdsWithin_le_nhds] with y hy
    simp [g, hy]
    rfl
  · intro i j x hx
    rcases sq_eq_one_iff.mp (hsq i j x hx) with h | h <;> simp [g, h, A.norm_root i j x hx]
  · intro i x hx
    have h := comp i i i x ⟨⟨hx, hx⟩, hx⟩
    exact mul_right_cancel₀ (nonzero i i x ⟨hx, hx⟩) (h.trans (one_mul _).symm)

end RootCharts

end Submission.Lib.CircleRootObstruction
