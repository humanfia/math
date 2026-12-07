-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/SquareConcat.lean, DifferentialGeometry/Topology/PiecewiseLinear/HoledSphereStrip.lean, DifferentialGeometry/Topology/PiecewiseLinear/TubeFreeFaceStrips.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.CylindricalDiagram
import Submission.DG.Topology.PiecewiseLinear.PLHomeomorphGluing
import Submission.DG.Topology.PiecewiseLinear.PLPath
import Submission.DG.Topology.PiecewiseLinear.HoledSphereExtension
import Submission.DG.Topology.PiecewiseLinear.BallGluingTwo
import Submission.DG.Topology.PiecewiseLinear.ConvexPolytope
import Submission.DG.Topology.PiecewiseLinear.CirclePrismComparison
import Submission.DG.Topology.PiecewiseLinear.PseudoCell
import Mathlib.Combinatorics.SimpleGraph.Paths
import Submission.DG.Topology.PiecewiseLinear.TwoComponentsOfPseudoCell
import Submission.DG.Topology.PiecewiseLinear.PolyhedralTubeNeighborhood
import Submission.DG.Topology.PiecewiseLinear.CircleReflection
import Submission.DG.Topology.SimplicialComplex.EdgeGraph

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/SquareConcat.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem isPLHomeomorphOn_squareLowerHalf :
    IsPLHomeomorphOn (fun p : ℝ × ℝ => (p.1, 2 * p.2)) (Icc 0 1 ×ˢ Icc 0 (1 / 2))
      (Icc 0 1 ×ˢ Icc 0 1) := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • LinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ p : ℝ × ℝ, L p = (p.1, 2 * p.2) := fun p => Prod.ext rfl (smul_eq_mul _ _)
  have hpl : IsPiecewiseAffineOn (fun p : ℝ × ℝ => (p.1, 2 * p.2))
      (Icc 0 1 ×ˢ Icc 0 (1 / 2)) :=
    (isPiecewiseAffineOn_of_affine_of_isHPolytope L.toAffineMap
      (isHPolytope_Icc.prod isHPolytope_Icc)).congr fun p _ => (hL p).symm
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron hpl ⟨?_, ?_, ?_⟩
  · rintro p ⟨hp1, hp2⟩
    exact ⟨hp1, by constructor <;> linarith [hp2.1, hp2.2]⟩
  · rintro p - q - hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by linarith [hpq.2])
  · rintro q ⟨hq1, hq2⟩
    refine ⟨(q.1, q.2 / 2), ⟨hq1, by constructor <;> linarith [hq2.1, hq2.2]⟩, ?_⟩
    exact Prod.ext rfl (by change 2 * (q.2 / 2) = q.2; ring)

theorem isPLHomeomorphOn_squareUpperHalf :
    IsPLHomeomorphOn (fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1)) (Icc 0 1 ×ˢ Icc (1 / 2) 1)
      (Icc 0 1 ×ˢ Icc 0 1) := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ ℝ ℝ).prod ((2 : ℝ) • LinearMap.snd ℝ ℝ ℝ)
  let A : ℝ × ℝ →ᵃ[ℝ] ℝ × ℝ :=
    { toFun := fun p => L p + ((0 : ℝ), (-1 : ℝ))
      linear := L
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, map_add]
        abel }
  have hA : ∀ p : ℝ × ℝ, A p = (p.1, 2 * p.2 - 1) := fun p =>
    Prod.ext (add_zero p.1) (by
      change (2 : ℝ) • p.2 + -1 = 2 * p.2 - 1
      rw [smul_eq_mul, sub_eq_add_neg])
  have hpl : IsPiecewiseAffineOn (fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1))
      (Icc 0 1 ×ˢ Icc (1 / 2) 1) :=
    (isPiecewiseAffineOn_of_affine_of_isHPolytope A
      (isHPolytope_Icc.prod isHPolytope_Icc)).congr fun p _ => (hA p).symm
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron hpl ⟨?_, ?_, ?_⟩
  · rintro p ⟨hp1, hp2⟩
    exact ⟨hp1, by constructor <;> linarith [hp2.1, hp2.2]⟩
  · rintro p - q - hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext hpq.1 (by linarith [hpq.2])
  · rintro q ⟨hq1, hq2⟩
    refine ⟨(q.1, (q.2 + 1) / 2), ⟨hq1, by constructor <;> linarith [hq2.1, hq2.2]⟩, ?_⟩
    exact Prod.ext rfl (by change 2 * ((q.2 + 1) / 2) - 1 = q.2; ring)

theorem exists_isPLHomeomorphOn_square_concat {σ₁ σ₂ : ℝ × ℝ → E}
    (h₁ : IsPLHomeomorphOn σ₁ (Icc 0 1 ×ˢ Icc 0 1) (σ₁ '' (Icc 0 1 ×ˢ Icc 0 1)))
    (h₂ : IsPLHomeomorphOn σ₂ (Icc 0 1 ×ˢ Icc 0 1) (σ₂ '' (Icc 0 1 ×ˢ Icc 0 1)))
    (hjoin : ∀ t ∈ Icc (0 : ℝ) 1, σ₁ (t, 1) = σ₂ (t, 0))
    (hmeet : σ₁ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ σ₂ '' (Icc 0 1 ×ˢ Icc 0 1) ⊆
      σ₁ '' (Icc 0 1 ×ˢ {1})) :
    ∃ σ : ℝ × ℝ → E,
      IsPLHomeomorphOn σ (Icc 0 1 ×ˢ Icc 0 1)
        (σ₁ '' (Icc 0 1 ×ˢ Icc 0 1) ∪ σ₂ '' (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, σ (t, 0) = σ₁ (t, 0)) ∧ (∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = σ₂ (t, 1)) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2), σ p = σ₁ (p.1, 2 * p.2)) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1, σ p = σ₂ (p.1, 2 * p.2 - 1) := by
  have hf := isPLHomeomorphOn_squareLowerHalf.trans h₁
  have hg := isPLHomeomorphOn_squareUpperHalf.trans h₂
  have hP : IsPolyhedron (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have hQ : IsPolyhedron (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1) :=
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have hPQ : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1 =
      Icc (0 : ℝ) 1 ×ˢ {1 / 2} := by
    ext p
    simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, -, h4, -⟩
      exact ⟨h1, le_antisymm h3 h4⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by rw [h2]; norm_num, by rw [h2]⟩, h1, by rw [h2], by rw [h2]; norm_num⟩
  have hfg : EqOn (σ₁ ∘ fun p : ℝ × ℝ => (p.1, 2 * p.2))
      (σ₂ ∘ fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1) := by
    rw [hPQ]
    rintro p ⟨hp1, hp2⟩
    have hp2' : p.2 = 1 / 2 := hp2
    simp only [Function.comp_apply, hp2']
    norm_num
    exact hjoin p.1 hp1
  have hsurj : SurjOn (σ₁ ∘ fun p : ℝ × ℝ => (p.1, 2 * p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) ∩ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1)
      (σ₁ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ σ₂ '' (Icc 0 1 ×ˢ Icc 0 1)) := by
    rw [hPQ]
    intro y hy
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hmeet hy
    have hq2' : q.2 = 1 := hq2
    refine ⟨(q.1, 1 / 2), ⟨hq1, rfl⟩, ?_⟩
    simp only [Function.comp_apply]
    norm_num
    rw [← hq2']
  obtain ⟨σ, hσ, hσf, hσg⟩ := exists_isPLHomeomorphOn_union hP hQ hf hg hfg hsurj
  have hcover : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 2) ∪ Icc (0 : ℝ) 1 ×ˢ Icc (1 / 2 : ℝ) 1 =
      Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    simp only [mem_union, mem_prod, mem_Icc]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, by linarith⟩
      · exact ⟨h1, by linarith, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h : p.2 ≤ 1 / 2
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, by linarith, h3⟩
  rw [hcover] at hσ
  refine ⟨σ, hσ, fun t ht => ?_, fun t ht => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [hσf ⟨ht, by norm_num, by norm_num⟩]
    simp
  · rw [hσg ⟨ht, by norm_num, by norm_num⟩]
    simp only [Function.comp_apply]
    norm_num
  · exact hσf hp
  · exact hσg hp

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/SquareConcat.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/HoledSphereStrip.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem isHPolytope_rectTwo (a b c d : ℝ) : IsHPolytope (rectTwo a b c d) := by
  refine ⟨isCompact_rectTwo a b c d, Fin 2 ⊕ Fin 2, inferInstance,
    Sum.elim (fun i => euclideanCoord i) (fun i => -euclideanCoord i),
    Sum.elim ![b, d] ![-a, -c], ?_⟩
  ext p
  simp only [mem_rectTwo, mem_Icc, mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Fin.forall_fin_two, euclideanCoord_apply, LinearMap.neg_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, neg_le_neg_iff]
  tauto

theorem isPLBall_rectTwo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsPLBall 2 (rectTwo a b c d) := by
  have h := (isHPolytope_rectTwo a b c d).isPLBall ⟨EuclideanSpace.single 0 ((a + b) / 2) +
    EuclideanSpace.single 1 ((c + d) / 2), openRectTwo_subset_interior_rectTwo a b c d
      ⟨by simp; constructor <;> linarith, by simp; constructor <;> linarith⟩⟩
  rwa [finrank_euclideanSpace_fin] at h

theorem mem_frontier_rectTwo_of_apply_one_eq {a b c d : ℝ} {x : Plane}
    (hx : x ∈ rectTwo a b c d) (hc : x 1 = c) : x ∈ frontier (rectTwo a b c d) := by
  refine ⟨subset_closure hx, fun hint => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hint
  have hy : x - EuclideanSpace.single 1 (ε / 2) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have hn : ‖EuclideanSpace.single (1 : Fin 2) (ε / 2)‖ = ε / 2 := by
      simpa using hε.le
    rw [hn]
    linarith
  have h1 := (mem_rectTwo.mp (interior_subset (hball hy))).2.1
  simp [hc] at h1
  linarith

theorem exists_planar_strip {ι : Type*} [Finite ι] {D : Set Plane} {H : ι → Set Plane}
    (hD : IsPLBall 2 D) (hH : ∀ i, IsPLBall 2 (H i)) (hHD : ∀ i, H i ⊆ interior D)
    (hdis : Pairwise fun i j => Disjoint (H i) (H j)) (j : ι) {α β : ℝ → Plane}
    (hα : IsPLHomeomorphOn α (Icc 0 1) (α '' Icc 0 1)) (hαD : α '' Icc 0 1 ⊆ frontier D)
    (hβ : IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1)) (hβH : β '' Icc 0 1 ⊆ frontier (H j))
    {r : Plane → Plane} (hr : IsPLHomeomorphOn r (frontier (H j)) (frontier (H j)))
    (hnr : ¬ IsPLCirclePositive (frontier (H j)) r)
    (hrβ : ∀ t ∈ Icc (0 : ℝ) 1, r (β t) = β (1 - t)) :
    ∃ σ : ℝ × ℝ → Plane,
      IsPLHomeomorphOn σ (Icc 0 1 ×ˢ Icc 0 1) (σ '' (Icc 0 1 ×ˢ Icc 0 1)) ∧
      σ '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ D \ ⋃ i, interior (H i) ∧
      σ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ (frontier D ∪ ⋃ i, frontier (H i)) =
        α '' Icc 0 1 ∪ β '' Icc 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, σ (t, 0) = α t) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = β t) ∨ ∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = β (1 - t)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  set N : ℝ := (Fintype.card ι : ℝ) with hN
  let n : ι → ℕ := fun i => (Fintype.equivFin ι i : ℕ)
  have hninj : Function.Injective n := fun i i' h =>
    (Fintype.equivFin ι).injective (Fin.ext h)
  have hnN : ∀ i, (n i : ℝ) + 1 ≤ N := fun i => by
    have h := (Fintype.equivFin ι i).2
    rw [hN]
    exact_mod_cast h
  have hN0 : 0 < N + 1 := by
    have : (0 : ℝ) ≤ N := by rw [hN]; positivity
    linarith
  let xl : ι → ℝ := fun i => (n i : ℝ) / (N + 1)
  let w : ℝ := 1 / (2 * (N + 1))
  have hw : 0 < w := by positivity
  have hxl0 : ∀ i, 0 ≤ xl i := fun i => by positivity
  have hxw : ∀ i, xl i + w = (2 * (n i : ℝ) + 1) / (2 * (N + 1)) := by
    intro i
    simp only [xl, w]
    field_simp
  have hxl1 : ∀ i, xl i + w < 1 := by
    intro i
    rw [hxw, div_lt_one (by positivity)]
    linarith [hnN i]
  have hsep : ∀ i i', n i < n i' → xl i + w < xl i' := by
    intro i i' hlt
    rw [hxw]
    simp only [xl]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hle : (n i : ℝ) + 1 ≤ n i' := by exact_mod_cast hlt
    nlinarith
  let Hm : ι → Set Plane := fun i =>
    if i = j then rectTwo (-1) 1 (-1) 1 else rectTwo (xl i) (xl i + w) (3 / 2) (7 / 4)
  let D₀ : Set Plane := rectTwo (-2) 2 (-2) 2
  have hHmj : Hm j = rectTwo (-1) 1 (-1) 1 := ite_eq_left rfl
  have hHmi : ∀ i, i ≠ j → Hm i = rectTwo (xl i) (xl i + w) (3 / 2) (7 / 4) :=
    fun i hi => ite_eq_right hi
  have hD₀ : IsPLBall 2 D₀ := isPLBall_rectTwo (by norm_num) (by norm_num)
  have hHm : ∀ i, IsPLBall 2 (Hm i) := by
    intro i
    by_cases hi : i = j
    · rw [hi, hHmj]
      exact isPLBall_rectTwo (by norm_num) (by norm_num)
    · rw [hHmi i hi]
      exact isPLBall_rectTwo (by linarith) (by norm_num)
  have hHmD : ∀ i, Hm i ⊆ interior D₀ := by
    intro i x hx
    refine openRectTwo_subset_interior_rectTwo _ _ _ _ ?_
    by_cases hi : i = j
    · rw [hi, hHmj] at hx
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [hHmi i hi] at hx
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
      exact ⟨⟨by linarith [hxl0 i], by linarith [hxl1 i]⟩, by linarith, by linarith⟩
  have hHmdis : Pairwise fun i i' => Disjoint (Hm i) (Hm i') := by
    intro i i' hii
    rw [disjoint_left]
    intro x hx hx'
    by_cases hi : i = j
    · have hi' : i' ≠ j := fun h => hii (hi.trans h.symm)
      rw [hi, hHmj] at hx
      rw [hHmi i' hi'] at hx'
      linarith [(mem_rectTwo.mp hx).2.2, (mem_rectTwo.mp hx').2.1]
    · by_cases hi' : i' = j
      · rw [hi', hHmj] at hx'
        rw [hHmi i hi] at hx
        linarith [(mem_rectTwo.mp hx').2.2, (mem_rectTwo.mp hx).2.1]
      · rw [hHmi i hi] at hx
        rw [hHmi i' hi'] at hx'
        rcases lt_or_gt_of_ne (fun h => hii (hninj h)) with hlt | hlt
        · linarith [hsep i i' hlt, (mem_rectTwo.mp hx).1.2, (mem_rectTwo.mp hx').1.1]
        · linarith [hsep i' i hlt, (mem_rectTwo.mp hx').1.2, (mem_rectTwo.mp hx).1.1]
  let L : ℝ × ℝ →ₗ[ℝ] Plane :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  let p₀ : Plane := EuclideanSpace.single 0 (-(1 / 2)) + EuclideanSpace.single 1 (-2)
  let A : ℝ × ℝ →ᵃ[ℝ] Plane :=
    { toFun := fun p => L p + p₀
      linear := L
      map_vadd' := fun p v => by
        simp only [vadd_eq_add, map_add]
        abel }
  have hA0 : ∀ p : ℝ × ℝ, A p 0 = p.1 - 1 / 2 := by
    intro p
    change (L p + p₀) 0 = p.1 - 1 / 2
    simp [L, p₀]
    ring
  have hA1 : ∀ p : ℝ × ℝ, A p 1 = p.2 - 2 := by
    intro p
    change (L p + p₀) 1 = p.2 - 2
    simp [L, p₀]
    ring
  have hAinj : Function.Injective A := by
    intro p p' hpp
    have h0 := hA0 p
    have h1 := hA1 p
    rw [hpp, hA0] at h0
    rw [hpp, hA1] at h1
    exact Prod.ext (by linarith) (by linarith)
  have hAPL : ∀ {P : Set (ℝ × ℝ)}, IsPolyhedron P → IsPLHomeomorphOn A P (A '' P) :=
    fun hP => isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
      ((isPiecewiseAffineOn_of_affine A isOpen_univ).mono_of_isPolyhedron hP (subset_univ _))
      (hAinj.injOn.bijOn_image)
  let emb : ℝ → ℝ →ᵃ[ℝ] ℝ × ℝ := fun c =>
    { toFun := fun t => (t, c)
      linear := LinearMap.inl ℝ ℝ ℝ
      map_vadd' := fun t v => by
        simp [vadd_eq_add] }
  have hembPL : ∀ c : ℝ, IsPLHomeomorphOn (A.comp (emb c)) (Icc 0 1)
      ((A.comp (emb c)) '' Icc 0 1) := by
    intro c
    refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      ((isPiecewiseAffineOn_of_affine _ isOpen_univ).mono_of_isPolyhedron
        isHPolytope_Icc.isPolyhedron (subset_univ _)) (InjOn.bijOn_image ?_)
    intro t _ t' _ htt
    have h := congrArg (fun x : Plane => x 0) htt
    change A (t, c) 0 = A (t', c) 0 at h
    rw [hA0, hA0] at h
    simpa using h
  let pb : ℝ → Plane := A.comp (emb 0)
  let pt : ℝ → Plane := A.comp (emb 1)
  have hpb : ∀ t, pb t = A (t, 0) := fun t => rfl
  have hpt : ∀ t, pt t = A (t, 1) := fun t => rfl
  have hbot : IsPLHomeomorphOn pb (Icc 0 1) (pb '' Icc 0 1) := hembPL 0
  have htop : IsPLHomeomorphOn pt (Icc 0 1) (pt '' Icc 0 1) := hembPL 1
  have hAD₀ : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, A p ∈ D₀ := by
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hA0, hA1] <;> linarith
  have hbotfr : pb '' Icc 0 1 ⊆ frontier D₀ := by
    rintro _ ⟨t, ht, rfl⟩
    exact mem_frontier_rectTwo_of_apply_one_eq (hAD₀ (t, 0) ⟨ht, by norm_num⟩)
      (by rw [hpb, hA1]; norm_num)
  have htopfr : pt '' Icc 0 1 ⊆ frontier (Hm j) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hHmj]
    refine mem_frontier_rectTwo_of_apply_one_eq ⟨⟨?_, ?_⟩, ?_, ?_⟩ ?_ <;>
      simp only [hpt, hA0, hA1] <;> linarith [ht.1, ht.2]
  obtain ⟨φ, hφ, hφpb⟩ := exists_isPLHomeomorphOn_eqOn_arc_of_isPLSphere_one_of_ambient
    (hD₀.isPLSphere_frontier (n := 1)) (hD.isPLSphere_frontier (n := 1))
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hbot) hbotfr (hbot.symm.trans hα) hαD
  obtain ⟨f, hf, hfφ, hfHm, hext⟩ := exists_isPLHomeomorphOn_holed_disk_with_boundary_extension
    hD₀ hD hHm hH hHmD hHD hHmdis hdis hφ
  have hfr : ∀ i, IsPLHomeomorphOn f (frontier (Hm i)) (frontier (H i)) := by
    intro i
    have hsub : Hm i ⊆ D₀ := (hHmD i).trans interior_subset
    have h1 := hf.restrict (hHm i).isPolyhedron hsub
    rw [hfHm i] at h1
    have himg := h1.image_frontier rfl (hHm i).isPolyhedron.isClosed (hH i).isPolyhedron.isClosed
    have h2 := hf.restrict ((hHm i).isPLSphere_frontier (n := 1)).isPolyhedron
      ((hHm i).isPolyhedron.isClosed.frontier_subset.trans hsub)
    rwa [himg] at h2
  obtain ⟨ψp, hψp, hψpt⟩ := exists_isPLHomeomorphOn_eqOn_arc_of_isPLSphere_one_of_ambient
    ((hHm j).isPLSphere_frontier (n := 1)) ((hH j).isPLSphere_frontier (n := 1))
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn htop) htopfr (htop.symm.trans hβ) hβH
  have hψpt' : ∀ t ∈ Icc (0 : ℝ) 1, ψp (pt t) = β t := by
    intro t ht
    rw [hψpt ⟨t, ht, rfl⟩]
    change β (Function.invFunOn pt (Icc 0 1) (pt t)) = β t
    rw [htop.bijOn.invOn_invFunOn.1 ht]
  obtain ⟨ψj, hψj, hψjpos, hψjβ⟩ : ∃ ψj : Plane → Plane,
      IsPLHomeomorphOn ψj (frontier (Hm j)) (frontier (H j)) ∧
      IsPLCirclePositive (frontier (H j)) (ψj ∘ Function.invFunOn f (frontier (Hm j))) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, ψj (pt t) = β t) ∨
        ∀ t ∈ Icc (0 : ℝ) 1, ψj (pt t) = β (1 - t)) := by
    have hu : IsPLHomeomorphOn (ψp ∘ Function.invFunOn f (frontier (Hm j)))
        (frontier (H j)) (frontier (H j)) := (hfr j).symm.trans hψp
    by_cases hpos : IsPLCirclePositive (frontier (H j))
        (ψp ∘ Function.invFunOn f (frontier (Hm j)))
    · exact ⟨ψp, hψp, hpos, Or.inl hψpt'⟩
    · refine ⟨r ∘ ψp, hψp.trans hr, ?_, Or.inr fun t ht => ?_⟩
      · have h := isPLCirclePositive_comp_of_not_isPLCirclePositive (u := r)
          (v := ψp ∘ Function.invFunOn f (frontier (Hm j)))
          ((hH j).isPLSphere_frontier (n := 1)) hr hu hnr hpos
        exact h
      · change r (ψp (pt t)) = β (1 - t)
        rw [hψpt' t ht, hrβ t ht]
  let ψ : ι → Plane → Plane := fun i => if i = j then ψj else f
  have hψ : ∀ i, IsPLHomeomorphOn (ψ i) (frontier (Hm i)) (frontier (H i)) := by
    intro i
    by_cases hi : i = j
    · subst hi
      simpa [ψ] using hψj
    · simpa [ψ, hi] using hfr i
  have hψpos : ∀ i, IsPLCirclePositive (frontier (H i))
      (ψ i ∘ Function.invFunOn f (frontier (Hm i))) := by
    intro i
    by_cases hi : i = j
    · subst hi
      simpa [ψ] using hψjpos
    · have hid := isPLCirclePositive_id ((hH i).isPLSphere_frontier (n := 1))
      refine hid.of_eqOn fun z hz => ?_
      simp only [ψ, hi, ite_false, Function.comp_apply, id]
      exact (hfr i).bijOn.surjOn.rightInvOn_invFunOn hz
  obtain ⟨g, hg, hgφ, hgψ⟩ := hext ψ hψ hψpos
  have hsqpoly : IsPolyhedron (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have hAsq := hAPL hsqpoly
  have hSpoly : IsPolyhedron (A '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    hsqpoly.image_of_isPiecewiseAffineOn hAsq.isPiecewiseAffineOn hAsq.bijOn.injOn
  have hnotint : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ i, A p ∉ interior (Hm i) := by
    rintro p ⟨⟨h1, h2⟩, h3, h4⟩ i hint
    have hmem := interior_subset hint
    by_cases hi : i = j
    · rw [hi, hHmj] at hint hmem
      have hp2 : A p 1 = -1 := by
        have := (mem_rectTwo.mp hmem).2.1
        rw [hA1] at this ⊢
        linarith
      exact (mem_frontier_rectTwo_of_apply_one_eq hmem hp2).2 hint
    · rw [hHmi i hi] at hmem
      have := (mem_rectTwo.mp hmem).2.1
      rw [hA1] at this
      linarith
  have hSsub : A '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ D₀ \ ⋃ i, interior (Hm i) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨hAD₀ p hp, ?_⟩
    simp only [mem_iUnion, not_exists]
    exact hnotint p hp
  have hσ : IsPLHomeomorphOn (g ∘ A) (Icc 0 1 ×ˢ Icc 0 1)
      ((g ∘ A) '' (Icc 0 1 ×ˢ Icc 0 1)) := by
    rw [image_comp]
    exact hAsq.trans (hg.restrict hSpoly hSsub)
  have hσ0 : ∀ t ∈ Icc (0 : ℝ) 1, (g ∘ A) (t, 0) = α t := by
    intro t ht
    change g (pb t) = α t
    rw [hgφ (hbotfr ⟨t, ht, rfl⟩), hφpb ⟨t, ht, rfl⟩]
    change α (Function.invFunOn pb (Icc 0 1) (pb t)) = α t
    rw [hbot.bijOn.invOn_invFunOn.1 ht]
  have hσ1 : ∀ t ∈ Icc (0 : ℝ) 1, (g ∘ A) (t, 1) = ψj (pt t) := by
    intro t ht
    change g (pt t) = ψj (pt t)
    rw [hgψ j (htopfr ⟨t, ht, rfl⟩)]
    simp [ψ]
  have hCirc : g '' (frontier D₀ ∪ ⋃ i, frontier (Hm i)) = frontier D ∪ ⋃ i, frontier (H i) := by
    rw [image_union, image_iUnion, image_congr hgφ, hφ.image_eq]
    congr 1
    exact iUnion_congr fun i => (image_congr (hgψ i)).trans (hψ i).image_eq
  have hCircsub : frontier D₀ ∪ ⋃ i, frontier (Hm i) ⊆ D₀ \ ⋃ i, interior (Hm i) := by
    rintro x (hx | hx)
    · refine ⟨hD₀.isPolyhedron.isClosed.frontier_subset hx, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro i hi
      exact hx.2 (hHmD i (interior_subset hi))
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hxi : x ∈ Hm i := (hHm i).isPolyhedron.isClosed.frontier_subset hi
      refine ⟨(hHmD i).trans interior_subset hxi, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro i' hi'
      by_cases hii : i' = i
      · subst hii
        exact hi.2 hi'
      · exact disjoint_left.mp (hHmdis hii) (interior_subset hi') hxi
  have hmodel : A '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ (frontier D₀ ∪ ⋃ i, frontier (Hm i)) =
      pb '' Icc 0 1 ∪ pt '' Icc 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨⟨p, ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩, hx⟩
      rcases hx with hx | hx
      · left
        by_cases hp : p.2 = 0
        · exact ⟨p.1, ⟨h1, h2⟩, by rw [hpb]; congr 1; exact Prod.ext rfl hp.symm⟩
        · exfalso
          have hp' : 0 < p.2 := lt_of_le_of_ne h3 (Ne.symm hp)
          refine hx.2 (openRectTwo_subset_interior_rectTwo _ _ _ _ ⟨⟨?_, ?_⟩, ?_, ?_⟩)
          · rw [hA0]; linarith
          · rw [hA0]; linarith
          · rw [hA1]; linarith
          · rw [hA1]; linarith
      · right
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        have hxi : A p ∈ Hm i := (hHm i).isPolyhedron.isClosed.frontier_subset hi
        by_cases hij : i = j
        · rw [hij, hHmj] at hxi
          have hp : p.2 = 1 := by
            have := (mem_rectTwo.mp hxi).2.1
            rw [hA1] at this
            linarith
          exact ⟨p.1, ⟨h1, h2⟩, by rw [hpt]; congr 1; exact Prod.ext rfl hp.symm⟩
        · rw [hHmi i hij] at hxi
          have := (mem_rectTwo.mp hxi).2.1
          rw [hA1] at this
          linarith
    · rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact ⟨⟨(t, 0), ⟨ht, by norm_num⟩, rfl⟩, Or.inl (hbotfr ⟨t, ht, rfl⟩)⟩
      · exact ⟨⟨(t, 1), ⟨ht, by norm_num⟩, rfl⟩,
          Or.inr (mem_iUnion.mpr ⟨j, htopfr ⟨t, ht, rfl⟩⟩)⟩
  have hgbot : g '' (pb '' Icc 0 1) = α '' Icc 0 1 := by
    rw [image_image]
    exact image_congr fun t ht => hσ0 t ht
  have hgtop : g '' (pt '' Icc 0 1) = β '' Icc 0 1 := by
    rw [image_image]
    rcases hψjβ with h | h
    · exact image_congr fun t ht => (hσ1 t ht).trans (h t ht)
    · have heq : EqOn (fun x => g (pt x)) (fun t => β (1 - t)) (Icc 0 1) :=
        fun t ht => (hσ1 t ht).trans (h t ht)
      rw [image_congr heq]
      have hrev : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by
        rw [image_const_sub_Icc]
        norm_num
      rw [show (fun t : ℝ => β (1 - t)) = β ∘ fun t => 1 - t from rfl, image_comp, hrev]
  refine ⟨g ∘ A, hσ, ?_, ?_, hσ0, ?_⟩
  · rw [image_comp, ← hg.image_eq]
    exact image_mono hSsub
  · rw [image_comp, ← hCirc, ← hg.bijOn.injOn.image_inter hSsub hCircsub, hmodel, image_union,
      hgbot, hgtop]
  · rcases hψjβ with h | h
    · exact Or.inl fun t ht => (hσ1 t ht).trans (h t ht)
    · exact Or.inr fun t ht => (hσ1 t ht).trans (h t ht)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem IsPLSphere.exists_holed_strip {ι : Type*} [Finite ι] {S : Set E} (hS : IsPLSphere 2 S)
    {D : ι → Set E} {q : ι → (Fin 3 → ℝ) → E}
    (hq : ∀ i, IsPLHomeomorphOn (q i) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D i)) (hDS : ∀ i, D i ⊆ S)
    (hdis : Pairwise fun i j => Disjoint (D i) (D j)) {i₀ j : ι} (hj : j ≠ i₀) {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc 0 1) (α '' Icc 0 1))
    (hαc : α '' Icc 0 1 ⊆ q i₀ '' stdSimplexBoundary 2)
    (hβ : IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1))
    (hβc : β '' Icc 0 1 ⊆ q j '' stdSimplexBoundary 2) {r : E → E}
    (hr : IsPLHomeomorphOn r (q j '' stdSimplexBoundary 2) (q j '' stdSimplexBoundary 2))
    (hnr : ¬ IsPLCirclePositive (q j '' stdSimplexBoundary 2) r)
    (hrβ : ∀ t ∈ Icc (0 : ℝ) 1, r (β t) = β (1 - t)) :
    ∃ σ : ℝ × ℝ → E,
      IsPLHomeomorphOn σ (Icc 0 1 ×ˢ Icc 0 1) (σ '' (Icc 0 1 ×ˢ Icc 0 1)) ∧
      σ '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2) ∧
      σ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ ⋃ i, q i '' stdSimplexBoundary 2 =
        α '' Icc 0 1 ∪ β '' Icc 0 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, σ (t, 0) = α t) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = β t) ∨ ∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = β (1 - t)) := by
  classical
  obtain ⟨χ, Δ, hΔ, hχ, hχ0, hχi⟩ := hS.exists_holed_chart hq hDS hdis i₀
  set C := S \ (D i₀ \ q i₀ '' stdSimplexBoundary 2) with hCdef
  have hcD : ∀ i, q i '' stdSimplexBoundary 2 ⊆ D i := fun i => by
    rintro _ ⟨y, hy, rfl⟩
    exact (hq i).bijOn.mapsTo hy.1
  have hcC : ∀ i, q i '' stdSimplexBoundary 2 ⊆ C := by
    intro i x hx
    by_cases hi : i = i₀
    · subst hi
      exact ⟨hDS i (hcD i hx), fun h => h.2 hx⟩
    · exact (hχi i hi).1 (hcD i hx)
  have hcpoly : ∀ i, IsPolyhedron (q i '' stdSimplexBoundary 2) := fun i =>
    ((hq i).isPLSphere_image_stdSimplexBoundary (n := 1)).isPolyhedron
  have hintA : ∀ i, i ≠ i₀ → interior (χ '' D i) =
      χ '' D i \ χ '' (q i '' stdSimplexBoundary 2) := by
    intro i hi
    have hcl : IsClosed (χ '' D i) :=
      (IsPLBall.of_isPLHomeomorphOn ⟨q i, hq i⟩ (hχi i hi).2.2.1).isPolyhedron.isClosed
    rw [(hχi i hi).2.2.2, hcl.frontier_eq, sdiff_sdiff_right_self,
      inter_eq_right.mpr interior_subset]
  obtain ⟨hPeq, hPC⟩ := image_sdiff_iUnion_sdiff_eq (S := S) i₀ hχ.bijOn rfl
    (fun i hi => (hχi i hi).1) hcD hintA
  let H : {i // i ≠ i₀} → Set Plane := fun k => χ '' D k.1
  have hH : ∀ k, IsPLBall 2 (H k) := fun k =>
    IsPLBall.of_isPLHomeomorphOn ⟨q k.1, hq k.1⟩ (hχi k.1 k.2).2.2.1
  have hHdis : Pairwise fun k l => Disjoint (H k) (H l) := by
    intro k l hkl
    exact (hdis fun h => hkl (Subtype.ext h)).image hχ.bijOn.injOn (hχi k.1 k.2).1
      (hχi l.1 l.2).1
  have hχc : ∀ i, IsPLHomeomorphOn χ (q i '' stdSimplexBoundary 2)
      (χ '' (q i '' stdSimplexBoundary 2)) := fun i => hχ.restrict (hcpoly i) (hcC i)
  have hχj : IsPLHomeomorphOn χ (q j '' stdSimplexBoundary 2) (frontier (H ⟨j, hj⟩)) := by
    have h := hχc j
    rwa [(hχi j hj).2.2.2] at h
  have hαpoly : IsPolyhedron (α '' Icc 0 1) :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hα).isPolyhedron
  have hβpoly : IsPolyhedron (β '' Icc 0 1) :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hβ).isPolyhedron
  have hαpl : IsPLHomeomorphOn (χ ∘ α) (Icc 0 1) ((χ ∘ α) '' Icc 0 1) := by
    rw [image_comp]
    exact hα.trans (hχ.restrict hαpoly (hαc.trans (hcC i₀)))
  have hβpl : IsPLHomeomorphOn (χ ∘ β) (Icc 0 1) ((χ ∘ β) '' Icc 0 1) := by
    rw [image_comp]
    exact hβ.trans (hχ.restrict hβpoly (hβc.trans (hcC j)))
  have hαfr : (χ ∘ α) '' Icc 0 1 ⊆ frontier Δ := by
    rw [image_comp, ← hχ0]
    exact image_mono hαc
  have hβfr : (χ ∘ β) '' Icc 0 1 ⊆ frontier (H ⟨j, hj⟩) := by
    rw [image_comp, ← hχj.image_eq]
    exact image_mono hβc
  have hr' : IsPLHomeomorphOn (χ ∘ r ∘ Function.invFunOn χ (q j '' stdSimplexBoundary 2))
      (frontier (H ⟨j, hj⟩)) (frontier (H ⟨j, hj⟩)) :=
    (hχj.symm.trans hr).trans hχj
  have hnr' : ¬ IsPLCirclePositive (frontier (H ⟨j, hj⟩))
      (χ ∘ r ∘ Function.invFunOn χ (q j '' stdSimplexBoundary 2)) := by
    intro hpos
    apply hnr
    have hc := hpos.conj hr'.bijOn.mapsTo hχj.symm.isPiecewiseAffineOn.continuousOn
      hχj.symm.bijOn
    refine hc.of_eqOn fun y hy => ?_
    have hχy : χ y ∈ frontier (H ⟨j, hj⟩) := hχj.bijOn.mapsTo hy
    have h1 : Function.invFunOn (Function.invFunOn χ (q j '' stdSimplexBoundary 2))
        (frontier (H ⟨j, hj⟩)) y = χ y := by
      have h := hχj.symm.bijOn.injOn.leftInvOn_invFunOn hχy
      rwa [hχj.bijOn.invOn_invFunOn.1 hy] at h
    change r y = Function.invFunOn χ _ (χ (r (Function.invFunOn χ _
      (Function.invFunOn (Function.invFunOn χ _) _ y))))
    rw [h1, hχj.bijOn.invOn_invFunOn.1 hy, hχj.bijOn.invOn_invFunOn.1 (hr.bijOn.mapsTo hy)]
  have hrβ' : ∀ t ∈ Icc (0 : ℝ) 1,
      (χ ∘ r ∘ Function.invFunOn χ (q j '' stdSimplexBoundary 2)) ((χ ∘ β) t) =
        (χ ∘ β) (1 - t) := by
    intro t ht
    change χ (r (Function.invFunOn χ _ (χ (β t)))) = χ (β (1 - t))
    rw [hχj.bijOn.invOn_invFunOn.1 (hβc ⟨t, ht, rfl⟩), hrβ t ht]
  obtain ⟨σ, hσ, hσsub, hσint, hσ0, hσ1⟩ := exists_planar_strip hΔ hH
    (fun k => (hχi k.1 k.2).2.1) hHdis ⟨j, hj⟩ hαpl hαfr hβpl hβfr hr' hnr' hrβ'
  have hσpoly : IsPolyhedron (σ '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron.image_of_isPiecewiseAffineOn
      hσ.isPiecewiseAffineOn hσ.bijOn.injOn
  have hσΔ : σ '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ Δ := hσsub.trans sdiff_subset
  have hχback : ∀ X : Set Plane, X ⊆ Δ → χ '' (Function.invFunOn χ C '' X) = X := by
    intro X hX
    rw [image_image]
    exact (image_congr fun x hx => hχ.bijOn.surjOn.rightInvOn_invFunOn (hX hx)).trans
      (image_id X)
  have hinvP : Function.invFunOn χ C '' (Δ \ ⋃ k, interior (H k)) =
      S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2) := by
    rw [← hPeq, hχ.bijOn.injOn.invFunOn_image hPC]
  have hsub1 : (Function.invFunOn χ C ∘ σ) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆
      S \ ⋃ i, (D i \ q i '' stdSimplexBoundary 2) := by
    rw [image_comp, ← hinvP]
    exact image_mono hσsub
  have hback : ∀ i, ∀ y ∈ q i '' stdSimplexBoundary 2, Function.invFunOn χ C (χ y) = y :=
    fun i y hy => hχ.bijOn.invOn_invFunOn.1 (hcC i hy)
  refine ⟨Function.invFunOn χ C ∘ σ, ?_, hsub1, ?_, ?_, ?_⟩
  · rw [image_comp]
    exact hσ.trans (hχ.symm.restrict hσpoly hσΔ)
  · have hsub2 : ⋃ i, q i '' stdSimplexBoundary 2 ⊆ C := iUnion_subset hcC
    have hsub3 : α '' Icc 0 1 ∪ β '' Icc 0 1 ⊆ C :=
      union_subset (hαc.trans (hcC i₀)) (hβc.trans (hcC j))
    have hsplit : ⋃ i, q i '' stdSimplexBoundary 2 =
        q i₀ '' stdSimplexBoundary 2 ∪ ⋃ k : {i // i ≠ i₀}, q k.1 '' stdSimplexBoundary 2 := by
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        by_cases h : i = i₀
        · subst h
          exact Or.inl hi
        · exact Or.inr ⟨⟨i, h⟩, hi⟩
      · rintro (h | ⟨k, hk⟩)
        · exact ⟨i₀, h⟩
        · exact ⟨k.1, hk⟩
    have hL : χ '' ((Function.invFunOn χ C ∘ σ) '' (Icc 0 1 ×ˢ Icc 0 1) ∩
        ⋃ i, q i '' stdSimplexBoundary 2) =
        σ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ (frontier Δ ∪ ⋃ k, frontier (H k)) := by
      rw [hχ.bijOn.injOn.image_inter (hsub1.trans hPC) hsub2, image_comp, hχback _ hσΔ, hsplit,
        image_union, image_iUnion, hχ0]
      congr 2
      exact iUnion_congr fun k => (hχi k.1 k.2).2.2.2
    have hR : χ '' (α '' Icc 0 1 ∪ β '' Icc 0 1) = (χ ∘ α) '' Icc 0 1 ∪ (χ ∘ β) '' Icc 0 1 := by
      rw [image_union, image_comp, image_comp]
    rw [← hχ.bijOn.injOn.image_eq_image_iff (inter_subset_left.trans (hsub1.trans hPC)) hsub3,
      hL, hR, hσint]
  · intro t ht
    change Function.invFunOn χ C (σ (t, 0)) = α t
    rw [hσ0 t ht]
    exact hback i₀ (α t) (hαc ⟨t, ht, rfl⟩)
  · rcases hσ1 with h | h
    · refine Or.inl fun t ht => ?_
      change Function.invFunOn χ C (σ (t, 1)) = β t
      rw [h t ht]
      exact hback j (β t) (hβc ⟨t, ht, rfl⟩)
    · refine Or.inr fun t ht => ?_
      change Function.invFunOn χ C (σ (t, 1)) = β (1 - t)
      rw [h t ht]
      have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact hback j (β (1 - t)) (hβc ⟨1 - t, ht', rfl⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/HoledSphereStrip.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TubeFreeFaceStrips.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3} {C : E3 → Set E3}
  {D Dbd : Finset E3 → Set E3} {h : E3 → E3}

theorem IsTube.rim_subset_splitDisk (ht : IsTube K N C D Dbd h N') {e : Finset E3}
    (he : e ∈ K.faces) (hc : e.card = 2) : Dbd e ⊆ D e := by
  rw [← ht.splitProper e he hc]
  exact inter_subset_left

theorem IsTube.disjoint_rim_rim (ht : IsTube K N C D Dbd h N') {e f : Finset E3}
    (he : e ∈ K.faces) (hec : e.card = 2) (hf : f ∈ K.faces) (hfc : f.card = 2) (hef : e ≠ f) :
    Disjoint (Dbd e) (Dbd f) :=
  (ht.splitDisjoint he hec hf hfc hef).mono (ht.rim_subset_splitDisk he hec)
    (ht.rim_subset_splitDisk hf hfc)

theorem IsTube.freeFace_eq_sdiff (ht : IsTube K N C D Dbd h N') {v : E3} (hv : v ∈ K.vertices) :
    frontier (C v) ∩ frontier N =
      frontier (C v) \ ⋃ e : {e // e ∈ edgesAt K v}, (D e.1 \ Dbd e.1) := by
  ext x
  constructor
  · rintro ⟨hxC, hxN⟩
    refine ⟨hxC, ?_⟩
    intro hmem
    rw [mem_iUnion] at hmem
    obtain ⟨e, hxe⟩ := hmem
    obtain ⟨he1, hec, -⟩ := e.2
    have hxb : x ∈ Dbd e.1 := by
      rw [← ht.splitProper e.1 he1 hec]
      exact ⟨hxe.1, hxN⟩
    exact hxe.2 hxb
  · rintro ⟨hxC, hx⟩
    refine ⟨hxC, ?_⟩
    by_cases hD : ∃ f ∈ K.faces, f.card = 2 ∧ v ∈ f ∧ x ∈ D f
    · obtain ⟨f, hf, hfc, hvf, hxf⟩ := hD
      have hxb : x ∈ Dbd f := by
        by_contra hxb
        exact hx (mem_iUnion.mpr ⟨⟨f, hf, hfc, hvf⟩, hxf, hxb⟩)
      rw [← ht.splitProper f hf hfc] at hxb
      exact hxb.2
    · push Not at hD
      exact ht.mem_frontier_of_mem_frontier_dualCell hv hxC fun f hf hfc hvf => hD f hf hfc hvf

theorem IsTube.frontier_eq_iUnion_freeFace (ht : IsTube K N C D Dbd h N') :
    frontier N = ⋃ v ∈ K.vertices, frontier (C v) ∩ frontier N := by
  apply Subset.antisymm
  · intro x hx
    have hxN := ht.isClosed.frontier_subset hx
    rw [ht.unionEq] at hxN
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hxN
    exact mem_iUnion₂.mpr ⟨v, hv, ⟨subset_closure hxv, fun hxi =>
      hx.2 (interior_mono (ht.dualCell_subset hv) hxi)⟩, hx⟩
  · exact iUnion₂_subset fun v _ => inter_subset_right

theorem IsTube.exists_rim_of_mem_freeFace_inter (ht : IsTube K N C D Dbd h N') {u v : E3}
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v) {x : E3}
    (hxu : x ∈ frontier (C u) ∩ frontier N) (hxv : x ∈ frontier (C v) ∩ frontier N) :
    ∃ f ∈ K.faces, f.card = 2 ∧ u ∈ f ∧ v ∈ f ∧ x ∈ Dbd f := by
  have hxCu : x ∈ C u := (ht.dualBall u hu).isPolyhedron.isClosed.frontier_subset hxu.1
  have hxCv : x ∈ C v := (ht.dualBall v hv).isPolyhedron.isClosed.frontier_subset hxv.1
  by_cases hadj : ∃ f ∈ K.faces, u ∈ f ∧ v ∈ f
  · obtain ⟨f, hf, huf, hvf⟩ := hadj
    have hfc := ht.card_eq_two_of_mem hf huf hvf huv
    have hxD : x ∈ D f := ht.inter_eq_of_mem_faces hu hv huv hf huf hvf ▸ ⟨hxCu, hxCv⟩
    exact ⟨f, hf, hfc, huf, hvf, ht.splitProper f hf hfc ▸ ⟨hxD, hxu.2⟩⟩
  · push Not at hadj
    have h0 := ht.inter_eq_empty_of_forall_notMem_faces hu hv huv hadj
    exact absurd (h0 ▸ (⟨hxCu, hxCv⟩ : x ∈ C u ∩ C v)) (notMem_empty x)

theorem IsTube.rim_subset_freeFace (ht : IsTube K N C D Dbd h N') {e : Finset E3}
    (he : e ∈ K.faces) (hc : e.card = 2) {v : E3} (hv : v ∈ K.vertices) (hve : v ∈ e) :
    Dbd e ⊆ frontier (C v) ∩ frontier N := by
  intro x hx
  rw [← ht.splitProper e he hc] at hx
  exact ⟨ht.splitDisk_subset_frontier hv he hc hve hx.1, hx.2⟩

theorem IsTube.disjoint_rim_freeFace (ht : IsTube K N C D Dbd h N') {e : Finset E3}
    (he : e ∈ K.faces) (hc : e.card = 2) {v : E3} (hv : v ∈ K.vertices) (hve : v ∉ e) :
    Disjoint (Dbd e) (frontier (C v) ∩ frontier N) := by
  rw [disjoint_left]
  intro x hxe hxv
  obtain ⟨a, hae, b, hbe, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < e.card)
  have ha : a ∈ K.vertices :=
    K.down_closed he (Finset.singleton_subset_iff.mpr hae) (Finset.singleton_nonempty a)
  have hva : v ≠ a := fun h => hve (h ▸ hae)
  obtain ⟨f, hf, hfc, hvf, haf, hxf⟩ := ht.exists_rim_of_mem_freeFace_inter hv ha hva hxv
    (ht.rim_subset_freeFace he hc ha hae hxe)
  have hfe : f ≠ e := fun h => hve (h ▸ hvf)
  exact disjoint_left.mp (ht.disjoint_rim_rim hf hfc he hc hfe) hxf hxe

theorem IsTube.exists_freeFace_strip (ht : IsTube K N C D Dbd h N')
    {R : Finset E3 → (Fin 3 → ℝ) → E3}
    (hR : ∀ e ∈ K.faces, e.card = 2 → IsPLHomeomorphOn (R e) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D e) ∧
      Dbd e = R e '' stdSimplexBoundary 2)
    {v : E3} (hv : v ∈ K.vertices) {ein eout : Finset E3} (hein : ein ∈ edgesAt K v)
    (heout : eout ∈ edgesAt K v) (hne : ein ≠ eout) {α β : ℝ → E3}
    (hα : IsPLHomeomorphOn α (Icc 0 1) (α '' Icc 0 1)) (hαc : α '' Icc 0 1 ⊆ Dbd ein)
    (hβ : IsPLHomeomorphOn β (Icc 0 1) (β '' Icc 0 1)) (hβc : β '' Icc 0 1 ⊆ Dbd eout)
    {r : E3 → E3} (hr : IsPLHomeomorphOn r (Dbd eout) (Dbd eout))
    (hnr : ¬ IsPLCirclePositive (Dbd eout) r) (hrβ : ∀ t ∈ Icc (0 : ℝ) 1, r (β t) = β (1 - t)) :
    ∃ σ : ℝ × ℝ → E3,
      IsPLHomeomorphOn σ (Icc 0 1 ×ˢ Icc 0 1) (σ '' (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, σ (t, 0) = α t) ∧
      ((∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = β t) ∨ ∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = β (1 - t)) ∧
      σ '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ frontier (C v) ∩ frontier N ∧
      σ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ Dbd ein = α '' Icc 0 1 ∧
      σ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ Dbd eout = β '' Icc 0 1 ∧
      ∀ f ∈ K.faces, f.card = 2 → f ≠ ein → f ≠ eout →
        Disjoint (σ '' (Icc 0 1 ×ˢ Icc 0 1)) (Dbd f) := by
  classical
  have hS : IsPLSphere 2 (frontier (C v)) := (ht.dualBall v hv).isPLSphere_frontier (n := 2)
  have hfin : (edgesAt K v).Finite := ht.facesFinite.subset fun e he => he.1
  have _ : Finite {e // e ∈ edgesAt K v} := hfin.to_subtype
  have hq : ∀ e : {e // e ∈ edgesAt K v},
      IsPLHomeomorphOn (R e.1) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D e.1) := fun e =>
    (hR e.1 e.2.1 e.2.2.1).1
  have hc : ∀ e : {e // e ∈ edgesAt K v}, R e.1 '' stdSimplexBoundary 2 = Dbd e.1 := fun e =>
    (hR e.1 e.2.1 e.2.2.1).2.symm
  have hDS : ∀ e : {e // e ∈ edgesAt K v}, D e.1 ⊆ frontier (C v) := fun e =>
    ht.splitDisk_subset_frontier hv e.2.1 e.2.2.1 e.2.2.2
  have hdis : Pairwise fun e f : {e // e ∈ edgesAt K v} => Disjoint (D e.1) (D f.1) :=
    fun e f hef => ht.splitDisjoint e.2.1 e.2.2.1 f.2.1 f.2.2.1 fun h => hef (Subtype.ext h)
  have hj : (⟨eout, heout⟩ : {e // e ∈ edgesAt K v}) ≠ ⟨ein, hein⟩ := fun h =>
    hne (congrArg Subtype.val h).symm
  have hcin : R ein '' stdSimplexBoundary 2 = Dbd ein := hc ⟨ein, hein⟩
  have hcout : R eout '' stdSimplexBoundary 2 = Dbd eout := hc ⟨eout, heout⟩
  have hαc' : α '' Icc 0 1 ⊆ R ein '' stdSimplexBoundary 2 := by
    rw [hcin]
    exact hαc
  have hβc' : β '' Icc 0 1 ⊆ R eout '' stdSimplexBoundary 2 := by
    rw [hcout]
    exact hβc
  have hr' : IsPLHomeomorphOn r (R eout '' stdSimplexBoundary 2)
      (R eout '' stdSimplexBoundary 2) := by
    rw [hcout]
    exact hr
  have hnr' : ¬ IsPLCirclePositive (R eout '' stdSimplexBoundary 2) r := by
    rw [hcout]
    exact hnr
  obtain ⟨σ, hσ, hsub, hint, h0, h1⟩ := hS.exists_holed_strip (D := fun e => D e.1)
    (q := fun e => R e.1) hq hDS hdis hj hα hαc' hβ hβc' hr' hnr' hrβ
  have hholed : frontier (C v) \ ⋃ e : {e // e ∈ edgesAt K v},
      (D e.1 \ R e.1 '' stdSimplexBoundary 2) = frontier (C v) ∩ frontier N := by
    rw [ht.freeFace_eq_sdiff hv]
    congr 1
    exact iUnion_congr fun e => by rw [hc e]
  have hcirc : ⋃ e : {e // e ∈ edgesAt K v}, R e.1 '' stdSimplexBoundary 2 =
      ⋃ e : {e // e ∈ edgesAt K v}, Dbd e.1 := iUnion_congr hc
  rw [hholed] at hsub
  rw [hcirc] at hint
  have hin : Dbd ein ⊆ ⋃ e : {e // e ∈ edgesAt K v}, Dbd e.1 :=
    subset_iUnion (fun e : {e // e ∈ edgesAt K v} => Dbd e.1) ⟨ein, hein⟩
  have hout : Dbd eout ⊆ ⋃ e : {e // e ∈ edgesAt K v}, Dbd e.1 :=
    subset_iUnion (fun e : {e // e ∈ edgesAt K v} => Dbd e.1) ⟨eout, heout⟩
  have hdisio := ht.disjoint_rim_rim hein.1 hein.2.1 heout.1 heout.2.1 hne
  have hbot : α '' Icc 0 1 ⊆ σ '' (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro _ ⟨t, ht', rfl⟩
    exact ⟨(t, 0), ⟨ht', by norm_num⟩, h0 t ht'⟩
  have htop : β '' Icc 0 1 ⊆ σ '' (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro _ ⟨t, ht', rfl⟩
    rcases h1 with h1 | h1
    · exact ⟨(t, 1), ⟨ht', by norm_num⟩, h1 t ht'⟩
    · have ht'' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht'.2], by linarith [ht'.1]⟩
      refine ⟨(1 - t, 1), ⟨ht'', by norm_num⟩, ?_⟩
      rw [h1 (1 - t) ht'']
      congr 1
      ring
  refine ⟨σ, hσ, h0, h1, hsub, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨hyσ, hyb⟩
      rcases (hint.subset ⟨hyσ, hin hyb⟩ : y ∈ α '' Icc 0 1 ∪ β '' Icc 0 1) with hy | hy
      · exact hy
      · exact absurd (hβc hy) (disjoint_left.mp hdisio hyb)
    · exact subset_inter hbot hαc
  · apply Subset.antisymm
    · rintro y ⟨hyσ, hyb⟩
      rcases (hint.subset ⟨hyσ, hout hyb⟩ : y ∈ α '' Icc 0 1 ∪ β '' Icc 0 1) with hy | hy
      · exact absurd (hαc hy) (disjoint_right.mp hdisio hyb)
      · exact hy
    · exact subset_inter htop hβc
  · intro f hf hfc hfin hfout
    by_cases hvf : v ∈ f
    · rw [disjoint_left]
      intro y hyσ hyf
      have hyf' : y ∈ ⋃ e : {e // e ∈ edgesAt K v}, Dbd e.1 :=
        subset_iUnion (fun e : {e // e ∈ edgesAt K v} => Dbd e.1) ⟨f, hf, hfc, hvf⟩ hyf
      rcases (hint.subset ⟨hyσ, hyf'⟩ : y ∈ α '' Icc 0 1 ∪ β '' Icc 0 1) with hy | hy
      · exact disjoint_left.mp (ht.disjoint_rim_rim hein.1 hein.2.1 hf hfc
          fun h => hfin h.symm) (hαc hy) hyf
      · exact disjoint_left.mp (ht.disjoint_rim_rim heout.1 heout.2.1 hf hfc
          fun h => hfout h.symm) (hβc hy) hyf
    · exact ((ht.disjoint_rim_freeFace hf hfc hv hvf).mono_right hsub).symm

theorem IsTube.exists_freeFace_chain (ht : IsTube K N C D Dbd h N')
    {R : Finset E3 → (Fin 3 → ℝ) → E3}
    (hR : ∀ e ∈ K.faces, e.card = 2 → IsPLHomeomorphOn (R e) (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (D e) ∧
      Dbd e = R e '' stdSimplexBoundary 2)
    {x y : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk x y) :
    p.IsPath → ∀ {ein eout : Finset E3}, ein ∈ edgesAt K x → eout ∈ edgesAt K y → ein ≠ eout →
      (∀ v ∈ p.support, (v : E3) ∈ ein → v = x) → (∀ v ∈ p.support, (v : E3) ∈ eout → v = y) →
      ∀ {α : ℝ → E3}, IsPLHomeomorphOn α (Icc 0 1) (α '' Icc 0 1) → α '' Icc 0 1 ⊆ Dbd ein →
      ∃ (S : ℝ × ℝ → E3) (γ : ℝ → E3),
        IsPLHomeomorphOn S (Icc 0 1 ×ˢ Icc 0 1) (S '' (Icc 0 1 ×ˢ Icc 0 1)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, S (t, 0) = α t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, S (t, 1) = γ t) ∧
        IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1) ∧ γ '' Icc 0 1 ⊆ Dbd eout ∧
        S '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ ⋃ v ∈ p.support, frontier (C v) ∩ frontier N ∧
        S '' (Icc 0 1 ×ˢ Icc 0 1) ∩ Dbd ein = α '' Icc 0 1 ∧
        S '' (Icc 0 1 ×ˢ Icc 0 1) ∩ Dbd eout = γ '' Icc 0 1 ∧
        ∀ f ∈ K.faces, f.card = 2 → f ≠ ein → f ≠ eout →
          (∃ u ∈ f, ∀ v ∈ p.support, (v : E3) ≠ u) →
          Disjoint (S '' (Icc 0 1 ×ˢ Icc 0 1)) (Dbd f) := by
  classical
  have hsqpoly : IsPolyhedron (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isHPolytope_Icc.prod isHPolytope_Icc).isPolyhedron
  have htopedge : ∀ {σ : ℝ × ℝ → E3},
      IsPLHomeomorphOn σ (Icc 0 1 ×ˢ Icc 0 1) (σ '' (Icc 0 1 ×ˢ Icc 0 1)) →
      IsPLHomeomorphOn (fun t => σ (t, 1)) (Icc 0 1) ((fun t => σ (t, 1)) '' Icc 0 1) := by
    intro σ hσ
    let emb : ℝ →ᵃ[ℝ] ℝ × ℝ :=
      { toFun := fun t => (t, 1)
        linear := LinearMap.inl ℝ ℝ ℝ
        map_vadd' := fun t w => by simp [vadd_eq_add] }
    have hemb : IsPLHomeomorphOn emb (Icc 0 1) (emb '' Icc 0 1) :=
      isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
        ((isPiecewiseAffineOn_of_affine emb isOpen_univ).mono_of_isPolyhedron
          isHPolytope_Icc.isPolyhedron (subset_univ _))
        (InjOn.bijOn_image fun s _ t _ hst => congrArg Prod.fst hst)
    have hembsub : emb '' Icc 0 1 ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
      rintro _ ⟨t, ht', rfl⟩
      exact ⟨ht', by change (1 : ℝ) ∈ Icc (0 : ℝ) 1; norm_num⟩
    have hembpoly : IsPolyhedron (emb '' Icc 0 1) :=
      isHPolytope_Icc.isPolyhedron.image_of_isPiecewiseAffineOn hemb.isPiecewiseAffineOn
        hemb.bijOn.injOn
    have h := hemb.trans (hσ.restrict hembpoly hembsub)
    rwa [← image_comp] at h
  induction p with
  | nil =>
    intro _ ein eout hein heout hne _ _ α hα hαc
    have hsph : IsPLSphere 1 (Dbd eout) := by
      rw [(hR eout heout.1 heout.2.1).2]
      exact (hR eout heout.1 heout.2.1).1.isPLSphere_image_stdSimplexBoundary (n := 1)
    obtain ⟨r, A, β, hr, hnr, -, hβ, hAS, hrβ⟩ := exists_isPLHomeomorphOn_reflection_arc hsph
    have hβim : β '' Icc 0 1 = A := hβ.image_eq
    rw [← hβim] at hAS hβ
    obtain ⟨σ, hσ, h0, h1, hsub, hin, hout, hdis⟩ := ht.exists_freeFace_strip hR
      (Subtype.coe_prop _) hein heout hne hα hαc hβ hAS hr hnr hrβ
    have hγim : (fun t => σ (t, 1)) '' Icc 0 1 = β '' Icc 0 1 := by
      rcases h1 with h1 | h1
      · exact image_congr fun t ht' => h1 t ht'
      · rw [image_congr fun t ht' => h1 t ht']
        have hrev : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by
          rw [image_const_sub_Icc]
          norm_num
        rw [show (fun t : ℝ => β (1 - t)) = β ∘ fun t => 1 - t from rfl, image_comp, hrev]
    refine ⟨σ, fun t => σ (t, 1), hσ, h0, fun t _ => rfl, htopedge hσ, by rw [hγim]; exact hAS,
      ?_, hin, by rw [hγim]; exact hout, fun f hf hfc hfin hfout _ => hdis f hf hfc hfin hfout⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, iUnion_iUnion_eq_left]
    exact hsub
  | @cons x z y hadj p' ih =>
    intro hp ein eout hein heout hne hinp houtp α hα hαc
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    obtain ⟨hp', hxp'⟩ := hp
    have hxz : (x : E3) ≠ z := fun h => hadj.1 (Subtype.ext h)
    have hexz : ({(x : E3), (z : E3)} : Finset E3) ∈ K.faces := by
      have h := hadj.2
      rwa [classical_insert_singleton_eq_pair] at h
    have hexzc : ({(x : E3), (z : E3)} : Finset E3).card = 2 := Finset.card_pair hxz
    have hxexz : ({(x : E3), (z : E3)} : Finset E3) ∈ edgesAt K x :=
      ⟨hexz, hexzc, Finset.mem_insert_self _ _⟩
    have hzexz : ({(x : E3), (z : E3)} : Finset E3) ∈ edgesAt K z :=
      ⟨hexz, hexzc, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    have hzsupp : z ∈ (SimpleGraph.Walk.cons hadj p').support := by
      simp
    have hzein : (z : E3) ∉ ein := fun h => hadj.1 (hinp z hzsupp h).symm
    have hne1 : ein ≠ {(x : E3), (z : E3)} := fun h =>
      hzein (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hxeout : (x : E3) ∉ eout := by
      intro h
      have hxy := houtp x (by simp) h
      subst hxy
      exact hxp' p'.end_mem_support
    have hne2 : ({(x : E3), (z : E3)} : Finset E3) ≠ eout := fun h =>
      hxeout (h ▸ Finset.mem_insert_self _ _)
    have hsph : IsPLSphere 1 (Dbd {(x : E3), (z : E3)}) := by
      rw [(hR _ hexz hexzc).2]
      exact (hR _ hexz hexzc).1.isPLSphere_image_stdSimplexBoundary (n := 1)
    obtain ⟨r, A, β, hr, hnr, -, hβ, hAS, hrβ⟩ := exists_isPLHomeomorphOn_reflection_arc hsph
    have hβim : β '' Icc 0 1 = A := hβ.image_eq
    rw [← hβim] at hAS hβ
    obtain ⟨σ, hσ, h0, h1, hsub, hin, hout, hdis⟩ := ht.exists_freeFace_strip hR
      (Subtype.coe_prop x) hein hxexz hne1 hα hαc hβ hAS hr hnr hrβ
    have hγim : (fun t => σ (t, 1)) '' Icc 0 1 = β '' Icc 0 1 := by
      rcases h1 with h1 | h1
      · exact image_congr fun t ht' => h1 t ht'
      · rw [image_congr fun t ht' => h1 t ht']
        have hrev : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by
          rw [image_const_sub_Icc]
          norm_num
        rw [show (fun t : ℝ => β (1 - t)) = β ∘ fun t => 1 - t from rfl, image_comp, hrev]
    have hinp' : ∀ v ∈ p'.support, (v : E3) ∈ ({(x : E3), (z : E3)} : Finset E3) → v = z := by
      intro v hv hvexz
      rcases Finset.mem_insert.mp hvexz with h | h
      · exact absurd (Subtype.ext h ▸ hv) hxp'
      · exact Subtype.ext (Finset.mem_singleton.mp h)
    have houtp' : ∀ v ∈ p'.support, (v : E3) ∈ eout → v = y := fun v hv hve =>
      houtp v (by simp [hv]) hve
    obtain ⟨S', γ, hS', hS'0, hS'1, hγ, hγc, hS'sub, hS'in, hS'out, hS'dis⟩ :=
      ih hp' hzexz heout hne2 hinp' houtp' (htopedge hσ) (by rw [hγim]; exact hAS)
    have hmeet : σ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ S' '' (Icc 0 1 ×ˢ Icc 0 1) ⊆
        σ '' (Icc 0 1 ×ˢ {1}) := by
      rintro w ⟨hwσ, hwS'⟩
      obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.mp (hS'sub hwS')
      have hvx : (x : E3) ≠ v := fun h => hxp' (Subtype.ext h ▸ hv)
      obtain ⟨f, hf, hfc, hxf, hvf, hwf⟩ := ht.exists_rim_of_mem_freeFace_inter
        (Subtype.coe_prop x) (Subtype.coe_prop v) hvx (hsub hwσ) hwv
      by_cases hfe : f = ({(x : E3), (z : E3)} : Finset E3)
      · subst hfe
        have hw' : w ∈ β '' Icc 0 1 := hout.subset ⟨hwσ, hwf⟩
        rw [← hγim] at hw'
        obtain ⟨t, ht', rfl⟩ := hw'
        exact ⟨(t, 1), ⟨ht', mem_singleton 1⟩, rfl⟩
      · by_cases hfin : f = ein
        · subst hfin
          exact absurd (hinp v (by simp [hv]) hvf) (fun h => hvx (congrArg Subtype.val h).symm)
        · exact absurd hwf (disjoint_left.mp (hdis f hf hfc hfin hfe) hwσ)
    have hjoin : ∀ t ∈ Icc (0 : ℝ) 1, σ (t, 1) = S' (t, 0) := fun t ht' => (hS'0 t ht').symm
    obtain ⟨S, hS, hS0, hS1, -, -⟩ := exists_isPLHomeomorphOn_square_concat hσ hS' hjoin hmeet
    have hSim : S '' (Icc 0 1 ×ˢ Icc 0 1) =
        σ '' (Icc 0 1 ×ˢ Icc 0 1) ∪ S' '' (Icc 0 1 ×ˢ Icc 0 1) := hS.image_eq
    refine ⟨S, γ, by rw [hSim]; exact hS, fun t ht' => (hS0 t ht').trans (h0 t ht'),
      fun t ht' => (hS1 t ht').trans (hS'1 t ht'), hγ, hγc, ?_, ?_, ?_, ?_⟩
    · rw [hSim]
      refine union_subset (hsub.trans ?_) (hS'sub.trans ?_)
      · exact subset_iUnion₂ (s := fun v (_ : v ∈ (SimpleGraph.Walk.cons hadj p').support) =>
          frontier (C v) ∩ frontier N) x (by simp)
      · exact iUnion₂_subset fun v hv => subset_iUnion₂
          (s := fun v (_ : v ∈ (SimpleGraph.Walk.cons hadj p').support) =>
            frontier (C v) ∩ frontier N) v (by simp [hv])
    · rw [hSim, union_inter_distrib_right, hin]
      have hempty : S' '' (Icc 0 1 ×ˢ Icc 0 1) ∩ Dbd ein = ∅ :=
        disjoint_iff_inter_eq_empty.mp (hS'dis ein hein.1 hein.2.1 hne1 hne
          ⟨x, hein.2.2, fun v hv h => hxp' (Subtype.ext h ▸ hv)⟩)
      rw [hempty, union_empty]
    · rw [hSim, union_inter_distrib_right, hS'out]
      have hempty : σ '' (Icc 0 1 ×ˢ Icc 0 1) ∩ Dbd eout = ∅ :=
        disjoint_iff_inter_eq_empty.mp ((ht.disjoint_rim_freeFace heout.1 heout.2.1
          (Subtype.coe_prop x) hxeout).mono_right hsub).symm
      rw [hempty, empty_union]
    · intro f hf hfc hfin hfout ⟨u, huf, hu⟩
      rw [hSim]
      have hfexz : f ≠ ({(x : E3), (z : E3)} : Finset E3) := by
        rintro rfl
        rcases Finset.mem_insert.mp huf with h | h
        · exact hu x (by simp) h.symm
        · exact hu z hzsupp (Finset.mem_singleton.mp h).symm
      refine Disjoint.union_left (hdis f hf hfc hfin hfexz) (hS'dis f hf hfc hfexz hfout
        ⟨u, huf, fun v hv => hu v (by simp [hv])⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TubeFreeFaceStrips.lean ======
