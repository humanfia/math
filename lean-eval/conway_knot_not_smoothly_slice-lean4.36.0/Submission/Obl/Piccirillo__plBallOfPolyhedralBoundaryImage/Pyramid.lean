-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/Pyramid.lean.
import Submission.Obl.Piccirillo__collarTriangulatedRegion.PolygonCone
import Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Pyramid

/-- Separate the horizontal and vertical coordinates using a linear equivalence. -/
noncomputable def pack : (ModelPlane × ℝ) ≃ₗ[ℝ] R3 where
  toFun x := WithLp.toLp 2 ![x.1 0,x.1 1,x.2]
  invFun x := (WithLp.toLp 2 ![x 0,x 1],x 2)
  left_inv x := by refine Prod.ext ?_ rfl; ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl

noncomputable def lift : ModelPlane →ᵃ[ℝ] R3 :=
  pack.toAffineEquiv.toAffineMap.comp ((AffineMap.id ℝ ModelPlane).prod (AffineMap.const ℝ _ 1))

theorem lift_apply (p : ModelPlane) : lift p = linkLift p := rfl

noncomputable def verts (b : AffineBasis (Fin 3) ℝ ModelPlane) : Fin 4 → R3 :=
  Fin.cons 0 (fun i => linkLift (b i))

theorem independent (b : AffineBasis (Fin 3) ℝ ModelPlane) : AffineIndependent ℝ (verts b) := by
  apply (affineIndependent_iff_of_fintype _ _).mpr
  intro w hsum hvec
  rw [Finset.weightedVSub_eq_linear_combination _ hsum] at hvec
  simp only [Fin.sum_univ_succ,verts,Fin.cons_zero,Fin.cons_succ,smul_zero,zero_add] at hvec
  let H := (LinearMap.fst ℝ ModelPlane ℝ).comp pack.symm.toLinearMap
  let Z := (LinearMap.snd ℝ ModelPlane ℝ).comp pack.symm.toLinearMap
  have hf (q : ModelPlane) : H (linkLift q) = q := by ext i; fin_cases i <;> rfl
  have hz (q : ModelPlane) : Z (linkLift q) = 1 := rfl
  have hhor := congrArg H hvec
  have hver := congrArg Z hvec
  simp only [map_add,map_smul,map_zero,hf] at hhor
  simp only [map_add,map_smul,map_zero,hz,smul_eq_mul,mul_one] at hver
  have h1 : ∑ i : Fin 3, w i.succ = 0 := by simpa [Fin.sum_univ_succ] using hver
  have h2 : ∑ i : Fin 3, w i.succ • b i = 0 := by simpa [Fin.sum_univ_succ] using hhor
  have h := b.ind.eq_zero_of_sum_eq_zero h1 h2
  intro i
  refine Fin.cases ?_ (fun j => h j (Finset.mem_univ j)) i
  simpa only [Fin.sum_univ_succ w,h1,add_zero] using hsum

noncomputable def basis (b : AffineBasis (Fin 3) ℝ ModelPlane) : AffineBasis (Fin 4) ℝ R3 :=
  ⟨verts b,independent b,(independent b).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩

theorem basis_zero (b : AffineBasis (Fin 3) ℝ ModelPlane) : basis b 0 = 0 := rfl

theorem basis_succ (b : AffineBasis (Fin 3) ℝ ModelPlane) (i : Fin 3) :
    basis b i.succ = linkLift (b i) := rfl

private theorem eq_on_basis {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : AffineBasis (Fin n) ℝ E) (f g : E →ᵃ[ℝ] ℝ) (he : ∀ i, f (b i) = g (b i)) : f = g := by
  ext x
  have agree : EqOn f g (range b) := by
    rintro _ ⟨i,rfl⟩
    exact he i
  exact AffineMap.eqOn_affineSpan agree (by rw [b.tot]; trivial)

theorem height_coord (b : AffineBasis (Fin 3) ℝ ModelPlane) (x : R3) :
    (basis b).coord 0 x = 1 - x 2 := by
  let Z : R3 →ᵃ[ℝ] ℝ := (EuclideanSpace.proj (2 : Fin 3)).toLinearMap.toAffineMap
  have h := eq_on_basis (basis b) ((basis b).coord 0) (AffineMap.const ℝ R3 1 - Z) (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [(basis b).coord_apply_eq]
      change (1 : ℝ) = 1 - 0
      ring
    · rw [(basis b).coord_apply_ne (Fin.succ_ne_zero j).symm]
      change (0 : ℝ) = 1 - 1
      ring)
  exact congrArg (fun L : R3 →ᵃ[ℝ] ℝ => L x) h

private theorem lifted_coord (b : AffineBasis (Fin 3) ℝ ModelPlane) (i : Fin 3) (q : ModelPlane) :
    (basis b).coord i.succ (linkLift q) = b.coord i q := by
  have h := eq_on_basis b (((basis b).coord i.succ).comp lift) (b.coord i) (by
    intro j
    change (basis b).coord i.succ (basis b j.succ) = _
    simp [(basis b).coord_apply,b.coord_apply])
  exact congrArg (fun L : ModelPlane →ᵃ[ℝ] ℝ => L q) h

private theorem scaled_coord (b : AffineBasis (Fin 3) ℝ ModelPlane) (i : Fin 3) (t : ℝ) (x : R3) :
    (basis b).coord i.succ (t • x) = t * (basis b).coord i.succ x := by
  let L := (basis b).coord i.succ
  have h0 : L 0 = 0 := by
    change (basis b).coord i.succ (basis b 0) = 0
    exact (basis b).coord_apply_ne (Fin.succ_ne_zero i)
  simpa only [AffineMap.lineMap_apply_module,h0,smul_zero,zero_add,smul_eq_mul,mul_zero] using L.apply_lineMap 0 x t

/-- The cone over the triangle boundary lies in the lateral frontier of the
ordinary solid tetrahedron, down to and including its apex. -/
theorem cone_on_frontier (b : AffineBasis (Fin 3) ℝ ModelPlane) {q : ModelPlane}
    (hq : q ∈ frontier (convexHull ℝ (range b))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • linkLift q ∈ frontier (solid (basis b)) := by
  have hqD := ((finite_range b).isCompact_convexHull ℝ).isClosed.frontier_subset hq
  rw [b.convexHull_eq_nonneg_coord] at hqD
  have hn := hq.2
  rw [b.interior_convexHull] at hn
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hz : b.coord i q = 0 := le_antisymm (le_of_not_gt hi) (hqD i)
  have coord (j : Fin 3) : (basis b).coord j.succ (t • linkLift q) = t * b.coord j q := by
    rw [scaled_coord,lifted_coord]
  constructor
  · apply subset_closure
    rw [solid,(basis b).convexHull_eq_nonneg_coord]
    intro j
    refine Fin.cases ?_ (fun k => coord k ▸ mul_nonneg ht.1 (hqD k)) j
    rw [height_coord]
    change 0 ≤ 1 - t * 1
    linarith [ht.2]
  · rw [solid,(basis b).interior_convexHull]
    intro h
    have := h i.succ
    rwa [coord,hz,mul_zero,lt_self_iff_false] at this

/-- A horizontal truncation is precisely a homothetic copy of the pyramid. -/
theorem scale_iff (b : AffineBasis (Fin 3) ℝ ModelPlane) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (x : R3) :
    t • x ∈ solid (basis b) ∧ (t • x) 2 ≤ t ↔ x ∈ solid (basis b) := by
  have test (y : R3) : y ∈ solid (basis b) ↔ y 2 ≤ 1 ∧ ∀ j : Fin 3, 0 ≤ (basis b).coord j.succ y := by
    rw [solid,(basis b).convexHull_eq_nonneg_coord]
    exact ⟨fun h => ⟨sub_nonneg.mp (height_coord b y ▸ h 0),fun j => h j.succ⟩,
      fun ⟨hy,h⟩ j => Fin.cases ((height_coord b y).symm ▸ sub_nonneg.mpr hy) h j⟩
  rw [test,test]
  change (_ ∧ _) ∧ t * x 2 ≤ t ↔ _
  constructor
  · rintro ⟨⟨_,h⟩,hle⟩
    exact ⟨(mul_le_mul_iff_right₀ ht).mp (hle.trans_eq (mul_one t).symm),fun j =>
      nonneg_of_mul_nonneg_right ((scaled_coord b j t x) ▸ h j) ht⟩
  · rintro ⟨hx,h⟩
    have htx : t * x 2 ≤ t := (mul_le_mul_of_nonneg_left hx ht.le).trans_eq (mul_one t)
    exact ⟨⟨htx.trans h1,fun j => (scaled_coord b j t x).symm ▸ mul_nonneg ht.le (h j)⟩,htx⟩

end Pyramid
end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
