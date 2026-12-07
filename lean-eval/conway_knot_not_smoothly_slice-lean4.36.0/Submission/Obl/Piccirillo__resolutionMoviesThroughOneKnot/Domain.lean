-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Domain.lean.
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Holes
import Submission.Obl.Piccirillo__matchSplitRims.Parameters

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot

open Function Set LeanEval.KnotTheory Submission.Lib.RibbonSurface
open Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
  (domain_iff planeDist planeDist_nonneg planeDist_sq capSquaredDist center unitLen unitLen_pos
   patchDisk patchDisk_interior patchDisk_mono)

theorem circle_in_domain (d : ℕ) : circle1 ⊆ domain d := by
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
  refine domain_iff.mpr ⟨hp.le, fun i => le_of_not_gt fun h => ?_⟩
  have inside := patchDisk_interior i (patchDisk_mono i (by norm_num : (4 : ℝ) ≤ 7) h.le)
  exact hp.not_lt inside

/-- Moving vertically toward the outer semicircle on the same side of the real
axis stays outside each of the holes. -/
theorem vertical_mem {d : ℕ} {x y v : ℝ} (hxy : (x,y) ∈ domain d)
    (out : y ^ 2 ≤ v ^ 2) (inside : x ^ 2 + v ^ 2 ≤ 1) : (x,v) ∈ domain d := by
  refine domain_iff.mpr ⟨inside, fun i => ((domain_iff.mp hxy).2 i).trans ?_⟩
  apply (sq_le_sq₀ (planeDist_nonneg (x,y) (center i))
    (planeDist_nonneg (x,v) (center i))).mp
  simp only [planeDist_sq, capSquaredDist, Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.center, sub_zero]
  linarith

theorem domain_connected (d : ℕ) : IsConnected (domain d) := by
  let base : Plane := (1,0)
  have root : base ∈ circle1 := by change (1:ℝ)^2+0^2 = 1; norm_num
  have outer : IsPreconnected circle1 := by
    rw [← Submission.Obl.Piccirillo__matchSplitRims.unitCircle_range]
    exact isPreconnected_range Submission.Obl.Piccirillo__matchSplitRims.unitCircle_simpleLoop.cont
  refine ⟨⟨base, circle_in_domain d root⟩, isPreconnected_of_forall base ?_⟩
  rintro ⟨x,y⟩ hp
  have disk : x ^ 2 + y ^ 2 ≤ 1 := hp.1
  let b := Real.sqrt (1 - x^2)
  have sqb : b ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith only [disk,sq_nonneg y])
  have bpos : 0 ≤ b := Real.sqrt_nonneg _
  have ylo : -b ≤ y := by nlinarith only [disk,sqb,bpos,sq_nonneg y]
  have yhi : y ≤ b := by nlinarith only [disk,sqb,bpos,sq_nonneg y]
  suffices ∃ (a : ℝ) (J : Set ℝ), (x,a) ∈ circle1 ∧ a ∈ J ∧ y ∈ J ∧
      IsPreconnected J ∧ ∀ v ∈ J, (x,v) ∈ domain d by
    obtain ⟨a,J,ha,hja,hjy,hj,hmem⟩ := this
    let T := (fun v : ℝ => (x,v)) '' J
    exact ⟨circle1 ∪ T, union_subset (circle_in_domain d) (image_subset_iff.mpr hmem),
      Or.inl root, Or.inr ⟨y,hjy,rfl⟩, outer.union (x,a) ha ⟨a,hja,rfl⟩
        (hj.image _ (continuous_const.prodMk continuous_id).continuousOn)⟩
  by_cases hy : 0 ≤ y
  · refine ⟨b,Icc y b, ?_,right_mem_Icc.mpr yhi,left_mem_Icc.mpr yhi,isPreconnected_Icc,?_⟩
    · change x^2+b^2=1
      linarith
    · intro v hv
      apply vertical_mem hp ((sq_le_sq₀ hy (hy.trans hv.1)).mpr hv.1)
      linarith only [(sq_le_sq₀ (hy.trans hv.1) bpos).mpr hv.2,sqb]
  · refine ⟨-b,Icc (-b) y, ?_,left_mem_Icc.mpr ylo,right_mem_Icc.mpr ylo,isPreconnected_Icc,?_⟩
    · change x^2+(-b)^2=1
      rw [neg_sq,sqb]; ring
    · intro v hv
      have h₁ := (sq_le_sq₀ (neg_nonneg.mpr (le_of_not_ge hy))
        (neg_nonneg.mpr (hv.2.trans (le_of_not_ge hy)))).mpr (neg_le_neg hv.2)
      have h₂ := (sq_le_sq₀ (neg_nonneg.mpr (hv.2.trans (le_of_not_ge hy))) bpos).mpr
        (neg_le.mp hv.1)
      apply vertical_mem hp <;> nlinarith only [h₁,h₂,sqb]

/-- A locally consistent labeling of a finite closed cover takes just one value
wherever that cover meets a connected set. -/
theorem closed_cover_label {X ι α : Type*} [TopologicalSpace X] [Finite ι] {S : Set X}
    (conn : IsPreconnected S) (C : ι → Set X) (closed : ∀ i, IsClosed (C i))
    (cover : S ⊆ ⋃ i, C i) (label : ι → α)
    (agree : ∀ x ∈ S, ∀ i, x ∈ C i → ∀ j, x ∈ C j → label i = label j)
    {i j : ι} {x y : X} (hx : x ∈ S) (hxi : x ∈ C i) (hy : y ∈ S) (hyj : y ∈ C j) :
    label i = label j := by
  classical
  by_contra different
  let A := ⋃ k : {k // label k = label i}, C k.val
  let B := ⋃ k : {k // label k ≠ label i}, C k.val
  have split : S ⊆ A ∪ B := by
    intro z hz
    obtain ⟨k, hk⟩ := mem_iUnion.mp (cover hz)
    by_cases e : label k = label i
    · exact Or.inl (mem_iUnion_of_mem (⟨k,e⟩ : {k // label k = label i}) hk)
    · exact Or.inr (mem_iUnion_of_mem (⟨k,e⟩ : {k // label k ≠ label i}) hk)
  obtain ⟨z,hz,ha,hb⟩ := isPreconnected_closed_iff.mp conn A B
    (isClosed_iUnion_of_finite fun k => closed k.val)
    (isClosed_iUnion_of_finite fun k => closed k.val) split
    ⟨x, hx, mem_iUnion_of_mem (⟨i,rfl⟩ : {k // label k = label i}) hxi⟩
    ⟨y, hy, mem_iUnion_of_mem (⟨j,Ne.symm different⟩ : {k // label k ≠ label i}) hyj⟩
  obtain ⟨a,ha⟩ := mem_iUnion.mp ha
  obtain ⟨b,hb⟩ := mem_iUnion.mp hb
  exact b.property ((agree z hz _ hb _ ha).trans a.property)

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot
