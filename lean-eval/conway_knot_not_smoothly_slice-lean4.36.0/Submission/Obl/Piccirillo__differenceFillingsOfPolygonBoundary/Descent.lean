import Submission.Obl.Piccirillo__matchSplitRims.Parameters

namespace Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary

open Set Function Topology LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Obl.Piccirillo__matchSplitRims Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped unitInterval

noncomputable section

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]
variable {c : ℝ → X} {S : Set X}

def traversal (h : SimpleLoop c) (hr : range c = S) : C(I,S) where
  toFun i := ⟨c i, hr ▸ mem_range_self _⟩
  continuous_toFun := (h.cont.comp continuous_subtype_val).subtype_mk _

theorem traversal_surjective (h : SimpleLoop c) (hr : range c = S) :
    Surjective (traversal h hr) := by
  intro x
  obtain ⟨t,ht⟩ : x.val ∈ range c := hr.symm.subset x.property
  use ⟨Int.fract t, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  apply Subtype.ext
  change c (Int.fract t) = _
  exact (show c (Int.fract t) = c t by
    simpa only [Int.fract, zsmul_eq_mul, mul_one] using h.per.sub_zsmul_eq (x := t) ⌊t⌋).trans ht

theorem traversal_ends (h : SimpleLoop c) (hr : range c = S) :
    traversal h hr 0 = traversal h hr 1 := by
  apply Subtype.ext
  change c 0 = c 1
  simpa using (h.per 0).symm

theorem traversal_factors (h : SimpleLoop c) (hr : range c = S)
    {Z : Type*} (g : I → Z) (hg : g 0 = g 1) : g.FactorsThrough (traversal h hr) := by
  classical
  let r (s : I) : I := if s = 1 then 0 else s
  have hrange (s : I) : ((r s : I) : ℝ) ∈ Ico (0 : ℝ) 1 := by
    by_cases he : s = 1
    · simp [r, he]
    · simpa [r, he] using And.intro s.2.1 (lt_of_le_of_ne s.2.2 (fun h => he (Subtype.ext h)))
  have hc (s : I) : c (r s) = c s := by
    by_cases he : s = 1
    · subst s
      simpa [r] using (h.per 0).symm
    · simp [r, he]
  have hgr (s : I) : g (r s) = g s := by by_cases he : s = 1 <;> simp [r, he, hg]
  intro i j eq
  have hij : r i = r j := Subtype.ext <| h.inj (hrange i) (hrange j)
    ((hc i).trans ((congrArg Subtype.val eq).trans (hc j).symm))
  rw [← hgr i, ← hgr j, hij]

/-- Descend a continuous family of loops through one circuit of a simple curve. -/
theorem descend_traversal [T2Space X] [CompactSpace D] [T2Space D]
    (h : SimpleLoop c) (hr : range c = S) (K : C(D × I,Y)) (he : ∀ d, K (d,0) = K (d,1)) :
    ∃ F : C(D × S,Y), ∀ d s, F (d,traversal h hr s) = K (d,s) := by
  let q : C(D × I, D × S) := ⟨Prod.map id (traversal h hr), by fun_prop⟩
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous
    (Surjective.prodMap surjective_id (traversal_surjective h hr))
  have hK : FactorsThrough K q := by
    rintro ⟨d,i⟩ ⟨d',j⟩ hij
    obtain rfl : d = d' := congrArg Prod.fst hij
    exact traversal_factors h hr (fun t => K (d,t)) (he d) (congrArg Prod.snd hij)
  exact ⟨hq.lift K hK, fun d s => DFunLike.congr_fun (hq.lift_comp K hK) (d,s)⟩

/-- A homotopy from a constant to a prescribed rim map factors through the polar disk. -/
theorem fill_disk (K : C(I × circle1,Y)) (y : Y) (he : ∀ u, K (0,u) = y) :
    ∃ F : C(disk2,Y), ∀ u : circle1, F ⟨u.val, le_of_eq u.property⟩ = K (1,u) := by
  let q : C(I × circle1,disk2) :=
    ⟨fun z => ⟨(z.1 : ℝ) • z.2.val, mem_disk.mpr (by
      rw [radius_smul, mem_circle.mp z.2.property, abs_of_nonneg z.1.2.1, mul_one]
      exact z.1.2.2)⟩, Continuous.subtype_mk (by fun_prop) _⟩
  have qs : Surjective q := by
    intro p
    refine ⟨(⟨radius p.val, radius_nonneg _, mem_disk.mp p.property⟩,
      ⟨unitVec (angleOf p.val), mem_circle.mpr (radius_unit _)⟩), ?_⟩
    exact Subtype.ext (polar_angle p.val)
  let : CompactSpace circle1 := isCompact_iff_compactSpace.mp circle_compact
  have hq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous qs
  have hK : FactorsThrough K q := by
    rintro ⟨r,u⟩ ⟨s,v⟩ eq
    have hxy : (r : ℝ) • u.val = (s : ℝ) • v.val := congrArg Subtype.val eq
    have hrs : r = s := by
      apply Subtype.ext
      simpa [radius_smul, mem_circle.mp u.property, mem_circle.mp v.property,
        abs_of_nonneg r.2.1, abs_of_nonneg s.2.1] using congrArg radius hxy
    subst s
    by_cases h : (r : ℝ) = 0
    · obtain rfl : r = 0 := Subtype.ext h
      rw [he, he]
    · have huv : u = v := Subtype.ext (smul_right_injective (M := Plane) h hxy)
      rw [huv]
  refine ⟨hq.lift K hK, fun u => ?_⟩
  have eq : q (1,u) = ⟨u.val, le_of_eq u.property⟩ := Subtype.ext (one_smul ℝ u.val)
  rw [← eq]
  exact DFunLike.congr_fun (hq.lift_comp K hK) (1,u)

end
end Submission.Obl.Piccirillo__differenceFillingsOfPolygonBoundary
