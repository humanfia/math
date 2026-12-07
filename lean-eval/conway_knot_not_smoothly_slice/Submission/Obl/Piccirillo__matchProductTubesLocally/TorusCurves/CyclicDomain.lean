-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CyclicDomain.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicNesting

/-! A closed fundamental region for the torus cut along an essential curve. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane

open Set Metric Function Topology Bornology Real Submission.Lib.SquareTubeGeometry

namespace LiftedDisk

variable {f : C(Square,Torus)}

theorem shift_mem (d : LiftedDisk f) (k i : ℤ) (x : Plane) :
    dilate k x ∈ d.region (i+k) ↔ x ∈ d.region i := by
  rw [d.region_add]
  exact (dilate k).injective.mem_set_image

theorem shift_mem_interior (d : LiftedDisk f) (k i : ℤ) (x : Plane) :
    dilate k x ∈ interior (d.region (i+k)) ↔ x ∈ interior (d.region i) := by
  rw [d.region_add,←(dilate k).image_interior]
  exact (dilate k).injective.mem_set_image

theorem eventually_excludes (d : LiftedDisk f) (x : Punctured) : ∃ i : ℤ, x.val ∉ d.region i := by
  have pos : 0 < ‖x.val‖ := norm_pos_iff.mpr (fun h => x.property (mem_singleton_iff.mpr h))
  obtain ⟨R,hR⟩ := (d.compact_region 0).isBounded.subset_closedBall (0:Plane)
  obtain ⟨n,hn⟩ := exists_large_scale (R/‖x.val‖)
  refine ⟨-(n:ℤ),fun hx => ?_⟩
  have hi := (d.shift_mem (n:ℤ) (-(n:ℤ)) x.val).mpr hx
  rw [neg_add_cancel] at hi
  have hle := mem_closedBall_zero_iff.mp (hR hi)
  change ‖scale n • x.val‖ ≤ R at hle
  rw [norm_smul,Real.norm_of_nonneg (scale_pos _).le] at hle
  exact ((div_lt_iff₀ pos).mp hn).not_ge hle

def domain (d : LiftedDisk f) := d.region 1 \ interior (d.region 0)

theorem domain_avoids_zero (d : LiftedDisk f) : (0 : Plane) ∉ d.domain :=
  fun h => h.2 (d.center_region 0)

def projection (d : LiftedDisk f) : C(d.domain,Torus) :=
  quotient.comp ⟨fun x => ⟨x.val,fun eq => d.domain_avoids_zero (mem_singleton_iff.mp eq ▸ x.property)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- Every torus point is covered by the annular region between a lifted curve
and its first deck translate. -/
theorem projection_surjective (d : LiftedDisk f) (fi : Injective f) : Surjective d.projection := by
  intro a
  obtain ⟨x,hx⟩ := quotient_surjective a
  obtain ⟨k,he⟩ := d.eventually_excludes x
  obtain ⟨n,hn⟩ := d.contains_compact (isCompact_singleton (x := x.val))
  obtain ⟨v,hv,least⟩ := Int.exists_least_of_bdd (P := fun i => x.val ∈ interior (d.region i))
    ⟨k,fun i hi => le_of_not_gt (fun ik => he (interior_subset
      (d.nested fi ik (interior_subset hi))))⟩ ⟨n,hn (mem_singleton _)⟩
  let j := 1-v
  let z := shift j x
  have small : x.val ∉ interior (d.region (v-1)) := fun h => (show v-1 < v by omega).not_ge (least _ h)
  have hz : z.val ∈ d.domain := by
    have up := (d.shift_mem j v x.val).mpr (interior_subset hv)
    have low := mt (d.shift_mem_interior j (v-1) x.val).mp small
    rw [show v+j=1 by dsimp [j]; omega] at up
    rw [show v-1+j=0 by dsimp [j]; omega] at low
    change (shift j x).val ∈ d.region 1 ∧ (shift j x).val ∉ interior (d.region 0)
    exact shift_value j x ▸ And.intro up low
  exact ⟨⟨z.val,hz⟩,(quotient_shift j x).trans hx⟩

private theorem positive_period (d : LiftedDisk f) (fi : Injective f) {x y : d.domain}
    {k : ℤ} (pos : 0 < k) (eq : x.val = dilate k y.val) :
    x.val ∈ frontier (d.region 1) ∧ y.val ∈ frontier (d.region 0) := by
  have ou : x.val ∉ interior (d.region k) := by
    have h := mt (d.shift_mem_interior k 0 y.val).mp y.property.2
    simpa only [zero_add,←eq] using h
  have ke : k = 1 := by
    by_contra h
    exact ou (d.nested fi (show 1 < k by omega) x.property.1)
  subst k
  have yo : y.val ∈ d.region 0 := (d.shift_mem 1 0 y.val).mp (eq ▸ x.property.1)
  exact ⟨⟨subset_closure x.property.1,ou⟩,⟨subset_closure yo,y.property.2⟩⟩

/-- Different points of the closed fundamental region can be identified only
across the two boundary circles. -/
theorem projection_fibers (d : LiftedDisk f) (fi : Injective f) (x y : d.domain)
    (h : d.projection x = d.projection y) :
    x = y ∨ (x.val ∈ frontier (d.region 1) ∧ y.val ∈ frontier (d.region 0)) ∨
      (x.val ∈ frontier (d.region 0) ∧ y.val ∈ frontier (d.region 1)) := by
  let point (z : d.domain) : Punctured := ⟨z.val,fun e => d.domain_avoids_zero (mem_singleton_iff.mp e ▸ z.property)⟩
  obtain ⟨k,hk⟩ := (quotient_eq_iff (point x) (point y)).mp h
  change x.val = scale k • y.val at hk
  rcases lt_trichotomy k 0 with hn | hz | hp
  · right; right
    have inv : y.val = dilate (-k) x.val := by
      change _ = scale (-k) • x.val
      rw [hk,smul_smul,←scale_add,neg_add_cancel,scale_zero,one_smul]
    exact (d.positive_period fi (neg_pos.mpr hn) inv).symm
  · exact Or.inl (Subtype.ext (by simpa only [hz,scale_zero,one_smul] using hk))
  · exact Or.inr (Or.inl (d.positive_period fi hp hk))

end LiftedDisk

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CyclicPlane
