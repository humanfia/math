import Submission.Lib.PolyhedralTorus
import Submission.Lib.PolyhedralPairs

open Set LeanEval.KnotTheory Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair

theorem core_subset_tube : core ⊆ tube := by
  intro x hx
  change depth x ≤ 1
  rw [show depth x = 0 from hx]
  norm_num

private theorem compact_tube : IsCompact tube := by
  have hc : Continuous depth := by unfold depth; fun_prop
  apply (isCompact_closedBall (0 : R3) 6).of_isClosed_subset (isClosed_le hc continuous_const)
  intro x hx
  change max |max |x 0| |x 1| - 2| |x 2| ≤ 1 at hx
  have h := (abs_le.mp (max_le_iff.mp hx).1).2
  have hb : max |x 0| |x 1| ≤ 3 := by linarith
  have h₀ := (abs_le.mp (max_le_iff.mp hb).1)
  have h₁ := (abs_le.mp (max_le_iff.mp hb).2)
  have h₂ := abs_le.mp (max_le_iff.mp hx).2
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq := EuclideanSpace.real_norm_sq_eq x
  rw [Fin.sum_univ_three] at hsq
  nlinarith [mul_nonneg (show 0 ≤ 3 + x 0 by linarith) (show 0 ≤ 3 - x 0 by linarith),
    mul_nonneg (show 0 ≤ 3 + x 1 by linarith) (show 0 ≤ 3 - x 1 by linarith),
    mul_nonneg (show 0 ≤ 1 + x 2 by linarith) (show 0 ≤ 1 - x 2 by linarith)]

variable {D : Set R3}

/-- The chart carrier as a subset of the ambient domain subtype. -/
def carrierIn (c : Chart D) : Set D := Subtype.val ⁻¹' c.carrier

theorem closed_carrierIn (c : Chart D) : IsClosed (carrierIn c) :=
  (compact_tube.image_of_continuousOn (c.coord.continuousOn.mono c.definedOn)).isClosed.preimage
    continuous_subtype_val

/-- Put the chart values inside D as well as inside its tube. -/
def paramIn (c : Chart D) : tube ≃ₜ carrierIn c :=
  c.param.trans {
    toFun := fun x => ⟨⟨x.val, interior_subset (c.inside x.property)⟩, x.property⟩
    invFun := fun x => ⟨x.val.val, x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }

theorem mark_subset_carrier (c : Chart D) : c.mark ⊆ c.carrier :=
  image_mono core_subset_tube

theorem mem_mark_iff (c : Chart D) (z : tube) :
    (paramIn c z).val.val ∈ c.mark ↔ z.val ∈ core := by
  constructor
  · rintro ⟨p, hp, he⟩
    have heq := c.coord.injOn (c.definedOn (core_subset_tube hp)) (c.definedOn z.property) he
    exact heq ▸ hp
  · exact fun hz => ⟨z.val, hz, rfl⟩

theorem frontier_in_chart (c : Chart D) (z : tube)
    (hz : (paramIn c z).val ∈ frontier (carrierIn c)) : z.val ∈ frontier tube := by
  refine ⟨subset_closure z.property, fun h => hz.2 ?_⟩
  have ho := c.coord.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans c.definedOn)
  apply interior_maximal (preimage_mono (image_mono (f := c.coord) interior_subset))
    (ho.preimage (continuous_subtype_val (p := (· ∈ D))))
  exact ⟨_, h, rfl⟩

/-- Transport the finite formulas on an open set through both tube charts. -/
theorem chart_formulas (e f : Chart D) (v : tube ≃ₜ tube) (k : D ≃ₜ D)
    (he : e.HasAffineFormulas) (hf : f.HasAffineFormulas)
    (hk : ∀ z : tube, k (paramIn e z).val = (paramIn f (v z)).val)
    {U : Set R3} (hU : U ⊆ tube) (hv : HasAffineFormulas v U) :
    HasAffineFormulas k (e.coord '' U) := by
  classical
  obtain ⟨F, hF⟩ := he.2
  obtain ⟨G, hG⟩ := hv
  obtain ⟨H, hH⟩ := hf.1
  let compose (p : ((R3 →ᵃ[ℝ] R3) × (R3 →ᵃ[ℝ] R3)) × (R3 →ᵃ[ℝ] R3)) :=
    p.2.comp (p.1.2.comp p.1.1)
  refine ⟨(((F ×ˢ G) ×ˢ H).image compose), ?_⟩
  rintro x ⟨t, ht, htx⟩
  let z : tube := ⟨t, hU ht⟩
  have hzx : (paramIn e z).val = x := Subtype.ext htx
  obtain ⟨a, ha, ea⟩ := hF (e.param z) (e.param z).property
  obtain ⟨b, hb, eb⟩ := hG z ht
  obtain ⟨c, hc, ec⟩ := hH (v z) (v z).property
  refine ⟨compose ((a,b),c), Finset.mem_image.mpr ⟨((a,b),c), by simp [ha, hb, hc], rfl⟩, ?_⟩
  rw [← hzx, hk]
  change (f.param (v z)).val = c (b (a (e.param z).val))
  rw [e.param.symm_apply_apply] at ea
  rw [← ea, ← eb, ec]

end Submission.Obl.Piccirillo__plNearCoreOfMarkedTetrahedronPair
