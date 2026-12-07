import Submission.Obl.Weinstein__repairRegularPlaneProjection.Coordinates

/-! # Rank and regularity of the projected plane field -/

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Submission.Obl.Weinstein__repairRegularPlaneProjection

noncomputable section

open Module Submodule

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold J ∞ X]

def defects (A : Field X 3) : Set X := {x | ¬ Injective (A x)}

def RegularAtDefects (A : Field X 3) : Prop :=
  ∀ x ∈ defects A, ∃ u : TangentSpace J x, A x u = 0 ∧
    Surjective (mfderiv J.tangent 𝓘(ℝ, Space) (evalField A) (⟨x, u⟩ : TX X))

variable {v : Four} (hv : v ≠ 0) (L : Four →L[ℝ] Space)
  (hL : ∀ w, L w = 0 ↔ w ∈ span ℝ ({v} : Set Four))

include hL in
theorem projection_ker : LinearMap.ker L.toLinearMap = span ℝ ({v} : Set Four) :=
  Submodule.ext hL

include hv hL in
theorem projection_surjective : Surjective L := by
  change Surjective L.toLinearMap
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have h := L.toLinearMap.finrank_range_add_finrank_ker
  rw [projection_ker L hL, finrank_span_singleton hv] at h
  simp [Four, Space, Module.finrank_pi] at h ⊢
  omega

variable (B : Field X 4) (hB : ∀ x, Injective (B x))

include hv hL hB in
theorem projection_defects :
    defects (fun x => L.toLinearMap.comp (B x)) = {x | ∃ u, B x u = v} := by
  ext x
  change (¬Injective (L.toLinearMap.comp (B x))) ↔ ∃ u, B x u = v
  constructor
  · contrapose!
    intro hn
    apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro u hu
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp ((hL _).mp hu)
    by_cases hz : r = 0
    · apply hB x
      simpa [hz] using hr.symm
    · exact (hn (r⁻¹ • u) (by rw [map_smul, ← hr, inv_smul_smul₀ hz])).elim
  · rintro ⟨u, hu⟩ hi
    have hz : L v = 0 := (hL _).mpr (Submodule.subset_span (Set.mem_singleton _))
    have he : (L.toLinearMap.comp (B x)) u = (L.toLinearMap.comp (B x)) 0 := by
      rw [map_zero]
      exact (congrArg L hu).trans hz
    exact hv (hu.symm.trans ((congrArg (B x) (hi he)).trans (map_zero _)))

include hv hL hB in
theorem projection_nonzero (x : X) : L.toLinearMap.comp (B x) ≠ 0 := by
  intro he
  have hsub := LinearMap.range_le_ker_iff.mpr he
  have hdim := Submodule.finrank_mono hsub
  rw [projection_ker L hL, finrank_span_singleton hv, LinearMap.finrank_range_of_inj (hB x)] at hdim
  change finrank ℝ Plane ≤ 1 at hdim
  norm_num [Plane, Module.finrank_pi] at hdim

include hv hL hB in
theorem projection_regular
    (hs : ContMDiff J.tangent 𝓘(ℝ, Four) ∞ (evalField B))
    (hr : ∀ p : TX X, evalField B p = v →
      Surjective (mfderiv J.tangent 𝓘(ℝ, Four) (evalField B) p)) :
    RegularAtDefects (fun x => L.toLinearMap.comp (B x)) := by
  intro x hx
  rw [projection_defects hv L hL B hB] at hx
  obtain ⟨u, hu⟩ := hx
  refine ⟨u, ?_, ?_⟩
  · exact (show L (B x u) = 0 by rw [hu]; exact (hL _).mpr (subset_span (Set.mem_singleton _)))
  · let p : TX X := ⟨x, u⟩
    change Surjective (mfderiv J.tangent 𝓘(ℝ, Space) (L ∘ evalField B) p)
    rw [mfderiv_comp p L.differentiableAt.mdifferentiableAt ((hs p).mdifferentiableAt (by simp)),
      L.mfderiv_eq]
    exact (projection_surjective hv L hL).comp (hr p hu)

end
end Submission.Obl.Weinstein__repairRegularPlaneProjection
