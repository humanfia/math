import Submission.Lib.DiffeomorphismLoops
import Submission.Obl.Root.NormalizeFamily

open scoped Manifold ContDiff Topology

namespace Submission.Obl.Root

open Lib.DiffeomorphismLoops hiding Sphere

private theorem reassociate {f : (unitInterval × unitInterval) × Sphere → Sphere}
    (hf : ContMDiff (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡 4)) (𝓡 4) ∞ f) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡 4) ∞
      (fun z : unitInterval × unitInterval × Sphere ↦ f ((z.1, z.2.1), z.2.2)) :=
  hf.comp ((contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)).prodMk
    (contMDiff_snd.comp contMDiff_snd))

/-- An orthogonal-ended deformation of a loop supported away from `a` gives a contraction
through diffeomorphisms with identity value and derivative at `a`. -/
theorem normalizeOrthogonalEndpoint (a : Sphere) (g : SphereLoop) (hg : FixesNear a g.perm)
    (h : Deformation g)
    (hO : ∀ x, ∃ A : Matrix.orthogonalGroup (Fin 5) ℝ, ∀ p : Sphere,
      (h.perm (x, 1) p : EuclideanSpace ℝ (Fin 5)) =
        Matrix.UnitaryGroup.toLinearEquiv A (p : EuclideanSpace ℝ (Fin 5))) :
    ∃ k : Deformation g, k.IsContraction ∧ ∀ b, FixesFirstJet a (k.perm b) := by
  let J := (𝓡∂ 1).prod (𝓡∂ 1)
  let assoc := Equiv.prodAssoc unitInterval unitInterval Sphere
  have hAssoc : ContMDiff (J.prod (𝓡 4)) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) ∞ assoc :=
    (contMDiff_fst.comp contMDiff_fst).prodMk ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)
  have he : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞
      (fun z : (unitInterval × unitInterval) × Sphere ↦ h.perm z.1 z.2) :=
    h.smooth.comp hAssoc
  have hi : ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞
      (fun z : (unitInterval × unitInterval) × Sphere ↦ (h.perm z.1).symm z.2) :=
    h.smooth_inv.comp hAssoc
  let N b := normalizeEquiv (h.perm b) (contMDiff_slice he b) (contMDiff_slice hi b) a
  obtain ⟨hs, hs_inv⟩ := contMDiff_normalizeEquiv h.perm a he hi
  change ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞
    (fun z : (unitInterval × unitInterval) × Sphere ↦ N z.1 z.2) at hs
  change ContMDiff (J.prod (𝓡 4)) (𝓡 4) ∞
    (fun z : (unitInterval × unitInterval) × Sphere ↦ (N z.1).symm z.2) at hs_inv
  have hid {b} (hb : h.perm b = Equiv.refl Sphere) : N b = Equiv.refl Sphere := by
    have hid' : (h.perm b : Sphere → Sphere) =ᶠ[𝓝 a] id := by simp [hb, Equiv.coe_refl]
    exact (normalizeEquiv_of_eq_near_id hid').trans hb
  obtain ⟨U, hopen, ha, hfix⟩ := hg
  let k : Deformation g := {
    perm := N
    smooth := reassociate (f := fun z ↦ N z.1 z.2) hs
    smooth_inv := reassociate (f := fun z ↦ (N z.1).symm z.2) hs_inv
    initial := fun x ↦ by
      have hu : (h.perm (x, 0) : Sphere → Sphere) =ᶠ[𝓝 a] id :=
        Filter.mem_of_superset (hopen.mem_nhds ha) fun y hy ↦ by
          change h.perm (x, 0) y = y
          rw [h.initial]
          exact hfix x y hy
      exact (normalizeEquiv_of_eq_near_id hu).trans (h.initial x)
    left := fun t ↦ hid (h.left t)
    right := fun t ↦ hid (h.right t) }
  refine ⟨k, fun x ↦ ?_, fun b ↦ ?_⟩
  · change N (x, 1) = _
    obtain ⟨A, hA⟩ := hO x
    exact normalizeEquiv_of_orthogonal A hA
  · change FixesFirstJet a (N b)
    exact ⟨normalizeEquiv_apply_pole a, mfderiv_normalizeEquiv_pole a⟩

end Submission.Obl.Root
