import Submission.Lib.DiffeomorphismLoops
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

open scoped Manifold ContDiff EuclideanSpace Topology

namespace Submission.Obl.Root

open Submission.Lib.DiffeomorphismLoops

noncomputable section

private abbrev ChartSpace := EuclideanSpace ℝ (Fin 4)
private abbrev stereo (a : Sphere) := stereographic' 4 a

private theorem stereo_atlas (a : Sphere) : stereo a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ Sphere :=
  IsManifold.subset_maximalAtlas ⟨a, rfl⟩

private theorem stereo_source {a p : Sphere} (hp : p ≠ a) : p ∈ (stereo a).source := by
  simpa only [stereo, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using hp

private theorem stereo_inv_ne (a : Sphere) (v : ChartSpace) : (stereo a).symm v ≠ a := by
  have h := (stereo a).map_target (show v ∈ (stereo a).target by simp [stereo])
  simpa only [stereo, stereographic'_source, Set.mem_compl_iff, Set.mem_singleton_iff] using h

private theorem stereo_right (a : Sphere) (v : ChartSpace) : stereo a ((stereo a).symm v) = v :=
  (stereo a).right_inv (by simp [stereo])

private theorem stereo_inv_smooth (a : Sphere) : ContMDiff (𝓡 4) (𝓡 4) ∞ (stereo a).symm :=
  fun _ ↦ contMDiffAt_symm_of_mem_maximalAtlas (stereo_atlas a) (by simp [stereo])

/-- Extend a map in stereographic coordinates by fixing the missing point. -/
private def extendMap (a : Sphere) (f : ChartSpace → ChartSpace) (p : Sphere) : Sphere :=
  if p = a then a else (stereo a).symm (f (stereo a p))

private theorem extendMap_off {a p : Sphere} (f : ChartSpace → ChartSpace) (hp : p ≠ a) :
    extendMap a f p = (stereo a).symm (f (stereo a p)) := ite_eq_right hp

private theorem extendMap_chart (a : Sphere) (f : ChartSpace → ChartSpace) (v : ChartSpace) :
    extendMap a f ((stereo a).symm v) = (stereo a).symm (f v) := by
  rw [extendMap_off f (stereo_inv_ne a v), stereo_right]

private def extendPerm (a : Sphere) (e : Equiv.Perm ChartSpace) : Equiv.Perm Sphere where
  toFun := extendMap a e
  invFun := extendMap a e.symm
  left_inv p := by
    by_cases hp : p = a
    · simp [extendMap, hp]
    · rw [extendMap_off _ hp, extendMap_chart, e.symm_apply_apply, (stereo a).left_inv (stereo_source hp)]
  right_inv p := by
    by_cases hp : p = a
    · simp [extendMap, hp]
    · rw [extendMap_off _ hp, extendMap_chart, e.apply_symm_apply, (stereo a).left_inv (stereo_source hp)]

private theorem extendPerm_refl (a : Sphere) : extendPerm a (Equiv.refl ChartSpace) = Equiv.refl Sphere := by
  ext p : 1
  by_cases hp : p = a
  · simp [extendPerm, extendMap, hp]
  · exact (extendMap_off _ hp).trans ((stereo a).left_inv (stereo_source hp))

private theorem extendMap_outside (a : Sphere) {K : Set ChartSpace} {f : ChartSpace → ChartSpace}
    (hfix : ∀ v, v ∉ K → f v = v) {p : Sphere} (hp : p ∉ (stereo a).symm '' K) :
    extendMap a f p = p := by
  by_cases h : p = a
  · simp [extendMap, h]
  · have hinv := (stereo a).left_inv (stereo_source h)
    have hout : stereo a p ∉ K := fun hv ↦ hp ⟨_, hv, hinv⟩
    rw [extendMap_off f h, hfix _ hout, hinv]

private theorem extendMap_smooth (a : Sphere) (f : unitInterval → ChartSpace → ChartSpace)
    (hs : ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞ (fun z : unitInterval × ChartSpace ↦ f z.1 z.2))
    {K : Set ChartSpace} (hK : IsCompact K) (hfix : ∀ x v, v ∉ K → f x v = v) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 4)) (𝓡 4) ∞ (fun z : unitInterval × Sphere ↦ extendMap a (f z.1) z.2) := by
  intro z
  by_cases hp : z.2 = a
  · have hopen := (hK.image (stereo_inv_smooth a).continuous).isClosed.isOpen_compl
    have hmem : z.2 ∈ ((stereo a).symm '' K)ᶜ :=
      fun ⟨v, _, hv⟩ ↦ stereo_inv_ne a v (hv.trans hp)
    apply contMDiffAt_snd.congr_of_eventuallyEq
    filter_upwards [(hopen.preimage continuous_snd).mem_nhds hmem] with y hy
    exact extendMap_outside a (hfix y.1) hy
  · have hc := (contMDiffAt_of_mem_maximalAtlas (stereo_atlas a) (stereo_source hp)).comp z
      (contMDiffAt_snd (I := 𝓡∂ 1) (J := 𝓡 4))
    have heval := (hs _).comp z (contMDiffAt_fst.prodMk hc)
    apply ((stereo_inv_smooth a _).comp z heval).congr_of_eventuallyEq
    filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hp] with y hy
    exact extendMap_off (f y.1) hy

theorem extendStereographicLoop (a : Sphere) (f : EuclideanLoop)
    (hcompact : HasCommonCompactSupport f.perm) :
    ∃ g : SphereLoop, StereographicExtension a f g ∧ FixesNear a g.perm := by
  obtain ⟨K, hK, hfix⟩ := hcompact
  let g : SphereLoop := {
    perm := fun x ↦ extendPerm a (f.perm x)
    smooth := extendMap_smooth a (fun x ↦ f.perm x) f.smooth hK hfix
    smooth_inv := extendMap_smooth a (fun x ↦ (f.perm x).symm) f.smooth_inv hK
      (fun x v hv ↦ (f.perm x).symm_apply_eq.mpr (hfix x v hv).symm)
    at_zero := by rw [f.at_zero, extendPerm_refl]
    at_one := by rw [f.at_one, extendPerm_refl]
  }
  exact ⟨g, fun x ↦ extendMap_chart a (f.perm x), ((stereo a).symm '' K)ᶜ,
    (hK.image (stereo_inv_smooth a).continuous).isClosed.isOpen_compl,
    fun ⟨v, _, hv⟩ ↦ stereo_inv_ne a v hv, fun x _ hp ↦ extendMap_outside a (hfix x) hp⟩

private theorem perm_ne_pole {a p : Sphere} (e : Equiv.Perm Sphere) (ha : e a = a)
    (hp : p ≠ a) : e p ≠ a := fun h ↦ hp (e.injective (h.trans ha.symm))

/-- Express a sphere permutation fixing the pole in stereographic coordinates. -/
private def inCoordinates (a : Sphere) (e : Equiv.Perm Sphere) (ha : e a = a) :
    Equiv.Perm ChartSpace where
  toFun v := stereo a (e ((stereo a).symm v))
  invFun v := stereo a (e.symm ((stereo a).symm v))
  left_inv v := by
    dsimp only
    rw [(stereo a).left_inv (stereo_source (perm_ne_pole e ha (stereo_inv_ne a v))),
      e.symm_apply_apply, stereo_right]
  right_inv v := by
    dsimp only
    have hi := e.symm_apply_eq.mpr ha.symm
    rw [(stereo a).left_inv (stereo_source (perm_ne_pole e.symm hi (stereo_inv_ne a v))),
      e.apply_symm_apply, stereo_right]

private theorem smooth_inCoordinates (a : Sphere) (e : unitInterval × unitInterval → Equiv.Perm Sphere)
    (he : ∀ b, e b a = a)
    (hs : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡 4) ∞
      (fun z : unitInterval × unitInterval × Sphere ↦ e (z.1, z.2.1) z.2.2)) :
    ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) (𝓡 4) ∞
      (fun z : unitInterval × unitInterval × ChartSpace ↦ stereo a (e (z.1, z.2.1) ((stereo a).symm z.2.2))) := by
  have harg : ContMDiff ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 4))) ∞
      (fun z : unitInterval × unitInterval × ChartSpace ↦ (z.1, z.2.1, (stereo a).symm z.2.2)) :=
    contMDiff_fst.prodMk ((contMDiff_fst.comp contMDiff_snd).prodMk
      ((stereo_inv_smooth a).comp (contMDiff_snd.comp contMDiff_snd)))
  intro z
  exact (contMDiffAt_of_mem_maximalAtlas (stereo_atlas a)
    (stereo_source (perm_ne_pole _ (he (z.1, z.2.1)) (stereo_inv_ne a z.2.2)))).comp z ((hs.comp harg) z)

theorem restrictStereographicContraction (a : Sphere) (f : EuclideanLoop) (g : SphereLoop)
    (hg : StereographicExtension a f g) (h : Deformation g) (hc : h.IsContraction)
    (hu : FixesNear a h.perm) :
    ∃ k : Deformation f, k.IsContraction ∧ HasCommonCompactSupport k.perm := by
  obtain ⟨U, hU, haU, hfix⟩ := hu
  have ha (b) := hfix b a haU
  let k : Deformation f := {
    perm := fun b ↦ inCoordinates a (h.perm b) (ha b)
    smooth := smooth_inCoordinates a h.perm ha h.smooth
    smooth_inv := smooth_inCoordinates a (fun b ↦ (h.perm b).symm)
      (fun b ↦ (h.perm b).symm_apply_eq.mpr (ha b).symm) h.smooth_inv
    initial := fun x ↦ Equiv.ext fun v ↦ by
      change stereo a (h.perm (x, 0) ((stereo a).symm v)) = f.perm x v
      rw [h.initial, hg, stereo_right]
    left := fun t ↦ Equiv.ext fun v ↦ by
      change stereo a (h.perm (0, t) ((stereo a).symm v)) = v
      rw [h.left]
      exact stereo_right a v
    right := fun t ↦ Equiv.ext fun v ↦ by
      change stereo a (h.perm (1, t) ((stereo a).symm v)) = v
      rw [h.right]
      exact stereo_right a v
  }
  refine ⟨k, ?_, (stereo a) '' Uᶜ, ?_, ?_⟩
  · intro x
    ext v : 1
    change stereo a (h.perm (x, 1) ((stereo a).symm v)) = v
    rw [hc]
    exact stereo_right a v
  · apply hU.isClosed_compl.isCompact.image_of_continuousOn
    apply (contMDiffOn_of_mem_maximalAtlas (stereo_atlas a)).continuousOn.mono
    intro p hp
    exact stereo_source fun heq ↦ hp (heq ▸ haU)
  · intro b v hv
    have hmem : (stereo a).symm v ∈ U := by
      by_contra hnot
      exact hv ⟨_, hnot, stereo_right a v⟩
    change stereo a (h.perm b ((stereo a).symm v)) = v
    rw [hfix b _ hmem, stereo_right]

end

end Submission.Obl.Root
