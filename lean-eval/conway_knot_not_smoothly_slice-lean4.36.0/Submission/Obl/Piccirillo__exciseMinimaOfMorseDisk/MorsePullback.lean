import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Parameters

namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Set Function Filter
open scoped Topology ContDiff

noncomputable section

abbrev height {K : Knot} (D : TransverseSliceDisk K) : Plane → ℝ := Prod.snd ∘ D.disk
abbrev space {K : Knot} (D : TransverseSliceDisk K) : Plane → R3 := Prod.fst ∘ D.disk

def critical (h : Plane → ℝ) := {p ∈ disk2 | fderiv ℝ h p = 0}
def minima (h : Plane → ℝ) :=
  {p ∈ critical h | ∀ v : Plane, 0 ≤ fderiv ℝ (fderiv ℝ h) p v v}

structure MorseData (h : Plane → ℝ) : Prop where
  finite : (critical h).Finite
  distinct : InjOn h (critical h)
  regular : ∀ p ∈ critical h, Injective (fderiv ℝ (fderiv ℝ h) p)

theorem critical_interior {K : Knot} (D : TransverseSliceDisk K) {x : Plane}
    (hx : x ∈ critical (height D)) : x ∈ openDisk := by
  apply lt_of_le_of_ne (show x.1^2 + x.2^2 ≤ 1 from hx.1)
  intro e
  have hn := D.transverse x e
  change fderiv ℝ (height D) x x < 0 at hn
  rw [hx.2] at hn
  exact (lt_irrefl 0) hn

theorem height_pos {K : Knot} (D : TransverseSliceDisk K) {x : Plane} (hx : x ∈ openDisk) :
    0 < height D x :=
  lt_of_le_of_ne (D.height_nonneg _ (openDisk_sub hx))
    (fun e => circle_out ((D.height_zero _ (openDisk_sub hx)).mp e.symm) hx)

def pullDisk {K : Knot} (D : TransverseSliceDisk K) {f : Plane → Plane} (hf : IsParam f) :
    TransverseSliceDisk K where
  disk := D.disk ∘ f
  smooth := D.smooth.comp hf.smooth
  injOn := D.injOn.comp hf.inj hf.maps
  immersion x hx := by
    rw [fderiv_comp _ (D.smooth.differentiable (by decide) _) (hf.smooth.differentiable (by decide) _)]
    exact (D.immersion _ (hf.maps hx)).comp (hf.reg _ hx)
  height_nonneg x hx := D.height_nonneg _ (hf.maps hx)
  height_zero x hx := by
    change (D.disk (f x)).2 = 0 ↔ _
    rw [D.height_zero _ (hf.maps hx)]
    constructor
    · intro hc
      by_contra h
      exact circle_out hc (hf.interior (lt_of_le_of_ne (show x.1^2+x.2^2 ≤ 1 from hx) h))
    · intro hc
      simpa only [(hf.fix x (circle_out hc)).eq_of_nhds, id_eq] using hc
  boundary := by
    rw [← D.boundary]
    exact image_congr fun x hx => congrArg (space D) (hf.fix x (circle_out hx)).eq_of_nhds
  transverse x hx := by
    have e : height D ∘ f =ᶠ[𝓝 x] height D :=
      (hf.fix x (circle_out hx)).mono fun y hy => congrArg (height D) hy
    change fderiv ℝ (height D ∘ f) x x < 0
    rw [e.fderiv_eq]
    exact D.transverse x hx

variable {h : Plane → ℝ} {f : Plane → Plane}

theorem IsParam.critical_iff (hf : IsParam f) (hh : ContDiff ℝ ∞ h) {p : Plane} (hp : p ∈ disk2) :
    p ∈ critical (h ∘ f) ↔ f p ∈ critical h := by
  have ds := LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) (hf.reg _ hp)
  change (_ ∧ fderiv ℝ (h ∘ f) p = 0) ↔ (_ ∧ _)
  rw [fderiv_comp _ (hh.differentiable (by decide) _) (hf.smooth.differentiable (by decide) _)]
  constructor
  · rintro ⟨_, eq⟩
    refine ⟨hf.maps hp, ContinuousLinearMap.ext fun v => ?_⟩
    obtain ⟨w, rfl⟩ := ds v
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L w) eq
  · rintro ⟨_, eq⟩
    simp [eq, hp]

/-- At a critical point the extra term in the second derivative chain rule vanishes. -/
theorem hessian_pull (hf : IsParam f) (hh : ContDiff ℝ ∞ h) {p : Plane}
    (hz : fderiv ℝ h (f p) = 0) (v w : Plane) :
    fderiv ℝ (fderiv ℝ (h ∘ f)) p v w =
      fderiv ℝ (fderiv ℝ h) (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) := by
  have eq : fderiv ℝ (h ∘ f) =
      fun x => (fderiv ℝ h (f x)).comp (fderiv ℝ f x) := funext fun x =>
    fderiv_comp x (hh.differentiable (by decide) _) (hf.smooth.differentiable (by decide) _)
  have dh := ((hh.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by decide) (f p)).hasFDerivAt
  have df := ((hf.smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by decide) p).hasFDerivAt
  have d := (dh.comp p (hf.smooth.differentiable (by decide) p).hasFDerivAt).clm_comp df
  rw [eq, show fderiv ℝ (fun x => (fderiv ℝ h (f x)).comp (fderiv ℝ f x)) p = _ from d.fderiv]
  change fderiv ℝ h (f p) (fderiv ℝ (fderiv ℝ f) p v w) + _ = _
  rw [hz]
  exact zero_add _

theorem MorseData.pull (M : MorseData h) (hh : ContDiff ℝ ∞ h) (hf : IsParam f) :
    MorseData (h ∘ f) := by
  have hm : MapsTo f (critical (h ∘ f)) (critical h) := fun _ hp => (hf.critical_iff hh hp.1).mp hp
  have hi : InjOn f (critical (h ∘ f)) := hf.inj.mono fun _ hx => hx.1
  refine ⟨Set.Finite.of_injOn hm hi M.finite, M.distinct.comp hi hm, ?_⟩
  intro p hp v w eq
  have ds := LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) (hf.reg _ hp.1)
  apply hf.reg _ hp.1
  apply M.regular _ (hm hp)
  apply ContinuousLinearMap.ext
  intro u
  obtain ⟨t,rfl⟩ := ds u
  exact ((hessian_pull hf hh (hm hp).2 v t).symm.trans
    (congrArg (fun L : Plane →L[ℝ] ℝ => L t) eq)).trans (hessian_pull hf hh (hm hp).2 w t)

theorem IsParam.minima_iff (hf : IsParam f) (hh : ContDiff ℝ ∞ h) {p : Plane} (hp : p ∈ disk2) :
    p ∈ minima (h ∘ f) ↔ f p ∈ minima h := by
  constructor
  · rintro ⟨hc, hs⟩
    have c := (hf.critical_iff hh hp).mp hc
    refine ⟨c, fun u => ?_⟩
    obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective (f := (fderiv ℝ f p).toLinearMap) (hf.reg _ hp) u
    exact (hessian_pull hf hh c.2 w w) ▸ hs w
  · rintro ⟨hc, hs⟩
    refine ⟨(hf.critical_iff hh hp).mpr hc, fun u => ?_⟩
    rw [hessian_pull hf hh hc.2]
    exact hs _

end
end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
