import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.FootMatching
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Region
import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.Tilt
import Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.RibbonTransport

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface Submission.Lib.RibbonImmersion LeanEval.KnotTheory Set Metric Function Filter
open scoped ContDiff Topology Manifold

/-- Make both feet agree as ambient surface germs, keeping the entire
spatial marking fixed and preserving the singleton fibers of both feet. -/
theorem match_two_feet {K M : Set Plane} (cm : IsCompact M) (mK : M ⊆ K)
    {g X : Plane → R3} (rib : IsRibbon K g) (sX : ContDiff ℝ ∞ X) (jX : InjOn X M)
    (mark : EqOn g X M) {h : Plane → ℝ} (sh : ContDiff ℝ ∞ h) {c : ℝ}
    (level : ∀ x ∈ M, h x = c) {u v : Plane} (uv : u ≠ v)
    (feet : ∀ x ∈ ({u,v} : Set Plane), x ∈ M ∧ Injective (fderiv ℝ X x) ∧
      fderiv ℝ h x ≠ 0 ∧ (∀ᶠ y in 𝓝 x, h y = c → y ∈ M) ∧
      ∀ y ∈ K, g x = g y → x = y) :
    ∃ f : Plane → R3, IsRibbon K f ∧ EqOn f X M ∧
      ∀ x ∈ ({u,v} : Set Plane), f =ᶠ[𝓝 x] X ∧ ∀ y ∈ K, f x = f y → x = y := by
  have hu := feet u (by simp)
  have hv := feet v (by simp)
  have jg := jX.congr mark.symm
  have ne := fun (eq : g u = g v) => uv (jg hu.1 hv.1 eq)
  obtain ⟨A,B,oA,oB,ua,vb,dis⟩ := t2_separation ne
  have motion (x : Plane) (hx : x ∈ ({u,v} : Set Plane)) (O : Set R3) (oO : IsOpen O) (xo : g x ∈ O) :=
    match_foot_germs cm (feet x hx).1 rib.1 sX jg mark (rib.2.1 x (mK (feet x hx).1))
      (feet x hx).2.1 sh (feet x hx).2.2.1 (fun y ym => (level y ym).trans (level x (feet x hx).1).symm)
      (by rw [level x (feet x hx).1]; exact (feet x hx).2.2.2.1) oO xo
  obtain ⟨U,uFix,ug⟩ := motion u (by simp) A oA ua
  obtain ⟨V,vFix,vg⟩ := motion v (by simp) B oB vb
  let H := U.trans V
  have r := Submission.Obl.Piccirillo__transportRibbonImmersionOnSlab.transport_ribbon rib
    (Diffeomorph.refl (𝓘(ℝ,Plane)) Plane ∞) H
  have fix (x : Plane) (xm : x ∈ M) : H (g x) = g x := by
    change V (U (g x)) = g x
    exact (congrArg V (uFix (Or.inl (mem_image_of_mem g xm)))).trans (vFix (Or.inl (mem_image_of_mem g xm)))
  refine ⟨H ∘ g,by simpa using r,fun x xm => (fix x xm).trans (mark xm),?_⟩
  intro x hxs
  refine ⟨?_,fun y hy eq => (feet x hxs).2.2.2.2 y hy (H.injective eq)⟩
  rcases hxs with hxs | hxs
  · subst x
    have near := (sX.continuous.continuousAt (x := u)) (oA.mem_nhds (mark hu.1 ▸ ua))
    filter_upwards [ug,near] with y h hy
    change V (U (g y)) = X y
    rw [show U (g y) = X y from h]
    exact vFix (Or.inr (fun b => Set.disjoint_left.mp dis hy b))
  · have e : x = v := hxs
    subst x
    have near := (rib.1.continuous.continuousAt (x := v)) (oB.mem_nhds vb)
    filter_upwards [vg,near] with y h hy
    change V (U (g y)) = X y
    rw [show U (g y) = g y from uFix (Or.inr (fun a => Set.disjoint_left.mp dis a hy))]
    exact h

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane}

structure CleanFeet (B : SaddleBox D F p) (a : ℝ) (f : Plane → R3) : Prop where
  ribbon : IsRibbon (upperRegion D F ((F p).2+a^2)) f
  mark : EqOn f (Prod.fst ∘ F) (levelMark D F ((F p).2+a^2))
  germs : ∀ v : ℝ, |v| = a → f =ᶠ[𝓝 (B.bandPoint (v,0))] Prod.fst ∘ F
  single : ∀ v : ℝ, |v| = a → ∀ x ∈ upperRegion D F ((F p).2+a^2),
    f (B.bandPoint (v,0)) = f x → B.bandPoint (v,0) = x

theorem core_mem_ball (B : SaddleBox D F p) {a v : ℝ} (ha : a < B.size) (hv : |v| ≤ a) :
    ((v,0):Plane) ∈ ball 0 B.size := by
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
  exact ⟨hv.trans_lt ha,by simpa using B.size_pos⟩

theorem foot_mark (B : SaddleBox D F p) {a v : ℝ} (ha : a < B.size) (hv : |v| = a) :
    B.bandPoint (v,0) ∈ levelMark D F ((F p).2+a^2) := by
  have mem := ball_subset_closedBall (B.core_mem_ball ha hv.le)
  refine ⟨interior_subset (B.inDomain (B.band_inside mem)),?_⟩
  rw [B.band_height mem,← hv]
  simp

theorem choose_feet {d : ℕ} (B : SaddleBox (domain d) F p) {a : ℝ}
    (ha : 0 < a) (fits : a < B.size/4) (sF : ContDiff ℝ ∞ F)
    (inj : InjOn F (domain d))
    (regular : ∀ x ∈ levelMark (domain d) F ((F p).2+a^2), fderiv ℝ (Prod.snd ∘ F) x ≠ 0)
    (realized : RealizedAbove d F ((F p).2+a^2)) :
    ∃ (k : ℝ) (hk : |k| ≤ 1) (f : Plane → R3), (B.tilt k hk).CleanFeet a f := by
  let D := domain d
  let X := Prod.fst ∘ F
  let h := Prod.snd ∘ F
  let c := (F p).2+a^2
  let K := upperRegion D F c
  let M := levelMark D F c
  obtain ⟨g,rg,mg⟩ := realized
  have mK : M ⊆ K := fun _ hx => ⟨hx.1,hx.2.ge⟩
  have jX : InjOn X M := fun x hx y hy he => inj hx.1 hy.1 (Prod.ext he (hx.2.trans hy.2.symm))
  obtain ⟨E,finite,clean⟩ := finite_bad_feet rg
  obtain ⟨k,hk,plus,minus⟩ := B.exists_tilt_avoiding ha fits finite
  let C := B.tilt k hk
  have size : a < C.size := fits
  let u := C.bandPoint (a,0)
  let v := C.bandPoint (-a,0)
  have posEq : |a| = a := abs_of_pos ha
  have negEq : |-a| = a := by simp [posEq]
  have memP := ball_subset_closedBall (C.core_mem_ball size posEq.le)
  have memN := ball_subset_closedBall (C.core_mem_ball size negEq.le)
  have ne : u ≠ v := fun e => (show a ≠ -a by linarith) (congrArg Prod.fst (C.band_inj memP memN e))
  have data (w : ℝ) (ew : |w| = a) (outside : C.bandPoint (w,0) ∉ E) :
      let x := C.bandPoint (w,0)
      x ∈ M ∧ Injective (fderiv ℝ X x) ∧ fderiv ℝ h x ≠ 0 ∧
        (∀ᶠ y in 𝓝 x, h y = c → y ∈ M) ∧ ∀ y ∈ K, g x = g y → x = y := by
    intro x
    have m := C.foot_mark size ew
    have reg := regular x m
    have inU := C.band_inside (ball_subset_closedBall (C.core_mem_ball size ew.le))
    refine ⟨m,C.patch.immersion _ (C.inPatch inU),reg,?_,clean _ (mark_mem_frontier m reg) (mK m) outside⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp (C.inDomain inU)] with y hy using fun e => ⟨hy,e⟩
  obtain ⟨f,rf,mf,ends⟩ := match_two_feet (mark_compact (Submission.Lib.BranchedCoverSheets.domain_compact d) sF c)
    mK rg sF.fst jX mg sF.snd (fun _ hm => hm.2) ne (by
      intro x hx
      rcases hx with rfl | ex
      · exact data a posEq plus
      · have e : x = v := ex
        exact e ▸ data (-a) negEq minus)
  have memFoot (w : ℝ) (hw : |w| = a) : C.bandPoint (w,0) ∈ ({u,v}: Set Plane) := by
    rcases le_total 0 w with hw'|hw'
    · rw [abs_of_nonneg hw'] at hw
      simp [hw,u]
    · rw [abs_of_nonpos hw'] at hw
      simp [show w = -a by linarith,v]
  exact ⟨k,hk,f,rf,mf,fun w hw => (ends _ (memFoot w hw)).1,fun w hw => (ends _ (memFoot w hw)).2⟩

end SaddleBox
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
