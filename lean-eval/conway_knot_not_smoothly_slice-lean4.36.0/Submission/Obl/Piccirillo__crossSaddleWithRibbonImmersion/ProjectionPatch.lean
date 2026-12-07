import Submission.Lib.RibbonSurface
import Submission.Lib.TraceGluing

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Set Function Filter Metric
open scoped ContDiff Topology

/-- Over this neighborhood the spatial projection is embedded, and no other
point of the surface with a nearby height projects onto it. -/
structure ProjectionPatch (D : Set Plane) (F : Plane → R3 × ℝ) (p : Plane) where
  source : Set Plane
  radius : ℝ
  isOpen : IsOpen source
  center : p ∈ source
  pos : 0 < radius
  embedded : InjOn (Prod.fst ∘ F) source
  immersion : ∀ x ∈ source, Injective (fderiv ℝ (Prod.fst ∘ F) x)
  single : ∀ x ∈ source, ∀ y ∈ D, |(F y).2 - (F x).2| < radius → (F x).1 = (F y).1 → x = y

theorem projectionPatch_at_critical {D : Set Plane} (compact : IsCompact D)
    {F : Plane → R3 × ℝ} (hs : ContDiff ℝ ∞ F) (inj : InjOn F D) {p : Plane} (hp : p ∈ D)
    (imm : Injective (fderiv ℝ F p)) (crit : fderiv ℝ (Prod.snd ∘ F) p = 0) :
    Nonempty (ProjectionPatch D F p) := by
  let X := Prod.fst ∘ F
  let h := Prod.snd ∘ F
  have sx : ContDiff ℝ ∞ X := hs.fst
  have sh : ContDiff ℝ ∞ h := hs.snd
  have dx := (sx.differentiable (by decide) p).hasFDerivAt
  have dh := (sh.differentiable (by decide) p).hasFDerivAt
  have reg : Injective (fderiv ℝ X p) := by
    intro u v he
    apply imm
    rw [show fderiv ℝ F p = _ from (dx.prodMk dh).fderiv]
    exact Prod.ext he (by change fderiv ℝ h p u = fderiv ℝ h p v; simp [show fderiv ℝ h p = 0 from crit])
  obtain ⟨L,_,rec⟩ := Submission.Lib.TraceGluing.local_left_inverse sx.contDiffAt reg
  have near := (sx.continuous_fderiv (by decide)).continuousAt
    (ContinuousLinearMap.isOpen_injective.mem_nhds reg)
  obtain ⟨U,loc,oU,pU⟩ := _root_.mem_nhds_iff.mp (rec.and near)
  have jU : InjOn X U := fun x hx y hy he =>
    (loc hx).1.symm.trans ((congrArg L he).trans (loc hy).1)
  let outside := F '' (D \ U)
  have closed : IsClosed outside := ((compact.diff oU).image hs.continuous).isClosed
  have miss : F p ∉ outside := by
    rintro ⟨y,⟨hy,hn⟩,he⟩
    exact hn (inj hy hp he ▸ pU)
  let G (z : ℝ × Plane) := (X z.2,h z.2 + z.1)
  have cg : Continuous G := (sx.continuous.comp continuous_snd).prodMk
    ((sh.continuous.comp continuous_snd).add continuous_fst)
  have good : G ⁻¹' outsideᶜ ∈ 𝓝 (0,p) := (closed.isOpen_compl.preimage cg).mem_nhds
    (by simpa [G,X,h] using miss)
  obtain ⟨δ,pos,ballOk⟩ := Metric.mem_nhds_iff.mp good
  let W := U ∩ ball p δ
  refine ⟨⟨W,δ,oU.inter isOpen_ball,⟨pU,mem_ball_self pos⟩,pos,jU.mono inter_subset_left,
    fun x hx => (loc hx.1).2,?_⟩⟩
  intro x hx y hy close eq
  by_cases yU : y ∈ U
  · exact jU hx.1 yU eq
  · have inBall : (h y-h x,x) ∈ ball ((0:ℝ),p) δ := by
      change max (dist (h y-h x) 0) (dist x p) < δ
      rw [Real.dist_eq,sub_zero]
      exact max_lt close hx.2
    have val : G (h y-h x,x) = F y := Prod.ext eq (by change h x + (h y - h x) = h y; ring)
    exact (ballOk inBall (val.symm ▸ mem_image_of_mem F ⟨hy,yU⟩)).elim

/-- A height correction in this patch may have arbitrarily large derivatives
as its support narrows. A bound on its values preserves the embedding. -/
theorem ProjectionPatch.lift_embedding {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane}
    (P : ProjectionPatch D F p) (hs : ContDiff ℝ ∞ F) (inj : InjOn F D)
    (imm : ∀ x ∈ D, Injective (fderiv ℝ F x))
    {k : Plane → ℝ} (sk : ContDiff ℝ ∞ k) (supp : tsupport k ⊆ P.source)
    (bound : ∀ x, k x ∈ Ico 0 P.radius) :
    let G := fun x => ((F x).1,(F x).2+k x)
    InjOn G D ∧ ∀ x ∈ D, Injective (fderiv ℝ G x) := by
  intro G
  have fixed {x : Plane} (hx : x ∉ P.source) : G =ᶠ[𝓝 x] F := by
    have hz := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hx (supp ht))
    filter_upwards [hz] with y hy using Prod.ext rfl (add_eq_left.mpr hy)
  constructor
  · intro x hx y hy eq
    have he : (F x).2 + k x = (F y).2 + k y := congrArg Prod.snd eq
    have ex : (G x).1 = (G y).1 := congrArg Prod.fst eq
    have near : |(F y).2 - (F x).2| < P.radius := abs_lt.mpr
      ⟨by linarith [(bound x).1,(bound y).2], by linarith [(bound y).1,(bound x).2]⟩
    by_cases xs : x ∈ P.source
    · exact P.single x xs y hy near ex
    by_cases ys : y ∈ P.source
    · exact (P.single y ys x hx (by rw [abs_sub_comm]; exact near) ex.symm).symm
    exact inj hx hy ((fixed xs).eq_of_nhds.symm.trans (eq.trans (fixed ys).eq_of_nhds))
  · intro x hx
    by_cases xs : x ∈ P.source
    · have dx := (hs.fst.differentiable (by decide) x).hasFDerivAt
      have dh := ((hs.snd.add sk).differentiable (by decide) x).hasFDerivAt
      have dG : fderiv ℝ G x = _ := (dx.prodMk dh).fderiv
      intro u v he
      rw [dG] at he
      exact P.immersion x xs (congrArg Prod.fst he)
    · rw [(fixed xs).fderiv_eq]
      exact imm x hx

end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
