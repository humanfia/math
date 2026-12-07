import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Cuffs
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.Normal
import Submission.Lib.TraceGluing
import Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion.SquareCuffs

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff

noncomputable section

private theorem regularChart (b : Plane × ℝ → R3) (U : Set (Plane × ℝ))
    (ho : IsOpen U) (hi : InjOn b U) (hr : ∀ x ∈ U, RegularAt b x) :
    ∃ c : OpenPartialHomeomorph (Plane × ℝ) R3, c.source = U ∧ (⇑c) = b ∧
      ContDiffOn ℝ ∞ c.symm c.target := by
  let e : R3 ≃L[ℝ] (Plane × ℝ) := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Plane, Module.finrank_prod])
  let g := e ∘ b
  have gi : InjOn g U := e.injective.comp_injOn hi
  have gr (x) (hx : x ∈ U) : RegularAt g x :=
    (show RegularAt e (b x) from ⟨e.contDiff.contDiffAt, by rw [e.fderiv]; exact e.injective⟩).comp (hr x hx)
  obtain ⟨hot, hinv⟩ := inverse_chart ho gi gr
  have hsinv : ContDiffOn ℝ ∞ (invFunOn g U) (g '' U) := fun y hy => (hinv y hy).smooth.contDiffWithinAt
  let c : OpenPartialHomeomorph (Plane × ℝ) (Plane × ℝ) := {
    toPartialEquiv := gi.toPartialEquiv g U
    open_source := ho
    open_target := hot
    continuousOn_toFun := fun x hx => (gr x hx).smooth.continuousAt.continuousWithinAt
    continuousOn_invFun := hsinv.continuousOn }
  let d := c.trans e.symm.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨d,by simp [d,c],funext fun x => e.symm_apply_apply (b x),?_⟩
  exact hsinv.comp e.contDiff.contDiffOn (fun y hy => hy.2)

theorem redCircle_compact : IsCompact Submission.Lib.MarkedHandles.redCircle := by
  apply Piccirillo__existsCollaredSliceDisk.circle_compact.image
  unfold Submission.Lib.MarkedHandles.floorPoint BraidClosure.mkR3
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi fun i => by fin_cases i <;> norm_num <;> fun_prop

/-- A single normal chart thickens the entire enlarged planar sheet off the red circle.
Its zero section agrees with the given sheet throughout the base. -/
theorem chart_of_sheet (F : Plane → R3) (hs : ContDiff ℝ ∞ F) (hi : InjOn F base)
    (hr : ∀ p ∈ base, Injective (fderiv ℝ F p))
    (hred : Disjoint (F '' base) Submission.Lib.MarkedHandles.redCircle) :
    ∃ P : Chart, EqOn (fun p : Plane => P.coord (p,(0:ℝ))) F base := by
  let b := normalExtension F
  let K := base ×ˢ ({0} : Set ℝ)
  have bs := normalExtension_smooth hs
  have zero (p : Plane) : b (p,0) = F p := by simp [b,normalExtension]
  have ir : InjOn b K := by
    rintro ⟨p,t⟩ ⟨hp,rfl⟩ ⟨q,s⟩ ⟨hq,rfl⟩ he
    exact Prod.ext (hi hp hq ((zero p).symm.trans (he.trans (zero q)))) rfl
  have reg : ∀ z ∈ K, RegularAt b z := by
    rintro ⟨p,t⟩ ⟨hp,rfl⟩
    exact normalExtension_regular hs (hr p hp)
  obtain ⟨W,hW,hKW,hw⟩ := ir.exists_isOpen_superset (base_compact.prod isCompact_singleton)
    (fun _ _ => bs.continuous.continuousAt) (by
      intro z hz
      obtain ⟨L,_,hl⟩ := Lib.TraceGluing.local_left_inverse (reg z hz).smooth (reg z hz).inj
      exact ⟨_,hl,fun x hx y hy e => hx.symm.trans ((congrArg L e).trans hy)⟩)
  let U := W ∩ {z | Injective (fderiv ℝ b z)} ∩ b ⁻¹' Lib.MarkedHandles.redCircleᶜ
  have hU : IsOpen U := (hW.inter (ContinuousLinearMap.isOpen_injective.preimage
    (bs.continuous_fderiv (by simp)))).inter (redCircle_compact.isClosed.isOpen_compl.preimage bs.continuous)
  have hKU : K ⊆ U := by
    rintro ⟨p,t⟩ h
    obtain ⟨hp,rfl⟩ := h
    exact ⟨⟨hKW ⟨hp,rfl⟩,(reg _ ⟨hp,rfl⟩).inj⟩,
      by change b (p,0) ∉ _; rw [zero]; exact disjoint_left.mp hred (mem_image_of_mem F hp)⟩
  obtain ⟨V,S,_,hS,hV,h0,hVS⟩ := generalized_tube_lemma base_compact isCompact_singleton hU hKU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hS.mem_nhds (h0 rfl))
  let k := ε/2
  have hk : 0 < k := half_pos hε
  let narrow (z : Plane × ℝ) := (z.1,k*z.2)
  have ns : ContDiff ℝ ∞ narrow := by dsimp [narrow]; fun_prop
  have nleft : LeftInverse (fun z : Plane × ℝ => (z.1,z.2 / k)) narrow := by
    rintro ⟨p,t⟩
    exact Prod.ext rfl (by change k*t/k = t; field_simp)
  have ni := nleft.injective
  have nr (z) : RegularAt narrow z := regularAt_of_leftInverse ns.contDiffAt
    (by fun_prop : DifferentiableAt ℝ (fun w : Plane × ℝ => (w.1,w.2/k)) (narrow z))
    (Eventually.of_forall nleft)
  have sub : block ⊆ narrow ⁻¹' U := by
    rintro ⟨p,t⟩ ⟨hp,h₁,h₂,ht⟩
    apply hVS
    refine ⟨hV ⟨hp,h₁,h₂⟩,hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos hk]
    exact (mul_le_of_le_one_right hk.le ht).trans_lt (half_lt_self hε)
  have br (z) (hz : z ∈ narrow ⁻¹' U) : RegularAt (b ∘ narrow) z :=
    (show RegularAt b (narrow z) from ⟨bs.contDiffAt,hz.1.2⟩).comp (nr z)
  obtain ⟨c,sc,ec,ic⟩ := regularChart (b ∘ narrow) _ (hU.preimage ns.continuous)
    (fun x hx y hy he => ni (hw hx.1.1 hy.1.1 he)) br
  choose J hJ using fun i => cuff_knot F hi i fun p hp => ⟨hs.contDiffAt,hr p hp⟩
  refine ⟨⟨c,sc ▸ sub,ec ▸ (bs.comp ns).contDiffOn,ic,?_,J,?_⟩,?_⟩
  · apply disjoint_left.mpr
    rintro y ⟨z,hz,rfl⟩
    rw [ec]
    exact (sub hz).2
  · intro i
    rw [hJ, image_image, ec]
    apply image_congr
    intro u _
    rw [collarPoint_zero]
    simpa only [narrow,comp_apply,mul_zero] using zero (cuffPlane i u)
  · intro p _
    change c (p,0) = F p
    rw [ec]
    simpa only [narrow,comp_apply,mul_zero] using zero p


open Submission.Lib.MarkedHandles (redCircle compIsotopy)

theorem squareCuff_base (i : Fin 3) : CuffMotion.squareCuff i ⊆ base := by
  intro p hp
  have h := CuffMotion.squareCuff_in_block i hp
  exact ⟨h.1,h.2.1,h.2.2.1⟩

/-- Pull a sheet back along the prescribed smooth motion of red. One composition of
ambient isotopies then recovers all four original marked subsets. -/
theorem marking_of_square_sheet (Ω : AmbientIsotopy) (C : Fin 3 → Set R3)
    (F : Plane → R3) (A : TopAmbientIsotopy)
    (hs : ContDiff ℝ ∞ F) (hi : InjOn F base) (hr : ∀ p ∈ base, Injective (fderiv ℝ F p))
    (hdis : Disjoint (F '' base) (Ω.H 1 '' redCircle))
    (fixes : A.H 1 '' (Ω.H 1 '' redCircle) = Ω.H 1 '' redCircle)
    (hc : ∀ i, A.H 1 '' (F '' CuffMotion.squareCuff i) = C i) :
    ∃ (P : Chart) (Φ : TopAmbientIsotopy), Φ.H 1 '' redCircle = Ω.H 1 '' redCircle ∧
      ∀ i, Φ.H 1 '' range (P.knot i).curve = C i := by
  let B : TopAmbientIsotopy := {
    H := Ω.H, Hinv := Ω.Hinv
    inv_left := Ω.inv_left, inv_right := Ω.inv_right, start := Ω.start
    continuous := Ω.smooth.continuous, continuous_inv := Ω.smooth_inv.continuous }
  have left : LeftInverse (Ω.H 1) (Ω.Hinv 1) := Ω.inv_right 1
  have atOne : ContDiff ℝ ∞ (fun x : R3 => ((1 : ℝ),x)) := by fun_prop
  have invs : ContDiff ℝ ∞ (Ω.Hinv 1) := Ω.smooth_inv.comp atOne
  have fwds : ContDiff ℝ ∞ (Ω.H 1) := Ω.smooth.comp atOne
  have rr (x : R3) := regularAt_of_leftInverse invs.contDiffAt
    (fwds.differentiable (by simp) (Ω.Hinv 1 x)) (Eventually.of_forall left)
  let G := Ω.Hinv 1 ∘ F
  have clear : Disjoint (G '' base) redCircle := by
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ h
    exact disjoint_left.mp hdis (mem_image_of_mem F hp) ⟨_,h,left _⟩
  obtain ⟨P,hP⟩ := chart_of_sheet G (invs.comp hs) (left.injective.comp_injOn hi)
    (fun p hp => ((rr (F p)).comp (show RegularAt F p from ⟨hs.contDiffAt,hr p hp⟩)).inj) clear
  obtain ⟨J,redJ,markJ⟩ := CuffMotion.mark_square_cuffs P
  refine ⟨P,compIsotopy A (compIsotopy B J),?_,fun i => ?_⟩
  · change (A.H 1 ∘ Ω.H 1 ∘ J.H 1) '' redCircle = _
    rwa [image_comp,image_comp,(redJ 1).image_eq_self]
  · change (A.H 1 ∘ Ω.H 1 ∘ J.H 1) '' _ = _
    rw [image_comp,image_comp,markJ,(hP.mono (squareCuff_base i)).image_eq]
    have e (S : Set Plane) : Ω.H 1 '' (G '' S) = F '' S := by
      rw [image_image]
      exact image_congr fun _ _ => left _
    rw [e,hc]

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
