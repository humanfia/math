import Submission.Lib.MeridianModels
import Submission.Lib.CompactChartMotion
import Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.Triangle

namespace Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

open Set Filter Topology Function Metric
open LeanEval.KnotTheory Lib.KnotTrace Lib.MeridianModels
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open Submission.Obl.Piccirillo__existsCollaredSliceDisk (circle_compact mem_disk mem_circle)
open scoped ContDiff NNReal

noncomputable section

/-- Horizontal projection in the standard floor coordinates. -/
abbrev xy := Submission.Obl.Piccirillo__axialMarkingOfPiercedTriangle.horizontal

def drill : Set (Plane × ℝ) :=
  (circle1 ×ˢ Icc (-2) 0) ∪ (disk2 ×ˢ {(-2 : ℝ)})

theorem drill_compact : IsCompact drill :=
  (circle_compact.prod isCompact_Icc).union (Lib.SliceHandle.disk2_compact.prod isCompact_singleton)

theorem drill_disk {p : Plane × ℝ} (hp : p ∈ drill) : p.1 ∈ disk2 := by
  rcases hp with h | h
  · exact (show p.1.1^2 + p.1.2^2 = 1 from h.1).le
  · exact h.1

def liftDisk (f : Plane → R3) (p : Plane × ℝ) : FourSpace := (f p.1, p.2)

/-- A smooth height-preserving motion of the collared disk fixing a closed attaching region. -/
def Moves (A : Set R3) (f g : Plane → R3) : Prop :=
  ∃ e : FourSpace ≃ₜ FourSpace, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
    (∀ x, (e x).2 = x.2) ∧ EqOn e id (A ×ˢ Icc (-1) 0) ∧
    EqOn (e ∘ liftDisk f) (liftDisk g) drill

theorem Moves.trans {A : Set R3} {f g h : Plane → R3} (a : Moves A f g)
    (b : Moves A g h) : Moves A f h := by
  obtain ⟨e,se,si,he,ef,em⟩ := a
  obtain ⟨d,sd,di,hd,df,dm⟩ := b
  exact ⟨e.trans d,sd.comp se,si.comp di,fun x => (hd _).trans (he x),
    fun x hx => (congrArg d (ef hx)).trans (df hx),
    fun x hx => (congrArg d (em hx)).trans (dm hx)⟩

theorem Moves.symm {A : Set R3} {f g : Plane → R3} (a : Moves A f g) :
    Moves A g f := by
  obtain ⟨e,se,si,he,ef,em⟩ := a
  exact ⟨e.symm,si,se,fun x => ((congrArg Prod.snd (e.apply_symm_apply x)).symm.trans
    (he (e.symm x))).symm, fun _ hx => e.symm_apply_eq.mpr (ef hx).symm,
    fun _ hx => e.symm_apply_eq.mpr (em hx).symm⟩

private theorem small_perturbation (v : FourSpace → FourSpace) (sv : ContDiff ℝ ∞ v)
    (dv : ∀ x, ‖fderiv ℝ v x‖ ≤ 1/2) :
    ∃ e : FourSpace ≃ₜ FourSpace, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x + v x := by
  let k : ℝ≥0 := 1 / 2
  have hl : LipschitzWith k v := lipschitzWith_of_nnNorm_fderiv_le (sv.differentiable (by decide))
    (fun x => by change ‖fderiv ℝ v x‖ ≤ (k : ℝ); simpa [k] using dv x)
  obtain ⟨e,he,es,ei⟩ := Lib.CompactChartMotion.smooth_displacement (by norm_num [k] : k < 1) hl sv
  exact ⟨e,es,ei,he⟩

/-- A family of displacements with common compact support and zero initial
slice gives small diffeomorphisms for nearby parameters. -/
private theorem local_perturbation (v : ℝ → FourSpace → FourSpace)
    (sv : ContDiff ℝ ∞ (uncurry v)) {t : ℝ} (ht : v t = 0)
    {L : Set FourSpace} (hL : IsCompact L) (supp : ∀ s, EqOn (v s) 0 Lᶜ) :
    ∀ᶠ s in 𝓝 t, ∃ e : FourSpace ≃ₜ FourSpace, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ x, e x = x + v s x := by
  have joint : ContDiff ℝ ∞ (fun z : ℝ × FourSpace => fderiv ℝ (v z.1) z.2) := by
    apply ContDiff.fderiv (f := fun z x => v z.1 x) (g := Prod.snd) (m := ∞) (n := ∞) _ contDiff_snd (by decide)
    exact sv.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have near : ∀ᶠ s in 𝓝 t, ∀ x ∈ L, ‖fderiv ℝ (v s) x‖ < 1/2 := by
    apply hL.eventually_forall_of_forall_eventually
    intro x _
    apply (joint.continuous.norm.continuousAt (x := (t,x))).eventually_lt continuousAt_const
    simp [ht]
  filter_upwards [near] with s hs
  apply small_perturbation (v s) (sv.comp (contDiff_const.prodMk contDiff_id))
  intro x
  by_cases hx : x ∈ L
  · exact (hs x hx).le
  · have he : v s =ᶠ[𝓝 x] 0 := by
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy using supp s hy
    rw [he.fderiv_eq]
    norm_num

/-- A family of disks whose horizontal projections are coordinate charts can
be moved through a closed attaching region provided its moving rim misses
that region. At cap depth all horizontal directions are available. -/
theorem move_disks {A : Set R3} (hA : IsClosed A) (H : ℝ → Plane → R3)
    (sH : ContDiff ℝ ∞ (uncurry H))
    (charts : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U, IsOpen U ∧ disk2 ⊆ U ∧
      InjOn (xy ∘ H s) U ∧ ∀ v ∈ U, RegularAt (xy ∘ H s) v)
    (avoid : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ circle1, H s v ∉ A) :
    Moves A (H 0) (H 1) := by
  let P (t s : unitInterval) := Moves A (H t) (H s)
  have loc (t : unitInterval) : ∀ᶠ s in 𝓝 t, P t s := by
    let f := xy ∘ H t
    obtain ⟨U,hU,hDU,hi,hr⟩ := charts t t.property
    obtain ⟨op,inv⟩ := inverse_chart hU hi hr
    let g := invFunOn f U
    let B := A ×ˢ Icc (-1 : ℝ) 0
    let V : Set FourSpace := (fun y => xy y.1) ⁻¹' (f '' U) \ B
    have hV : IsOpen V := (op.preimage (xy.continuous.comp continuous_fst)).sdiff (hA.prod isClosed_Icc)
    let K := liftDisk (H t) '' drill
    have hK : IsCompact K := drill_compact.image
      (((sH.comp (contDiff_const.prodMk contDiff_id)).continuous.comp continuous_fst).prodMk continuous_snd)
    have hKV : K ⊆ V := by
      rintro _ ⟨p,hp,rfl⟩
      refine ⟨mem_image_of_mem f (hDU (drill_disk hp)), ?_⟩
      intro hB
      rcases hp with h | h
      · exact avoid t t.property _ h.1 hB.1
      · have h₁ : -1 ≤ p.2 := hB.2.1
        have h₂ : p.2 = -2 := h.2
        linarith
    obtain ⟨L,hL,hKL,hLV⟩ := exists_compact_between hK hV hKV
    obtain ⟨β,hβ,_,sup,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      isOpen_interior hK.isClosed hKL
    have off {y : FourSpace} (hy : y ∉ L) : β y = 0 :=
      notMem_support.mp (fun h => hy (interior_subset (sup ▸ h)))
    let v (s : ℝ) (y : FourSpace) : FourSpace :=
      (β y • (H s (g (xy y.1)) - H t (g (xy y.1))), 0)
    have vs : ContDiff ℝ ∞ (uncurry v) := by
      apply contDiff_iff_contDiffAt.mpr
      rintro ⟨s,y⟩
      by_cases hy : y ∈ L
      · have cg := (inv _ (hLV hy).1).smooth
        have c : ContDiffAt ℝ ∞ (fun z : ℝ × FourSpace => g (xy z.2.1)) (s,y) :=
          cg.comp (s,y) (xy.contDiff.contDiffAt.comp (s,y) contDiffAt_snd.fst)
        exact ((hβ.contDiffAt.comp _ contDiffAt_snd).smul
          ((sH.contDiffAt.comp _ (contDiffAt_fst.prodMk c)).sub
            (sH.contDiffAt.comp _ (contDiffAt_const.prodMk c)))).prodMk contDiffAt_const
      · apply (contDiffAt_const (c := (0 : FourSpace))).congr_of_eventuallyEq
        filter_upwards [(continuous_snd.continuousAt (x := (s,y))).preimage_mem_nhds
          (hL.isClosed.isOpen_compl.mem_nhds hy)] with z hz
        simp [uncurry,v,off hz]
    have atT : v (t : ℝ) = 0 := by ext y <;> simp [v]
    have hv := local_perturbation v vs atT hL (fun s y hy => by simp [v,off hy])
    filter_upwards [continuous_subtype_val.continuousAt (x := t) hv] with s hs
    obtain ⟨e,es,ei,he⟩ := hs
    refine ⟨e,es,ei,fun y => by rw [he]; exact add_zero _,fun y hy => ?_,fun p hp => ?_⟩
    · rw [he]
      have out : y ∉ L := fun h => (hLV h).2 hy
      simp [v,off out]
    · change e (liftDisk (H t) p) = _
      rw [he]
      have b : β (liftDisk (H t) p) = 1 := (one _).mp (mem_image_of_mem _ hp)
      have gi : g (xy (H t p.1)) = p.1 := hi.leftInvOn_invFunOn (hDU (drill_disk hp))
      apply Prod.ext
      · change H t p.1 + β (liftDisk (H t) p) • (H s (g (xy (H t p.1))) - H t (g (xy (H t p.1)))) = H s p.1
        rw [gi,b,one_smul,add_sub_cancel]
      · exact add_zero _
  exact PreconnectedSpace.induction₂' P (fun t => (loc t).mono fun s h => ⟨h,h.symm⟩)
    ⟨fun _ _ _ a b => a.trans b⟩ 0 1

end
end Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
