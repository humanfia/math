import Submission.Lib.SliceHandle
import Mathlib.Analysis.Calculus.LocalExtr.Basic

-- Adapted from: here:root
-- x0001, EmbeddedFamily.lean and SliceDisk.lean at c30e376.
-- The parameter in eventually_embedded_slices may be any finite-dimensional space.

namespace Submission.Lib.TransverseDisks

open LeanEval.KnotTheory Submission.Lib.KnotTrace Submission.Lib.SliceHandle

open Set Function Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Projecting back onto the tangent space reduces a full-rank map to the inverse function theorem. -/
private theorem injOn_nhds_of_immersion [CompleteSpace E] [FiniteDimensional ℝ F]
    {f : E → F} {p : E} (hs : ContDiffAt ℝ 1 f p) (hi : Injective (fderiv ℝ f p)) :
    ∃ U ∈ 𝓝 p, InjOn f U := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  have hs' : ContDiffAt ℝ 1 (L ∘ f) p := L.contDiff.contDiffAt.comp p hs
  have hd : HasFDerivAt (L ∘ f) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p :=
    (L.hasFDerivAt.comp p (hs.differentiableAt one_ne_zero).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext hL)
  let homeo := hs'.toOpenPartialHomeomorph _ hd one_ne_zero
  exact ⟨homeo.source, homeo.open_source.mem_nhds (hs'.mem_toOpenPartialHomeomorph_source hd
    one_ne_zero), (show InjOn (L ∘ f) homeo.source from homeo.injOn).of_comp⟩

section Family

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

private theorem total_deriv_inj_iff {f : A × E → F} {a : A} {p : E}
    (hf : DifferentiableAt ℝ f (a,p)) :
    Injective (fderiv ℝ (fun z : A × E => (z.1, f z)) (a,p)) ↔
    Injective (fderiv ℝ (fun x : E => f (a,x)) p) := by
  let d := fderiv ℝ f (a,p)
  rw [(hasFDerivAt_fst.prodMk hf.hasFDerivAt).fderiv,
    show fderiv ℝ (fun x : E => f (a,x)) p = _ from
      (hf.hasFDerivAt.comp p (hasFDerivAt_prodMk_right a p)).fderiv]
  change Injective (fun w : A × E => (w.1, d w)) ↔ Injective (fun w : E => d (0,w))
  constructor
  · intro h x y he
    exact congrArg Prod.snd (@h (0,x) (0,y) (Prod.ext rfl he))
  · rintro h ⟨r, x⟩ ⟨s, y⟩ he
    obtain ⟨hrs, hd⟩ := Prod.mk.inj he
    dsimp only at hrs
    subst s
    congr 1
    apply h
    have hsub := congrArg (fun v => v - d (r,0)) hd
    simpa only [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero] using hsub

/-- Injectivity and immersion persist on a compact domain for small smooth perturbations. -/
theorem eventually_embedded_slices [FiniteDimensional ℝ A] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Set E} (hc : IsCompact K) (f : A × E → F) (hf : ContDiff ℝ 1 f)
    (hi : InjOn (fun p => f (0,p)) K)
    (hd : ∀ p ∈ K, Injective (fderiv ℝ (fun x => f (0,x)) p)) :
    ∀ᶠ a in 𝓝 (0 : A), InjOn (fun p => f (a,p)) K ∧
      ∀ p ∈ K, Injective (fderiv ℝ (fun x => f (a,x)) p) := by
  let T (z : A × E) := (z.1, f z)
  have hs : ContDiff ℝ 1 T := contDiff_fst.prodMk hf
  have hdiff (z : A × E) := hf.differentiable one_ne_zero z
  have ht : InjOn T ({0} ×ˢ K) := by
    rintro ⟨a,x⟩ ⟨rfl, hx⟩ ⟨b,y⟩ ⟨rfl, hy⟩ he
    exact Prod.ext rfl (hi hx hy (congrArg Prod.snd he))
  have hdt {p} (hp : p ∈ K) : Injective (fderiv ℝ T (0,p)) :=
    (total_deriv_inj_iff (hdiff (0,p))).mpr (hd p hp)
  let : CompleteSpace A := FiniteDimensional.completeSpace ℝ A
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨W, hW, hsub, hWi⟩ := ht.exists_isOpen_superset (isCompact_singleton.prod hc)
    (fun _ _ => hs.continuous.continuousAt) (by
      rintro ⟨a,x⟩ ⟨rfl,hx⟩
      exact injOn_nhds_of_immersion hs.contDiffAt (hdt hx))
  have hdn : IsOpen {z : A × E | Injective (fderiv ℝ T z)} :=
    ContinuousLinearMap.isOpen_injective.preimage (hs.continuous_fderiv one_ne_zero)
  obtain ⟨U, V, hU, _, h0, hK, hUV⟩ := generalized_tube_lemma isCompact_singleton hc (hW.inter hdn)
    (show {0} ×ˢ K ⊆ _ from by
      rintro ⟨a,x⟩ ⟨rfl,hx⟩
      exact ⟨hsub ⟨rfl,hx⟩, hdt hx⟩)
  filter_upwards [hU.mem_nhds (h0 rfl)] with a ha
  constructor
  · intro x hx y hy heq
    have hh : T (a,x) = T (a,y) := Prod.ext rfl heq
    exact congrArg Prod.snd (hWi (hUV ⟨ha, hK hx⟩).1 (hUV ⟨ha, hK hy⟩).1 hh)
  · exact fun x hx => (total_deriv_inj_iff (hdiff (a,x))).mp (hUV ⟨ha, hK hx⟩).2

end Family

private def radialMargin (p : ℝ × ℝ) : ℝ := 1 - (p.1^2 + p.2^2)

private theorem margin_deriv {p : ℝ × ℝ} (hp : p ∈ circle1) :
    fderiv ℝ radialMargin p p = -2 := by
  have hd := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2 |>.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2))
  rw [show fderiv ℝ radialMargin p = _ from hd.fderiv]
  simp
  change p.1^2 + p.2^2 = 1 at hp
  linarith

private theorem height_outward_nonpos {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ circle1)
    (hd : DifferentiableAt ℝ h p) (hmin : IsMinOn h disk2 p) :
    fderiv ℝ h p p ≤ 0 := by
  have hs : segment ℝ p 0 ⊆ disk2 := by
    rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    rw [smul_zero, add_zero]
    change (a*p.1)^2 + (a*p.2)^2 ≤ 1
    rw [mul_pow, mul_pow, ← mul_add, (show p.1^2 + p.2^2 = 1 from hp), mul_one]
    exact pow_le_one₀ ha (by linarith)
  simpa using hmin.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset hs)

/-- A small positive multiple of the radial margin in the height coordinate
makes the disk transverse without changing its boundary. -/
theorem exists_transverse_slice_disk {J : Knot} (hJ : J.SmoothlySlice) :
    Nonempty (TransverseSliceDisk J) := by
  obtain ⟨D, hs, hi, hn, hz, hd, hbd⟩ := hJ
  let f (q : ℝ × (ℝ × ℝ)) := ((D q.2).1, (D q.2).2 + q.1 * radialMargin q.2)
  have hmargin : ContDiff ℝ (⊤ : ℕ∞) radialMargin := by unfold radialMargin; fun_prop
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by dsimp [f]; fun_prop
  have hf0 : (fun p => f (0,p)) = D := by funext p; simp [f]
  have hsmall := eventually_embedded_slices disk2_compact f (hf.of_le (by decide))
    (hf0 ▸ hi) (hf0 ▸ hd)
  obtain ⟨a, ⟨hinj, himm⟩, (ha : 0 < a)⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ nhdsWithin 0 (Ioi 0))).exists
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun p => f (a,p)) :=
    hf.comp (contDiff_const.prodMk contDiff_id)
  have hpos {p} (hp : p ∈ disk2) : 0 ≤ radialMargin p := sub_nonneg.mpr hp
  refine ⟨⟨_, hsm, hinj, fun p hp => add_nonneg (hn p hp) (mul_nonneg ha.le (hpos hp)),
    ?_, himm, hbd, ?_⟩⟩
  · intro p hp
    change (D p).2 + a * radialMargin p = 0 ↔ p ∈ circle1
    constructor
    · intro he
      exact (hz p hp).mp (by linarith only [hn p hp, mul_nonneg ha.le (hpos hp), he])
    · intro hc
      rw [(hz p hp).mpr hc, radialMargin, (show p.1^2+p.2^2 = 1 from hc)]
      ring
  · intro p hp
    let h := fun q => (D q).2
    have hdif : DifferentiableAt ℝ h p := (hs.snd.differentiable (by decide)) p
    have hmin : IsMinOn h disk2 p := fun q hq => by
      change (D p).2 ≤ (D q).2
      rw [(hz p (le_of_eq hp)).mpr hp]
      exact hn q hq
    have hneg := height_outward_nonpos hp hdif hmin
    have hdr := hdif.hasFDerivAt.add
      (((hmargin.differentiable (by decide)) p).hasFDerivAt.const_mul a)
    rw [show fderiv ℝ (fun q => (f (a,q)).2) p = _ from hdr.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      margin_deriv hp]
    linarith

end Submission.Lib.TransverseDisks
