-- Adapted from: here:o050
import Submission.Lib.KirbyStage

namespace Submission.Lib.KirbyReparam

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace
open Submission.Lib.MarkedHandles hiding Plane
open Submission.Lib.PantsBlock (Tube Charts)
open Submission.Lib.KirbyStage (HandleDomain CollarMove charts_iff_of_collarMove)

noncomputable section

private theorem precomp_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (e : E ≃L[ℝ] E) (hd : ∀ x, x ∈ D ↔ e x ∈ D)
    (ho : IsOpen D) {f : E → TraceSpace} (hf : IsChartOn D f) :
    IsChartOn D (f ∘ e) := by
  have hm : MapsTo e D D := fun x hx => (hd x).mp hx
  refine ⟨hf.1.comp e.contDiff.contDiffOn hm,
    hf.2.1.comp (e.toHomeomorph.subtype hd).isEmbedding, fun x hx => ?_⟩
  rw [fderiv_comp x ((hf.1.contDiffAt (ho.mem_nhds (hm hx))).differentiableAt (by decide))
    e.differentiableAt, e.fderiv]
  exact (hf.2.2 _ (hm hx)).comp e.injective

/-- Linear reparametrizations of the handles preserve prescribed charts when
they identify the two collar equations. -/
theorem charts_reparam {t v : Bool → Tube} {T : Set TraceSpace}
    (L : Bool → (HandleDomain ≃L[ℝ] HandleDomain))
    (hD : ∀ i p, p ∈ twoHandle ↔ L i p ∈ twoHandle)
    (hO : ∀ i p, p ∈ overlap ↔ L i p ∈ overlap)
    (he : ∀ i, EqOn (attach (v i)) (attach (t i) ∘ L i) overlap)
    (hc : Charts t T) : Charts v T := by
  obtain ⟨b, h, bc, hh, cov, bo, ho, dh, old⟩ := hc
  let k (i : Bool) := h i ∘ L i
  have im (i : Bool) : k i '' twoHandle = h i '' twoHandle := by
    rw [show k i = h i ∘ L i from rfl, image_comp]
    have hsur : twoHandle ⊆ L i '' twoHandle := by
      intro p hp
      exact ⟨(L i).symm p, (hD i _).mpr (by simpa using hp), (L i).apply_symm_apply _⟩
    rw [Subset.antisymm ((mapsTo_iff_image_subset.mp (fun x hx => (hD i x).mp hx))) hsur]
  have hop : IsOpen twoHandle := by
    have hr : Continuous radius := by delta radius; fun_prop
    exact (isOpen_lt (hr.comp continuous_fst) continuous_const).inter
      (isOpen_lt (hr.comp continuous_snd) continuous_const)
  refine ⟨b,k,bc,fun i => precomp_chart (L i) (hD i) hop (hh i), by simpa only [im] using cov,
    bo, fun i => by simpa only [im] using ho i, by simpa only [im] using dh, fun i => ?_⟩
  refine ⟨fun p hp => (he i hp).symm ▸ (old i).1 ((hO i p).mp hp), fun a ha p hp => ?_⟩
  change b a = h i (L i p) ↔ _
  rw [(old i).2 _ ha _ ((hD i p).mp hp), ← hO]
  exact and_congr_right fun hov => by rw [show attach (v i) p = attach (t i) (L i p) from he i hov]

/-- Reverse the first normal coordinate while leaving the angular parameter fixed. -/
def reflectFiber : HandleDomain ≃L[ℝ] HandleDomain :=
  (ContinuousLinearEquiv.refl ℝ Plane).prodCongr
    ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))

theorem reflectFiber_apply (p : HandleDomain) : reflectFiber p = (p.1, (-p.2.1, p.2.2)) := rfl

def reflectedTube (u : Tube) : Tube := u ∘ reflectFiber

private theorem refl_refl (x : HandleDomain) : reflectFiber (reflectFiber x) = x := by
  simp [reflectFiber_apply]

private theorem reflect_radius (z : HandleDomain) : radius (reflectFiber z).2 = radius z.2 := by
  simp [reflectFiber_apply, radius]

theorem tubeImage_reflectedTube (u : Tube) : tubeImage (reflectedTube u) = tubeImage u := by
  let D := circle1 ×ˢ {v : Plane | radius v ≤ 3 / 2}
  have hm : MapsTo reflectFiber D D := fun p hp => ⟨hp.1, (reflect_radius p).le.trans hp.2⟩
  change (u ∘ reflectFiber) '' D = u '' D
  rw [image_comp, Subset.antisymm hm.image_subset (fun p hp => ⟨_,hm hp,refl_refl p⟩)]

def reflectBlue (t : Bool → Tube) : Bool → Tube
  | false => reflectedTube (t false)
  | true => t true

private theorem charts_reflectBlue {t : Bool → Tube} {T : Set TraceSpace} (hc : Charts t T) :
    Charts (reflectBlue t) T := by
  let L (i : Bool) := cond i (ContinuousLinearEquiv.refl ℝ HandleDomain) reflectFiber
  apply charts_reparam L _ _ _ hc
  · intro i p
    cases i
    · change (_ ∧ radius p.2 < 1) ↔ (_ ∧ radius (reflectFiber p).2 < 1)
      rw [reflect_radius]
      rfl
    · rfl
  · intro i p
    cases i
    · change ((_ ∧ radius p.2 < 1) ∧ _) ↔ ((_ ∧ radius (reflectFiber p).2 < 1) ∧ _)
      rw [reflect_radius]
      rfl
    · rfl
  · intro i p _
    cases i <;> rfl

theorem charts_iff_reflectBlue (t : Bool → Tube) (T : Set TraceSpace) :
    Charts t T ↔ Charts (reflectBlue t) T := by
  refine ⟨charts_reflectBlue, fun h => ?_⟩
  have eq : reflectBlue (reflectBlue t) = t := by
    funext i p
    cases i
    · exact congrArg (t false) (refl_refl p)
    · rfl
  exact eq ▸ charts_reflectBlue h

/-- Inner and outer cuffs of PantsBlock use opposite radial fiber directions.
An orientation-preserving collar move can absorb the difference with a reflection
of the new normal disk. -/
theorem charts_iff_of_reflected_move {t t' : Bool → Tube} (hfixed : t' true = t true)
    (h : CollarMove (t true) (t false) (reflectedTube (t' false)))
    (hc : Disjoint (tubeImage (t false)) (tubeImage (t true)))
    (hc' : Disjoint (tubeImage (t' false)) (tubeImage (t' true)))
    (hr : Disjoint (tubeImage (t false)) redCircle)
    (hr' : Disjoint (tubeImage (t' false)) redCircle)
    (T : Set TraceSpace) : Charts t T ↔ Charts t' T := by
  apply Iff.trans _ (charts_iff_reflectBlue t' T).symm
  apply charts_iff_of_collarMove (t' := reflectBlue t') hfixed h hc _ hr _ T
  · simpa only [reflectBlue, tubeImage_reflectedTube] using hc'
  · simpa only [reflectBlue, tubeImage_reflectedTube] using hr'

end
end Submission.Lib.KirbyReparam
