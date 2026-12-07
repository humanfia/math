import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Fiber
import Submission.Obl.Piccirillo__compressZeroFramingInCollar.Tube

namespace Submission.Obl.Piccirillo__compressZeroFramingInCollar

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MeridianModels
open Submission.Lib.MarkedHandles (tubeImage)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff Topology

noncomputable section

/-- The extension of a change of normal coordinates to the ambient floor. -/
private structure FloorMap (t : Tube) (A : ℝ × Plane → Plane) where
  map : FourSpace → FourSpace
  smooth : ContDiff ℝ ∞ map
  height : ∀ a, (map a).2 = a.2
  outside : ∀ a, a.1 ∉ tubeImage t → map a = a
  onTube : ∀ p ∈ tubeDomain, ∀ h, map (t p,h) = (t (p.1,A (h,p.2)),h)

private theorem lift_fiber_map {K : Knot} {t : Tube} (ht : IsZeroFraming K t)
    (A : ℝ × Plane → Plane) (hs : ContDiff ℝ ∞ A)
    (inside : ∀ h v, radius v < 2 → radius (A (h,v)) < 2)
    (far : ∀ h v, 3/2 ≤ radius v → A (h,v) = v) :
    Nonempty (FloorMap t A) := by
  classical
  obtain ⟨ho,q,qs,qt⟩ := tube_coordinates ht
  let V := t '' tubeDomain
  let params (a : FourSpace) : Params := ((q a.1).1,A (a.2,(q a.1).2))
  let W (a : FourSpace) : FourSpace := ((attach t (params a)).1,a.2)
  let F (a : FourSpace) := if a.1 ∈ V then W a else a
  have onTube (p : Params) (hp : p ∈ tubeDomain) (h : ℝ) :
      F (t p,h) = (t (p.1,A (h,p.2)),h) := by
    have hx : t p ∈ V := mem_image_of_mem t hp
    simp only [F,ite_eq_left hx,W,params, qt hp,attach_unit t hp.1]
  have outside (a : FourSpace) (hx : a.1 ∉ tubeImage t) : F a = a := by
    rcases a with ⟨x,h⟩
    by_cases hv : x ∈ V
    · obtain ⟨p,hp,rfl⟩ := hv
      have hr : 3/2 ≤ radius p.2 :=
        le_of_not_ge (fun e => hx ⟨p,⟨hp.1,e⟩,rfl⟩)
      rw [onTube p hp, far _ _ hr]
    · simp [F,hv]
  refine ⟨⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, outside, onTube⟩⟩
  · rintro ⟨x,h⟩
    by_cases hx : x ∈ V
    · obtain ⟨p,hp,rfl⟩ := hx
      have hv : t p ∈ V := mem_image_of_mem t hp
      have hq : ContDiffAt ℝ ∞ (fun a : FourSpace => q a.1) (t p,h) :=
        (qs _ hv).comp (t p,h) contDiffAt_fst
      have sm : ContDiffAt ℝ ∞ params (t p,h) :=
        hq.fst.prodMk (hs.contDiffAt.comp _ (contDiffAt_snd.prodMk hq.snd))
      have hm : params (t p,h) ∈ collar := by
        simp only [params,qt hp]
        exact tubeDomain_subset ⟨hp.1,inside _ _ hp.2⟩
      have sw : ContDiffAt ℝ ∞ W (t p,h) :=
        ((ht.1.contDiffAt (collar_open.mem_nhds hm)).comp _ sm).fst.prodMk contDiffAt_snd
      apply sw.congr_of_eventuallyEq
      filter_upwards [(ho.preimage (continuous_fst (X := R3) (Y := ℝ))).mem_nhds hv] with b hb
      exact ite_eq_left hb
    · apply (contDiffAt_id (𝕜 := ℝ) (n := ∞)).congr_of_eventuallyEq
      have hn : x ∈ (tubeImage t)ᶜ := fun e => hx (tubeImage_subset t e)
      filter_upwards [((tubeImage_closed ht).isOpen_compl.preimage
        (continuous_fst (X := R3) (Y := ℝ))).mem_nhds hn] with b hb
      exact outside b hb
  · intro a
    by_cases h : a.1 ∈ V <;> simp [F,W,h]

private theorem floor_leftInverse {t : Tube} {A B : ℝ × Plane → Plane}
    (F : FloorMap t A) (G : FloorMap t B)
    (inside : ∀ h v, radius v < 2 → radius (A (h,v)) < 2)
    (undo : ∀ h v, B (h,A (h,v)) = v) : LeftInverse G.map F.map := by
  rintro ⟨x,h⟩
  by_cases hx : x ∈ t '' tubeDomain
  · obtain ⟨p,hp,rfl⟩ := hx
    have newMem : (p.1, A (h,p.2)) ∈ tubeDomain := ⟨hp.1, inside _ _ hp.2⟩
    rw [F.onTube p hp, G.onTube _ newMem]
    simp only [undo]
  · have hx' : x ∉ tubeImage t := fun e => hx (tubeImage_subset t e)
    rw [F.outside _ hx', G.outside _ hx']

/-- Extend the radial diffeomorphism and its inverse in the tube coordinates
at every height. Both extensions agree with the identity off the closed tube. -/
theorem compression_exists {K : Knot} {t : Tube} (ht : IsZeroFraming K t)
    {k : ℝ} (hk : k ∈ Ioc 0 1) : Nonempty (Compression t k) := by
  obtain ⟨M⟩ := fiberChange_exists hk
  have farG (h : ℝ) (v : Plane) (hv : 3/2 ≤ radius v) : M.g (h,v) = v := by
    simpa only [M.far h v hv] using M.left_inv h v
  have inside {A B : ℝ × Plane → Plane} (undo : ∀ h v, B (h,A (h,v)) = v)
      (far : ∀ h v, 3/2 ≤ radius v → B (h,v) = v)
      (h : ℝ) (v : Plane) (hv : radius v < 2) : radius (A (h,v)) < 2 := by
    by_contra! hn
    have eq := far h (A (h,v)) (by linarith)
    rw [undo] at eq
    exact hn.not_gt (eq ▸ hv)
  have fi := inside M.left_inv farG
  have gi := inside M.right_inv M.far
  obtain ⟨F⟩ := lift_fiber_map ht M.f M.smooth_f fi M.far
  obtain ⟨G⟩ := lift_fiber_map ht M.g M.smooth_g gi farG
  let e : FourSpace ≃ₜ FourSpace := {
    toFun := F.map, invFun := G.map
    left_inv := floor_leftInverse F G fi M.left_inv
    right_inv := floor_leftInverse G F gi M.right_inv
    continuous_toFun := F.smooth.continuous
    continuous_invFun := G.smooth.continuous }
  refine ⟨⟨e,F.smooth,G.smooth,F.height,?_,F.outside,?_⟩⟩
  · rintro ⟨x,h⟩ hh
    change F.map (x,h) = (x,h)
    by_cases hx : x ∈ t '' tubeDomain
    · obtain ⟨p,hp,rfl⟩ := hx
      rw [F.onTube p hp, M.deep _ _ hh]
    · exact F.outside _ (fun e => hx (tubeImage_subset t e))
  · intro p hp
    have hu : direction p.1 ∈ circle1 := direction_mem (lt_trans (by norm_num) hp.2)
    have hm : (direction p.1,p.2) ∈ tubeDomain := ⟨hu,hp.1.2.trans (by norm_num : (1 : ℝ) < 2)⟩
    change F.map (t (direction p.1,p.2),1-radius p.1) = (t (direction p.1,k • p.2),1-radius p.1)
    rw [F.onTube _ hm, M.inner _ _ (by linarith [hp.1.1]) hp.1.2.le]

end
end Submission.Obl.Piccirillo__compressZeroFramingInCollar
