import Submission.Obl.Piccirillo__placeDrillOnMeridianFiber.Motion
import Submission.Lib.KirbyStage

namespace Submission.Obl.Piccirillo__placeDrillOnMeridianFiber

open Set Function LeanEval.KnotTheory Lib.KnotTrace Lib.MeridianModels
open Lib.MarkedHandles (tubeImage floorPoint carved redCircle)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open scoped ContDiff

noncomputable section

private theorem drill_compl (f : Plane → R3) :
    zeroHandle \ (liftDisk f '' drill) =
      zeroHandle \ (((f '' circle1) ×ˢ Ici (-2)) ∪ ((f '' disk2) ×ˢ {(-2:ℝ)})) := by
  have im : liftDisk f '' drill =
      ((f '' circle1) ×ˢ Icc (-2) 0) ∪ ((f '' disk2) ×ˢ {(-2:ℝ)}) :=
    by rw [drill,image_union,prod_image_left f circle1,prod_image_left f disk2]; rfl
  rw [im]
  ext x
  change (x.2 < 0 ∧ ¬ ((x.1 ∈ _ ∧ -2 ≤ x.2 ∧ x.2 ≤ 0) ∨ _)) ↔
    (x.2 < 0 ∧ ¬ ((x.1 ∈ _ ∧ -2 ≤ x.2) ∨ _))
  grind

private theorem image_of_radius {f : Plane → Plane} (fs : Surjective f) {r : ℝ} (hr : 0 < r)
    (eq : ∀ v, radius (f v) = r * radius v) :
    f '' circle1 = {v | radius v = r} ∧ f '' disk2 = {v | radius v ≤ r} := by
  constructor
  · ext v
    obtain ⟨w,rfl⟩ := fs v
    constructor
    · rintro ⟨z,hz,e⟩
      rw [← e]
      change radius (f z) = r
      rw [eq,mem_circle.mp hz,mul_one]
    · intro h
      refine ⟨w,mem_circle.mpr ?_,rfl⟩
      have e : r * radius w = r := (eq w).symm.trans h
      nlinarith
  · ext v
    obtain ⟨w,rfl⟩ := fs v
    constructor
    · rintro ⟨z,hz,e⟩
      rw [← e]
      change radius (f z) ≤ r
      rw [eq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_disk.mp hz) hr.le
    · intro h
      refine ⟨w,mem_disk.mpr ?_,rfl⟩
      have e : r * radius w ≤ r := (eq w).symm ▸ (show radius (f w) ≤ r from h)
      nlinarith

theorem placement_of_moves (q : Bool → Tube) (u : Plane) (Q : Plane →L[ℝ] Plane)
    (qi : Injective Q) (qr : ∀ v, radius (Q v) = radius v)
    (apart : Disjoint (outerTube (q false)) (tubeImage (q true)))
    (clear : ∀ i, Disjoint (tubeImage (q i)) redCircle)
    (move : Moves (tubeImage (q false) ∪ tubeImage (q true)) (floorPoint ∘ Q)
      (fun v => q false (u,(7/4 : ℝ) • v))) : Nonempty (Placement q u) := by
  obtain ⟨e,es,ei,he,fix,em⟩ := move
  let f := floorPoint ∘ Q
  let g (v : Plane) := q false (u,(7/4 : ℝ) • v)
  have hs : zeroHandle \ (liftDisk f '' drill) = carved := by
    have h := image_of_radius (LinearMap.surjective_of_injective (f := Q.toLinearMap) qi)
      (r := 1) zero_lt_one (fun v => by simpa using qr v)
    have c : Q '' circle1 = circle1 := h.1.trans (Set.ext fun _ => mem_circle.symm)
    have d : Q '' disk2 = disk2 := h.2.trans (Set.ext fun _ => mem_disk.symm)
    rw [drill_compl]
    simp only [f,image_comp,c,d,carved,redCircle]
  have ht : zeroHandle \ (liftDisk g '' drill) = fiberCarved (q false) u := by
    let r : ℝ := 7/4
    have hr : 0 < r := by norm_num [r]
    have sur : Surjective (fun v : Plane => r • v) := fun v => ⟨r⁻¹ • v,by simp [smul_smul,hr.ne']⟩
    have h := image_of_radius sur hr (fun v => by rw [radius_smul,abs_of_pos hr])
    have fg : g = (fun w => q false (u,w)) ∘ (fun v => r • v) := rfl
    rw [drill_compl,fg,image_comp,image_comp,h.1,h.2]
    rfl
  have ez : e '' zeroHandle = zeroHandle := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change (e x).2 < 0
      rwa [he]
    · intro hy
      refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
      change (e.symm y).2 < 0
      rwa [← he, e.apply_symm_apply]
  have im : e '' carved = fiberCarved (q false) u := by
    rw [← hs,← ht,image_sdiff e.injective,ez,← image_comp]
    rw [show (e ∘ liftDisk f) '' drill = liftDisk g '' drill from em.image_eq]
  let p := e.toOpenPartialHomeomorphOfImageEq carved Lib.KirbyStage.carved_open _ im
  refine ⟨⟨p,rfl,rfl,es.contDiffOn,ei.contDiffOn,apart,clear,fun i z hz => ?_⟩⟩
  have hz₁ : 1 < radius z.1 := hz.2
  have hz₂ : radius z.1 < 2 := hz.1.1
  have him := Lib.KirbyStage.attach_mem_tubeImage (q i) hz
  apply fix
  exact ⟨by cases i; exact Or.inl him; exact Or.inr him,
    show -1 ≤ 1-radius z.1 ∧ 1-radius z.1 ≤ 0 by constructor <;> linarith⟩

end
end Submission.Obl.Piccirillo__placeDrillOnMeridianFiber
