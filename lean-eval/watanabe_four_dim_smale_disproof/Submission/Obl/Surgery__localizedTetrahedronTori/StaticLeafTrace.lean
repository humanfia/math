import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPair

/-! # The three actual meridians of a switched stationary page

In the smooth switched chart the map attached to an incident edge is
the inverse of its selected filling. On the full physical slab this is
the inverse three-dimensional motion evaluated at the height clock. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.StaticLeafTrace

open PairChoice StaticDeletions StaticDeletions.Family TypeIPush Set Metric Filter Topology Function
open Submission.Lib.StaticSurgeryCoordinates
open scoped Manifold ContDiff unitInterval

noncomputable section

abbrev P := ℝ × TypeIPush.V

/-- Combining the flags of the point in the page with the fixed flags of
the whole other chamber. -/
def combine (a b : ℝ × ℝ) : ℝ × ℝ :=
  (1-(1-a.1)*(1-b.1),1-(1-a.2)*(1-b.2))

theorem combine_comm (a b : ℝ × ℝ) : combine a b = combine b a :=
  Prod.ext (by simp [combine,mul_comm]) (by simp [combine,mul_comm])

theorem protects (c : LeafColor) (a : ℝ × ℝ) (ha : a.1 = 0 ∨ a.2 = 0) :
    c.protects (combine a c.bits).1 (combine a c.bits).2 := by
  cases c
  · simp [LeafColor.protects,combine,LeafColor.bits]
  · simp [LeafColor.protects,combine,LeafColor.bits]
  · simpa [LeafColor.protects,combine,LeafColor.bits] using ha

variable {M : Model} (L : Family M)

/-- Cartesian coordinates before reading the corresponding circle or sphere.
The selector is allowed to depend on the point in the prescribed smooth chart. -/
def undo (f : P → ℝ × ℝ) (c : LeafColor) (z : P) : P :=
  let w := combine (f z) c.bits
  (L.extMap w.1 w.2).symm z

theorem undo_smooth {f : P → ℝ × ℝ} (hf : ContDiff ℝ ∞ f) (c : LeafColor) :
    ContDiff ℝ ∞ (undo L f c) := by
  have h (b : ℝ) (g : P → ℝ) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun x ↦ 1-(1-g x)*(1-b)) :=
    contDiff_const.sub ((contDiff_const.sub hg).mul contDiff_const)
  let g (z : P) : (ℝ × ℝ × ℝ) × P := (( (combine (f z) c.bits).1, (combine (f z) c.bits).2,0),z)
  have hg : ContDiff ℝ ∞ g := ((h c.bits.1 _ hf.fst).prodMk
    ((h c.bits.2 _ hf.snd).prodMk (contDiff_const (c := (0:ℝ))))).prodMk contDiff_id
  unfold undo
  simpa only [Function.comp_def,extDir,ite_true,g,undo] using (L.smooth_extDir true).comp hg

theorem slice (f : P → ℝ × ℝ) (c : LeafColor) {h : ℝ} (hh : h ≤ 1) (x : TypeIPush.V) :
    let w := combine (f (h,x)) c.bits
    undo L f c (h,x) = (h,(L.perm ((ramp w.1:ℝ),(ramp w.2:ℝ),level h)).symm x) := by
  dsimp only
  let w := combine (f (h,x)) c.bits
  change (h,(L.perm ((ramp w.1:ℝ),(ramp w.2:ℝ),level h)).symm (L.ballMotion.perm 1 ((L.ballMotion.perm (level (2-h))).symm x))) = _
  rw [level_right (by linarith : 2/3 ≤ 2-h),Equiv.apply_symm_apply]

theorem bottom (f : P → ℝ × ℝ) (c : LeafColor) {h : ℝ} (hh : h ≤ 1/3) (x : TypeIPush.V) :
    undo L f c (h,x) = (h,x) := by
  rw [slice L f c (by linarith : h ≤ 1),level_left hh]
  exact congrArg (Prod.mk h) ((congrArg (fun p : Equiv.Perm TypeIPush.V ↦ p.symm x) (L.start ..)))

theorem top (f : P → ℝ × ℝ) (c : LeafColor) {h : ℝ} (hh : h ∈ Icc (2/3:ℝ) 1) (x : TypeIPush.V) :
    undo L f c (h,x) = (h,M.push.symm x) := by
  rw [slice L f c hh.2,level_right hh.1]
  exact congrArg (Prod.mk h) ((congrArg (fun p : Equiv.Perm TypeIPush.V ↦ p.symm x) (L.finish ..)))

theorem outer (f : P → ℝ × ℝ) (c : LeafColor) {h : ℝ} (hh : h ≤ 1) {x : TypeIPush.V}
    (hx : M.R - M.r ≤ ‖x‖) : undo L f c (h,x) = (h,x) := by
  rw [slice L f c hh]
  apply congrArg (Prod.mk h)
  apply (L.perm _).symm_apply_eq.mpr
  exact (L.far (ramp _,ramp _,⟨level h,level_mem h⟩) x hx).symm

def wallCollar (M : Model) (c : LeafColor) (x : TypeIPush.V) : Prop :=
  match c with
  | .mark => ‖x‖ ≤ M.r
  | .peg => ‖x.fst-1‖ ≤ 2*M.r
  | .tunnel => ‖x.fst-(-1)‖ ≤ 2*M.r

theorem protected_fix (c : LeafColor) (a b : ℝ) (hz : c.protects a b) (t : I)
    {x : TypeIPush.V} (hx : wallCollar M c x) :
    L.perm ((ramp a:ℝ),(ramp b:ℝ),(t:ℝ)) x = x := by
  cases c with
  | mark =>
    change a = 1 at hz
    subst a; rw [ramp_one]; exact L.mark _ t _ hx
  | peg =>
    change b = 1 at hz
    subst b; rw [ramp_one]; exact L.tunnel true _ t _ hx
  | tunnel =>
    change a = 0 ∨ b = 0 at hz
    rcases hz with rfl | rfl
    · rw [ramp_zero]; exact L.common _ t _ _ (Or.inr rfl) hx
    · rw [ramp_zero]; exact L.tunnel false _ t _ hx

theorem wall (f : P → ℝ × ℝ) (c d : LeafColor) {z : P} (hh : z.1 ≤ 1)
    (hf : f z = d.bits)
    (hx : wallCollar M d z.2) : undo L f c z = z := by
  rcases z with ⟨h,x⟩
  rw [slice L f c hh,hf,combine_comm]
  apply congrArg (Prod.mk h)
  apply (L.perm _).symm_apply_eq.mpr
  exact (protected_fix L d _ _ (protects d c.bits (by cases c <;> simp [LeafColor.bits])) ⟨level h,level_mem h⟩ hx).symm

theorem preserves_body : ∀ z, L.exterior z ∈ L.body ↔ z ∈ L.body := by
  rintro ⟨h,x⟩
  change (h ∈ Icc 0 1 ∧ _ ∈ M.region) ↔ (h ∈ Icc 0 1 ∧ x ∈ M.region)
  apply and_congr_right
  intro hh
  change (if h ≤ 1/2 then Equiv.refl _ else L.ballMotion.perm (level (2-h))) x ∈ M.region ↔ _
  rw [level_right (by linarith [hh.2] : 2/3 ≤ 2-h)]
  split_ifs
  · rfl
  · rw [show L.ballMotion.perm 1 = M.move 1 from L.finish 0 0]
    exact ⟨fun hx ↦ by simpa using M.mapsTo_push_inv (x := M.push x) hx, fun hx ↦ M.mapsTo_push hx⟩

namespace Placed

open PhysicalSurgerySystem PhysicalKernels RawAssembly
open Submission.Lib.TetrahedronIntegral

variable {S : PhysicalSurgerySystem.System} (F : PhysicalKernels.Selection S)

def flags (i : Fin 4) (x : P) := (F.flags i).val (chart S.stationary S.moving S.disk i x)

theorem smooth_flags (i : Fin 4) : ContDiff ℝ ∞ (flags F i) :=
  ((F.flags i).smooth_mark.prodMk (F.flags i).smooth_peg).comp (chart _ _ _ i).contDiff

private theorem read_in (i : Fin 4) (hi : i.val ≤ 1) (x : P) :
    (placed S i).read (chart S.stationary S.moving S.disk i x) =
      chart S.stationary S.moving S.disk i (S.staticFamily.exterior x) := by
  let e := chart S.stationary S.moving S.disk i
  change e ((localKernel S i).read (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  simp only [localKernel,hi,ite_true]
  rfl

theorem flags_wall (i : Fin 4) (hi : i.val ≤ 1) (c : LeafColor) {x : P}
    (hx : x ∈ S.staticFamily.holeDemand c) : flags F i x = c.bits := by
  apply F.demand
  refine ⟨x,?_,rfl⟩
  change x ∈ (localKernel S i).demand c
  simp only [localKernel,hi,ite_true]
  exact hx

/-- The actual separated edge input used by the physical four-room construction.
The source of the inverse motion is the point in the smooth switched coordinates. -/
theorem selected {i : Fin 4} (hi : i.val ≤ 1) (c : LeafColor) (q : Fin 4 → Time)
    {x : P} {y : E} (hx : x ∈ S.staticFamily.body) (hy : y ∈ neighbor S i c) :
    let e := chart S.stationary S.moving S.disk i
    F.rawSystem.point q (e x) y =
      e (if (q i).1 then undo S.staticFamily (flags F i) c (S.staticFamily.exterior x) else x) := by
  dsimp only
  let e := chart S.stationary S.moving S.disk i
  have hx' : e x ∈ F.rawSystem.room i := by
    change e x ∈ e '' (localKernel S i).body
    refine ⟨x,?_,rfl⟩
    simp only [localKernel,hi,ite_true]; exact hx
  rw [F.rawSystem.one_room q i hx']
  let A := placed S i
  let w := (F.flags i).controls (A.read (e x)) (A.read y)
  change e ((localKernel S i).motion w (q i) (e.symm (e x))) = _
  rw [e.symm_apply_apply]
  have hw : w = combine (flags F i (S.staticFamily.exterior x)) c.bits := by
    have sat := F.saturated i c y hy
    change combine ((F.flags i).val (A.read (e x))) ((F.flags i).val (A.read y)) = _
    rw [sat,read_in i hi]
    rfl
  simp only [localKernel,hi,ite_true,static]
  rw [hw]
  split <;> rfl

end Placed

end
end Submission.Obl.Surgery__localizedTetrahedronTori.StaticLeafTrace
