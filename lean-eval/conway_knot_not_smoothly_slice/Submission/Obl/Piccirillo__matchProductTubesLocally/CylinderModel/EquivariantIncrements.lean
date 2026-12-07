-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/CylinderModel/EquivariantIncrements.lean.
-- Adapted from this LOT tree, o014/x0025 at 8c24416, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/EquivariantIncrements.lean.
import Submission.Obl.Piccirillo__nestedBallAnnulusChart.Wrap

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization

open Set Filter Function Topology
open Submission.Obl.Piccirillo__nestedBallAnnulusChart

/-! The periodic good-slice argument is adapted from o039,
`Piccirillo__nestedBallAnnulusChart/Periodic.lean`. Here the prescribed
motion already commutes with longitudinal deck translations. Only its two
transverse directions are wrapped, so the full longitude is retained. -/

private def Good (ε : ℝ) (a : Family) (p : Q) : Prop :=
  ContinuousAt a.f p ∧ ContinuousAt a.g p ∧ a.g (a.f p) = p ∧ a.f (a.g p) = p ∧
  ‖(a.f p).2 - p.2‖ < ε

private theorem good_near {ε : ℝ} (pos : 0 < ε) (a : Family) (ha : a.Based) (x : E) :
    ∀ᶠ p in 𝓝 (0,x), Good ε a p := by
  have hc := a.continuousAt_f (p := (0,x)) rfl
  have hh : ∀ᶠ p : Q in 𝓝 (0,x), ‖(a.f p).2 - p.2‖ < ε :=
    ((continuous_snd.continuousAt.comp hc).sub continuous_snd.continuousAt).norm.eventually_lt
      continuousAt_const (by simpa [ha x] using pos)
  exact (a.eventually_continuousAt rfl).and ((a.symm.eventually_continuousAt rfl).and
    ((a.inv_eventually rfl).and ((a.symm.inv_eventually rfl).and hh)))

private theorem continuousAt_shift {f : Q → Q} {i : Fin 3} (hf : Along f i) (n : ℤ)
    {p : Q} (hp : ContinuousAt f p) : ContinuousAt f (shift i n p) := by
  let T := shiftHomeo i n
  have h1 : ContinuousAt f (T.symm (T p)) := by simpa using hp
  have he : f = T ∘ f ∘ T.symm := by
    funext q
    change f q = shift i n (f (shift i (-n) q))
    rw [hf, shift_add, add_neg_cancel, shift_zero]
  exact he ▸ (T.continuous.continuousAt.comp (h1.comp T.symm.continuous.continuousAt) :
    ContinuousAt (T ∘ f ∘ T.symm) (T p))

private theorem good_shift {ε : ℝ} {a : Family} {i : Fin 3} (h : a.PeriodicIn i) (n : ℤ)
    {p : Q} (hp : Good ε a p) : Good ε a (shift i n p) := by
  refine ⟨continuousAt_shift h.1 n hp.1, continuousAt_shift h.2 n hp.2.1, ?_, ?_, ?_⟩
  · rw [h.1, h.2, hp.2.2.1]
  · rw [h.2, h.1, hp.2.2.2.1]
  · rw [h.1]
    simpa only [shift, add_sub_add_right_eq_sub] using hp.2.2.2.2

private theorem good_everywhere {ε : ℝ} {a : Family} (hp : ∀ i, a.PeriodicIn i) {t : ℝ}
    (h : ∀ x ∈ Icc (0:E) (fun _ => 1), Good ε a (t,x)) (x : E) : Good ε a (t,x) := by
  let m (i : Fin 3) := ⌊x i⌋
  let p := shift 0 (-(m 0)) (shift 1 (-(m 1)) (shift 2 (-(m 2)) (t,x)))
  have hn (i : Fin 3) : 0 ≤ x i + (-(m i) : ℤ) ∧ x i + (-(m i) : ℤ) ≤ 1 := by
    simp only [Int.cast_neg, m]
    constructor <;> linarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
  have hh (i : Fin 3) : p.2 i = x i + (-(m i) : ℤ) := by
    fin_cases i <;> simp [p, shift]
  have hh' := h p.2 ⟨fun i => (hh i).symm ▸ (hn i).1, fun i => (hh i).symm ▸ (hn i).2⟩
  change Good ε a p at hh'
  simpa only [p, shift_add, add_neg_cancel, shift_zero] using
    good_shift (hp 2) (m 2) (good_shift (hp 1) (m 1) (good_shift (hp 0) (m 0) hh'))


private theorem periodic_slice {v : Q → Q} (hv : Along v 0) (n : ℤ) (t : ℝ) (x : E) :
    (v (t,x+Pi.single 0 (n:ℝ))).2 = (v (t,x)).2 + Pi.single 0 (n:ℝ) :=
  congrArg Prod.snd (hv n (t,x))

/-- Extend a small increment across a whole longitude with any prescribed
displacement bound. The extension commutes with every longitudinal deck
translation. -/
theorem equivariant_small_increment (a : Family) (ha : a.Based) (long : a.PeriodicIn 0)
    {K : Set E} (hK : IsCompact K) (inside : ∀ x ∈ K, x 1 ∈ Ico (0:ℝ) (1/4) ∧ x 2 ∈ Ico (0:ℝ) (1/4))
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ e : E ≃ₜ E, (∀ x, ‖e x-x‖ ≤ ε) ∧
      (∀ (n : ℤ) (x : E), e (x+Pi.single 0 (n:ℝ)) = e x + Pi.single 0 (n:ℝ)) ∧
      ∀ x ∈ K, e x = (a.f (t,x)).2 := by
  classical
  let c := wrap a ha 1
  have hc : c.Based := wrap_based ha 1
  let b := wrap c hc 2
  have hb : b.Based := wrap_based hc 2
  have hp (i : Fin 3) : b.PeriodicIn i := by
    fin_cases i
    · exact wrap_preserves_period hc (by decide : (2:Fin 3) ≠ 0)
        (wrap_preserves_period ha (by decide : (1:Fin 3) ≠ 0) long)
    · exact wrap_preserves_period hc (by decide : (2:Fin 3) ≠ 1) (wrap_periodic ha 1)
    · exact wrap_periodic hc 2
  have hba (x : E) (hx : x ∈ K) : b.f =ᶠ[𝓝 (0,x)] a.f :=
    (wrap_agrees hc 2 x (inside x hx).2).trans (wrap_agrees ha 1 x (inside x hx).1)
  have hs : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Icc (0:E) (fun _ => 1), Good ε b (t,x) := (isCompact_Icc (a := (0:E)) (b := fun _ => (1:ℝ))).eventually_forall_of_forall_eventually
    (fun x _ => good_near pos b hb x)
  have hk : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, b.f (t,x) = a.f (t,x) := hK.eventually_forall_of_forall_eventually (fun x hx => hba x hx)
  filter_upwards [hs,hk] with t ht htK
  have H := good_everywhere hp ht
  let e : E ≃ₜ E := {
    toFun := fun x => (b.f (t,x)).2
    invFun := fun x => (b.g (t,x)).2
    left_inv x := by
      have he := congrArg Prod.snd (H x).2.2.1
      change (b.g (t,(b.f (t,x)).2)).2 = x
      rwa [show (t,(b.f (t,x)).2) = b.f (t,x) by apply Prod.ext <;> simp [b.time_f]]
    right_inv x := by
      have he := congrArg Prod.snd (H x).2.2.2.1
      change (b.f (t,(b.g (t,x)).2)).2 = x
      rwa [show (t,(b.g (t,x)).2) = b.g (t,x) by apply Prod.ext <;> simp [b.time_g]]
    continuous_toFun := continuous_iff_continuousAt.mpr fun x =>
      continuous_snd.continuousAt.comp ((H x).1.comp (continuousAt_const.prodMk continuousAt_id))
    continuous_invFun := continuous_iff_continuousAt.mpr fun x =>
      continuous_snd.continuousAt.comp ((H x).2.1.comp (continuousAt_const.prodMk continuousAt_id)) }
  have ed (x : E) : e x = (b.f (t,x)).2 := rfl
  refine ⟨e,fun x => (H x).2.2.2.2.le,fun n x => ?_,fun x hx => congrArg Prod.snd (htK x hx)⟩
  rw [ed,ed]
  exact periodic_slice (hp 0).1 n t x

end Submission.Obl.Piccirillo__matchProductTubesLocally.CylinderModel.CylinderLocalization
