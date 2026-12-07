import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalPair
import Submission.Obl.Surgery__localizedTetrahedronTori.Monodromy

/-! Compact isotopies of the actual horizontal and vertical return maps
of the four-site raw pair system, and the smooth free clutch of its cut
cylinder. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalDecks

open PhysicalSurgerySystem PhysicalKernels PhysicalKernels.Selection
open Submission.Lib.TetrahedronIntegral Set
open scoped Manifold ContDiff

noncomputable section

variable (S : System)

private def path (i : Fin 4) (t : ℝ) : E ≃ₘ[ℝ] E :=
  let e := chart S.stationary S.moving S.disk i
  (e.symm.trans (S.moving.path (0,0,t))).trans e

def isotopy (i : Fin 4) (hi : 1 < i.val) : MonodromyIsotopy (deck S i) where
  path := path S i
  smooth := by
    let e := chart S.stationary S.moving S.disk i
    exact e.contDiff.comp (S.moving.smooth_path.comp (f := fun z : ℝ × E ↦ ((0,0,z.1),e.symm z.2))
      ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).prodMk (e.symm.contDiff.comp contDiff_snd)))
  smooth_inv := by
    let e := chart S.stationary S.moving S.disk i
    exact e.contDiff.comp (S.moving.smooth_path_inv.comp (f := fun z : ℝ × E ↦ ((0,0,z.1),e.symm z.2))
      ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_fst)).prodMk (e.symm.contDiff.comp contDiff_snd)))
  start := by
    let e := chart S.stationary S.moving S.disk i
    ext1 y
    change e (S.moving.path (0,0,0) (e.symm y)) = y
    rw [S.moving.path_start,e.apply_symm_apply]
  finish := rfl
  collar := by
    let e := chart S.stationary S.moving S.disk i
    refine ⟨1/2,by norm_num,fun t _ y hy ↦ ?_⟩
    have h : e.symm y ∉ S.moving.carrier := by
      intro h
      have h' : e.symm y ∈ track S.stationary S.staticFamily S.moving i := by
        simpa only [track,not_le.mpr hi,ite_false] using h
      have h'' : ‖e (e.symm y)‖ < 1/2 := S.collar i _ h'
      rw [e.apply_symm_apply] at h''
      exact lt_asymm hy h''
    change e (S.moving.path _ (e.symm y)) = y
    rw [S.moving.path_supported _ h,e.apply_symm_apply]

theorem fixed {i : Fin 4} (hi : 1 < i.val) {y : E} (hy : y ∉ S.disk.room i) : deck S i y = y := by
  let e := chart S.stationary S.moving S.disk i
  have h : e.symm y ∉ S.moving.body := by
    intro h
    apply hy
    rw [← image_body S.stationary S.staticFamily S.moving S.disk i]
    refine ⟨e.symm y,?_,e.apply_symm_apply _⟩
    simpa only [original,not_le.mpr hi,ite_false] using h
  have h' := (S.moving.pair_finish (e.symm y,e.symm y)).symm.trans
    (S.moving.pair_fixed_off_body h h 1)
  exact (congrArg e (congrArg Prod.fst h')).trans (e.apply_symm_apply y)

theorem commute : Function.Commute (deck S 2) (deck S 3) := by
  have hd := S.disk.rooms_disjoint 2 3 (by decide)
  have h : Equiv.Perm.Disjoint (deck S 2).toEquiv (deck S 3).toEquiv := by
    intro x
    by_cases hx : x ∈ S.disk.room 2
    · exact Or.inr (fixed S (i := 3) (by decide) (disjoint_left.mp hd hx))
    · exact Or.inl (fixed S (i := 2) (by decide) hx)
  exact fun x ↦ DFunLike.congr_fun h.commute.eq x

/-- The raw top face is the bottom face evaluated at the forward deck.
Thus a cylinder coordinate moving upwards uses the inverse return. -/
def inverseIsotopy (i : Fin 4) (hi : 1 < i.val) : MonodromyIsotopy (deck S i).symm where
  path t := ((isotopy S i hi).path t).symm
  smooth := (isotopy S i hi).smooth_inv
  smooth_inv := (isotopy S i hi).smooth
  start := by rw [(isotopy S i hi).start]; rfl
  finish := by rw [(isotopy S i hi).finish]
  collar := by
    obtain ⟨r,hr,h⟩ := (isotopy S i hi).collar
    exact ⟨r,hr,fun t ht x hx ↦ ((isotopy S i hi).path t).symm_apply_eq.mpr (h t ht x hx).symm⟩

theorem commute_inverse : Function.Commute (deck S 2) (deck S 3).symm := by
  intro x
  symm
  apply (deck S 3).symm_apply_eq.mpr
  exact (congrArg (deck S 2) ((deck S 3).apply_symm_apply x)).symm.trans
    (commute S ((deck S 3).symm x))

def clutch (t : ℝ) := (inverseIsotopy S 3 (by decide)).clutch (deck S 2) t

theorem periodic : Function.Periodic (clutch S) 1 :=
  (inverseIsotopy S 3 (by decide)).periodic_clutch (deck S 2) (commute_inverse S)

theorem smooth : ContDiff ℝ ∞ (fun z : ℝ × E ↦ clutch S z.1 z.2) :=
  (inverseIsotopy S 3 (by decide)).smooth_clutch (deck S 2)

end
end Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalDecks
