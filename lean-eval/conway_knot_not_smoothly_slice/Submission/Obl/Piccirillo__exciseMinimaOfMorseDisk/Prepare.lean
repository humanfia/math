import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Shrink
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.MorsePullback
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.Projection
import Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk.RadialMinimum

namespace Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk

open LeanEval.KnotTheory Submission.Lib.KnotTrace
open Set Function Filter
open scoped Topology ContDiff

noncomputable section

/-- Put precisely the critical points with no negative Hessian direction at the hole centers. -/
private theorem center_minima {K : Knot} (D : TransverseSliceDisk K) (M : MorseData (height D)) :
    ∃ (d : ℕ) (A : TransverseSliceDisk K), MorseData (height A) ∧
      minima (height A) = range (@center d) := by
  classical
  have hm : (minima (height D)).Finite := M.finite.subset fun _ hx => hx.1
  let := hm.fintype
  let d := Fintype.card (minima (height D))
  let e : Fin d ≃ minima (height D) := (Fintype.equivFin _).symm
  let a (i : Fin d) : Plane := e i
  have hai : Injective a := Subtype.val_injective.comp e.injective
  have ha (i : Fin d) : a i ∈ openDisk := critical_interior D (e i).property.1
  obtain ⟨f,hf,hc⟩ := match_points (center_injective d) hai center_interior ha
  refine ⟨d,pullDisk D hf,M.pull D.smooth.snd hf, ?_⟩
  ext p
  change p ∈ minima (height D ∘ f) ↔ _
  constructor
  · intro hp
    have hD := (hf.minima_iff D.smooth.snd hp.1.1).mp hp
    let i := e.symm ⟨f p,hD⟩
    have hi : a i = f p := congrArg Subtype.val (e.apply_symm_apply _)
    exact ⟨i,hf.inj (openDisk_sub (center_interior i)) hp.1.1 ((hc i).trans hi)⟩
  · rintro ⟨i,rfl⟩
    apply (hf.minima_iff D.smooth.snd (openDisk_sub (center_interior i))).mpr
    rw [hc i]
    exact (e i).property

/-- On a separated projected patch the spatial map is an immersion with singleton
fibers even when the whole parameter disk is considered. -/
def SingleSheet {K : Knot} (D : TransverseSliceDisk K) (p : Plane) : Prop :=
  Injective (fderiv ℝ (space D) p) ∧ ∀ q ∈ disk2, space D p = space D q → p = q

structure Prepared {K : Knot} (D : TransverseSliceDisk K) (d : ℕ) : Prop where
  morse : MorseData (height D)
  centers : minima (height D) ⊆ range (@center d)
  patches : ∀ i : Fin d, ∀ x ∈ patchDisk i 5, SingleSheet D x
  radial : ∀ i : Fin d, ∀ x ∈ patchDisk i 5, x ≠ center i → 0 < fderiv ℝ (height D) x (x-center i)

/-- Prepare the disk so that each prescribed round collar lies on a single
spatial sheet, with positive radial height derivative off its center. -/
theorem prepare {K : Knot} (D : TransverseSliceDisk K) (M : MorseData (height D)) :
    ∃ (d : ℕ) (B : TransverseSliceDisk K), Prepared B d := by
  obtain ⟨d,D',M',hcent⟩ := center_minima D M
  have hsub : range (@center d) ⊆ disk2 := by
    rintro _ ⟨i,rfl⟩
    exact openDisk_sub (center_interior i)
  obtain ⟨A,hA,sep⟩ := shear_separating D' (finite_range (@center d)) hsub
  have he : height A = height D' := funext hA
  have MA : MorseData (height A) := he ▸ M'
  have hAc : minima (height A) = range (@center d) := he ▸ hcent
  let P (i : Fin d) (p : Plane) := SingleSheet A p ∧
    (p ≠ center i → 0 < fderiv ℝ (height A) p (p-center i))
  have hP (i : Fin d) : ∀ᶠ x in 𝓝 (center i), P i x := by
    have hm : center i ∈ minima (height A) := hAc.symm ▸ mem_range_self i
    have hreg := projection_regular_at_critical A hm.1.1 hm.1.2
    exact (projected_patch A.smooth.fst hreg (sep _ (mem_range_self i))).and
      (radial_deriv_pos A.smooth.snd hm.1.2 (MA.regular _ hm.1) hm.2)
  obtain ⟨f,hf,t,ht,hlocal⟩ := shrink_patches hP
  let B := pullDisk A hf
  have hfix (i : Fin d) : f (center i) = center i := by
    simpa using (hlocal i _ (patchDisk_mono i (by norm_num) (center_mem i))).2.eq_of_nhds
  refine ⟨d,B, MA.pull A.smooth.snd hf, ?_, ?_, ?_⟩
  · intro x hx
    have hm := (hf.minima_iff A.smooth.snd hx.1.1).mp hx
    obtain ⟨i,hi⟩ := hAc ▸ hm
    exact ⟨i, hf.inj (openDisk_sub (center_interior i)) hx.1.1 ((hfix i).trans hi)⟩
  · intro i x hx
    have hs := (hlocal i x hx).1.1
    have hxd := openDisk_sub (patchDisk_interior i (patchDisk_mono i (by norm_num) hx))
    constructor
    · change Injective (fderiv ℝ (space A ∘ f) x)
      rw [fderiv_comp (g := space A) _ (A.smooth.fst.differentiable (by decide) _) (hf.smooth.differentiable (by decide) _)]
      exact hs.1.comp (hf.reg _ hxd)
    · intro q hq eq
      exact hf.inj hxd hq (hs.2 _ (hf.maps hq) eq)
  · intro i x hx hne
    obtain ⟨hpos, hg⟩ := hlocal i x hx
    have hxd := openDisk_sub (patchDisk_interior i (patchDisk_mono i (by norm_num) hx))
    have hn : f x ≠ center i := fun h => hne (hf.inj hxd (openDisk_sub (center_interior i)) (h.trans (hfix i).symm))
    have hd := (hasFDerivAt_const (center i) x).add (((hasFDerivAt_id x (𝕜 := ℝ)).sub_const (center i)).const_smul t)
    have dg : fderiv ℝ f x = t • ContinuousLinearMap.id ℝ Plane := by
      rw [hg.fderiv_eq, show fderiv ℝ (fun y : Plane => center i + t • (y-center i)) x = _ from hd.fderiv]
      simp
    have hr : f x - center i = t • (x-center i) := by rw [hg.eq_of_nhds]; simp
    change 0 < fderiv ℝ (height A ∘ f) x (x-center i)
    rw [fderiv_comp (g := height A) _ (A.smooth.snd.differentiable (by decide) _) (hf.smooth.differentiable (by decide) _), dg]
    change 0 < fderiv ℝ (height A) (f x) (t • (x-center i))
    rw [← hr]
    exact hpos.2 hn

end
end Submission.Obl.Piccirillo__exciseMinimaOfMorseDisk
