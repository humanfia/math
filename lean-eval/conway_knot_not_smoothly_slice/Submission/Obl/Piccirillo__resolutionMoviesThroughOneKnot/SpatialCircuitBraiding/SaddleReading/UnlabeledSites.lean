-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleReading/UnlabeledSites.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleReading/UnlabeledSites.lean.
-- From this LOT tree, o011/x0019, UnlabeledSites.lean at ae59e0d (x0085).
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfigurationTransport

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites

open Function Set Submission.Lib.DiskMeridians
open Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass (label_cylindrical_homotopy)
open scoped unitInterval
noncomputable section

private theorem stationary_sheet {n : ℕ} (K : C(I,Conf n)) (v : C(I,ℂ)) (z : ℂ)
    (hv : ∀ t, v t ∈ ((K t).val : Set ℂ)) (hz : ∀ t, z ∈ ((K t).val : Set ℂ))
    (init : v 0 = z) : ∀ t, v t = z := by
  let F : C(I,Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfPoints.Marked n) :=
    ⟨fun t => ⟨(K t,v t),hv t⟩,(K.continuous.prodMk v.continuous).subtype_mk _⟩
  let G : C(I,Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfPoints.Marked n) :=
    ⟨fun t => ⟨(K t,z),hz t⟩,(K.continuous.prodMk continuous_const).subtype_mk _⟩
  have eq := Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfPoints.covering.eq_of_comp_eq
    F.continuous G.continuous (show _ = _ from rfl) (0:I) (Subtype.ext (Prod.ext rfl init))
  exact fun t => congrArg (fun p => p.val.2) (congrFun eq t)

private theorem list_exterior {m : ℕ} (K : C(I,Conf (m+2))) (E : I → Set ℂ)
    (points : ∀ t, ((K t).val : Set ℂ) = insert 1 (insert (-1) (E t)))
    (clear : ∀ t, ∀ z ∈ E t, 1 < ‖z‖) :
    ∃ v : Fin m → C(I,ℂ), (∀ t, Injective (fun i => v i t)) ∧
      ∀ t, range (fun i => v i t) = E t := by
  obtain ⟨w,_,cw,_,inj,rangeW⟩ := label_cylindrical_homotopy (K.comp ContinuousMap.fst)
  let f (i : Fin (m+2)) : C(I,ℂ) := ⟨fun t => w t 0 i,(cw i).comp (continuous_id.prodMk continuous_const)⟩
  have image (t : I) : range (fun i => f i t) = insert 1 (insert (-1) (E t)) := (rangeW t 0).trans (points t)
  have member (i) (t : I) : f i t ∈ ((K t).val : Set ℂ) := (rangeW t 0) ▸ mem_range_self i
  have roots (t : I) : (1:ℂ) ∈ ((K t).val : Set ℂ) ∧ (-1:ℂ) ∈ ((K t).val : Set ℂ) := by
    rw [points]; simp
  obtain ⟨i,ei⟩ : ∃ i, f i 0 = 1 := by
    change (1:ℂ) ∈ range (fun i => f i 0); rw [image]; simp
  obtain ⟨j,ej⟩ : ∃ j, f j 0 = -1 := by
    change (-1:ℂ) ∈ range (fun j => f j 0); rw [image]; simp
  have fi := stationary_sheet K (f i) 1 (member i) (fun t => (roots t).1) ei
  have fj := stationary_sheet K (f j) (-1) (member j) (fun t => (roots t).2) ej
  have ji : j ≠ i := by rintro rfl; exact (by norm_num : (-1:ℂ) ≠ 1) (ej.symm.trans ei)
  obtain ⟨j',hj⟩ := Fin.exists_succAbove_eq ji
  let index (k : Fin m) := i.succAbove (j'.succAbove k)
  have ii : Injective index := Fin.succAbove_right_injective.comp Fin.succAbove_right_injective
  have ni (k) : index k ≠ i := Fin.succAbove_ne i (j'.succAbove k)
  have nj (k) : index k ≠ j := fun eq => Fin.succAbove_ne j' k
    (Fin.succAbove_right_injective (eq.trans hj.symm))
  refine ⟨fun k => f (index k),fun t => (inj t 0).comp ii,fun t => ?_⟩
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    have all := image t ▸ (mem_range_self (index k) : f (index k) t ∈ range (fun i => f i t))
    rcases all with a|b|c
    · exact (ni k (inj t 0 (a.trans (fi t).symm))).elim
    · exact (nj k (inj t 0 (b.trans (fj t).symm))).elim
    · exact c
  · intro hz
    obtain ⟨k,ek⟩ : ∃ k, f k t = z := by
      change z ∈ range (fun k => f k t); rw [image]; exact Or.inr (Or.inr hz)
    have k₁ : k ≠ i := by rintro rfl; have := clear t z hz; rw [← ek,fi] at this; simp at this
    have k₂ : k ≠ j := by rintro rfl; have := clear t z hz; rw [← ek,fj] at this; simp at this
    obtain ⟨k',hk⟩ := Fin.exists_succAbove_eq k₁
    have k'j : k' ≠ j' := fun eq => k₂ (hk.symm.trans ((congrArg i.succAbove eq).trans hj))
    obtain ⟨l,el⟩ := Fin.exists_succAbove_eq k'j
    exact ⟨l,by change f (i.succAbove (j'.succAbove l)) t = z; rw [el,hk,ek]⟩

private def coordinates {m : ℕ} (v : Fin m → C(I,ℂ)) (t : I) : Option (Fin m) → ℂ
  | none => 0
  | some i => v i t

private def makeSite {m : ℕ} (v : Fin m → C(I,ℂ)) (inj : ∀ t, Injective (fun i => v i t))
    (gap : ∀ t i, 1 < ‖v i t‖) (t : I) : ExchangeSite (Fin m) := by
  refine ⟨(coordinates v t,1),?_,one_ne_zero,?_⟩
  · intro i j e
    have nz (k) : v k t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (gap t k))
    cases i <;> cases j
    · rfl
    · exact ((nz _) e.symm).elim
    · exact ((nz _) e).elim
    · exact congrArg some (inj t e)
  · intro i
    simpa [coordinates] using gap t i

private def sitePath {m : ℕ} (v : Fin m → C(I,ℂ)) (inj : ∀ t, Injective (fun i => v i t))
    (gap : ∀ t i, 1 < ‖v i t‖) : Path (makeSite v inj gap 0) (makeSite v inj gap 1) where
  toFun := makeSite v inj gap
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk _ continuous_const
    apply continuous_pi
    intro j
    cases j with
    | none => exact continuous_const
    | some j => exact (v j).continuous
  source' := rfl
  target' := rfl

/-- The exterior of a normalized physical saddle can be supplied as sets on
each page. The configuration covering gives its coherent continuous labeling. -/
theorem site_of_page_sets {m : ℕ} (K : C(I,Conf (m+2))) (E : I → Set ℂ)
    (points : ∀ t, ((K t).val : Set ℂ) = insert 1 (insert (-1) (E t)))
    (clear : ∀ t, ∀ z ∈ E t, 1 < ‖z‖) :
    ∃ (x y : ExchangeSite (Fin m)) (s : Path x y), ∀ t : I,
      (∀ phase : ExchangePhase, ((exchangeConfig (s t) phase).val : Set ℂ) =
        insert phase.val (insert (-phase.val) (E t))) := by
  obtain ⟨v,inj,im⟩ := list_exterior K E points clear
  have gap (t : I) (i : Fin m) : 1 < ‖v i t‖ := clear t _ (im t ▸ mem_range_self i)
  refine ⟨_,_,sitePath v inj gap,fun t phase => ?_⟩
  change range (exchangePoints (makeSite v inj gap t) phase) = _
  simp only [exchangePoints,makeSite,coordinates,one_mul,zero_add,zero_sub,Fin.range_cons,im]

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.SaddleSites
