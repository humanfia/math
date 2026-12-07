import Submission.Lib.ClosedBraidTrace
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.FreeLoops
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.ConfigurationCover
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.TorusPages

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function LeanEval.KnotTheory Lib.DiskMeridians Lib.ClosedBraidTrace
open scoped unitInterval
noncomputable section

private def readPage (t : ℝ) (x : R3) : ℂ :=
  ⟨x 0 * (phase t).re + x 1 * (phase t).im - 2, x 2⟩

private theorem readPage_continuous : Continuous readPage.uncurry := by
  have h : Continuous phase := (continuous_subtype_val.comp phaseCircle_continuous).congr coe_phaseCircle
  have xy (i : Fin 3) : Continuous (fun p : ℝ × R3 => p.2 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_snd
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((((xy 0).mul (Complex.continuous_re.comp (h.comp continuous_fst))).add
      ((xy 1).mul (Complex.continuous_im.comp (h.comp continuous_fst)))).sub continuous_const).prodMk (xy 2))

private theorem readPage_point (t : ℝ) (w : ℂ) : readPage t (point t w) = w := by
  have h := Complex.sq_norm_sub_sq_re (phase t)
  rw [phase_norm] at h
  have eq : (phase t).re^2 + (phase t).im^2 = 1 := by linarith
  apply Complex.ext
  · change (2+w.re)*(phase t).re*(phase t).re + (2+w.re)*(phase t).im*(phase t).im - 2 = w.re
    linear_combination (2+w.re)*eq
  · rfl

variable {n : ℕ} {K : Conf n} {p : Path K K}

private theorem strand_coords (s : Strand p) (t : ℝ) :
    readPage t (s.track t) ∈ ((onCircle p (phaseCircle t)).val : Set ℂ) ∧
    point t (readPage t (s.track t)) = s.track t := by
  let u : I := ⟨Int.fract t,Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  have ht : (u : ℝ) + (⌊t⌋ : ℝ) = t := Int.fract_add_floor t
  have angle : phaseCircle t = phaseCircle u := phaseCircle_eq.mpr ⟨⌊t⌋,ht.symm⟩
  have pt (w : ℂ) : point u w = point t w :=
    congrArg (fun z => tubePoint z w) ((phase_eq_iff ..).mpr ⟨-⌊t⌋,by push_cast; linarith⟩)
  obtain ⟨w,hw,he⟩ := s.onPage u ⌊t⌋
  rw [ht,pt] at he
  rw [← he,readPage_point,angle,onCircle_apply]
  exact ⟨hw,rfl⟩

private def markedTrack (s : Strand p) : C(ℝ,ConfPoints.Marked n) where
  toFun t := ⟨(onCircle p (phaseCircle t),readPage t (s.track t)),(strand_coords s t).1⟩
  continuous_toFun := Continuous.subtype_mk (((onCircle p).continuous.comp phaseCircle_continuous).prodMk
    (readPage_continuous.comp (continuous_id.prodMk s.track.continuous))) _

/-- Two closed-braid lifts that meet at one time agree for every time. -/
theorem strand_track_eq_at (s v : Strand p) (t₀ : ℝ) (h : s.track t₀ = v.track t₀) :
    s.track = v.track := by
  have e := ConfPoints.covering.eq_of_comp_eq (markedTrack s).continuous (markedTrack v).continuous
    (show ConfPoints.forget ∘ markedTrack s = ConfPoints.forget ∘ markedTrack v from rfl) t₀
    (Subtype.ext (Prod.ext rfl (congrArg (readPage t₀) h)))
  ext1 t
  exact (strand_coords s t).2.symm.trans ((congrArg (fun a => point t (ConfPoints.coord a))
    (congrFun e t)).trans (strand_coords v t).2)

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
