-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/FixedMarks.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.AxisGerms

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter Metric LeanEval.KnotTheory
open scoped Topology

private theorem clock_to_left {l y x r : ℝ} (hl : l<y) (hy : y<x) (hr : x<r) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ StrictMono φ ∧ EqOn φ id (Ioo l r)ᶜ ∧ φ x=y := by
  let m := (y-l)/(x-l)
  let n := (r-y)/(r-x)
  have hx : 0 < x-l := by linarith
  have hp : 0 < r-x := by linarith
  have hm : 0 < m := div_pos (by linarith) hx
  have hn : 0 < n := div_pos (by linarith) hp
  have ms : m < 1 := (div_lt_one hx).mpr (by linarith)
  have ns : 1 < n := (one_lt_div hp).mpr (by linarith)
  have ml : m*(x-l)=y-l := div_mul_cancel₀ _ hx.ne'
  have nr : n*(r-x)=r-y := div_mul_cancel₀ _ hp.ne'
  let φ (t : ℝ) := min t (max (y + m*(t-x)) (y + n*(t-x)))
  refine ⟨φ,by dsimp [φ]; fun_prop,fun a b hab => min_lt_min hab (max_lt_max
    (by gcongr : y+m*(a-x)<y+m*(b-x)) (by gcongr : y+n*(a-x)<y+n*(b-x))),fun t ht => ?_,?_⟩
  · apply min_eq_left
    by_cases lo : t ≤ l
    · apply le_trans _ (le_max_left ..)
      nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr ms.le)]
    · have rt : r ≤ t := le_of_not_gt (fun h => ht ⟨lt_of_not_ge lo,h⟩)
      apply le_trans _ (le_max_right ..)
      nlinarith [mul_nonneg (sub_nonneg.mpr rt) (sub_nonneg.mpr ns.le)]
  · simp [φ,min_eq_right hy.le]

/-- Install an identity germ at any interior marked point of a fixed
interval, by a source correction of arbitrarily small support that still
fixes the entire straight line pointwise. -/
theorem install_interval_identity (h : R3 ≃ₜ R3) {l r t : ℝ}
    (ht : t ∈ Ioo l r) (fixed : ∀ z ∈ Icc l r, h (axialPoint z) = axialPoint z)
    (left : ⇑h =ᶠ[𝓝 (axialPoint l)] id) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ w : R3 ≃ₜ R3, SupportedIn w (ball (axialPoint t) ρ) ∧ EqOn w id (range axialPoint) ∧
      ⇑(w.trans h) =ᶠ[𝓝 (axialPoint t)] id := by
  let V := (ContinuousLinearMap.id ℝ ℝ).smulRight (axialPoint 1)
  have ax (z : ℝ) : V z = axialPoint z := by change z • axialPoint 1 = _; rw [axial_smul,mul_one]
  have cv : Continuous axialPoint := V.continuous.congr ax
  have leave : ∀ᶠ z in 𝓝[>] l, z ∈ Ioo l t := Ioo_mem_nhdsGT ht.1
  have prep : ∀ᶠ z in 𝓝 l, ⇑h =ᶠ[𝓝 (axialPoint z)] id :=
    cv.continuousAt.tendsto (eventually_eventually_nhds.mpr left)
  obtain ⟨y,hy,good⟩ := (leave.and (prep.filter_mono nhdsWithin_le_nhds)).exists
  let a := (l+y)/2
  let b := (t+r)/2
  have ay : a < y := by dsimp [a]; linarith [hy.1]
  have tb : t < b := by dsimp [b]; linarith [ht.2]
  have al : l < a := by dsimp [a]; linarith [hy.1]
  have br : b < r := by dsimp [b]; linarith [ht.2]
  obtain ⟨φ,cφ,iφ,endφ,py⟩ := clock_to_left ay hy.2 tb
  let L := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) 1
  let O := L ⁻¹' Ioo l r
  have oO : IsOpen O := isOpen_Ioo.preimage L.continuous
  have sub : axialPoint '' Icc a b ⊆ O ∩ h '' O := by
    rintro _ ⟨z,hz,rfl⟩
    have inI : z ∈ Ioo l r := ⟨al.trans_le hz.1,hz.2.trans_lt br⟩
    exact ⟨inI,_,inI,fixed z (Ioo_subset_Icc_self inI)⟩
  obtain ⟨s,ss,sa⟩ := extend_axis_clock φ cφ iφ endφ (oO.inter (h.isOpenMap _ oO)) sub
  let g := s.trans ((h.trans s.symm).trans h.symm)
  obtain ⟨K,hK,subK,off⟩ := ss
  have sg : SupportedIn g O := by
    refine ⟨K ∪ h ⁻¹' K,hK.union (h.isCompact_preimage.mpr hK),union_subset (subK.trans inter_subset_left)
      (fun x hx => h.injective.mem_set_image.mp (subK hx).2),fun x hx => ?_⟩
    change h.symm (s.symm (h (s x))) = x
    have back : s.symm (h x)=h x := s.symm_apply_eq.mpr (off (fun hh => hx (Or.inr hh))).symm
    rw [off (fun hh => hx (Or.inl hh)),id_eq,back,h.symm_apply_apply]
  have line : EqOn g id (range axialPoint) := by
    rintro _ ⟨z,rfl⟩
    by_cases hz : z ∈ Ioo l r
    · have ly : φ l=l := endφ (fun hh => (not_lt_of_ge al.le) hh.1)
      have ry : φ r=r := endφ (fun hh => (not_lt_of_ge br.le) hh.2)
      have fy : φ z ∈ Icc l r := ⟨ly ▸ (iφ hz.1).le,ry ▸ (iφ hz.2).le⟩
      change h.symm (s.symm (h (s (axialPoint z)))) = axialPoint z
      rw [sa,fixed _ fy,← sa,s.symm_apply_apply,h.symm_apply_eq]
      exact (fixed z (Ioo_subset_Icc_self hz)).symm
    · exact sg.eq_off hz
  obtain ⟨w,sw,wl,eg⟩ := localize_fixed_line_germ g (sg.mono (subset_univ _)) line t hρ
  have sv : s (axialPoint t)=axialPoint y := (sa t).trans (congrArg axialPoint py)
  have sn := (s.continuous.continuousAt (x := axialPoint t)).tendsto (sv.symm ▸ good)
  refine ⟨w,sw,wl,?_⟩
  filter_upwards [eg,sn] with x hw hs
  change h (w x)=x
  rw [hw]
  change h (h.symm (s.symm (h (s x))))=x
  rw [h.apply_symm_apply,hs,id_eq,s.symm_apply_apply]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
