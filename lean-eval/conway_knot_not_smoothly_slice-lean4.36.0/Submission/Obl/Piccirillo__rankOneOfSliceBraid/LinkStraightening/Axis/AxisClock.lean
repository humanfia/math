-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AxisClock.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.NormalizedTrace

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Function Filter Metric LeanEval.KnotTheory
open scoped Topology

/-- An increasing clock that already agrees with the original one outside
an interval extends to a homeomorphism supported in any neighborhood of the
closed interval on the line. -/
theorem extend_axis_clock (φ : ℝ → ℝ) (cf : Continuous φ) (inc : StrictMono φ)
    {l r : ℝ} (off : EqOn φ id (Ioo l r)ᶜ) {U : Set R3} (oU : IsOpen U)
    (inside : axialPoint '' Icc l r ⊆ U) :
    ∃ u : R3 ≃ₜ R3, SupportedIn u U ∧ ∀ t, u (axialPoint t) = axialPoint (φ t) := by
  let V := (ContinuousLinearMap.id ℝ ℝ).smulRight (axialPoint 1)
  let L : R3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 1
  have axis (t : ℝ) : V t = axialPoint t := by change t • axialPoint 1 = _; rw [axial_smul,mul_one]
  have lv (t : ℝ) : L (V t) = t := by rw [axis]; rfl
  let N (x : R3) := x - V (L x)
  have cn : Continuous N := continuous_id.sub (V.continuous.comp L.continuous)
  have ln (x : R3) : L (N x) = 0 := by rw [show N x=x-V (L x) from rfl,map_sub,lv,sub_self]
  have dec (x : R3) : N x + V (L x) = x := sub_add_cancel _ _
  let K := V '' Icc l r
  have ck : IsCompact K := isCompact_Icc.image V.continuous
  have ku : K ⊆ U := by simpa only [K,show ⇑V=axialPoint from funext axis] using inside
  obtain ⟨δ,hδ,room⟩ := ck.exists_cthickening_subset_open oU ku
  let β (n : R3) := max 0 (1-‖n‖/δ)
  have cβ : Continuous β := continuous_const.max (continuous_const.sub (continuous_norm.div_const _))
  have rangeβ (n : R3) : β n ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left ..,max_le zero_le_one (sub_le_self _ (div_nonneg (norm_nonneg _) hδ.le))⟩
  let T (a t : ℝ) := (1-a)*t+a*φ t
  have fixed {t : ℝ} (nt : t ∉ Ioo l r) (a) : T a t = t := by dsimp [T]; rw [off nt,id_eq]; ring
  have bij (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : Bijective (T a) := by
    have increasing : StrictMono (T a) := by
      intro t s hts
      change (1-a)*t+a*φ t < (1-a)*s+a*φ s
      by_cases h : a=1
      · simpa only [h,sub_self,zero_mul,one_mul,zero_add] using inc hts
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hts (sub_pos.mpr (lt_of_le_of_ne ha.2 h)))
          (mul_le_mul_of_nonneg_left (inc hts).le ha.1)
    have ct : Continuous (T a) := (continuous_const.mul continuous_id).add (continuous_const.mul cf)
    have top : id =ᶠ[atTop] T a := by
      filter_upwards [eventually_ge_atTop r] with t h using (fixed (fun ht => (not_lt_of_ge h) ht.2) a).symm
    have bot : id =ᶠ[atBot] T a := by
      filter_upwards [eventually_le_atBot l] with t h using (fixed (fun ht => (not_lt_of_ge h) ht.1) a).symm
    exact ⟨increasing.injective,ct.surjective (tendsto_id.congr' top) (tendsto_id.congr' bot)⟩
  let f (x : R3) := N x + V (T (β (N x)) (L x))
  have cz : Continuous f := cn.add (V.continuous.comp
    (((continuous_const.sub (cβ.comp cn)).mul L.continuous).add ((cβ.comp cn).mul (cf.comp L.continuous))))
  have lF (x : R3) : L (f x) = T (β (N x)) (L x) := by rw [show f x=N x+_ from rfl,map_add,ln,lv,zero_add]
  have nF (x : R3) : N (f x) = N x := by change f x - V (L (f x)) = _; rw [lF]; exact add_sub_cancel_right ..
  have spec {n : R3} (hn : L n=0) (t) : f (n+V t) = n + V (T (β n) t) := by
    have hL : L (n+V t)=t := by rw [map_add,hn,lv,zero_add]
    have hN : N (n+V t)=n := by change n+V t - V (L (n+V t))=n; rw [hL,add_sub_cancel_right]
    change N _ + V (T (β (N _)) (L _)) = _; rw [hL,hN]
  have bf : Bijective f := by
    constructor
    · intro x y h
      have en : N x = N y := (nF x).symm.trans ((congrArg N h).trans (nF y))
      have et := (lF x).symm.trans ((congrArg L h).trans (lF y))
      rw [en] at et
      have el := (bij _ (rangeβ _)).injective et
      calc x = N x + V (L x) := (dec x).symm
           _ = N y + V (L y) := by rw [en,el]
           _ = y := dec y
    · intro y
      obtain ⟨t,ht⟩ := (bij _ (rangeβ (N y))).surjective (L y)
      exact ⟨N y + V t,(spec (ln y) t).trans (by rw [ht,dec])⟩
  let C := cthickening δ K
  have fix {x : R3} (nx : x ∉ C) : f x=x := by
    by_cases ht : L x ∈ Ioo l r
    · have far : δ < ‖N x‖ := lt_of_not_ge fun hh => nx (mem_cthickening_of_dist_le _ (V (L x)) _ _
        (mem_image_of_mem _ (Ioo_subset_Icc_self ht)) (by simpa only [dist_eq_norm] using hh))
      have bz : β (N x)=0 := max_eq_left (sub_nonpos.mpr (by simpa using (le_div_iff₀ hδ).mpr (by linarith : 1*δ ≤ ‖N x‖)))
      simpa only [f,bz,T,sub_zero,one_mul,zero_mul,add_zero] using dec x
    · simpa only [f,fixed ht] using dec x
  have eq : id =ᶠ[cocompact R3] f := by
    filter_upwards [(ck.cthickening (r := δ)).compl_mem_cocompact] with x hx using (fix hx).symm
  have proper := isProperMap_iff_tendsto_cocompact.mpr ⟨cz,tendsto_id.congr' eq⟩
  let u := (Equiv.ofBijective f bf).toHomeomorphOfContinuousClosed cz proper.isClosedMap
  refine ⟨u,⟨C,ck.cthickening,room,fun _ hx => fix hx⟩,fun t => ?_⟩
  change f (axialPoint t) = _
  have he := spec (n := 0) (map_zero L) t
  simpa [β,T,axis] using he

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
