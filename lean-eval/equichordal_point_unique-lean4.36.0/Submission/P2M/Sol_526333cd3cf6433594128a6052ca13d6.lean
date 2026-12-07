import Submission.P2M.Context_25bc5383befd4778b7e583df75e35cb3
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic
import Submission.Definitions.Def_Geometry_Equichordal_HornRetractionData
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
                                         
                                                   
                                                         
                                       
                                            
                                                 
                     
                                                              
                                                
                                            

open Topology Filter Metric Set

namespace Geometry.Equichordal

private def fixedAxisImage (D : FixedLineAnalyticInput) : Set (ℂ × ℂ) :=
  (fun x : ℝ => ((x : ℂ), (0 : ℂ))) '' D.inner

private theorem fixedAxisImage_isCompact (D : FixedLineAnalyticInput) :
    IsCompact (fixedAxisImage D) := by
  exact D.inner_compact.image_of_continuousOn (by fun_prop)

private theorem fixedAxisImage_subset_tube (D : FixedLineAnalyticInput) :
    fixedAxisImage D ⊆ D.tube := by
  rintro _ ⟨x, hx, rfl⟩
  exact D.axis_outer_subset_tube
    ⟨rfl, interior_subset (D.inner_subset_outer hx), Complex.ofReal_im x⟩

private theorem ofReal_tendsto_nhdsNE (x : ℝ) :
    Tendsto Complex.ofReal (nhdsWithin x {x}ᶜ)
      (nhdsWithin (x : ℂ) {(x : ℂ)}ᶜ) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · exact Complex.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    simpa only [mem_compl_iff, mem_singleton_iff] using
      Complex.ofReal_injective.ne hy

private theorem fixedAxis_eventually (D : FixedLineAnalyticInput)
    {x : ℝ} (hx : x ∈ D.inner) :
    ∀ᶠ w in nhds (x : ℂ), D.T (w, 0) = (w, 0) := by
  have hxOuter : x ∈ D.outer :=
    interior_subset (D.inner_subset_outer hx)
  have hxTube : ((x : ℂ), (0 : ℂ)) ∈ D.tube :=
    D.axis_outer_subset_tube ⟨rfl, hxOuter, Complex.ofReal_im x⟩
  have hT : AnalyticAt ℂ (fun w : ℂ => D.T (w, 0)) (x : ℂ) := by
    have hline : AnalyticAt ℂ (fun w : ℂ => (w, (0 : ℂ))) (x : ℂ) := by
      fun_prop
    simpa only [Function.comp_def] using
      (AnalyticAt.comp (g := D.T)
        (f := fun w : ℂ => (w, (0 : ℂ))) (x := (x : ℂ))
        (D.analytic_T _ hxTube) hline)
  have hid : AnalyticAt ℂ (fun w : ℂ => (w, (0 : ℂ))) (x : ℂ) := by
    fun_prop
  rw [← hT.frequently_eq_iff_eventually_eq hid]
  apply (ofReal_tendsto_nhdsNE x).frequently
  have hOuter : ∀ᶠ y in nhdsWithin x {x}ᶜ, y ∈ D.outer :=
    mem_nhdsWithin_of_mem_nhds (D.outer_open.mem_nhds hxOuter)
  exact hOuter.frequently.mono fun y hy => D.fixes_axis y hy

private def fixedComplexAxisSet (D : FixedLineAnalyticInput) : Set ℂ :=
  {w | D.T (w, 0) = (w, 0)}

private theorem fixedAxisImage_subset_fixedInterior (D : FixedLineAnalyticInput) :
    fixedAxisImage D ⊆
      (fun z : (ℂ × ℂ) => z.1) ⁻¹' interior (fixedComplexAxisSet D) := by
  rintro _ ⟨x, hx, rfl⟩
  change (x : ℂ) ∈ interior (fixedComplexAxisSet D)
  rw [mem_interior_iff_mem_nhds]
  exact fixedAxis_eventually D hx

private theorem fixedAxisImage_reflect (D : FixedLineAnalyticInput)
    (z : (ℂ × ℂ)) :
    z ∈ fixedAxisImage D ↔ (z.1, -z.2) ∈ fixedAxisImage D := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by simp⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    apply Prod.ext
    · show (x : ℂ) = z.1
      simpa only [Prod.fst] using
        congrArg (fun p : (ℂ × ℂ) => p.1) h
    · have hs := congrArg Prod.snd h
      simpa using congrArg Neg.neg hs

private theorem affine_reflect_dist (z a : (ℂ × ℂ)) :
    dist (z.1, -z.2) (a.1, -a.2) = dist z a := by
  simp [Prod.dist_eq]

private theorem fixedAxisImage_reflect_thickening (D : FixedLineAnalyticInput)
    (r : ℝ) (z : (ℂ × ℂ)) :
    z ∈ Metric.thickening r (fixedAxisImage D) ↔
      (z.1, -z.2) ∈ Metric.thickening r (fixedAxisImage D) := by
  simp only [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨a, ha, hza⟩
    refine ⟨(a.1, -a.2), (fixedAxisImage_reflect D a).mp ha, ?_⟩
    simpa only [affine_reflect_dist] using hza
  · rintro ⟨a, ha, hza⟩
    refine ⟨(a.1, -a.2), (fixedAxisImage_reflect D a).mp ha, ?_⟩
    simp only [Prod.dist_eq, max_lt_iff] at hza ⊢
    exact ⟨hza.1, by
      calc
        dist z.2 (-a.2) = dist (-z.2) (-(-a.2)) :=
          (dist_neg_neg z.2 (-a.2)).symm
        _ = dist (-z.2) a.2 := by rw [neg_neg]
        _ < r := hza.2⟩

private def FixedLineHornData.toAnalyticInput
    (D : FixedLineHornData) : FixedLineAnalyticInput where
  outer := D.outer
  outer_open := D.outer_open
  inner := D.inner
  inner_compact := D.inner_compact
  inner_nonempty := D.inner_nonempty
  inner_subset_outer := D.inner_subset_outer
  T := D.T
  tube := D.tube
  tube_open := D.tube_open
  axis_outer_subset_tube := D.axis_outer_subset_tube
  analytic_T := D.analytic_T
  fixes_axis := D.fixes_axis
  reflection := D.reflection
  q := D.q
  q_bounds := ⟨D.q_bounds.1, D.q_bounds.2.1.trans D.q_bounds.2.2⟩
  normal_bound := D.normal_bound

private def hornAxisImage (D : FixedLineHornData) : Set (ℂ × ℂ) :=
  fixedAxisImage D.toAnalyticInput

private def hornAxisProjection (z : (ℂ × ℂ)) : (ℂ × ℂ) :=
  (z.1, 0)

private noncomputable def hornNormalDerivative
    (D : FixedLineHornData) (z : (ℂ × ℂ)) : (ℂ × ℂ) :=
  fderiv ℂ D.T (hornAxisProjection z) (0, 1)

private def hornAxisDomain (D : FixedLineHornData) : Set (ℂ × ℂ) :=
  hornAxisProjection ⁻¹' D.tube

private noncomputable def hornFixedDomain (D : FixedLineHornData) : Set (ℂ × ℂ) :=
  (fun z : (ℂ × ℂ) => z.1) ⁻¹'
    interior (fixedComplexAxisSet D.toAnalyticInput)

private noncomputable def hornNormalDomain
    (D : FixedLineHornData) (q₀ : ℝ) : Set (ℂ × ℂ) :=
  hornAxisDomain D ∩ hornNormalDerivative D ⁻¹' Metric.ball 0 q₀

private noncomputable def hornGoodDomain
    (D : FixedLineHornData) (q₀ : ℝ) : Set (ℂ × ℂ) :=
  D.tube ∩ hornFixedDomain D ∩ hornNormalDomain D q₀

private theorem hornAxisDomain_isOpen (D : FixedLineHornData) :
    IsOpen (hornAxisDomain D) := by
  exact D.tube_open.preimage (by
    unfold hornAxisProjection
    fun_prop)

private theorem hornNormalDerivative_continuousOn (D : FixedLineHornData) :
    ContinuousOn (hornNormalDerivative D) (hornAxisDomain D) := by
  have hdf : ContinuousOn (fderiv ℂ D.T) D.tube :=
    D.analytic_T.fderiv.continuousOn
  have hcomp : ContinuousOn
      (fun z : (ℂ × ℂ) => fderiv ℂ D.T (hornAxisProjection z))
      (hornAxisDomain D) := by
    exact hdf.comp (by
      unfold hornAxisProjection
      fun_prop) (fun _ hz => hz)
  exact (ContinuousLinearMap.apply ℂ (ℂ × ℂ) (0, 1)).continuous.comp_continuousOn hcomp

private theorem hornGoodDomain_isOpen
    (D : FixedLineHornData) (q₀ : ℝ) :
    IsOpen (hornGoodDomain D q₀) := by
  have hnormal : IsOpen (hornNormalDomain D q₀) :=
    (hornNormalDerivative_continuousOn D).isOpen_inter_preimage
      (hornAxisDomain_isOpen D) Metric.isOpen_ball
  have hfixed : IsOpen (hornFixedDomain D) := by
    unfold hornFixedDomain
    exact isOpen_interior.preimage (by fun_prop)
  exact (D.tube_open.inter hfixed).inter hnormal

private theorem hornAxisImage_isCompact (D : FixedLineHornData) :
    IsCompact (hornAxisImage D) :=
  fixedAxisImage_isCompact D.toAnalyticInput

private theorem hornAxisImage_subset_good
    (D : FixedLineHornData) {q₀ : ℝ} (hq₀ : D.q < q₀) :
    hornAxisImage D ⊆ hornGoodDomain D q₀ := by
  rintro _ ⟨x, hx, rfl⟩
  have hxOuter : x ∈ D.outer :=
    interior_subset (D.inner_subset_outer hx)
  have haxisTube : ((x : ℂ), (0 : ℂ)) ∈ D.tube :=
    D.axis_outer_subset_tube
      ⟨rfl, hxOuter, Complex.ofReal_im x⟩
  refine ⟨⟨haxisTube,
    fixedAxisImage_subset_fixedInterior D.toAnalyticInput ⟨x, hx, rfl⟩⟩,
    ?_, ?_⟩
  · simpa [hornAxisDomain, hornAxisProjection] using haxisTube
  · change dist (hornNormalDerivative D ((x : ℂ), 0)) 0 < q₀
    rw [dist_zero_right]
    unfold hornNormalDerivative hornAxisProjection
    exact (D.normal_bound x hxOuter).trans_lt hq₀

private def hornInnerComplex (D : FixedLineHornData) : Set ℂ :=
  Complex.ofReal '' D.inner

private theorem hornInnerComplex_nonempty (D : FixedLineHornData) :
    (hornInnerComplex D).Nonempty :=
  D.inner_nonempty.image Complex.ofReal

private noncomputable def hornPotential
    (D : FixedLineHornData) (K : ℝ) (z : (ℂ × ℂ)) : ℝ :=
  Metric.infDist z.1 (hornInnerComplex D) + K * ‖z.2‖ ^ 2

private noncomputable def fixedLineHorn
    (D : FixedLineHornData) (K r δ : ℝ) : Set (ℂ × ℂ) :=
  {z | hornPotential D K z < r ∧ ‖z.2‖ < δ}

private theorem fixedLineHorn_isOpen
    (D : FixedLineHornData) (K r δ : ℝ) :
    IsOpen (fixedLineHorn D K r δ) := by
  unfold fixedLineHorn; rw [Set.setOf_and]
  apply IsOpen.inter
  · have hInf : Continuous
        (fun z : (ℂ × ℂ) => Metric.infDist z.1 (hornInnerComplex D)) :=
      (Metric.continuous_infDist_pt (hornInnerComplex D)).comp continuous_fst
    have hSq : Continuous (fun z : (ℂ × ℂ) => ‖z.2‖ ^ 2) :=
      (continuous_norm.comp continuous_snd).pow 2
    exact isOpen_lt (hInf.add (continuous_const.mul hSq)) continuous_const
  · exact isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

private theorem fixedLineHorn_subset_thickening
    (D : FixedLineHornData) {K r δ : ℝ}
    (hK : 0 ≤ K) (hδr : δ ≤ r) :
    fixedLineHorn D K r δ ⊆ Metric.thickening r (hornAxisImage D) := by
  intro z hz
  have hInf : Metric.infDist z.1 (hornInnerComplex D) < r := by
    calc
      Metric.infDist z.1 (hornInnerComplex D) ≤
          hornPotential D K z := by
        unfold hornPotential
        exact le_add_of_nonneg_right (mul_nonneg hK (sq_nonneg _))
      _ < r := hz.1
  obtain ⟨w, hw, hzw⟩ :=
    (Metric.infDist_lt_iff (hornInnerComplex_nonempty D)).mp hInf
  rcases hw with ⟨x, hx, rfl⟩
  rw [Metric.mem_thickening_iff]
  refine ⟨((x : ℂ), (0 : ℂ)), ⟨x, hx, rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_zero_right]
  exact ⟨hzw, hz.2.trans_le hδr⟩

end Geometry.Equichordal

open Geometry.Equichordal

theorem _root_.P2M_Sol_526333cd3cf6433594128a6052ca13d6.solution
    (D : FixedLineHornData) : Nonempty (HornForwardData D) := by
  obtain ⟨q₀, hqq₀, hq₀q'⟩ := exists_between D.q_bounds.2.1
  obtain ⟨r, hr, hrGood⟩ :=
    (hornAxisImage_isCompact D).exists_cthickening_subset_open
      (hornGoodDomain_isOpen D q₀) (hornAxisImage_subset_good D hqq₀)
  let K : ℝ := (D.Cx + 1) / (1 - D.q' ^ 2)
  let δ : ℝ := min (r / 2)
    (min 1 ((D.q' - q₀) / (2 * (D.Cy + 1))))
  have hq'pos : 0 < D.q' :=
    lt_of_le_of_lt D.q_bounds.1 D.q_bounds.2.1
  have hq'nonneg : 0 ≤ D.q' := hq'pos.le
  have hq'sq : D.q' ^ 2 < 1 := by nlinarith [D.q_bounds.2.2]
  have hdenK : 0 < 1 - D.q' ^ 2 := sub_pos.mpr hq'sq
  have hK : 0 ≤ K := by
    dsimp [K]
    exact div_nonneg (by
      linarith [D.remainder_constants_nonnegative.1]) hdenK.le
  have hKbudget : D.Cx + K * D.q' ^ 2 ≤ K := by
    have hmul : K * (1 - D.q' ^ 2) = D.Cx + 1 := by
      dsimp [K]
      field_simp
    nlinarith [D.remainder_constants_nonnegative.1]
  have hδpos : 0 < δ := by
    dsimp [δ]
    have hgap : 0 < D.q' - q₀ := sub_pos.mpr hq₀q'
    have hCy : 0 ≤ D.Cy := D.remainder_constants_nonnegative.2
    positivity
  have hδnonneg : 0 ≤ δ := hδpos.le
  have hδone : δ ≤ 1 := by
    dsimp [δ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hδr : δ ≤ r := by
    calc
      δ ≤ r / 2 := by
        dsimp [δ]
        exact min_le_left _ _
      _ ≤ r := half_le_self hr.le
  have hCyδ : D.Cy * δ ^ 2 < D.q' - q₀ := by
    have hCy : 0 ≤ D.Cy := D.remainder_constants_nonnegative.2
    have hδgap : δ ≤ (D.q' - q₀) / (2 * (D.Cy + 1)) := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hCy1 : 0 < D.Cy + 1 := by positivity
    have hgap : 0 < D.q' - q₀ := sub_pos.mpr hq₀q'
    have hsq : δ ^ 2 ≤ δ := by nlinarith
    calc
      D.Cy * δ ^ 2 ≤ (D.Cy + 1) * δ := by
        nlinarith
      _ ≤ (D.q' - q₀) / 2 := by
        calc
          (D.Cy + 1) * δ ≤
              (D.Cy + 1) *
                ((D.q' - q₀) / (2 * (D.Cy + 1))) := by
            gcongr
          _ = (D.q' - q₀) / 2 := by field_simp
      _ < D.q' - q₀ := by linarith
  let horn := fixedLineHorn D K r δ
  have hhornOpen : IsOpen horn := fixedLineHorn_isOpen D K r δ
  have hhornThick : horn ⊆ Metric.thickening r (hornAxisImage D) :=
    fixedLineHorn_subset_thickening D hK hδr
  have hhornGood : horn ⊆ hornGoodDomain D q₀ := by
    intro z hz
    exact hrGood (Metric.thickening_subset_cthickening r
      (hornAxisImage D) (hhornThick hz))
  have hhornTube : horn ⊆ D.tube := fun z hz => (hhornGood hz).1.1
  have hnormalStep : ∀ z ∈ horn,
      ‖(D.T z).2‖ ≤ D.q' * ‖z.2‖ := by
    intro z hz
    have hgood := hhornGood hz
    have hztube : z ∈ D.tube := hgood.1.1
    have hnormal : ‖hornNormalDerivative D z‖ < q₀ := by
      have hb := hgood.2.2
      change dist (hornNormalDerivative D z) 0 < q₀ at hb
      simpa only [dist_zero_right] using hb
    let L := fderiv ℂ D.T (z.1, (0 : ℂ))
    have hlinear : ‖(L ((0 : ℂ), z.2)).2‖ ≤ q₀ * ‖z.2‖ := by
      calc
        ‖(L ((0 : ℂ), z.2)).2‖ ≤ ‖L ((0 : ℂ), z.2)‖ := by
          simp only [Prod.norm_def]
          exact le_max_right _ _
        _ = ‖z.2‖ * ‖L ((0 : ℂ), 1)‖ := by
          rw [show ((0 : ℂ), z.2) = z.2 • ((0 : ℂ), 1) by ext <;> simp,
            map_smul, norm_smul]
        _ ≤ ‖z.2‖ * q₀ := by
          gcongr
          simpa [L, hornNormalDerivative, hornAxisProjection] using hnormal.le
        _ = q₀ * ‖z.2‖ := mul_comm _ _
    have hyδ : ‖z.2‖ ≤ δ := hz.2.le
    have hCyY : D.Cy * ‖z.2‖ ^ 2 ≤ D.q' - q₀ := by
      calc
        D.Cy * ‖z.2‖ ^ 2 ≤ D.Cy * δ ^ 2 := by
          gcongr
          exact D.remainder_constants_nonnegative.2
        _ ≤ D.q' - q₀ := hCyδ.le
    have hrem := (D.value_remainder_bound z hztube).2
    calc
      ‖(D.T z).2‖ ≤
          ‖(D.T z).2 - (L ((0 : ℂ), z.2)).2‖ +
            ‖(L ((0 : ℂ), z.2)).2‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le ((D.T z).2 - (L ((0 : ℂ), z.2)).2)
            (L ((0 : ℂ), z.2)).2
      _ ≤ D.Cy * ‖z.2‖ ^ 3 + q₀ * ‖z.2‖ := by
        gcongr
      _ ≤ D.q' * ‖z.2‖ := by
        have hy : 0 ≤ ‖z.2‖ := norm_nonneg _
        nlinarith [mul_le_mul_of_nonneg_right hCyY hy]
  have hforward : MapsTo D.T horn horn := by
    intro z hz
    have hgood := hhornGood hz
    have hztube : z ∈ D.tube := hgood.1.1
    have hpot := hz.1
    have hnorm := hnormalStep z hz
    have hxrem := (D.value_remainder_bound z hztube).1
    have hInf : Metric.infDist (D.T z).1 (hornInnerComplex D) ≤
        Metric.infDist z.1 (hornInnerComplex D) + D.Cx * ‖z.2‖ ^ 2 := by
      calc
        Metric.infDist (D.T z).1 (hornInnerComplex D) ≤
            Metric.infDist z.1 (hornInnerComplex D) + dist (D.T z).1 z.1 :=
          Metric.infDist_le_infDist_add_dist
        _ ≤ Metric.infDist z.1 (hornInnerComplex D) +
            D.Cx * ‖z.2‖ ^ 2 := by
          gcongr
          simpa only [dist_eq_norm] using hxrem
    constructor
    · dsimp [hornPotential]
      calc
        Metric.infDist (D.T z).1 (hornInnerComplex D) +
            K * ‖(D.T z).2‖ ^ 2 ≤
            Metric.infDist z.1 (hornInnerComplex D) +
              (D.Cx + K * D.q' ^ 2) * ‖z.2‖ ^ 2 := by
          have hsq : ‖(D.T z).2‖ ^ 2 ≤
              (D.q' * ‖z.2‖) ^ 2 := by gcongr
          nlinarith [mul_le_mul_of_nonneg_left hsq hK]
        _ ≤ hornPotential D K z := by
          dsimp [hornPotential]
          nlinarith [mul_le_mul_of_nonneg_right hKbudget (sq_nonneg ‖z.2‖)]
        _ < r := hpot
    · calc
        ‖(D.T z).2‖ ≤ D.q' * ‖z.2‖ := hnorm
        _ < D.q' * δ := mul_lt_mul_of_pos_left hz.2 hq'pos
        _ < 1 * δ := mul_lt_mul_of_pos_right D.q_bounds.2.2 hδpos
        _ = δ := one_mul _
  have hinner : ∀ x ∈ D.inner, ((x : ℂ), (0 : ℂ)) ∈ horn := by
    intro x hx
    constructor
    · have hmem : (x : ℂ) ∈ hornInnerComplex D := ⟨x, hx, rfl⟩
      change hornPotential D K ((x : ℂ), (0 : ℂ)) < r
      unfold hornPotential
      rw [Metric.infDist_zero_of_mem hmem]
      simpa using hr
    · simpa using hδpos
  have haxisProjection : ∀ z ∈ horn, (z.1, (0 : ℂ)) ∈ horn := by
    intro z hz
    constructor
    · calc
        hornPotential D K (z.1, (0 : ℂ)) =
            Metric.infDist z.1 (hornInnerComplex D) := by
          simp [hornPotential]
        _ ≤ hornPotential D K z := by
          unfold hornPotential
          exact le_add_of_nonneg_right
            (mul_nonneg hK (sq_nonneg ‖z.2‖))
        _ < r := hz.1
    · simpa using hδpos
  have haxisFixed : ∀ z ∈ horn, D.T (z.1, (0 : ℂ)) = (z.1, 0) := by
    intro z hz
    change z.1 ∈ fixedComplexAxisSet D.toAnalyticInput
    exact interior_subset (hhornGood hz).1.2
  have hreflection : MapsTo affineReflectHorizontal horn horn := by
    intro z hz
    constructor
    · simpa [affineReflectHorizontal, horn, fixedLineHorn, hornPotential]
        using hz.1
    · simpa [affineReflectHorizontal] using hz.2
  refine ⟨{
    horn := horn
    horn_open := hhornOpen
    horn_subset := hhornTube
    inner_axis_subset := hinner
    axis_projection_mem := haxisProjection
    axis_fixed := haxisFixed
    normalRadius := δ
    normalRadius_pos := hδpos
    normal_lt := fun _ hz => hz.2
    reflection := hreflection
    forward := hforward
    normal_geometric := ?_ }⟩
  intro z hz n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hnmem : (D.T^[n]) z ∈ horn := by
        exact (hforward.iterate n) hz
      calc
        ‖(D.T ((D.T^[n]) z)).2‖ ≤
            D.q' * ‖((D.T^[n]) z).2‖ :=
          hnormalStep _ hnmem
        _ ≤ D.q' * (D.q' ^ n * ‖z.2‖) := by
          gcongr
        _ = D.q' ^ n.succ * ‖z.2‖ := by
          rw [pow_succ]
          ring

