-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/PiecewiseLinear/ModelSlideFwd.lean, DifferentialGeometry/Topology/PiecewiseLinear/BranchSlideSeparation.lean, DifferentialGeometry/Topology/PiecewiseLinear/BranchSlideEndpoint.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.PiecewiseLinear.ChartSlideLong

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/ModelSlideFwd.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

noncomputable def slideMapFwd (d R : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + slideAmountLong d R p, p.2.1, p.2.2)

def slideEndpointHalfSpace : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1}

def slideEndpointPlane : Set (ℝ × ℝ × ℝ) := {p | p.1 = 0}

theorem slideMapFwd_fst (d R : ℝ) (p : ℝ × ℝ × ℝ) :
    (slideMapFwd d R p).1 = p.1 + slideAmountLong d R p := rfl

theorem slideMapFwd_snd (d R : ℝ) (p : ℝ × ℝ × ℝ) : (slideMapFwd d R p).2 = p.2 := rfl

theorem slideMapFwd_eq_self_iff {d R : ℝ} {p : ℝ × ℝ × ℝ} :
    slideMapFwd d R p = p ↔ slideAmountLong d R p = 0 := by
  constructor
  · intro h
    have hfst := congrArg Prod.fst h
    rw [slideMapFwd_fst] at hfst
    linarith
  · intro h
    simp only [slideMapFwd, h, add_zero]

theorem slideMapFwd_eq_self_of_width {d R : ℝ} {p : ℝ × ℝ × ℝ} (hd : 0 ≤ d)
    (h : 1 ≤ |p.2.1| + |p.2.2|) : slideMapFwd d R p = p :=
  slideMapFwd_eq_self_iff.mpr (slideAmountLong_eq_zero_of_width hd h)

theorem slideMapFwd_eq_self_of_taper {d R : ℝ} {p : ℝ × ℝ × ℝ} (h : R ≤ |p.1|) :
    slideMapFwd d R p = p :=
  slideMapFwd_eq_self_iff.mpr (slideAmountLong_eq_zero_of_taper h)

theorem slideAmountLong_le_add' {d R : ℝ} {p q : ℝ × ℝ × ℝ} (hyz : p.2 = q.2) (hpq : p.1 ≤ q.1) :
    slideAmountLong d R p ≤ slideAmountLong d R q + (q.1 - p.1) / 2 := by
  have hc : 0 ≤ (q.1 - p.1) / 2 := by linarith
  have hw : slideWidthScaled d p = slideWidthScaled d q := by
    simp only [slideWidthScaled, hyz]
  have hab : |q.1| - |p.1| ≤ q.1 - p.1 := by
    have h := abs_sub_abs_le_abs_sub q.1 p.1
    rwa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ q.1 - p.1)] at h
  have hT : slideTaperRad R p ≤ slideTaperRad R q + (q.1 - p.1) / 2 := by
    simp only [slideTaperRad]
    linarith
  have hmin : min (slideWidthScaled d p) (slideTaperRad R p) ≤
      min (slideWidthScaled d q) (slideTaperRad R q) + (q.1 - p.1) / 2 := by
    rcases le_total (slideWidthScaled d q) (slideTaperRad R q) with h | h
    · rw [min_eq_left h]
      exact le_trans (min_le_left _ _) (by rw [hw]; linarith)
    · rw [min_eq_right h]
      exact le_trans (min_le_right _ _) (by linarith)
  have hmax : min (slideWidthScaled d q) (slideTaperRad R q) ≤ slideAmountLong d R q :=
    le_max_right _ _
  refine max_le (by linarith [slideAmountLong_nonneg d R q]) ?_
  linarith

theorem injective_slideMapFwd {d R : ℝ} : Function.Injective (slideMapFwd d R) := by
  intro p q hpq
  have h2 : p.2 = q.2 := by
    have h := congrArg Prod.snd hpq
    exact h
  have h1 : p.1 + slideAmountLong d R p = q.1 + slideAmountLong d R q := by
    have h := congrArg Prod.fst hpq
    exact h
  have hx : p.1 = q.1 := by
    rcases le_total p.1 q.1 with h | h
    · have hle := slideAmountLong_le_add' (d := d) (R := R) h2 h
      linarith
    · have hle := slideAmountLong_le_add' (d := d) (R := R) h2.symm h
      linarith
  exact Prod.ext hx h2

theorem isPiecewiseAffineOn_slideAmountLong {d R : ℝ} :
    IsPiecewiseAffineOn (slideAmountLong d R) univ := by
  have hid : IsPiecewiseAffineOn (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) univ :=
    (IsLocallyPolyhedral.of_isOpen isOpen_univ).isPiecewiseAffineOn_id
  have hx : IsPiecewiseAffineOn (fun p : ℝ × ℝ × ℝ => p.1) univ :=
    hid.affine_comp (LinearMap.fst ℝ ℝ (ℝ × ℝ)).toAffineMap
  have hy : IsPiecewiseAffineOn (fun p : ℝ × ℝ × ℝ => p.2.1) univ :=
    hid.affine_comp ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).toAffineMap
  have hz : IsPiecewiseAffineOn (fun p : ℝ × ℝ × ℝ => p.2.2) univ :=
    hid.affine_comp ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).toAffineMap
  have hconst : ∀ c : ℝ, IsPiecewiseAffineOn (fun _ : ℝ × ℝ × ℝ => c) univ := by
    intro c
    exact hid.affine_comp (AffineMap.const ℝ (ℝ × ℝ × ℝ) c)
  have hwidth : IsPiecewiseAffineOn (slideWidthScaled d) univ := by
    have h := (((hconst 1).add (hy.abs.affine_comp (-AffineMap.id ℝ ℝ))).add
      (hz.abs.affine_comp (-AffineMap.id ℝ ℝ))).affine_comp (scaleMap d)
    refine h.congr fun p _ => ?_
    change slideWidthScaled d p = scaleMap d (1 + -|p.2.1| + -|p.2.2|)
    rw [scaleMap_apply, slideWidthScaled]
    ring
  have htaper : IsPiecewiseAffineOn (slideTaperRad R) univ := by
    have h := ((hconst R).add (hx.abs.affine_comp (-AffineMap.id ℝ ℝ))).affine_comp halfMap
    refine h.congr fun p _ => ?_
    change slideTaperRad R p = halfMap (R + -|p.1|)
    rw [halfMap_apply, slideTaperRad]
    ring
  exact ((hconst 0).max (hwidth.min htaper)).congr fun _ _ => rfl

theorem isPiecewiseAffineOn_slideMapFwd {d R : ℝ} :
    IsPiecewiseAffineOn (slideMapFwd d R) univ := by
  have hid : IsPiecewiseAffineOn (id : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) univ :=
    (IsLocallyPolyhedral.of_isOpen isOpen_univ).isPiecewiseAffineOn_id
  have hx : IsPiecewiseAffineOn (fun p : ℝ × ℝ × ℝ => p.1) univ :=
    hid.affine_comp (LinearMap.fst ℝ ℝ (ℝ × ℝ)).toAffineMap
  have hy : IsPiecewiseAffineOn (fun p : ℝ × ℝ × ℝ => p.2.1) univ :=
    hid.affine_comp ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).toAffineMap
  have hz : IsPiecewiseAffineOn (fun p : ℝ × ℝ × ℝ => p.2.2) univ :=
    hid.affine_comp ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))).toAffineMap
  exact (hx.add isPiecewiseAffineOn_slideAmountLong).prod_mk (hy.prod_mk hz)

theorem continuous_slideMapFwd {d R : ℝ} : Continuous (slideMapFwd d R) := by
  rw [← continuousOn_univ]
  exact isPiecewiseAffineOn_slideMapFwd.continuousOn

theorem surjective_slideMapFwd {d R : ℝ} (hR : 0 ≤ R) :
    Function.Surjective (slideMapFwd d R) := by
  intro w
  have hcont : Continuous fun x : ℝ => (slideMapFwd d R (x, w.2.1, w.2.2)).1 :=
    continuous_fst.comp (continuous_slideMapFwd.comp (by fun_prop))
  rcases le_or_gt |w.1| R with hle | hgt
  · have h3 : (slideMapFwd d R ((R : ℝ), w.2.1, w.2.2)).1 = R := by
      rw [slideMapFwd_eq_self_of_taper (p := ((R : ℝ), w.2.1, w.2.2))
        (by simp [abs_of_nonneg hR])]
    have hm3 : (slideMapFwd d R ((-R : ℝ), w.2.1, w.2.2)).1 = -R := by
      rw [slideMapFwd_eq_self_of_taper (p := ((-R : ℝ), w.2.1, w.2.2))
        (by simp [abs_of_nonneg hR])]
    have hmem : w.1 ∈ Icc ((slideMapFwd d R ((-R : ℝ), w.2.1, w.2.2)).1)
        ((slideMapFwd d R ((R : ℝ), w.2.1, w.2.2)).1) := by
      rw [h3, hm3]
      exact abs_le.mp hle
    obtain ⟨x, -, hgx⟩ :=
      intermediate_value_Icc (by linarith : (-R : ℝ) ≤ R) hcont.continuousOn hmem
    exact ⟨(x, w.2.1, w.2.2), Prod.ext hgx rfl⟩
  · refine ⟨(w.1, w.2.1, w.2.2), ?_⟩
    rw [slideMapFwd_eq_self_of_taper (p := (w.1, w.2.1, w.2.2)) (by simpa using hgt.le)]

theorem bijective_slideMapFwd {d R : ℝ} (hR : 0 ≤ R) : Function.Bijective (slideMapFwd d R) :=
  ⟨injective_slideMapFwd, surjective_slideMapFwd hR⟩

theorem mapsTo_slideMapFwd_prod {d R : ℝ} (T : Set (ℝ × ℝ)) :
    MapsTo (slideMapFwd d R) {p : ℝ × ℝ × ℝ | p.2 ∈ T} {p : ℝ × ℝ × ℝ | p.2 ∈ T} :=
  fun _ hp => hp

theorem bijOn_slideMapFwd_prod {d R : ℝ} (hR : 0 ≤ R) (T : Set (ℝ × ℝ)) :
    BijOn (slideMapFwd d R) {p : ℝ × ℝ × ℝ | p.2 ∈ T} {p : ℝ × ℝ × ℝ | p.2 ∈ T} := by
  refine ⟨mapsTo_slideMapFwd_prod T, injective_slideMapFwd.injOn, ?_⟩
  intro w hw
  obtain ⟨p, hp⟩ := surjective_slideMapFwd (d := d) hR w
  refine ⟨p, ?_, hp⟩
  have h2 : p.2 = w.2 := by
    rw [← slideMapFwd_snd d R p, hp]
  change p.2 ∈ T
  rw [h2]
  exact hw

theorem eqOn_slideMapFwd_id_compl {d R : ℝ} (hd : 0 ≤ d) :
    EqOn (slideMapFwd d R) id (slideSupportLong R)ᶜ := by
  intro p hp
  simp only [slideSupportLong, mem_compl_iff, mem_ofPred_eq, not_and_or, not_le] at hp
  rcases hp with h | h
  · exact slideMapFwd_eq_self_of_width hd h.le
  · exact slideMapFwd_eq_self_of_taper h.le

theorem mapsTo_slideMapFwd_slideSupportLong {d R : ℝ} :
    MapsTo (slideMapFwd d R) (slideSupportLong R) (slideSupportLong R) := by
  rintro p ⟨h1, h2⟩
  obtain ⟨hlo, hhi⟩ := abs_le.mp h2
  have hnn := slideAmountLong_nonneg d R p
  have hmax : slideAmountLong d R p ≤ max 0 (slideTaperRad R p) :=
    max_le_max (le_refl 0) (min_le_right _ _)
  have hself := le_abs_self p.1
  have hle : slideAmountLong d R p ≤ R - p.1 := by
    refine le_trans hmax (max_le (by linarith) ?_)
    simp only [slideTaperRad]
    linarith
  refine ⟨h1, ?_⟩
  have hfst : (slideMapFwd d R p).1 = p.1 + slideAmountLong d R p := rfl
  rw [hfst, abs_le]
  constructor <;> linarith

theorem mapsTo_slideMapFwd_of_subset {d R : ℝ} (hd : 0 ≤ d) {T : Set (ℝ × ℝ × ℝ)}
    (hT : slideSupportLong R ⊆ T) : MapsTo (slideMapFwd d R) T T := by
  intro p hp
  by_cases hC : p ∈ slideSupportLong R
  · exact hT (mapsTo_slideMapFwd_slideSupportLong hC)
  · rw [eqOn_slideMapFwd_id_compl hd hC]
    exact hp

theorem mapsTo_slideMapFwd_slideEndpointHalfSpace {d R : ℝ} :
    MapsTo (slideMapFwd d R) slideEndpointHalfSpace slideEndpointHalfSpace := by
  intro p hp
  have hx : (0 : ℝ) ≤ p.1 := hp
  have hnn := slideAmountLong_nonneg d R p
  change (0 : ℝ) ≤ (slideMapFwd d R p).1
  rw [slideMapFwd_fst]
  linarith

theorem slideMapFwd_mem_slideEndpointPlane_iff {d R : ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ slideEndpointHalfSpace) :
    slideMapFwd d R p ∈ slideEndpointPlane ↔
      p ∈ slideEndpointPlane ∧ slideMapFwd d R p = p := by
  have hx : (0 : ℝ) ≤ p.1 := hp
  have hnn := slideAmountLong_nonneg d R p
  constructor
  · intro h
    have h0 : p.1 + slideAmountLong d R p = 0 := h
    have hx0 : p.1 = 0 := by linarith
    have ha0 : slideAmountLong d R p = 0 := by linarith
    exact ⟨hx0, slideMapFwd_eq_self_iff.mpr ha0⟩
  · rintro ⟨hx0, hfix⟩
    change (slideMapFwd d R p).1 = 0
    rw [hfix]
    exact hx0

theorem slideAmountLong_eq_zero_iff_of_fst_eq_zero {d R : ℝ} {p : ℝ × ℝ × ℝ} (hd : 0 < d)
    (hR : 0 < R) (hp : p.1 = 0) : slideAmountLong d R p = 0 ↔ 1 ≤ |p.2.1| + |p.2.2| := by
  have htaper : slideTaperRad R p = R / 2 := by
    simp only [slideTaperRad, hp, abs_zero, sub_zero]
  constructor
  · intro h
    rcases le_or_gt 1 (|p.2.1| + |p.2.2|) with hcon | hcon
    · exact hcon
    · exfalso
      have hw : 0 < slideWidthScaled d p := by
        simp only [slideWidthScaled]
        exact mul_pos hd (by linarith)
      have hmin : 0 < min (slideWidthScaled d p) (slideTaperRad R p) :=
        lt_min hw (by rw [htaper]; linarith)
      have hpos : 0 < slideAmountLong d R p := by
        refine lt_of_lt_of_le hmin ?_
        exact le_max_right _ _
      linarith
  · intro h
    exact slideAmountLong_eq_zero_of_width hd.le h

theorem slideMapFwd_eq_self_iff_of_fst_eq_zero {d R : ℝ} {p : ℝ × ℝ × ℝ} (hd : 0 < d)
    (hR : 0 < R) (hp : p.1 = 0) : slideMapFwd d R p = p ↔ 1 ≤ |p.2.1| + |p.2.2| :=
  slideMapFwd_eq_self_iff.trans (slideAmountLong_eq_zero_iff_of_fst_eq_zero hd hR hp)

theorem not_mapsTo_slideMapFwd_slideEndpointPlane {d R : ℝ} (hd : 0 < d) (hR : 0 < R) :
    ¬MapsTo (slideMapFwd d R) slideEndpointPlane slideEndpointPlane := by
  intro hmaps
  have hplane : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ slideEndpointPlane := rfl
  have hhalf : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ slideEndpointHalfSpace := by
    change (0 : ℝ) ≤ (0 : ℝ)
    exact le_rfl
  have hfix := (slideMapFwd_mem_slideEndpointPlane_iff (d := d) (R := R) hhalf).mp (hmaps hplane)
  have hw := (slideMapFwd_eq_self_iff_of_fst_eq_zero hd hR
    (p := ((0 : ℝ), (0 : ℝ), (0 : ℝ))) rfl).mp hfix.2
  norm_num at hw

theorem le_slideMapFwd_fst_of_mem_axis {d R : ℝ} {p : ℝ × ℝ × ℝ} (hd : 0 ≤ d)
    (hy : p.2.1 = 0) (hz : p.2.2 = 0) (hx : 0 ≤ p.1) :
    min d (R / 2) ≤ (slideMapFwd d R p).1 := by
  have hw : slideWidthScaled d p = d := by
    simp only [slideWidthScaled, hy, hz, abs_zero]
    ring
  rw [slideMapFwd_fst]
  rcases le_or_gt R p.1 with hcase | hcase
  · have hhalf : min d (R / 2) ≤ R / 2 := min_le_right _ _
    have hnn := slideAmountLong_nonneg d R p
    linarith
  · have hT : slideTaperRad R p = (R - p.1) / 2 := by
      simp only [slideTaperRad, abs_of_nonneg hx]
    have hamount : slideAmountLong d R p = min d ((R - p.1) / 2) := by
      simp only [slideAmountLong, hw, hT]
      exact max_eq_right (le_min hd (by linarith))
    rw [hamount]
    rcases le_total d ((R - p.1) / 2) with h | h
    · rw [min_eq_left h]
      have hdle := min_le_left d (R / 2)
      linarith
    · rw [min_eq_right h]
      have hRle := min_le_right d (R / 2)
      linarith

theorem not_surjOn_slideMapFwd_slideEndpointHalfSpace {d R : ℝ} (hd : 0 < d) (hR : 0 < R) :
    ¬SurjOn (slideMapFwd d R) slideEndpointHalfSpace slideEndpointHalfSpace := by
  intro hsurj
  have htpos : 0 < min d (R / 2) := lt_min hd (by linarith)
  have hw : (min d (R / 2) / 2, (0 : ℝ), (0 : ℝ)) ∈ slideEndpointHalfSpace := by
    change (0 : ℝ) ≤ min d (R / 2) / 2
    linarith
  obtain ⟨p, hp, hpe⟩ := hsurj hw
  have hsnd : p.2 = ((0 : ℝ), (0 : ℝ)) := by
    rw [← slideMapFwd_snd d R p, hpe]
  have hy : p.2.1 = 0 := by rw [hsnd]
  have hz : p.2.2 = 0 := by rw [hsnd]
  have hkey := le_slideMapFwd_fst_of_mem_axis (d := d) (R := R) hd.le hy hz hp
  rw [hpe] at hkey
  have hkey' : min d (R / 2) ≤ min d (R / 2) / 2 := hkey
  linarith

theorem disjoint_slideMapFwd_image_slideBandA {d R a b c : ℝ} (hd : 0 ≤ d)
    (hR : c + 2 * d ≤ R) (hb : b < d) :
    Disjoint (slideMapFwd d R '' slideBandA c) (slideBandQ a b) := by
  rw [Set.disjoint_left]
  rintro w ⟨p, ⟨hz, -, hx0, hx1⟩, rfl⟩ ⟨hy, -, -, hw2⟩
  have hpy : p.2.1 = 0 := hy
  have hwidth : slideWidthScaled d p = d := by
    simp only [slideWidthScaled, hpy, hz, abs_zero]
    ring
  have htaper : d ≤ slideTaperRad R p := by
    simp only [slideTaperRad, abs_of_nonneg hx0]
    linarith
  have hamount : slideAmountLong d R p = d := by
    simp only [slideAmountLong, hwidth, min_eq_left htaper, max_eq_right hd]
  have hfirst : (slideMapFwd d R p).1 = p.1 + d := by
    simp only [slideMapFwd, hamount]
  rw [hfirst] at hw2
  linarith

theorem not_disjoint_image_slideBandA_of_origin_fixed {a b c : ℝ}
    {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hc : 0 ≤ c) (ha : a ≤ 0) (hb : 0 ≤ b)
    (hfix : h ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ), (0 : ℝ))) :
    ¬Disjoint (h '' slideBandA c) (slideBandQ a b) := by
  intro hdisj
  have hA : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ slideBandA c := by
    refine ⟨rfl, ?_, ?_⟩
    · simp only [abs_zero]
      exact zero_le_one
    · rw [Set.mem_Icc]
      exact ⟨le_rfl, hc⟩
  have hQ : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ slideBandQ a b := by
    refine ⟨rfl, ?_, ?_⟩
    · simp only [abs_zero]
      exact zero_le_one
    · rw [Set.mem_Icc]
      exact ⟨ha, hb⟩
  exact Set.disjoint_left.mp hdisj ⟨_, hA, hfix⟩ hQ

theorem exists_slideMapFwd_parameters (b c : ℝ) :
    ∃ d R : ℝ, 0 < d ∧ b < d ∧ c + 2 * d ≤ R :=
  ⟨max (b + 1) 1, c + 2 * max (b + 1) 1,
    lt_of_lt_of_le one_pos (le_max_right _ _),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), le_refl _⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/ModelSlideFwd.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchSlideSeparation.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

structure IsBranchSlideChart (R c a b : ℝ) (P Q : Set M)
    (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) : Prop where
  isPiecewiseAffineOn_chart : IsPiecewiseAffineOn e e.source
  isPiecewiseAffineOn_symm : IsPiecewiseAffineOn e.symm e.target
  slideSupportLong_subset : slideSupportLong R ⊆ e.target
  slideBandA_subset : slideBandA c ⊆ e.target
  slideBandQ_subset : slideBandQ a b ⊆ e.target
  sheet_eq : P = e.symm '' slideBandA c
  crossing_eq : Q = e.symm '' slideBandQ a b

def HasBranchSlideChart (R c a b : ℝ) (P Q : Set M) : Prop :=
  ∃ e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ), IsBranchSlideChart R c a b P Q e

omit [NormedSpace ℝ M] in
theorem isCompact_symm_image_slideSupportLong {R : ℝ}
    {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (hsub : slideSupportLong R ⊆ e.target) :
    IsCompact (e.symm '' slideSupportLong R) :=
  (isCompact_slideSupportLong R).image_of_continuousOn (e.continuousOn_symm.mono hsub)

omit [NormedSpace ℝ M] in
theorem symm_image_subset_source {T : Set (ℝ × ℝ × ℝ)}
    {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (hsub : T ⊆ e.target) :
    e.symm '' T ⊆ e.source := by
  rintro x ⟨p, hp, rfl⟩
  exact e.map_target (hsub hp)

namespace IsBranchSlideChart

variable {R c a b : ℝ} {P Q : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}

theorem sheet_subset_source (h : IsBranchSlideChart R c a b P Q e) : P ⊆ e.source := by
  rw [h.sheet_eq]
  exact symm_image_subset_source h.slideBandA_subset

theorem crossing_subset_source (h : IsBranchSlideChart R c a b P Q e) : Q ⊆ e.source := by
  rw [h.crossing_eq]
  exact symm_image_subset_source h.slideBandQ_subset

theorem support_subset_source (h : IsBranchSlideChart R c a b P Q e) :
    e.symm '' slideSupportLong R ⊆ e.source :=
  symm_image_subset_source h.slideSupportLong_subset

theorem isCompact_support (h : IsBranchSlideChart R c a b P Q e) :
    IsCompact (e.symm '' slideSupportLong R) :=
  isCompact_symm_image_slideSupportLong h.slideSupportLong_subset

end IsBranchSlideChart

omit [NormedSpace ℝ M] in
theorem eqOn_chartSlideLong_id_compl {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) :
    EqOn (e.conjugateMap (slideMapLong d R)) id (e.symm '' slideSupportLong R)ᶜ :=
  e.conjugateMap_eqOn_compl (eqOn_slideMapLong_id_compl hd)

omit [NormedSpace ℝ M] in
theorem mapsTo_chartSlideLong_of_forall_mem_iff {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) (hsub : slideSupportLong R ⊆ e.target)
    {T : Set (ℝ × ℝ)} {B : Set M} (hB : ∀ x ∈ e.source, x ∈ B ↔ (e x).2 ∈ T) :
    MapsTo (e.conjugateMap (slideMapLong d R)) B B := by
  intro x hx
  by_cases hxs : x ∈ e.source
  · rw [e.conjugateMap_of_mem _ hxs]
    have hmem : slideMapLong d R (e x) ∈ e.target :=
      mapsTo_slideMapLong_of_subset hd hsub (e.map_source hxs)
    refine (hB _ (e.map_target hmem)).mpr ?_
    rw [e.right_inv hmem]
    exact mapsTo_slideMapLong_prod (d := d) (R := R) T ((hB x hxs).mp hx)
  · rw [e.conjugateMap_of_notMem _ hxs]
    exact hx

omit [NormedSpace ℝ M] in
theorem mapsTo_chartSlideLong_boundary {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) (hsub : slideSupportLong R ⊆ e.target)
    {B : Set M} (hB : ∀ x ∈ e.source, x ∈ B ↔ (e x).2.2 = 0) :
    MapsTo (e.conjugateMap (slideMapLong d R)) B B :=
  mapsTo_chartSlideLong_of_forall_mem_iff hd e hsub (T := {q : ℝ × ℝ | q.2 = 0}) hB

omit [NormedSpace ℝ M] in
theorem mapsTo_chartSlideLong_halfSpace {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)) (hsub : slideSupportLong R ⊆ e.target)
    {N : Set M} (hN : ∀ x ∈ e.source, x ∈ N ↔ 0 ≤ (e x).2.2) :
    MapsTo (e.conjugateMap (slideMapLong d R)) N N :=
  mapsTo_chartSlideLong_of_forall_mem_iff hd e hsub (T := {q : ℝ × ℝ | 0 ≤ q.2}) hN

variable [FiniteDimensional ℝ M]

theorem exists_supported_separation_of_isBranchSlideChart {R c a b d : ℝ} {P Q : Set M}
    {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (hchart : IsBranchSlideChart R c a b P Q e)
    (hd : 0 ≤ d) (hR : c + 2 * d ≤ R) (hca : c - d < a) :
    ∃ h : M → M, IsPiecewiseAffineOn h univ ∧ Function.Injective h ∧
      EqOn h id (e.symm '' slideSupportLong R)ᶜ ∧ Disjoint (h '' P) Q := by
  refine ⟨e.conjugateMap (slideMapLong d R), isPiecewiseAffineOn_chartSlideLong hd e
    hchart.isPiecewiseAffineOn_chart hchart.isPiecewiseAffineOn_symm
    hchart.slideSupportLong_subset, injective_chartSlideLong hd e hchart.slideSupportLong_subset,
    eqOn_chartSlideLong_id_compl hd e, ?_⟩
  rw [hchart.sheet_eq, hchart.crossing_eq]
  exact disjoint_chartSlideLong_image hd hR hca e hchart.slideSupportLong_subset
    hchart.slideBandA_subset hchart.slideBandQ_subset

theorem exists_supported_separation_of_isBranchSlideChart_boundary {R c a b d : ℝ}
    {P Q B : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hchart : IsBranchSlideChart R c a b P Q e) (hd : 0 ≤ d) (hR : c + 2 * d ≤ R)
    (hca : c - d < a) (hB : ∀ x ∈ e.source, x ∈ B ↔ (e x).2.2 = 0) :
    ∃ h : M → M, IsPiecewiseAffineOn h univ ∧ Function.Injective h ∧
      EqOn h id (e.symm '' slideSupportLong R)ᶜ ∧ Disjoint (h '' P) Q ∧
      h '' (e.symm '' slideSupportLong R ∩ B) ⊆ B := by
  have hmaps := mapsTo_chartSlideLong_boundary (d := d) hd e hchart.slideSupportLong_subset hB
  refine ⟨e.conjugateMap (slideMapLong d R), isPiecewiseAffineOn_chartSlideLong hd e
    hchart.isPiecewiseAffineOn_chart hchart.isPiecewiseAffineOn_symm
    hchart.slideSupportLong_subset, injective_chartSlideLong hd e hchart.slideSupportLong_subset,
    eqOn_chartSlideLong_id_compl hd e, ?_, ?_⟩
  · rw [hchart.sheet_eq, hchart.crossing_eq]
    exact disjoint_chartSlideLong_image hd hR hca e hchart.slideSupportLong_subset
      hchart.slideBandA_subset hchart.slideBandQ_subset
  · rintro y ⟨x, hx, rfl⟩
    exact hmaps hx.2

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchSlideSeparation.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/BranchSlideEndpoint.lean ======
section


open Set Topology

namespace OpenPartialHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem mapsTo_conjugateMap (e : _root_.OpenPartialHomeomorph X Y) {k : Y → Y}
    (hmap : MapsTo k e.target e.target) {A : Set X} {B : Set Y}
    (hcoord : ∀ x ∈ e.source, x ∈ A ↔ e x ∈ B) (hB : MapsTo k (e.target ∩ B) B) :
    MapsTo (e.conjugateMap k) A A := by
  intro x hx
  by_cases hxs : x ∈ e.source
  · rw [e.conjugateMap_of_mem _ hxs]
    have hmem : k (e x) ∈ e.target := hmap (e.map_source hxs)
    refine (hcoord _ (e.map_target hmem)).mpr ?_
    rw [e.right_inv hmem]
    exact hB ⟨e.map_source hxs, (hcoord x hxs).mp hx⟩
  · rw [e.conjugateMap_of_notMem _ hxs]
    exact hx

end OpenPartialHomeomorph

namespace DifferentialGeometry.Topology.PiecewiseLinear

section Topological

variable {X : Type*} [TopologicalSpace X]

theorem injective_chartSlideFwd {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph X (ℝ × ℝ × ℝ)) (hsub : slideSupportLong R ⊆ e.target) :
    Function.Injective (e.conjugateMap (slideMapFwd d R)) := by
  have hmaps := mapsTo_slideMapFwd_of_subset (d := d) hd hsub
  intro x y hxy
  by_cases hx : x ∈ e.source
  · by_cases hy : y ∈ e.source
    · rw [e.conjugateMap_of_mem _ hx, e.conjugateMap_of_mem _ hy] at hxy
      have h1 : slideMapFwd d R (e x) ∈ e.target := hmaps (e.map_source hx)
      have h2 : slideMapFwd d R (e y) ∈ e.target := hmaps (e.map_source hy)
      have hslide : slideMapFwd d R (e x) = slideMapFwd d R (e y) := by
        have hc := congrArg e hxy
        rwa [e.right_inv h1, e.right_inv h2] at hc
      have hex : e x = e y := injective_slideMapFwd hslide
      have hs := congrArg e.symm hex
      rwa [e.left_inv hx, e.left_inv hy] at hs
    · rw [e.conjugateMap_of_mem _ hx, e.conjugateMap_of_notMem _ hy] at hxy
      exact absurd (hxy ▸ e.map_target (hmaps (e.map_source hx))) hy
  · by_cases hy : y ∈ e.source
    · rw [e.conjugateMap_of_notMem _ hx, e.conjugateMap_of_mem _ hy] at hxy
      exact absurd (hxy.symm ▸ e.map_target (hmaps (e.map_source hy))) hx
    · rwa [e.conjugateMap_of_notMem _ hx, e.conjugateMap_of_notMem _ hy] at hxy

theorem eqOn_chartSlideFwd_id_compl {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph X (ℝ × ℝ × ℝ)) :
    EqOn (e.conjugateMap (slideMapFwd d R)) id (e.symm '' slideSupportLong R)ᶜ :=
  e.conjugateMap_eqOn_compl (eqOn_slideMapFwd_id_compl hd)

theorem disjoint_chartSlideFwd_image {d R a b c : ℝ} (hd : 0 ≤ d) (hR : c + 2 * d ≤ R)
    (hb : b < d) (e : OpenPartialHomeomorph X (ℝ × ℝ × ℝ))
    (hsub : slideSupportLong R ⊆ e.target) (hA : slideBandA c ⊆ e.target)
    (hQ : slideBandQ a b ⊆ e.target) :
    Disjoint (e.conjugateMap (slideMapFwd d R) '' (e.symm '' slideBandA c))
      (e.symm '' slideBandQ a b) := by
  have hmaps := mapsTo_slideMapFwd_of_subset (d := d) hd hsub
  rw [Set.disjoint_left]
  rintro w ⟨u, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, hqe⟩
  have hps : e.symm p ∈ e.source := e.map_target (hA hp)
  have hval : e.conjugateMap (slideMapFwd d R) (e.symm p) = e.symm (slideMapFwd d R p) := by
    rw [e.conjugateMap_of_mem _ hps, e.right_inv (hA hp)]
  rw [hval] at hqe
  have h1 : slideMapFwd d R p ∈ e.target := hmaps (hA hp)
  have hpq : slideMapFwd d R p = q := by
    have hcong := congrArg e hqe
    rw [e.right_inv h1, e.right_inv (hQ hq)] at hcong
    exact hcong.symm
  exact Set.disjoint_left.mp (disjoint_slideMapFwd_image_slideBandA (a := a) hd hR hb)
    ⟨p, hp, rfl⟩ (hpq ▸ hq)

theorem mapsTo_chartSlideFwd_of_forall_mem_iff {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph X (ℝ × ℝ × ℝ)) (hsub : slideSupportLong R ⊆ e.target)
    {T : Set (ℝ × ℝ)} {B : Set X} (hB : ∀ x ∈ e.source, x ∈ B ↔ (e x).2 ∈ T) :
    MapsTo (e.conjugateMap (slideMapFwd d R)) B B :=
  e.mapsTo_conjugateMap (B := {p : ℝ × ℝ × ℝ | p.2 ∈ T})
    (mapsTo_slideMapFwd_of_subset hd hsub) hB
    fun _ hp => mapsTo_slideMapFwd_prod (d := d) (R := R) T hp.2

theorem mapsTo_chartSlideFwd_halfSpace {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph X (ℝ × ℝ × ℝ)) (hsub : slideSupportLong R ⊆ e.target)
    {N : Set X} (hN : ∀ x ∈ e.source, x ∈ N ↔ 0 ≤ (e x).1) :
    MapsTo (e.conjugateMap (slideMapFwd d R)) N N :=
  e.mapsTo_conjugateMap (B := slideEndpointHalfSpace)
    (mapsTo_slideMapFwd_of_subset hd hsub) hN
    fun _ hp => mapsTo_slideMapFwd_slideEndpointHalfSpace (d := d) (R := R) hp.2

theorem not_mapsTo_chartSlideFwd_boundaryPlane {d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (e : OpenPartialHomeomorph X (ℝ × ℝ × ℝ)) (hsub : slideSupportLong R ⊆ e.target)
    {B : Set X} (hB : ∀ x ∈ e.source, x ∈ B ↔ (e x).1 = 0) :
    ¬MapsTo (e.conjugateMap (slideMapFwd d R)) B B := by
  intro hmapsB
  have h0 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ slideSupportLong R := by
    refine ⟨?_, ?_⟩
    · change |(0 : ℝ)| + |(0 : ℝ)| ≤ 1
      rw [abs_zero]
      norm_num
    · change |(0 : ℝ)| ≤ R
      rw [abs_zero]
      exact hR.le
  have h0t : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ e.target := hsub h0
  have hxs : e.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ e.source := e.map_target h0t
  have hex : e (e.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ))) = ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
    e.right_inv h0t
  have hxB : e.symm ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ B := by
    refine (hB _ hxs).mpr ?_
    rw [hex]
  have himg := hmapsB hxB
  rw [e.conjugateMap_of_mem _ hxs, hex] at himg
  have hmem : slideMapFwd d R ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ e.target :=
    mapsTo_slideMapFwd_of_subset hd.le hsub h0t
  have hval := (hB _ (e.map_target hmem)).mp himg
  rw [e.right_inv hmem, slideMapFwd_fst] at hval
  have ha : slideAmountLong d R ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := by
    have hz : ((0 : ℝ), (0 : ℝ), (0 : ℝ)).1 = 0 := rfl
    rw [hz] at hval
    linarith
  have hw := (slideAmountLong_eq_zero_iff_of_fst_eq_zero (d := d) (R := R)
    (p := ((0 : ℝ), (0 : ℝ), (0 : ℝ))) hd hR rfl).mp ha
  norm_num at hw

end Topological

section Normed

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]

theorem isPiecewiseAffineOn_chartSlideFwd {d R : ℝ} (hd : 0 ≤ d)
    (e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ))
    (he : IsPiecewiseAffineOn e e.source) (hei : IsPiecewiseAffineOn e.symm e.target)
    (hsub : slideSupportLong R ⊆ e.target) :
    IsPiecewiseAffineOn (e.conjugateMap (slideMapFwd d R)) univ :=
  isPiecewiseAffineOn_conjugateMap e he hei
    (isPiecewiseAffineOn_slideMapFwd.mono e.open_target (subset_univ _))
    (mapsTo_slideMapFwd_of_subset hd hsub) (isCompact_slideSupportLong R) hsub
    (eqOn_slideMapFwd_id_compl hd)

theorem exists_supported_separation_of_isBranchSlideChart_endpoint {R c a b d : ℝ}
    {P Q N : Set M} {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)}
    (hchart : IsBranchSlideChart R c a b P Q e) (hd : 0 ≤ d) (hR : c + 2 * d ≤ R) (hb : b < d)
    (hN : ∀ x ∈ e.source, x ∈ N ↔ 0 ≤ (e x).1) :
    ∃ h : M → M, IsPiecewiseAffineOn h univ ∧ Function.Injective h ∧
      EqOn h id (e.symm '' slideSupportLong R)ᶜ ∧ Disjoint (h '' P) Q ∧ MapsTo h N N := by
  refine ⟨e.conjugateMap (slideMapFwd d R), isPiecewiseAffineOn_chartSlideFwd hd e
    hchart.isPiecewiseAffineOn_chart hchart.isPiecewiseAffineOn_symm
    hchart.slideSupportLong_subset, injective_chartSlideFwd hd e hchart.slideSupportLong_subset,
    eqOn_chartSlideFwd_id_compl hd e, ?_,
    mapsTo_chartSlideFwd_halfSpace hd e hchart.slideSupportLong_subset hN⟩
  rw [hchart.sheet_eq, hchart.crossing_eq]
  exact disjoint_chartSlideFwd_image hd hR hb e hchart.slideSupportLong_subset
    hchart.slideBandA_subset hchart.slideBandQ_subset

omit [FiniteDimensional ℝ M] in
theorem not_mapsTo_boundary_of_isBranchSlideChart_endpoint {R c a b d : ℝ} {P Q B : Set M}
    {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (hchart : IsBranchSlideChart R c a b P Q e)
    (hd : 0 < d) (hR : 0 < R) (hB : ∀ x ∈ e.source, x ∈ B ↔ (e x).1 = 0) :
    ¬MapsTo (e.conjugateMap (slideMapFwd d R)) B B :=
  not_mapsTo_chartSlideFwd_boundaryPlane hd hR e hchart.slideSupportLong_subset hB

end Normed

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/BranchSlideEndpoint.lean ======
