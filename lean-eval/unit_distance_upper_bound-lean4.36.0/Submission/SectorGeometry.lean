import Submission.ArcPaths

namespace Submission.SectorGeometry

open scoped InnerProductSpace RealInnerProductSpace

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The unit radial direction of angle `θ`, transported back to the
Euclidean plane. -/
noncomputable def radialNormal (θ : ℝ) : Plane :=
  Submission.Transport.planeEquiv.symm (Circle.exp θ : ℂ)

/-- The scalar product with a radial direction is the cosine of the
corresponding angular difference. -/
lemma inner_radialNormal_eq_cos
    {c x : Plane} (hx : dist x c = 1) (θ : ℝ) :
    ⟪radialNormal θ, x - c⟫_ℝ =
      Real.cos (Submission.CircleArcs.angleFrom c x - θ) := by
  let z := Submission.ArcPaths.unitDirection c x hx
  have hz :
      (Submission.Transport.planeEquiv (x - c) : ℂ) =
        (Circle.exp (Submission.CircleArcs.angleFrom c x) : Circle) := by
    change (z : ℂ) =
      (Circle.exp (Complex.arg (z : ℂ)) : Circle)
    exact congrArg Subtype.val (Circle.exp_arg z).symm
  rw [← Submission.Transport.planeEquiv.inner_map_map, hz]
  simp [radialNormal, Circle.coe_exp, Complex.exp_mul_I,
    Complex.inner, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Real.cos_sub]

/-- Radial vectors whose principal arguments differ from `θ` by less than
`π / 2` lie strictly in the open half-plane with normal `radialNormal θ`. -/
lemma inner_radialNormal_pos
    {c x : Plane} (hx : dist x c = 1) (θ : ℝ)
    (hangle :
      Submission.CircleArcs.angleFrom c x - θ ∈
        Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    0 < ⟪radialNormal θ, x - c⟫_ℝ := by
  rw [inner_radialNormal_eq_cos hx θ]
  exact Real.cos_pos_of_mem_Ioo hangle

/-- Every radial direction along an arc lies strictly in one selected
half-plane. -/
def FitsOpenHalfPlane
    (n : Plane) (a : Σ _c : Plane, Plane × Plane) : Prop :=
  ∀ x ∈ Submission.CircleArcs.arcCarrier a,
    0 < ⟪n, x - a.1⟫_ℝ

/-- A unit-circle centre is determined by one endpoint and the principal
argument of the radial vector from the centre to that endpoint. -/
lemma center_eq_of_unit_dist_of_angleFrom_eq
    {c d x : Plane} (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hangle :
      Submission.CircleArcs.angleFrom c x =
        Submission.CircleArcs.angleFrom d x) :
    c = d := by
  let zc := Submission.ArcPaths.unitDirection c x hxc
  let zd := Submission.ArcPaths.unitDirection d x hxd
  have hz : zc = zd := by
    change Submission.ArcPaths.unitDirection c x hxc =
      Submission.ArcPaths.unitDirection d x hxd
    apply Circle.injective_arg
    simpa only [Submission.ArcPaths.unitDirection_arg] using hangle
  have hsub : x - c = x - d := by
    apply Submission.Transport.planeEquiv.injective
    exact congrArg Subtype.val hz
  calc
    c = x - (x - c) := by abel
    _ = x - (x - d) := by rw [hsub]
    _ = d := by abel

/-- Four closed quarter-circle sectors cover all principal arguments.
Their overlaps at the three cut angles ensure that only adjacent pairs
strictly straddling a cut are exceptional. -/
inductive SectorIndex
  | lowerLeft
  | lowerRight
  | upperRight
  | upperLeft
  deriving DecidableEq

instance SectorIndex.instFintype : Fintype SectorIndex :=
  ⟨⟨{SectorIndex.lowerLeft, SectorIndex.lowerRight, SectorIndex.upperRight,
      SectorIndex.upperLeft}, by decide⟩, by intro x; cases x <;> decide⟩

namespace SectorIndex

def lower : SectorIndex → ℝ
  | lowerLeft => -Real.pi
  | lowerRight => -(Real.pi / 2)
  | upperRight => 0
  | upperLeft => Real.pi / 2

def upper : SectorIndex → ℝ
  | lowerLeft => -(Real.pi / 2)
  | lowerRight => 0
  | upperRight => Real.pi / 2
  | upperLeft => Real.pi

def middle : SectorIndex → ℝ
  | lowerLeft => -(3 * Real.pi / 4)
  | lowerRight => -(Real.pi / 4)
  | upperRight => Real.pi / 4
  | upperLeft => 3 * Real.pi / 4

/-- A direction transverse to the radial middle of a sector. Along every
positively oriented arc in that sector, projection to this direction is
strictly increasing. -/
noncomputable def sweepNormal (k : SectorIndex) : Plane :=
  radialNormal (middle k + Real.pi / 2)

/-- Projection to the common sweep direction of a sector. -/
noncomputable def sweepCoord (k : SectorIndex) (x : Plane) : ℝ :=
  ⟪sweepNormal k, x⟫_ℝ

def Contains (k : SectorIndex) (θ : ℝ) : Prop :=
  lower k ≤ θ ∧ θ ≤ upper k

lemma lower_lt_upper (k : SectorIndex) :
    k.lower < k.upper := by
  cases k <;>
    simp only [lower, upper] <;>
    linarith [Real.pi_pos]

lemma upper_sub_pi_div_two (k : SectorIndex) :
    k.upper - Real.pi / 2 = k.lower := by
  cases k <;> simp [lower, upper] <;> ring

lemma lower_add_pi_div_two (k : SectorIndex) :
    k.lower + Real.pi / 2 = k.upper := by
  cases k <;> simp [lower, upper]
  all_goals ring

lemma exists_contains {θ : ℝ}
    (hlo : -Real.pi ≤ θ) (hhi : θ ≤ Real.pi) :
    ∃ k : SectorIndex, k.Contains θ := by
  by_cases h₀ : θ ≤ -(Real.pi / 2)
  · exact ⟨lowerLeft, hlo, h₀⟩
  · by_cases h₁ : θ ≤ 0
    · exact ⟨lowerRight, le_of_not_ge h₀, h₁⟩
    · by_cases h₂ : θ ≤ Real.pi / 2
      · exact ⟨upperRight, le_of_not_ge h₁, h₂⟩
      · exact ⟨upperLeft, le_of_not_ge h₂, hhi⟩

lemma sub_middle_mem_Ioo (k : SectorIndex) {θ : ℝ}
    (hθ : k.Contains θ) :
    θ - k.middle ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  change -(Real.pi / 2) < θ - k.middle ∧
    θ - k.middle < Real.pi / 2
  rcases hθ with ⟨hlo, hhi⟩
  cases k <;>
    simp only [lower, upper, middle] at hlo hhi ⊢ <;>
    constructor <;> linarith [Real.pi_pos]

lemma inner_sweepNormal_eq_sin
    (k : SectorIndex) {c x : Plane} (hx : dist x c = 1) :
    ⟪sweepNormal k, x - c⟫_ℝ =
      Real.sin (Submission.CircleArcs.angleFrom c x - k.middle) := by
  rw [sweepNormal, inner_radialNormal_eq_cos hx]
  convert Real.cos_sub_pi_div_two
    (Submission.CircleArcs.angleFrom c x - k.middle) using 1
  all_goals ring

/-- Sweep-coordinate displacement from a unit-circle centre is the sine of
the centered principal argument. -/
lemma sweepCoord_sub_center_eq_sin
    (k : SectorIndex) {c x : Plane} (hx : dist x c = 1) :
    k.sweepCoord x - k.sweepCoord c =
      Real.sin (Submission.CircleArcs.angleFrom c x - k.middle) := by
  rw [← inner_sweepNormal_eq_sin k hx]
  simp [sweepCoord, inner_sub_right]

/-- The fixed-sector circular arcs are strictly monotone for one common
linear projection. -/
lemma sweepCoord_lt_of_angleFrom_lt
    (k : SectorIndex) {c x y : Plane}
    (hx : dist x c = 1) (hy : dist y c = 1)
    (hxSector : k.Contains (Submission.CircleArcs.angleFrom c x))
    (hySector : k.Contains (Submission.CircleArcs.angleFrom c y))
    (hxy :
      Submission.CircleArcs.angleFrom c x <
        Submission.CircleArcs.angleFrom c y) :
    sweepCoord k x < sweepCoord k y := by
  have hxMiddle := k.sub_middle_mem_Ioo hxSector
  have hyMiddle := k.sub_middle_mem_Ioo hySector
  have hsin :
      Real.sin (Submission.CircleArcs.angleFrom c x - k.middle) <
        Real.sin (Submission.CircleArcs.angleFrom c y - k.middle) := by
    apply Real.strictMonoOn_sin
    · exact ⟨hxMiddle.1.le, hxMiddle.2.le⟩
    · exact ⟨hyMiddle.1.le, hyMiddle.2.le⟩
    · linarith
  have hxInner := inner_sweepNormal_eq_sin k hx
  have hyInner := inner_sweepNormal_eq_sin k hy
  simp only [inner_sub_right] at hxInner hyInner
  change ⟪k.sweepNormal, x⟫_ℝ < ⟪k.sweepNormal, y⟫_ℝ
  linarith

/-- Two angles in one closed quarter-sector differ by strictly less than
`π`.  The deliberately loose strict estimate is what separates the two
possible endpoint germs of a positively oriented selected arc. -/
lemma sub_lt_pi_of_contains (k : SectorIndex) {θ φ : ℝ}
    (hθ : k.Contains θ) (hφ : k.Contains φ) :
    φ - θ < Real.pi := by
  rcases hθ with ⟨hθl, hθu⟩
  rcases hφ with ⟨hφl, hφu⟩
  cases k <;>
    simp only [lower, upper] at hθl hθu hφl hφu <;>
    linarith [Real.pi_pos]

end SectorIndex

/-- Every point of an arc whose endpoints lie in one sector also has its
centered argument in that sector. -/
lemma SectorIndex.contains_angleFrom_of_mem_arcCarrier
    {a : Σ _c : Plane, Plane × Plane} (k : SectorIndex)
    (hleft : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.1))
    (hright : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.2))
    {x : Plane} (hx : x ∈ Submission.CircleArcs.arcCarrier a) :
    k.Contains (Submission.CircleArcs.angleFrom a.1 x) :=
  ⟨hleft.1.trans hx.2.1, hx.2.2.trans hright.2⟩

/-- If both endpoint arguments lie in one quarter-circle sector, the whole
closed selected arc fits the corresponding open half-plane. -/
lemma fitsOpenHalfPlane_of_endpoints_in_sector
    {a : Σ _c : Plane, Plane × Plane} (k : SectorIndex)
    (hleft : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.1))
    (hright : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.2)) :
    FitsOpenHalfPlane (radialNormal k.middle) a := by
  intro x hx
  apply inner_radialNormal_pos hx.1
  apply k.sub_middle_mem_Ioo
  exact
    ⟨hleft.1.trans hx.2.1,
      hx.2.2.trans hright.2⟩

/-- Projection to the sector sweep direction strictly preserves the
angular order of any two points on a selected arc whose endpoints lie in
that sector. -/
lemma sweepCoord_lt_of_mem_arcCarrier
    {a : Σ _c : Plane, Plane × Plane} (k : SectorIndex)
    (hleft : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.1))
    (hright : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.2))
    {x y : Plane} (hx : x ∈ Submission.CircleArcs.arcCarrier a)
    (hy : y ∈ Submission.CircleArcs.arcCarrier a)
    (hxy :
      Submission.CircleArcs.angleFrom a.1 x <
        Submission.CircleArcs.angleFrom a.1 y) :
    k.sweepCoord x < k.sweepCoord y := by
  apply k.sweepCoord_lt_of_angleFrom_lt hx.1 hy.1
  · exact ⟨hleft.1.trans hx.2.1, hx.2.2.trans hright.2⟩
  · exact ⟨hleft.1.trans hy.2.1, hy.2.2.trans hright.2⟩
  · exact hxy

/-- The parametrized selected arc is strictly monotone in the common sweep
coordinate of its sector. -/
lemma sweepCoord_arcPath_strictMono
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ Submission.CircleArcs.arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.1))
    (hright : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.2)) :
    StrictMono fun t : unitInterval =>
      k.sweepCoord (Submission.ArcPaths.arcPath P a ha t) := by
  intro s t hst
  have hsCarrier :
      Submission.ArcPaths.arcPath P a ha s ∈
        Submission.CircleArcs.arcCarrier a := by
    rw [← Submission.ArcPaths.range_arcPath P a ha]
    exact ⟨s, rfl⟩
  have htCarrier :
      Submission.ArcPaths.arcPath P a ha t ∈
        Submission.CircleArcs.arcCarrier a := by
    rw [← Submission.ArcPaths.range_arcPath P a ha]
    exact ⟨t, rfl⟩
  apply k.sweepCoord_lt_of_angleFrom_lt
    hsCarrier.1 htCarrier.1
  · exact
      ⟨hleft.1.trans hsCarrier.2.1,
        hsCarrier.2.2.trans hright.2⟩
  · exact
      ⟨hleft.1.trans htCarrier.2.1,
        htCarrier.2.2.trans hright.2⟩
  · exact
      Submission.ArcPaths.angleFrom_arcPath_strictMono P a ha hst

/-- Two distinct common points of two distinct unit circles are antipodal
after translating one point from each circle to its centre. -/
lemma sum_eq_sum_of_four_unit_dists
    {c d x y : Plane} (hcd : c ≠ d) (hxy : x ≠ y)
    (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hyc : dist y c = 1) (hyd : dist y d = 1) :
    x + y = c + d := by
  let A : Plane := d - c
  let B : Plane := y - x
  let W : Plane := x + y - c - d
  have hA : A ≠ 0 := by
    simpa [A, sub_eq_zero] using hcd.symm
  have hB : B ≠ 0 := by
    simpa [B, sub_eq_zero] using hxy.symm
  have hAB : ⟪A, B⟫_ℝ = 0 := by
    simpa [A, B] using
      (EuclideanGeometry.inner_vsub_vsub_of_dist_eq_of_dist_eq
        (hxc.trans hyc.symm) (hxd.trans hyd.symm))
  let b : Fin 2 → Plane := ![A, B]
  have hb : LinearIndependent ℝ b := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
    · intro i
      fin_cases i <;> simp [b, hA, hB]
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [b, real_inner_comm]
  have hxA :
      ⟪x - c, A⟫_ℝ = dist c d ^ 2 / 2 := by
    apply
      (AffineSubspace.mem_perpBisector_iff_inner_eq
        (c := x) (p₁ := c) (p₂ := d)).1
    exact
      (AffineSubspace.mem_perpBisector_iff_dist_eq).2
        (by simpa [dist_comm] using hxc.trans hxd.symm)
  have hyA :
      ⟪y - c, A⟫_ℝ = dist c d ^ 2 / 2 := by
    apply
      (AffineSubspace.mem_perpBisector_iff_inner_eq
        (c := y) (p₁ := c) (p₂ := d)).1
    exact
      (AffineSubspace.mem_perpBisector_iff_dist_eq).2
        (by simpa [dist_comm] using hyc.trans hyd.symm)
  have hAA : ⟪A, A⟫_ℝ = dist c d ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖d - c‖ ^ 2 = dist c d ^ 2
    rw [← dist_eq_norm, dist_comm]
  have hWA : ⟪W, A⟫_ℝ = 0 := by
    calc
      ⟪W, A⟫_ℝ =
          ⟪x - c, A⟫_ℝ + ⟪y - c, A⟫_ℝ - ⟪A, A⟫_ℝ := by
            simp only [W, A, inner_sub_left, inner_add_left]
            ring
      _ = 0 := by rw [hxA, hyA, hAA]; ring
  have hcB :
      ⟪c - x, B⟫_ℝ = dist x y ^ 2 / 2 := by
    apply
      (AffineSubspace.mem_perpBisector_iff_inner_eq
        (c := c) (p₁ := x) (p₂ := y)).1
    exact
      (AffineSubspace.mem_perpBisector_iff_dist_eq).2
        (by simpa [dist_comm] using hxc.trans hyc.symm)
  have hdB :
      ⟪d - x, B⟫_ℝ = dist x y ^ 2 / 2 := by
    apply
      (AffineSubspace.mem_perpBisector_iff_inner_eq
        (c := d) (p₁ := x) (p₂ := y)).1
    exact
      (AffineSubspace.mem_perpBisector_iff_dist_eq).2
        (by simpa [dist_comm] using hxd.trans hyd.symm)
  have hBB : ⟪B, B⟫_ℝ = dist x y ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
    change ‖y - x‖ ^ 2 = dist x y ^ 2
    rw [← dist_eq_norm, dist_comm]
  have hWB : ⟪W, B⟫_ℝ = 0 := by
    calc
      ⟪W, B⟫_ℝ =
          ⟪B, B⟫_ℝ - ⟪c - x, B⟫_ℝ - ⟪d - x, B⟫_ℝ := by
            simp only [W, B, inner_sub_left, inner_add_left]
            ring
      _ = 0 := by rw [hBB, hcB, hdB]; ring
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    hb.span_eq_top_of_card_eq_finrank' (by simp)
  have horth : W ∈ (Submodule.span ℝ (Set.range b))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro z hz
      obtain ⟨i, rfl⟩ := hz
      fin_cases i
      · simpa [b] using hWA
      · simpa [b] using hWB
    · simp
    · intro u v hu hv hWu hWv
      simp [inner_add_right, hWu, hWv]
    · intro r u hu hWu
      simp [inner_smul_right, hWu]
  have hW : W = 0 := by
    rw [hspan] at horth
    simpa using horth
  apply sub_eq_zero.mp
  have : x + y - (c + d) = 0 := by
    calc
      x + y - (c + d) = W := by simp [W]; abel
      _ = 0 := hW
  exact this

/-- Two different unit circles have at most one common point whose two
selected radial directions lie in the same open half-plane. -/
lemma eq_of_four_unit_dists_of_same_openHalfPlane
    (n : Plane) {c d x y : Plane} (hcd : c ≠ d)
    (hxc : dist x c = 1) (hxd : dist x d = 1)
    (hyc : dist y c = 1) (hyd : dist y d = 1)
    (hxn : 0 < ⟪n, x - c⟫_ℝ)
    (hyn : 0 < ⟪n, y - d⟫_ℝ) :
    x = y := by
  by_contra hxy
  have hsum :=
    sum_eq_sum_of_four_unit_dists hcd hxy hxc hxd hyc hyd
  have hvec : y - d = -(x - c) := by
    apply sub_eq_zero.mp
    calc
      (y - d) - (-(x - c)) = x + y - (c + d) := by abel
      _ = 0 := sub_eq_zero.mpr hsum
  have hinner := congrArg (fun z : Plane => ⟪n, z⟫_ℝ) hvec
  rw [inner_neg_right] at hinner
  nlinarith

lemma left_mem_arcCarrier
    (P : Finset Plane) {a : Σ _c : Plane, Plane × Plane}
    (ha : a ∈ Submission.CircleArcs.arcWitnesses P) :
    a.2.1 ∈ Submission.CircleArcs.arcCarrier a := by
  refine
    ⟨(Finset.mem_filter.1
        (Submission.CircleArcs.arcWitness_left_mem_neighbors P ha)).2.2,
      le_rfl, ?_⟩
  exact (Submission.CircleArcs.arcWitness_angle_lt P ha).le

lemma right_mem_arcCarrier
    (P : Finset Plane) {a : Σ _c : Plane, Plane × Plane}
    (ha : a ∈ Submission.CircleArcs.arcWitnesses P) :
    a.2.2 ∈ Submission.CircleArcs.arcCarrier a := by
  refine
    ⟨(Finset.mem_filter.1
        (Submission.CircleArcs.arcWitness_right_mem_neighbors P ha)).2.2,
      ?_, le_rfl⟩
  exact (Submission.CircleArcs.arcWitness_angle_lt P ha).le

/-- In one open-half-plane class, two different represented simple edges
that share an endpoint have disjoint relative interiors.  For distinct
centres a second intersection is excluded by the antipodal-direction
lemma; for one centre it is excluded by consecutiveness. -/
lemma arcInteriors_disjoint_of_fits_of_common_endpoint
    (P : Finset Plane) (n : Plane)
    {a b : Σ _c : Plane, Plane × Plane}
    (ha : a ∈ Submission.CircleArcs.arcWitnesses P)
    (hb : b ∈ Submission.CircleArcs.arcWitnesses P)
    (hfitA : FitsOpenHalfPlane n a)
    (hfitB : FitsOpenHalfPlane n b)
    (hedge : Submission.CircleArcs.arcEndpoints a ≠
      Submission.CircleArcs.arcEndpoints b)
    {v : Plane} (hvA : v = a.2.1 ∨ v = a.2.2)
    (hvB : v = b.2.1 ∨ v = b.2.2) :
    Disjoint (Submission.CircleArcs.arcInterior a)
      (Submission.CircleArcs.arcInterior b) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  by_cases hcentres : a.1 = b.1
  · have hab :=
      Submission.CircleArcs.arcWitness_eq_of_same_center_of_mem_interiors
        P ha hb hcentres hxA hxB
    exact hedge (congrArg Submission.CircleArcs.arcEndpoints hab)
  · have hxCarrierA : x ∈ Submission.CircleArcs.arcCarrier a :=
      ⟨hxA.1, hxA.2.1.le, hxA.2.2.le⟩
    have hvCarrierB : v ∈ Submission.CircleArcs.arcCarrier b := by
      rcases hvB with rfl | rfl
      · exact left_mem_arcCarrier P hb
      · exact right_mem_arcCarrier P hb
    have hvDistA : dist v a.1 = 1 := by
      rcases hvA with rfl | rfl
      · exact
          (Finset.mem_filter.1
            (Submission.CircleArcs.arcWitness_left_mem_neighbors P ha)).2.2
      · exact
          (Finset.mem_filter.1
            (Submission.CircleArcs.arcWitness_right_mem_neighbors P ha)).2.2
    have hvDistB : dist v b.1 = 1 := hvCarrierB.1
    have hxv : x = v :=
      eq_of_four_unit_dists_of_same_openHalfPlane n hcentres
        hxA.1 hxB.1 hvDistA hvDistB
        (hfitA x hxCarrierA) (hfitB v hvCarrierB)
    have hvP : v ∈ P := by
      rcases hvA with rfl | rfl
      · exact
          (Finset.mem_filter.1
            (Submission.CircleArcs.arcWitness_left_mem_neighbors P ha)).1
      · exact
          (Finset.mem_filter.1
            (Submission.CircleArcs.arcWitness_right_mem_neighbors P ha)).1
    exact
      (Set.disjoint_left.1
        (Submission.CircleArcs.arcInterior_disjoint_points P ha))
        (hxv ▸ hxA) hvP

/-- A continuous real-valued function which never vanishes on a connected
parameter space has a uniform strict sign. -/
lemma continuous_nowhereZero_sign
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (f : X → ℝ) (hf : Continuous f) (hne : ∀ x, f x ≠ 0) :
    (∀ x, 0 < f x) ∨ (∀ x, f x < 0) := by
  let x₀ : X := Classical.choice inferInstance
  rcases lt_or_gt_of_ne (hne x₀) with hneg | hpos
  · right
    intro x
    by_contra hx
    have hxpos : 0 < f x :=
      (le_of_not_gt hx).lt_of_ne (hne x).symm
    obtain ⟨z, hz⟩ :=
      intermediate_value_univ x₀ x hf
        (show (0 : ℝ) ∈ Set.Icc (f x₀) (f x) from
          ⟨hneg.le, hxpos.le⟩)
    exact hne z hz
  · left
    intro x
    by_contra hx
    have hxneg : f x < 0 :=
      (le_of_not_gt hx).lt_of_ne (hne x)
    obtain ⟨z, hz⟩ :=
      intermediate_value_univ x x₀ hf
        (show (0 : ℝ) ∈ Set.Icc (f x) (f x₀) from
          ⟨hxneg.le, hpos.le⟩)
    exact hne z hz

/-- Two disjoint continuous tracks synchronized in one coordinate retain a
uniform strict order in any complementary coordinate. -/
lemma synchronized_secondCoord_order
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (first second : Plane → ℝ) (hsecond : Continuous second)
    (hcoord : Function.Injective fun x : Plane => (first x, second x))
    (p q : X → Plane) (hp : Continuous p) (hq : Continuous q)
    (hsynchronized : ∀ t, first (p t) = first (q t))
    (hdisjoint : ∀ t, p t ≠ q t) :
    (∀ t, second (p t) < second (q t)) ∨
      (∀ t, second (q t) < second (p t)) := by
  let gap : X → ℝ := fun t => second (p t) - second (q t)
  have hgap : Continuous gap :=
    (hsecond.comp hp).sub (hsecond.comp hq)
  have hgap_ne (t : X) : gap t ≠ 0 := by
    intro hzero
    apply hdisjoint t
    apply hcoord
    apply Prod.ext
    · exact hsynchronized t
    · exact sub_eq_zero.mp hzero
  rcases continuous_nowhereZero_sign gap hgap hgap_ne with hpos | hneg
  · right
    intro t
    exact sub_pos.mp (hpos t)
  · left
    intro t
    exact sub_neg.mp (hneg t)

namespace SectorIndex

/-- Projection to the radial middle direction, complementary to the sweep
coordinate. -/
noncomputable def crossCoord (k : SectorIndex) (x : Plane) : ℝ :=
  ⟪radialNormal k.middle, x⟫_ℝ

/-- Transverse-coordinate displacement from a unit-circle centre is the
cosine of the centered principal argument. -/
lemma crossCoord_sub_center_eq_cos
    (k : SectorIndex) {c x : Plane} (hx : dist x c = 1) :
    k.crossCoord x - k.crossCoord c =
      Real.cos (Submission.CircleArcs.angleFrom c x - k.middle) := by
  rw [← inner_radialNormal_eq_cos hx k.middle]
  simp [crossCoord, inner_sub_right]

/-- Sweep and transverse displacement satisfy the unit-circle equation in
the fixed orthogonal sector coordinates. -/
lemma sweepCoord_sq_add_crossCoord_sq
    (k : SectorIndex) {c x : Plane} (hx : dist x c = 1) :
    (k.sweepCoord x - k.sweepCoord c) ^ 2 +
        (k.crossCoord x - k.crossCoord c) ^ 2 =
      1 := by
  rw [k.sweepCoord_sub_center_eq_sin hx,
    k.crossCoord_sub_center_eq_cos hx]
  exact Real.sin_sq_add_cos_sq _

/-- Every point of the selected quarter-circle branch lies strictly above
its centre in the transverse coordinate. -/
lemma crossCoord_center_lt_of_contains
    (k : SectorIndex) {c x : Plane} (hx : dist x c = 1)
    (hθ : k.Contains (Submission.CircleArcs.angleFrom c x)) :
    k.crossCoord c < k.crossCoord x := by
  rw [← sub_pos, k.crossCoord_sub_center_eq_cos hx]
  exact Real.cos_pos_of_mem_Ioo (k.sub_middle_mem_Ioo hθ)

/-- On the selected quarter-circle branch, the transverse coordinate is
the positive square-root graph over the sweep coordinate. -/
lemma crossCoord_sub_center_eq_sqrt
    (k : SectorIndex) {c x : Plane} (hx : dist x c = 1)
    (hθ : k.Contains (Submission.CircleArcs.angleFrom c x)) :
    k.crossCoord x - k.crossCoord c =
      Real.sqrt
        (1 - (k.sweepCoord x - k.sweepCoord c) ^ 2) := by
  have hcircle := k.sweepCoord_sq_add_crossCoord_sq hx
  have hradicand :
      1 - (k.sweepCoord x - k.sweepCoord c) ^ 2 =
        (k.crossCoord x - k.crossCoord c) ^ 2 := by
    linarith
  rw [hradicand, Real.sqrt_sq_eq_abs,
    abs_of_pos (sub_pos.mpr (k.crossCoord_center_lt_of_contains hx hθ))]

/-- The elementary real graph representing the selected branch of the unit
circle with centre `c`. -/
noncomputable def circleGraph
    (k : SectorIndex) (c : Plane) (u : ℝ) : ℝ :=
  k.crossCoord c +
    Real.sqrt (1 - (u - k.sweepCoord c) ^ 2)

lemma continuous_circleGraph
    (k : SectorIndex) (c : Plane) :
    Continuous (k.circleGraph c) := by
  unfold circleGraph
  fun_prop

/-- The derivative of the sector circle graph away from its two vertical
endpoints. -/
lemma hasDerivAt_circleGraph
    (k : SectorIndex) (c : Plane) {u : ℝ}
    (hu :
      1 - (u - k.sweepCoord c) ^ 2 ≠ 0) :
    HasDerivAt (k.circleGraph c)
      ((-2 * (u - k.sweepCoord c)) /
        (2 * Real.sqrt
          (1 - (u - k.sweepCoord c) ^ 2))) u := by
  let s := k.sweepCoord c
  have hlinear :
      HasDerivAt (fun z : ℝ => z - s) 1 u :=
    (hasDerivAt_id u).sub_const s
  have hsquare :
      HasDerivAt (fun z : ℝ => (z - s) ^ 2)
        (2 * (u - s)) u := by
    convert hlinear.pow 2 using 1
    all_goals first | rfl | norm_num
  have hradicand :
      HasDerivAt (fun z : ℝ => 1 - (z - s) ^ 2)
        (-2 * (u - s)) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub hsquare using 1
    all_goals first | rfl | norm_num
  have hu' : 1 - (u - s) ^ 2 ≠ 0 := by
    simpa [s] using hu
  unfold circleGraph
  change HasDerivAt
    (fun z : ℝ =>
      k.crossCoord c + Real.sqrt (1 - (z - k.sweepCoord c) ^ 2))
    _ u
  convert
    (hasDerivAt_const u (k.crossCoord c)).add
      (hradicand.sqrt hu') using 1
  all_goals first | rfl | simp [s]

lemma continuous_crossCoord (k : SectorIndex) :
    Continuous k.crossCoord := by
  unfold crossCoord
  fun_prop

lemma continuous_sweepCoord (k : SectorIndex) :
    Continuous k.sweepCoord := by
  unfold sweepCoord
  fun_prop

private lemma radialNormal_ne_zero (θ : ℝ) :
    radialNormal θ ≠ 0 := by
  intro hzero
  have hmap := congrArg Submission.Transport.planeEquiv hzero
  simp [radialNormal] at hmap

private lemma inner_radialNormal_sweepNormal (k : SectorIndex) :
    ⟪radialNormal k.middle, k.sweepNormal⟫_ℝ = 0 := by
  rw [← Submission.Transport.planeEquiv.inner_map_map]
  simp only [sweepNormal, radialNormal,
    Submission.Transport.planeEquiv.apply_symm_apply]
  simp [Circle.coe_exp, Complex.exp_mul_I, Complex.inner]
  ring

/-- Every radial normal used by the sector coordinates is a unit vector. -/
  lemma norm_radialNormal (θ : ℝ) :
    ‖radialNormal θ‖ = 1 := by
  rw [← Submission.Transport.planeEquiv.norm_map]
  simp [radialNormal]

/-- The common sweep normal is a unit vector. -/
lemma norm_sweepNormal (k : SectorIndex) :
    ‖k.sweepNormal‖ = 1 := by
  exact norm_radialNormal (k.middle + Real.pi / 2)

/-- Reconstruct a point from its sweep and transverse coordinates. -/
noncomputable def pointOfCoords
    (k : SectorIndex) (u v : ℝ) : Plane :=
  u • k.sweepNormal + v • radialNormal k.middle

@[simp]
lemma sweepCoord_pointOfCoords
    (k : SectorIndex) (u v : ℝ) :
    k.sweepCoord (k.pointOfCoords u v) = u := by
  rw [sweepCoord, pointOfCoords, inner_add_right,
    inner_smul_right, inner_smul_right]
  have horth :
      ⟪k.sweepNormal, radialNormal k.middle⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_radialNormal_sweepNormal k
  rw [horth, mul_zero, add_zero, real_inner_self_eq_norm_sq,
    k.norm_sweepNormal]
  norm_num

@[simp]
lemma crossCoord_pointOfCoords
    (k : SectorIndex) (u v : ℝ) :
    k.crossCoord (k.pointOfCoords u v) = v := by
  rw [crossCoord, pointOfCoords, inner_add_right,
    inner_smul_right, inner_smul_right,
    inner_radialNormal_sweepNormal, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, norm_radialNormal]
  norm_num

lemma continuous_pointOfCoords (k : SectorIndex) :
    Continuous fun p : ℝ × ℝ => k.pointOfCoords p.1 p.2 := by
  unfold pointOfCoords
  fun_prop

/-- The common sweep and transverse coordinates form an injective coordinate
system on the Euclidean plane. -/
lemma sweepCoord_crossCoord_injective (k : SectorIndex) :
    Function.Injective fun x : Plane => (k.sweepCoord x, k.crossCoord x) := by
  let b : Fin 2 → Plane :=
    ![radialNormal k.middle, k.sweepNormal]
  have hb : LinearIndependent ℝ b := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_
    · intro i
      fin_cases i
      · simpa [b] using radialNormal_ne_zero k.middle
      · simpa [b, sweepNormal] using
          radialNormal_ne_zero (k.middle + Real.pi / 2)
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [b, inner_radialNormal_sweepNormal, real_inner_comm]
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    hb.span_eq_top_of_card_eq_finrank' (by simp)
  intro x y hxy
  have hsweep : k.sweepCoord x = k.sweepCoord y :=
    congrArg Prod.fst hxy
  have hcross : k.crossCoord x = k.crossCoord y :=
    congrArg Prod.snd hxy
  let d : Plane := x - y
  have hdRadial : ⟪d, radialNormal k.middle⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_right, sub_eq_zero]
    exact hcross
  have hdSweep : ⟪d, k.sweepNormal⟫_ℝ = 0 := by
    rw [real_inner_comm, inner_sub_right, sub_eq_zero]
    exact hsweep
  have hdOrth : d ∈ (Submodule.span ℝ (Set.range b))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro z hz
      obtain ⟨i, rfl⟩ := hz
      fin_cases i
      · simpa [b] using hdRadial
      · simpa [b] using hdSweep
    · simp
    · intro u v hu hv hdu hdv
      simp [inner_add_right, hdu, hdv]
    · intro r u hu hdu
      simp [inner_smul_right, hdu]
  have hd : d = 0 := by
    rw [hspan] at hdOrth
    simpa using hdOrth
  exact sub_eq_zero.mp hd

/-- Reconstructing from the two sector coordinates recovers the point. -/
lemma pointOfCoords_sweepCoord_crossCoord
    (k : SectorIndex) (x : Plane) :
    k.pointOfCoords (k.sweepCoord x) (k.crossCoord x) = x := by
  apply k.sweepCoord_crossCoord_injective
  simp

/-- Synchronized disjoint tracks have one fixed transverse order in the
sector coordinates. -/
lemma synchronized_crossCoord_order
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    (k : SectorIndex) (p q : X → Plane)
    (hp : Continuous p) (hq : Continuous q)
    (hsynchronized : ∀ t, k.sweepCoord (p t) = k.sweepCoord (q t))
    (hdisjoint : ∀ t, p t ≠ q t) :
    (∀ t, k.crossCoord (p t) < k.crossCoord (q t)) ∨
      (∀ t, k.crossCoord (q t) < k.crossCoord (p t)) :=
  synchronized_secondCoord_order
    k.sweepCoord k.crossCoord k.continuous_crossCoord
      k.sweepCoord_crossCoord_injective p q hp hq
      hsynchronized hdisjoint

/-- Every sweep value between the endpoints of a fixed-sector selected arc
is attained at a unique path parameter. -/
lemma existsUnique_sweepCoord_arcPath_eq
    (P : Finset Plane) (a : Σ _c : Plane, Plane × Plane)
    (ha : a ∈ Submission.CircleArcs.arcWitnesses P)
    (k : SectorIndex)
    (hleft : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.1))
    (hright : k.Contains
      (Submission.CircleArcs.angleFrom a.1 a.2.2))
    {u : ℝ}
    (hu : u ∈ Set.Icc (k.sweepCoord a.2.1) (k.sweepCoord a.2.2)) :
    ∃! t : unitInterval,
      k.sweepCoord (Submission.ArcPaths.arcPath P a ha t) = u := by
  let p := Submission.ArcPaths.arcPath P a ha
  have hp : Continuous fun t : unitInterval => k.sweepCoord (p t) :=
    k.continuous_sweepCoord.comp p.continuous
  obtain ⟨t, ht⟩ :=
    intermediate_value_univ (0 : unitInterval) 1 hp (by
      simpa [p] using hu)
  refine ⟨t, ht, ?_⟩
  intro s hs
  apply
    (sweepCoord_arcPath_strictMono P a ha k hleft hright).injective
  exact hs.trans ht.symm

end SectorIndex

end

end Submission.SectorGeometry
