import WangZahlLot.ChallengeDeps
open Set Metric MeasureTheory
open scoped ENNReal

namespace WangZahlLot.Obl.Root

open LeanEval.Analysis.WangZahlKakeya

/-- The doubled covering balls that meet a given set. -/
noncomputable def ballShade {ι : Type*} (F : Finset ι) (c : ι → Space) (ρ : ι → ℝ)
    (L : Set Space) : Set Space :=
  ⋃ j ∈ F, ⋃ (_ : (ball (c j) (ρ j) ∩ L).Nonempty), ball (c j) (2 * ρ j)

theorem isOpen_ballShade {ι : Type*} (F : Finset ι) (c : ι → Space) (ρ : ι → ℝ)
    (L : Set Space) : IsOpen (ballShade F c ρ L) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

theorem ballShade_subset_cover {ι : Type*} (F : Finset ι) (c : ι → Space)
    (ρ : ι → ℝ) (L : Set Space) :
    ballShade F c ρ L ⊆ ⋃ j ∈ F, ball (c j) (2 * ρ j) := by
  intro z hz
  simp only [ballShade, mem_iUnion] at hz
  obtain ⟨j, hj, _, hz⟩ := hz
  exact mem_iUnion₂.mpr ⟨j, hj, hz⟩

/-- Doubling balls of radii at most `R` that meet `L` gives a shading in its `3R`-tube. -/
theorem ballShade_subset_thickening {ι : Type*} {F : Finset ι} {c : ι → Space}
    {ρ : ι → ℝ} {R : ℝ} (L : Set Space) (hρ : ∀ j ∈ F, ρ j ≤ R) :
    ballShade F c ρ L ⊆ thickening (3 * R) L := by
  intro z hz
  simp only [ballShade, mem_iUnion] at hz
  obtain ⟨j, hj, ⟨q, hqball, hqL⟩, hz⟩ := hz
  refine mem_thickening_iff.mpr ⟨q, hqL, ?_⟩
  have hq : dist (c j) q < ρ j := by simpa only [mem_ball, dist_comm] using hqball
  have hz' : dist z (c j) < 2 * ρ j := hz
  calc
    dist z q ≤ dist z (c j) + dist (c j) q := dist_triangle _ _ _
    _ < 3 * R := by linarith [hρ j hj]

/-- Around a covered point of `L`, the doubled balls contain a ball as large as the
smallest original radius. -/
theorem ball_subset_ballShade {ι : Type*} {F : Finset ι} {c : ι → Space}
    {ρ : ι → ℝ} {L : Set Space} {r : ℝ} (hρ : ∀ j ∈ F, r ≤ ρ j)
    {a : Space} (ha : a ∈ L) (hcover : a ∈ ⋃ j ∈ F, ball (c j) (ρ j)) :
    ball a r ⊆ ballShade F c ρ L := by
  obtain ⟨j, hj, haj⟩ := mem_iUnion₂.mp hcover
  intro z hz
  simp only [ballShade, mem_iUnion]
  refine ⟨j, hj, ⟨a, haj, ha⟩, ?_⟩
  have hz' : dist z a < r := hz
  have ha' : dist a (c j) < ρ j := haj
  change dist z (c j) < 2 * ρ j
  calc
    dist z (c j) ≤ dist z a + dist a (c j) := dist_triangle _ _ _
    _ < 2 * ρ j := by linarith [hρ j hj]

/-- A finite ball shading is bounded above by the sum of the doubled ball volumes. -/
theorem volume_ballShade_le {ι : Type*} (F : Finset ι) (c : ι → Space)
    (ρ : ι → ℝ) (L : Set Space) :
    volume (ballShade F c ρ L) ≤
      ∑ j ∈ F, ENNReal.ofReal (2 * ρ j) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  calc
    volume (ballShade F c ρ L) ≤ volume (⋃ j ∈ F, ball (c j) (2 * ρ j)) :=
      measure_mono (ballShade_subset_cover F c ρ L)
    _ ≤ ∑ j ∈ F, volume (ball (c j) (2 * ρ j)) := measure_biUnion_finset_le _ _
    _ = _ := by simp

/-- The global union bound for a family of shadings uses the covering balls just once. -/
theorem volume_iUnion_ballShade_le {ι τ : Type*} (F : Finset ι) (c : ι → Space)
    (ρ : ι → ℝ) (L : τ → Set Space) :
    volume (⋃ i, ballShade F c ρ (L i)) ≤
      ∑ j ∈ F, ENNReal.ofReal (2 * ρ j) ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  calc
    volume (⋃ i, ballShade F c ρ (L i)) ≤
        volume (⋃ j ∈ F, ball (c j) (2 * ρ j)) :=
      measure_mono (iUnion_subset fun i => ballShade_subset_cover F c ρ (L i))
    _ ≤ ∑ j ∈ F, volume (ball (c j) (2 * ρ j)) := measure_biUnion_finset_le _ _
    _ = _ := by simp

/-- Balls of radius `r` around points at distance at least `2r` are disjoint. -/
theorem disjoint_balls_of_two_mul_le_dist {a b : Space} {r : ℝ}
    (h : 2 * r ≤ dist a b) : Disjoint (ball a r) (ball b r) := by
  apply Set.disjoint_left.mpr
  intro z hza hzb
  have hza' : dist a z < r := by simpa only [mem_ball, dist_comm] using hza
  have hzb' : dist z b < r := hzb
  linarith [dist_triangle a z b]

/-- Separated covered points give disjoint balls in the shading and hence a volume lower bound. -/
theorem volume_ballShade_ge_of_separated {ι τ : Type*} {F : Finset ι}
    {c : ι → Space} {ρ : ι → ℝ} {L : Set Space} {r : ℝ}
    (hρ : ∀ j ∈ F, r ≤ ρ j) (P : Finset τ) (a : τ → Space)
    (ha : ∀ i ∈ P, a i ∈ L)
    (hcover : ∀ i ∈ P, a i ∈ ⋃ j ∈ F, ball (c j) (ρ j))
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → 2 * r ≤ dist (a i) (a j)) :
    (P.card : ℝ≥0∞) * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) ≤
      volume (ballShade F c ρ L) := by
  have hd : Set.PairwiseDisjoint (P : Set τ) (fun i => ball (a i) r) := by
    intro i hi j hj hij
    exact disjoint_balls_of_two_mul_le_dist (hsep i hi j hj hij)
  calc
    (P.card : ℝ≥0∞) * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) =
        ∑ i ∈ P, volume (ball (a i) r) := by simp
    _ = volume (⋃ i ∈ P, ball (a i) r) :=
      (measure_biUnion_finset hd (fun _ _ => isOpen_ball.measurableSet)).symm
    _ ≤ volume (ballShade F c ρ L) := by
      apply measure_mono
      exact iUnion₂_subset fun i hi => ball_subset_ballShade hρ (ha i hi) (hcover i hi)

/-- A unit segment lies in the closed half-unit ball around its midpoint. -/
theorem norm_sub_midpoint_le_half {x v p : Space} (hv : ‖v‖ = 1)
    (hp : p ∈ segment ℝ x (x + v)) :
    ‖p - (x + (1 / 2 : ℝ) • v)‖ ≤ 1 / 2 := by
  rw [segment_eq_image'] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  have heq : x + t • (x + v - x) - (x + (1 / 2 : ℝ) • v) =
      (t - 1 / 2) • v := by
    simp only [add_sub_cancel_left, sub_smul]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs, hv, mul_one]
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Midpoints in a ball of radius `r` give tubes in a ball of radius `r + 1/2 + δ`. -/
theorem tube_subset_ball_of_midpoint {x v a : Space} {r δ : ℝ} (hv : ‖v‖ = 1)
    (hmid : dist (x + (1 / 2 : ℝ) • v) a < r) :
    thickening δ (segment ℝ x (x + v)) ⊆ ball a (r + 1 / 2 + δ) := by
  intro z hz
  obtain ⟨p, hp, hzp⟩ := mem_thickening_iff.mp hz
  have hp' : dist p (x + (1 / 2 : ℝ) • v) ≤ 1 / 2 :=
    norm_sub_midpoint_le_half hv hp
  change dist z a < r + 1 / 2 + δ
  linarith [dist_triangle z p a, dist_triangle p (x + (1 / 2 : ℝ) • v) a]

/-- This is the unit-ball hypothesis needed by the frozen tube estimate. -/
theorem tube_subset_unit_ball {x v : Space} {δ : ℝ} (hv : ‖v‖ = 1)
    (hmid : ‖x + (1 / 2 : ℝ) • v‖ < 1 / 4) (hδ : δ ≤ 1 / 4) :
    thickening δ (segment ℝ x (x + v)) ⊆ ball (0 : Space) 1 := by
  apply (tube_subset_ball_of_midpoint (a := 0) (r := 1 / 4) hv (by simpa only [dist_zero_right] using hmid)).trans
  exact ball_subset_ball (by linarith)

/-- Compactness supplies finitely many midpoint classes, independently of the scale. -/
theorem exists_finite_midpoint_centers {K : Set Space}
    (hK : LeanEval.Analysis.WangZahlKakeya.IsKakeya K) {r : ℝ} (hr : 0 < r) :
    ∃ C : Finset Space, ∀ x v : Space, segment ℝ x (x + v) ⊆ K →
      ∃ a ∈ C, dist (x + (1 / 2 : ℝ) • v) a < r := by
  classical
  have hcover : K ⊆ ⋃ a : Space, ball a r := by
    intro z _
    exact mem_iUnion.mpr ⟨z, by simpa using hr⟩
  obtain ⟨C, hC⟩ := hK.1.elim_finite_subcover (fun a : Space => ball a r)
    (fun _ => isOpen_ball) hcover
  refine ⟨C, ?_⟩
  intro x v hseg
  have hm : x + (1 / 2 : ℝ) • v ∈ segment ℝ x (x + v) := by
    rw [segment_eq_image']
    exact ⟨1 / 2, by constructor <;> norm_num, by simp⟩
  simpa only [mem_ball, exists_prop] using mem_iUnion₂.mp (hC (hseg hm))

end WangZahlLot.Obl.Root
