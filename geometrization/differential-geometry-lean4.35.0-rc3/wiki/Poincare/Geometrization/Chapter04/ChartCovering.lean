module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Order.Floor.Ring
public import Poincare.Geometrization.Chapter04.RadialContraction

@[expose] public section

/-!
# GC blueprint, Chapter 4: a local Euclidean chart gives uniform nets

This file formalizes AC04.  Its finite-dimensional packing lemma records the
coordinate-bin argument separately from the Alexandrov radial contraction.
-/

open Set
open scoped ENNReal NNReal

namespace Poincare.Geometrization.Chapter04

noncomputable section

open Chapter03

/-- A finite subset of a Euclidean cube whose points are `s`-separated has at
most one point for every coordinate-bin code.  The hypotheses expose the two
numerical facts needed by the binning argument: a bin is narrow enough in
Euclidean norm, and there are at most `1 + ceil C` bins per coordinate. -/
theorem finite_euclideanCube_ncard_le
    {n : ℕ} (hn : 0 < n) {B w s C : ℝ}
    (hB : 0 ≤ B) (hw : 0 < w) (hs : 0 < s)
    (hwidth : (n : ℝ) * w ^ 2 < s ^ 2)
    (hbins : 2 * B / w ≤ C)
    (T : Set (EuclideanSpace ℝ (Fin n))) (hTfinite : T.Finite)
    (hTbound : ∀ z ∈ T, ‖z‖ ≤ B)
    (hTsep : IsSeparatedAtLeast s T) :
    T.ncard ≤ (1 + Nat.ceil C) ^ n := by
  letI : Fintype T := hTfinite.fintype
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m : ℕ := 1 + Nat.ceil C
  have hC : 0 ≤ C := by
    have : 0 ≤ 2 * B / w := div_nonneg (mul_nonneg (by norm_num) hB) hw.le
    exact this.trans hbins
  let code : T → Fin n → Fin m := fun z i ↦
    ⟨Nat.floor (((z : EuclideanSpace ℝ (Fin n)) i + B) / w), by
      have hcoord : |(z : EuclideanSpace ℝ (Fin n)) i| ≤ B := by
        have hi := PiLp.norm_apply_le (z : EuclideanSpace ℝ (Fin n)) i
        rw [Real.norm_eq_abs] at hi
        exact hi.trans (hTbound z z.2)
      have hnonneg : 0 ≤ ((z : EuclideanSpace ℝ (Fin n)) i + B) / w := by
        exact div_nonneg (by linarith [neg_le_of_abs_le hcoord]) hw.le
      have hupper : ((z : EuclideanSpace ℝ (Fin n)) i + B) / w ≤ C := by
        have hzi : (z : EuclideanSpace ℝ (Fin n)) i ≤ B := le_trans (le_abs_self _) hcoord
        exact (div_le_div_of_nonneg_right (by linarith) hw.le).trans hbins
      have hfloorReal :
          (Nat.floor (((z : EuclideanSpace ℝ (Fin n)) i + B) / w) : ℝ) ≤
            (Nat.ceil C : ℕ) := by
        exact (Nat.floor_le hnonneg).trans (hupper.trans (Nat.le_ceil C))
      have hfloorNat :
          Nat.floor (((z : EuclideanSpace ℝ (Fin n)) i + B) / w) ≤ Nat.ceil C := by
        exact_mod_cast hfloorReal
      simpa only [m, Nat.lt_add_one_iff, add_comm] using hfloorNat⟩
  have hcodeInjective : Function.Injective code := by
    intro z y hzy
    apply Subtype.ext
    by_contra hne
    have hsep : s ≤ dist (z : EuclideanSpace ℝ (Fin n)) y :=
      hTsep z.2 y.2 hne
    have hcoordDist (i : Fin n) :
        dist ((z : EuclideanSpace ℝ (Fin n)) i)
          ((y : EuclideanSpace ℝ (Fin n)) i) < w := by
      have hzi : |(z : EuclideanSpace ℝ (Fin n)) i| ≤ B := by
        have hi := PiLp.norm_apply_le (z : EuclideanSpace ℝ (Fin n)) i
        rw [Real.norm_eq_abs] at hi
        exact hi.trans (hTbound z z.2)
      have hyi : |(y : EuclideanSpace ℝ (Fin n)) i| ≤ B := by
        have hi := PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin n)) i
        rw [Real.norm_eq_abs] at hi
        exact hi.trans (hTbound y y.2)
      let a := (((z : EuclideanSpace ℝ (Fin n)) i + B) / w)
      let b := (((y : EuclideanSpace ℝ (Fin n)) i + B) / w)
      have ha0 : 0 ≤ a := by
        dsimp only [a]
        exact div_nonneg (by linarith [neg_le_of_abs_le hzi]) hw.le
      have hb0 : 0 ≤ b := by
        dsimp only [b]
        exact div_nonneg (by linarith [neg_le_of_abs_le hyi]) hw.le
      have hfloor : Nat.floor a = Nat.floor b := by
        have hi := congrFun hzy i
        exact Fin.ext_iff.mp hi
      have hab : a - b < 1 := by
        have haUpper := Nat.lt_floor_add_one a
        have hbLower := Nat.floor_le hb0
        rw [hfloor] at haUpper
        linarith
      have hba : b - a < 1 := by
        have hbUpper := Nat.lt_floor_add_one b
        have haLower := Nat.floor_le ha0
        rw [← hfloor] at hbUpper
        linarith
      rw [Real.dist_eq]
      rw [abs_lt]
      constructor <;> dsimp only [a, b] at hab hba <;>
        field_simp [ne_of_gt hw] at hab hba ⊢ <;> linarith
    have hsum :
        ∑ i : Fin n, dist ((z : EuclideanSpace ℝ (Fin n)) i)
            ((y : EuclideanSpace ℝ (Fin n)) i) ^ 2 <
          ∑ _i : Fin n, w ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact Finset.univ_nonempty
      · intro i _hi
        have hdist0 : 0 ≤ dist ((z : EuclideanSpace ℝ (Fin n)) i)
            ((y : EuclideanSpace ℝ (Fin n)) i) := dist_nonneg
        exact (sq_lt_sq₀ hdist0 hw.le).mpr (hcoordDist i)
    have hdistSq : dist (z : EuclideanSpace ℝ (Fin n)) y ^ 2 < s ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq]
      calc
        ∑ i : Fin n, dist ((z : EuclideanSpace ℝ (Fin n)) i)
            ((y : EuclideanSpace ℝ (Fin n)) i) ^ 2 <
            ∑ _i : Fin n, w ^ 2 := hsum
        _ = (n : ℝ) * w ^ 2 := by simp
        _ < s ^ 2 := hwidth
    have hdist : dist (z : EuclideanSpace ℝ (Fin n)) y < s :=
      (sq_lt_sq₀ dist_nonneg hs.le).mp hdistSq
    exact (not_lt_of_ge hsep) hdist
  rw [← Nat.card_coe_set_eq]
  calc
    Nat.card T ≤ Nat.card (Fin n → Fin m) :=
      Nat.card_le_card_of_injective code hcodeInjective
    _ = m ^ n := by simp
    _ = (1 + Nat.ceil C) ^ n := by rfl

/-- The explicit cardinal bound printed in AC04. -/
def chartCoveringBound (n : ℕ) (L R ε : ℝ) : ℕ :=
  (1 + Nat.ceil (4 * L ^ 2 * Real.sqrt n * Real.sinh (2 * R) / ε)) ^ n

/-- **AC04, a small chart supplies uniform nets in a large ball.**

The chart radius is used only to choose the radial scale and cancels from the
cardinal estimate.  No continuity of the radial selection or the chart is
assumed: only the two printed metric inequalities are used. -/
theorem exists_chartCovering_finiteNet
    {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hX : IsMetricLengthSpace X) {p q : X} {R : ℝ}
    (hR : 0 < R)
    [LocallyCompactSpace (Metric.ball p (8 * R))]
    (hq : q ∈ Metric.ball p (R / 2))
    (dU : MetricSpace (Metric.ball p (8 * R)))
    (hU : letI := intrinsicRegionMetricSpace dU;
      IsIntrinsicMetricOn (Metric.ball p (8 * R)))
    (hTop : letI := intrinsicRegionMetricSpace dU;
      LocalToponogovMinusOne
        (Z := IntrinsicRegion (Metric.ball p (8 * R))))
    {n : ℕ} (hn : 1 ≤ n) {L δ₀ : ℝ} (hL : 1 ≤ L) (hδ₀ : 0 < δ₀)
    (φ : Metric.ball q δ₀ → EuclideanSpace ℝ (Fin n))
    (hφq : φ ⟨q, Metric.mem_ball_self hδ₀⟩ = 0)
    (hφlower : ∀ u v : Metric.ball q δ₀,
      L⁻¹ * dist (u : X) (v : X) ≤ dist (φ u) (φ v))
    (hφupper : ∀ u v : Metric.ball q δ₀,
      dist (φ u) (φ v) ≤ L * dist (u : X) (v : X))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : WitnessedFiniteNet ⟨ε, hε.le⟩ (Metric.closedBall p R),
      N.centers.ncard ≤ chartCoveringBound n L R ε := by
  let δ : ℝ := min R δ₀ / 2
  have hδ : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδR : δ < R := by
    dsimp only [δ]
    have hmin : min R δ₀ ≤ R := min_le_left _ _
    nlinarith
  have hδδ₀ : δ < δ₀ := by
    dsimp only [δ]
    have hmin : min R δ₀ ≤ δ₀ := min_le_right _ _
    nlinarith
  obtain ⟨P⟩ := exists_radialPathSelection hX hR hq
  let τ : Set.Icc (0 : ℝ) 1 :=
    ⟨δ / (2 * R), by
      constructor
      · positivity
      · apply (div_le_one₀ (by positivity)).mpr
        linarith⟩
  have hcontract := quantitative_radial_contraction hX hR hδ hδR hq dU hU hTop P
  change (∀ z, radialContraction P τ z ∈ Metric.ball q δ) ∧
      ∀ x y : Metric.closedBall p R,
        (δ / Real.sinh (2 * R)) * dist (x : X) (y : X) ≤
          dist (radialContraction P τ x) (radialContraction P τ y) at hcontract
  let chartPoint (x : Metric.closedBall p R) : Metric.ball q δ₀ :=
    ⟨radialContraction P τ x,
      Metric.ball_subset_ball hδδ₀.le (hcontract.1 x)⟩
  let F (x : Metric.closedBall p R) : EuclideanSpace ℝ (Fin n) :=
    φ (chartPoint x)
  have hFbound (x : Metric.closedBall p R) : ‖F x‖ ≤ L * δ := by
    have hdist : dist (radialContraction P τ x) q < δ :=
      Metric.mem_ball.mp (hcontract.1 x)
    have hupper := hφupper (chartPoint x) ⟨q, Metric.mem_ball_self hδ₀⟩
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    calc
      ‖F x‖ = dist (φ (chartPoint x)) 0 := by rw [dist_zero_right]
      _ = dist (φ (chartPoint x)) (φ ⟨q, Metric.mem_ball_self hδ₀⟩) := by
        rw [hφq]
      _ ≤ L * dist (radialContraction P τ x) q := hupper
      _ ≤ L * δ := (mul_lt_mul_of_pos_left hdist hLpos).le
  let s : ℝ := δ * ε / (L * Real.sinh (2 * R))
  let w : ℝ := s / (2 * Real.sqrt n)
  let C : ℝ := 4 * L ^ 2 * Real.sqrt n * Real.sinh (2 * R) / ε
  have hnpos : 0 < n := by omega
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hnpos)
  have hsinh : 0 < Real.sinh (2 * R) := Real.sinh_pos_iff.mpr (by positivity)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : 0 < s := by
    dsimp only [s]
    positivity
  have hw : 0 < w := by
    dsimp only [w]
    positivity
  have hwidth : (n : ℝ) * w ^ 2 < s ^ 2 := by
    have hsqrtSq : (Real.sqrt (n : ℝ)) ^ 2 = n :=
      Real.sq_sqrt (by positivity)
    dsimp only [w]
    field_simp [ne_of_gt hsqrt]
    nlinarith [sq_pos_of_pos hs]
  have hbins : 2 * (L * δ) / w ≤ C := by
    have hδne : δ ≠ 0 := ne_of_gt hδ
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hLne : L ≠ 0 := ne_of_gt hLpos
    have hsinhne : Real.sinh (2 * R) ≠ 0 := ne_of_gt hsinh
    have hsqrtne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt hsqrt
    dsimp only [w, s, C]
    field_simp [hδne, hεne, hLne, hsinhne, hsqrtne]
    norm_num
  obtain ⟨S, hSA, hSfinite, hScard, hScover⟩ :=
    exists_strict_finiteNet_of_finite_separated_ncard_le
      (Metric.closedBall p R) hε (chartCoveringBound n L R ε) (by
        intro T hTA hTfinite hTsep
        let f : T → EuclideanSpace ℝ (Fin n) := fun x ↦ F ⟨x, hTA x.2⟩
        have hfSeparated (x y : T) (hxy : x ≠ y) :
            s ≤ dist (f x) (f y) := by
          have hxyX : (x : X) ≠ (y : X) := by
            intro heq
            exact hxy (Subtype.ext heq)
          have hsepXY : ε ≤ dist (x : X) (y : X) := hTsep x.2 y.2 hxyX
          have hradial := hcontract.2 ⟨x, hTA x.2⟩ ⟨y, hTA y.2⟩
          have hlower := hφlower
            (chartPoint ⟨x, hTA x.2⟩) (chartPoint ⟨y, hTA y.2⟩)
          dsimp only [f, F]
          calc
            s = L⁻¹ * ((δ / Real.sinh (2 * R)) * ε) := by
              dsimp only [s]
              field_simp [ne_of_gt hLpos, ne_of_gt hsinh]
            _ ≤ L⁻¹ * ((δ / Real.sinh (2 * R)) *
                dist (x : X) (y : X)) := by
              gcongr
            _ ≤ L⁻¹ * dist (radialContraction P τ ⟨x, hTA x.2⟩)
                (radialContraction P τ ⟨y, hTA y.2⟩) := by
              gcongr
            _ ≤ dist (φ (chartPoint ⟨x, hTA x.2⟩))
                (φ (chartPoint ⟨y, hTA y.2⟩)) := hlower
        have hfInjective : Function.Injective f := by
          intro x y hxy
          by_contra hne
          have hpos : 0 < dist (f x) (f y) := hs.trans_le (hfSeparated x y hne)
          rw [hxy, dist_self] at hpos
          exact lt_irrefl 0 hpos
        let V : Set (EuclideanSpace ℝ (Fin n)) := Set.range f
        letI : Fintype T := hTfinite.fintype
        have hVfinite : V.Finite := Set.finite_range f
        have hVbound : ∀ z ∈ V, ‖z‖ ≤ L * δ := by
          intro z hz
          obtain ⟨x, rfl⟩ := hz
          exact hFbound ⟨x, hTA x.2⟩
        have hVsep : IsSeparatedAtLeast s V := by
          intro z hz z' hz' hzz'
          obtain ⟨x, rfl⟩ := hz
          obtain ⟨y, rfl⟩ := hz'
          exact hfSeparated x y (fun hxy ↦ hzz' (congrArg f hxy))
        have hVcard := finite_euclideanCube_ncard_le hnpos
          (B := L * δ) (w := w) (s := s) (C := C)
          (mul_nonneg hLpos.le hδ.le) hw hs hwidth hbins
          V hVfinite hVbound hVsep
        simpa only [V, Set.ncard_range_of_injective hfInjective,
          Nat.card_coe_set_eq, C, chartCoveringBound] using hVcard)
  let εnn : ℝ≥0 := ⟨ε, hε.le⟩
  let N : WitnessedFiniteNet εnn (Metric.closedBall p R) :=
    { centers := S
      centers_subset := hSA
      finite_centers := hSfinite
      isCover := by
        intro x hx
        obtain ⟨a, haS, hxa⟩ := hScover x hx
        refine ⟨a, haS, ?_⟩
        change edist x a ≤ (εnn : ℝ≥0∞)
        rw [edist_dist]
        exact ENNReal.ofReal_le_coe.mpr hxa.le }
  exact ⟨N, hScard⟩

end

end Poincare.Geometrization.Chapter04
