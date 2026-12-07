import Submission.ChamberReflections

noncomputable section

namespace Submission.PanelGeneration

open LeanEval.Geometry.SchlafliClassification
open Submission.ChamberReflections
open Submission.CoxeterRelations
open Submission.FlagChambers
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.PanelNormals
open Submission.PanelCoxeter
open Submission.PanelReflections
open Submission.SymmetryInvariants

/-- The panel coroots are the negatives of the coordinate functionals
dual to the radial centroid basis. -/
theorem panelCoroot_eq_neg_radialCentroidBasis_repr
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) (x : E d) :
    panelCoroot P hP hdiamond F i x =
      -(radialCentroidBasis P hP F).repr x i := by
  let B := radialCentroidBasis P hP F
  let f : Module.Dual ℝ (E d) :=
    panelCoroot P hP hdiamond F i
  let g : Module.Dual ℝ (E d) := -(B.coord i)
  have hfg : f = g := by
    apply B.ext
    intro j
    have hBj :
        B j =
          flagCentroid P F j - vertexCentroid P :=
      radialCentroidBasis_apply P hP F j
    by_cases hji : j = i
    · subst j
      calc
        f (B i) =
            f (flagCentroid P F i - vertexCentroid P) := by rw [hBj]
        _ = -1 :=
          panelCoroot_radial_self P hP hdiamond F i
        _ = g (B i) := by
          simp [g, Module.Basis.coord_apply,
            Module.Basis.repr_self]
    · calc
        f (B j) =
            f (flagCentroid P F j - vertexCentroid P) := by rw [hBj]
        _ = 0 :=
          panelCoroot_radial_eq_zero_of_ne
            P hP hdiamond F hji
        _ = g (B j) := by
          simp [g, Module.Basis.coord_apply,
            Module.Basis.repr_self, hji]
  have hx := LinearMap.congr_fun hfg x
  simpa only [f, g, LinearMap.neg_apply,
    Module.Basis.coord_apply, B] using hx

/-- Every point of the base flag chamber lies strictly on the negative
side of every one of its panel walls. -/
theorem panelCoroot_neg_on_own_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) {x : E d}
    (hx : x ∈ (flagFaceChain P hP.1 F).positiveInterior) :
    panelCoroot P hP hdiamond F i
        (x - vertexCentroid P) < 0 := by
  rcases
      panelCoroot_centered_strictSign_on_flagPositiveInterior
        P hP hdiamond F i F with hpos | hneg
  · have hcontinuous :
        Continuous (fun z : E d =>
          panelCoroot P hP hdiamond F i
            (z - vertexCentroid P)) :=
      (panelCoroot P hP hdiamond F i).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)
    have hclosed :
        IsClosed {z : E d |
          0 ≤ panelCoroot P hP hdiamond F i
            (z - vertexCentroid P)} :=
      isClosed_Ici.preimage hcontinuous
    have hi :
        0 ≤ panelCoroot P hP hdiamond F i
          (extendedFlagCentroid P F i.castSucc -
            vertexCentroid P) := by
      apply
        (closure_minimal
          (fun z hz => (hpos z hz).le) hclosed)
      exact
        extendedFlagCentroid_mem_closure_flagPositiveInterior
          P hP.1 F i.castSucc
    rw [extendedFlagCentroid_castSucc,
      panelCoroot_radial_self] at hi
    linarith
  · exact hneg x hx

/-- If a flag chamber lies on the negative side of every wall of a base
flag, radial contraction towards the common vertex centroid makes the
two chambers meet.  Hence the two flags coincide. -/
theorem flag_eq_of_all_panelCoroot_neg
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (hd : 0 < d)
    (F A : P.Flag) {x : E d}
    (hx : x ∈ (flagFaceChain P hP.1 A).positiveInterior)
    (hneg : ∀ i : Fin d,
      panelCoroot P hP hdiamond F i
          (x - vertexCentroid P) < 0) :
    A = F := by
  classical
  let c := vertexCentroid P
  let B := radialCentroidBasis P hP F
  let coefficient : Fin d → ℝ :=
    fun i =>
      -panelCoroot P hP hdiamond F i (x - c)
  let total : ℝ := ∑ i, coefficient i
  have hcoefficient (i : Fin d) :
      0 < coefficient i := by
    dsimp only [coefficient, c]
    exact neg_pos.mpr (hneg i)
  have htotal : 0 < total := by
    dsimp only [total]
    exact Finset.sum_pos
      (fun i _hi => hcoefficient i)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
  let a : ℝ := (1 + total)⁻¹
  have hden : 1 + total ≠ 0 := by
    linarith
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have haOne : a < 1 := by
    dsimp only [a]
    rw [inv_lt_one₀ (by linarith : 0 < 1 + total)]
    linarith
  have hrepr (i : Fin d) :
      B.repr (x - c) i = coefficient i := by
    dsimp only [coefficient]
    change
      (radialCentroidBasis P hP F).repr (x - c) i =
        -panelCoroot P hP hdiamond F i (x - c)
    rw [panelCoroot_eq_neg_radialCentroidBasis_repr]
    ring
  have hdecomp :
      x - c =
        ∑ i, coefficient i •
          (flagCentroid P F i - c) := by
    calc
      x - c = ∑ i, (B.repr (x - c) i) • B i :=
        (B.sum_repr (x - c)).symm
      _ = ∑ i, coefficient i •
          (flagCentroid P F i - c) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hrepr]
        have hBi :
            B i =
              flagCentroid P F i - vertexCentroid P :=
          radialCentroidBasis_apply P hP F i
        rw [hBi]
  let w : Fin (d + 1) → ℝ :=
    Fin.lastCases a (fun i => a * coefficient i)
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    rw [← Finset.mul_sum]
    change a * total + a = 1
    dsimp only [a]
    field_simp [hden]
    ring
  have hwpos (i : Fin (d + 1)) : 0 < w i := by
    cases i using Fin.lastCases with
    | last =>
        simpa only [w, Fin.lastCases_last] using ha
    | cast i =>
        simp only [w, Fin.lastCases_castSucc]
        exact mul_pos ha (hcoefficient i)
  let z : E d := c + a • (x - c)
  have hzF :
      z ∈ (flagFaceChain P hP.1 F).positiveInterior := by
    refine ⟨w, hsum, hwpos, ?_⟩
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      w (flagFaceChain P hP.1 F).simplex.points hsum c,
      Finset.weightedVSubOfPoint_apply,
      Fin.sum_univ_castSucc]
    simp only [flagFaceChain_simplex_points,
      extendedFlagCentroid_castSucc,
      extendedFlagCentroid_last, vsub_eq_sub,
      w, Fin.lastCases_castSucc, Fin.lastCases_last]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← hdecomp]
    dsimp only [z, c]
    simp only [vadd_eq_add, sub_self, smul_zero, add_zero]
    abel
  have hzA :
      z ∈ (flagFaceChain P hP.1 A).positiveInterior := by
    rw [flagPositiveInterior_eq_interior_convexHull
      P hP.1 A] at hx ⊢
    let s : Set (E d) :=
      convexHull ℝ (Set.range (extendedFlagCentroid P A))
    change x ∈ interior s at hx
    change z ∈ interior s
    have hc : c ∈ s := by
      apply subset_convexHull ℝ
      refine ⟨Fin.last d, ?_⟩
      simp only [extendedFlagCentroid_last, c]
    have hcombo :
        a • x + (1 - a) • c ∈ interior s :=
      (convex_convexHull ℝ _).combo_interior_self_mem_interior
        hx hc ha (sub_nonneg.mpr haOne.le) (by ring)
    have heq : a • x + (1 - a) • c = z := by
      dsimp only [z]
      module
    rw [heq] at hcombo
    exact hcombo
  exact
    (flag_eq_of_positiveInteriors_inter P hP.1
      ⟨z, hzA, hzF⟩)

/-- Reflection in a base panel strictly decreases distance to a point
on the negative side whenever the reflected point is on the positive
side. -/
theorem dist_panelGenerator_lt
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) (x y : E d)
    (hx : 0 <
      panelCoroot P hP hdiamond F i
        (x - vertexCentroid P))
    (hy :
      panelCoroot P hP hdiamond F i
          (y - vertexCentroid P) < 0) :
    dist ((panelGenerator P hP hdiamond F i).1 x) y <
      dist x y := by
  let c := vertexCentroid P
  let n := panelNormal P hP hdiamond F i
  let f := panelCoroot P hP hdiamond F i
  let t := f (x - c)
  have hn : n ≠ 0 :=
    panelNormal_ne_zero P hP hdiamond F i
  have hnSq : 0 < ‖n‖ ^ 2 := by positivity
  have ht : 0 < t := by
    simpa only [t, f, c] using hx
  have hpairX :
      t * ‖n‖ ^ 2 =
        2 * inner ℝ n (x - c) := by
    dsimp only [t, f]
    rw [panelCoroot_apply]
    change
      (2 / ‖n‖ ^ 2 * inner ℝ n (x - c)) * ‖n‖ ^ 2 =
        2 * inner ℝ n (x - c)
    field_simp [hnSq.ne']
  have hpairX' :
      t * ‖n‖ ^ 2 =
        2 * inner ℝ (x - c) n := by
    calc
      t * ‖n‖ ^ 2 = 2 * inner ℝ n (x - c) := hpairX
      _ = 2 * inner ℝ (x - c) n := by rw [real_inner_comm]
  have hpairY :
      inner ℝ n (y - c) < 0 := by
    have hfactor : 0 < 2 / ‖n‖ ^ 2 :=
      div_pos (by norm_num) hnSq
    have hvalue :
        (2 / ‖n‖ ^ 2) *
            inner ℝ n (y - c) < 0 := by
      simpa only [f, c, panelCoroot_apply] using hy
    nlinarith
  have hreflection :
      (panelGenerator P hP hdiamond F i).1 x - c =
        (x - c) - t • n := by
    calc
      (panelGenerator P hP hdiamond F i).1 x - c =
          (panelGenerator P hP hdiamond F i).1.linearIsometryEquiv
            (x - c) :=
        (symmetry_centered_apply P
          (panelGenerator P hP hdiamond F i).1
          (panelGenerator P hP hdiamond F i).2 x).symm
      _ = Module.reflection
            (panelCoroot_apply_self P hP hdiamond F i)
            (x - c) := by
        rw [show
          (panelGenerator P hP hdiamond F i).1.linearIsometryEquiv =
              (panelHyperplane P hP hdiamond F i).reflection from
            adjacentTransport_linear_eq_reflection
              P hP hdiamond F i]
        change
          (panelHyperplane P hP hdiamond F i).reflection.toLinearEquiv
              (x - c) =
            Module.reflection
              (panelCoroot_apply_self P hP hdiamond F i)
              (x - c)
        rw [panelReflection_toLinearEquiv]
      _ = (x - c) - t • n := by
        rw [Module.reflection_apply]
  have hpairX'' :
      t * ‖n‖ ^ 2 =
        2 * (inner ℝ x n - inner ℝ c n) := by
    simpa only [inner_sub_left] using hpairX'
  have hpairY' :
      inner ℝ n y - inner ℝ n c < 0 := by
    simpa only [inner_sub_right] using hpairY
  have hsquare :
      ‖((x - c) - t • n) - (y - c)‖ ^ 2 <
        ‖(x - c) - (y - c)‖ ^ 2 := by
    simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [mul_neg_of_pos_of_neg ht hpairY']
  have hnorm :
      ‖((x - c) - t • n) - (y - c)‖ <
        ‖(x - c) - (y - c)‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖(panelGenerator P hP hdiamond F i).1 x - y‖ =
        ‖((panelGenerator P hP hdiamond F i).1 x - c) -
          (y - c)‖ := by
      apply congrArg norm
      abel
    _ = ‖((x - c) - t • n) - (y - c)‖ := by
      rw [hreflection]
    _ < ‖(x - c) - (y - c)‖ := hnorm
    _ = ‖x - y‖ := by
      apply congrArg norm
      abel

/-- The subgroup generated by the panel reflections of a fixed flag. -/
noncomputable def panelSubgroup
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag) :
    Subgroup (Symmetry P) :=
  Subgroup.closure
    (Set.range (panelGenerator P hP hdiamond F))

theorem panelGenerator_mem_panelSubgroup
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    panelGenerator P hP hdiamond F i ∈
      panelSubgroup P hP hdiamond F :=
  Subgroup.subset_closure (Set.mem_range_self i)

/-- For a regular positive-dimensional polytope, the canonical panel
reflections generate its full symmetry group. -/
theorem mem_panelSubgroup
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (hd : 0 < d)
    (F : P.Flag) (g : Symmetry P) :
    g ∈ panelSubgroup P hP hdiamond F := by
  let H := panelSubgroup P hP hdiamond F
  let x₀ : E d :=
    Classical.choose
      (flagPositiveInterior_nonempty P hP.1 F)
  have hx₀ :
      x₀ ∈ (flagFaceChain P hP.1 F).positiveInterior :=
    Classical.choose_spec
      (flagPositiveInterior_nonempty P hP.1 F)
  letI : Finite (Symmetry P) :=
    finite_symmetry P hP.1
  letI : Finite H :=
    Finite.of_injective Subtype.val Subtype.val_injective
  obtain ⟨w, hw⟩ :=
    Finite.exists_min
      (fun w : H => dist ((w.1 * g).1 x₀) x₀)
  have hwg : w.1 * g = 1 := by
    by_contra hwg
    let A := symmetryToFlag P F (w.1 * g)
    let x := (w.1 * g).1 x₀
    have hx :
        x ∈ (flagFaceChain P hP.1 A).positiveInterior := by
      change
        x ∈
          (flagFaceChain P hP.1
            (mapFlag P (w.1 * g).1 (w.1 * g).2 F)).positiveInterior
      rw [← image_flagPositiveInterior
        P hP.1 (w.1 * g).1 (w.1 * g).2 F]
      exact ⟨x₀, hx₀, rfl⟩
    have hA : A ≠ F := by
      intro hAF
      apply hwg
      apply symmetryToFlag_injective P hP F
      rw [show symmetryToFlag P F (w.1 * g) = F from hAF,
        symmetryToFlag_one]
    have hpos :
        ∃ i : Fin d,
          0 < panelCoroot P hP hdiamond F i
            (x - vertexCentroid P) := by
      by_contra h
      push Not at h
      have hneg :
          ∀ i : Fin d,
            panelCoroot P hP hdiamond F i
                (x - vertexCentroid P) < 0 := by
        intro i
        have hne :=
          panelCoroot_centered_ne_zero_on_flagPositiveInterior
            P hP hdiamond F i A hx
        exact lt_of_le_of_ne (h i) hne
      exact hA
        (flag_eq_of_all_panelCoroot_neg
          P hP hdiamond hd F A hx hneg)
    rcases hpos with ⟨i, hi⟩
    let s := panelGenerator P hP hdiamond F i
    let w' : H :=
      ⟨s * w.1,
        H.mul_mem
          (panelGenerator_mem_panelSubgroup
            P hP hdiamond F i) w.2⟩
    have hbase :
        panelCoroot P hP hdiamond F i
            (x₀ - vertexCentroid P) < 0 :=
      panelCoroot_neg_on_own_flagPositiveInterior
        P hP hdiamond F i hx₀
    have hdecrease :
        dist (s.1 x) x₀ < dist x x₀ :=
      dist_panelGenerator_lt
        P hP hdiamond F i x x₀ hi hbase
    have hminimum := hw w'
    change
      dist ((w.1 * g).1 x₀) x₀ ≤
        dist ((w'.1 * g).1 x₀) x₀ at hminimum
    have hminimum' :
        dist x x₀ ≤ dist (s.1 x) x₀ := by
      change
        dist ((w.1 * g).1 x₀) x₀ ≤
          dist (s.1 ((w.1 * g).1 x₀)) x₀
      exact hminimum
    exact (not_le_of_gt hdecrease) hminimum'
  have hg : g = w.1⁻¹ := by
    calc
      g = 1 * g := (one_mul g).symm
      _ = (w.1⁻¹ * w.1) * g := by simp
      _ = w.1⁻¹ * (w.1 * g) := by rw [mul_assoc]
      _ = w.1⁻¹ := by rw [hwg, mul_one]
  rw [hg]
  exact H.inv_mem w.2

theorem panelSubgroup_eq_top
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (hd : 0 < d)
    (F : P.Flag) :
    panelSubgroup P hP hdiamond F = ⊤ := by
  apply top_unique
  intro g _hg
  exact mem_panelSubgroup P hP hdiamond hd F g

end Submission.PanelGeneration
