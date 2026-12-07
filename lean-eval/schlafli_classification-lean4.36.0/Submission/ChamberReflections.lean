import Submission.FlagChambers
import Submission.PanelCoxeter
import Submission.PanelReflections

noncomputable section

namespace Submission.ChamberReflections

open LeanEval.Geometry.SchlafliClassification
open Submission.CoxeterRelations
open Submission.FlagChambers
open Submission.FlagInvariants
open Submission.FlagPanels
open Submission.PanelCoxeter
open Submission.PanelCartan
open Submission.PanelNormals
open Submission.PanelOrders
open Submission.PanelReflections
open Submission.SymmetryInvariants

/-- A distinguished panel reflection has no fixed point in the positive
centroid chamber of any flag.  Otherwise that chamber would meet its
reflected chamber, forcing the two flags, and hence the symmetries, to be
equal. -/
theorem panelGenerator_no_fixed_point_in_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (G : P.Flag) (i : Fin d)
    (F : P.Flag) {x : E d}
    (hx : x ∈ (flagFaceChain P hP.1 F).positiveInterior) :
    (panelGenerator P hP hdiamond G i).1 x ≠ x := by
  let φ : Symmetry P :=
    panelGenerator P hP hdiamond G i
  intro hfix
  have hxImage :
      x ∈ (φ.1 : E d → E d) ''
        (flagFaceChain P hP.1 F).positiveInterior :=
    ⟨x, hx, hfix⟩
  have hxTarget :
      x ∈
        (flagFaceChain P hP.1
          (symmetryToFlag P F φ)).positiveInterior := by
    have himage :=
      image_flagPositiveInterior P hP.1 φ.1 φ.2 F
    have hxMapped :
        x ∈
          (flagFaceChain P hP.1
            (mapFlag P φ.1 φ.2 F)).positiveInterior :=
      himage ▸ hxImage
    simpa only [symmetryToFlag] using hxMapped
  have hflag :
      F = symmetryToFlag P F φ :=
    flag_eq_of_positiveInteriors_inter P hP.1
      ⟨x, hx, hxTarget⟩
  have hone :
      symmetryToFlag P F (1 : Symmetry P) = F :=
    symmetryToFlag_one P F
  have haction :
      symmetryToFlag P F φ =
        symmetryToFlag P F (1 : Symmetry P) :=
    hflag.symm.trans hone.symm
  have hφone : φ = 1 :=
    symmetryToFlag_injective P hP F haction
  exact
    (panelGenerator_ne_one P hP hdiamond G i)
      (by simpa only [φ] using hφone)

/-- The centered panel-coroot coordinate never vanishes inside a positive
flag chamber. -/
theorem panelCoroot_centered_ne_zero_on_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (G : P.Flag) (i : Fin d)
    (F : P.Flag) {x : E d}
    (hx : x ∈ (flagFaceChain P hP.1 F).positiveInterior) :
    panelCoroot P hP hdiamond G i
        (x - vertexCentroid P) ≠
      0 := by
  let φ := adjacentTransport P hP hdiamond G i
  let hφ : P.isSymmetry φ :=
    adjacentTransport_isSymmetry P hP hdiamond G i
  let f := panelCoroot P hP hdiamond G i
  let hf : f (panelNormal P hP hdiamond G i) = 2 :=
    panelCoroot_apply_self P hP hdiamond G i
  intro hzero
  have hcenter :=
    symmetry_centered_apply P φ hφ x
  have hlinear :=
    adjacentTransport_linear_eq_reflection
      P hP hdiamond G i
  rw [hlinear] at hcenter
  have href :=
    panelReflection_toLinearEquiv
      P hP hdiamond G i
  have hcenter' :
      Module.reflection hf (x - vertexCentroid P) =
        φ x - vertexCentroid P := by
    rw [← href]
    exact hcenter
  simp only [Module.reflection_apply, f, hzero,
    zero_smul, sub_zero] at hcenter'
  have hfix : φ x = x :=
    sub_left_injective hcenter'.symm
  exact
    panelGenerator_no_fixed_point_in_flagPositiveInterior
      P hP hdiamond G i F hx
      (by simpa only [panelGenerator, φ] using hfix)

/-- A real affine functional that does not vanish on a nonempty convex set
has one strict sign throughout that set. -/
private theorem affineFunctional_strictSign_on_convex
    {d : ℕ} {s : Set (E d)}
    (hs : Convex ℝ s) (hne : s.Nonempty)
    (f : Module.Dual ℝ (E d)) (c : E d)
    (hzero : ∀ x ∈ s, f (x - c) ≠ 0) :
    (∀ x ∈ s, 0 < f (x - c)) ∨
      (∀ x ∈ s, f (x - c) < 0) := by
  let g : E d → ℝ := fun x => f (x - c)
  have g_lineMap (x y : E d) (a : ℝ) :
      g (AffineMap.lineMap x y a) =
        (1 - a) * g x + a * g y := by
    simp only [g, AffineMap.lineMap_apply_module, map_sub, map_add,
      map_smul, smul_eq_mul]
    ring
  have opposite_impossible :
      ∀ {x y : E d}, x ∈ s → y ∈ s →
        0 < g x → g y < 0 → False := by
    intro x y hx hy hxpos hyneg
    let a : ℝ := g x / (g x - g y)
    have hden : 0 < g x - g y := sub_pos.mpr (hyneg.trans hxpos)
    have haPos : 0 < a := div_pos hxpos hden
    have haLt : a < 1 := by
      rw [div_lt_one hden]
      linarith
    have hlineMem :
        AffineMap.lineMap x y a ∈ s :=
      hs.lineMap_mem hx hy ⟨haPos.le, haLt.le⟩
    apply hzero _ hlineMem
    change g (AffineMap.lineMap x y a) = 0
    rw [g_lineMap]
    dsimp only [a]
    field_simp [hden.ne']
    ring
  rcases hne with ⟨x₀, hx₀⟩
  rcases lt_or_gt_of_ne (hzero x₀ hx₀) with hx₀neg | hx₀pos
  · right
    intro x hx
    rcases lt_or_gt_of_ne (hzero x hx) with hxneg | hxpos
    · exact hxneg
    · exact False.elim
        (opposite_impossible hx hx₀ hxpos hx₀neg)
  · left
    intro x hx
    rcases lt_or_gt_of_ne (hzero x hx) with hxneg | hxpos
    · exact False.elim
        (opposite_impossible hx₀ hx hx₀pos hxneg)
    · exact hxpos

/-- On every positive flag chamber, a centered panel-coroot coordinate
has a uniform strict sign. -/
theorem panelCoroot_centered_strictSign_on_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (G : P.Flag) (i : Fin d)
    (F : P.Flag) :
    (∀ x ∈ (flagFaceChain P hP.1 F).positiveInterior,
        0 <
          panelCoroot P hP hdiamond G i
            (x - vertexCentroid P)) ∨
      (∀ x ∈ (flagFaceChain P hP.1 F).positiveInterior,
        panelCoroot P hP hdiamond G i
            (x - vertexCentroid P) <
          0) := by
  apply affineFunctional_strictSign_on_convex
    (convex_flagPositiveInterior P hP.1 F)
    (flagPositiveInterior_nonempty P hP.1 F)
  intro x hx
  exact
    panelCoroot_centered_ne_zero_on_flagPositiveInterior
      P hP hdiamond G i F hx

/-- The chamber sign extends weakly to every centroid on the chamber
boundary. -/
theorem panelCoroot_centered_weakSign_on_extendedFlagCentroid
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (G : P.Flag) (i : Fin d)
    (F : P.Flag) :
    (∀ k : Fin (d + 1),
        0 ≤
          panelCoroot P hP hdiamond G i
            (extendedFlagCentroid P F k - vertexCentroid P)) ∨
      (∀ k : Fin (d + 1),
        panelCoroot P hP hdiamond G i
            (extendedFlagCentroid P F k - vertexCentroid P) ≤
          0) := by
  let f := panelCoroot P hP hdiamond G i
  let c := vertexCentroid P
  let S := (flagFaceChain P hP.1 F).positiveInterior
  have hcontinuous :
      Continuous (fun x : E d => f (x - c)) :=
    f.continuous_of_finiteDimensional.comp
      (continuous_id.sub continuous_const)
  rcases
      panelCoroot_centered_strictSign_on_flagPositiveInterior
        P hP hdiamond G i F with hpos | hneg
  · left
    have hclosed :
        IsClosed {x : E d | 0 ≤ f (x - c)} :=
      isClosed_Ici.preimage hcontinuous
    have hclosure :
        closure S ⊆ {x : E d | 0 ≤ f (x - c)} := by
      apply closure_minimal _ hclosed
      intro x hx
      exact (hpos x hx).le
    intro k
    exact
      hclosure
        (extendedFlagCentroid_mem_closure_flagPositiveInterior
          P hP.1 F k)
  · right
    have hclosed :
        IsClosed {x : E d | f (x - c) ≤ 0} :=
      isClosed_Iic.preimage hcontinuous
    have hclosure :
        closure S ⊆ {x : E d | f (x - c) ≤ 0} := by
      apply closure_minimal _ hclosed
      intro x hx
      exact (hneg x hx).le
    intro k
    exact
      hclosure
        (extendedFlagCentroid_mem_closure_flagPositiveInterior
          P hP.1 F k)

/-- The panel coroot evaluates to minus one on its matching radial
centroid direction. -/
theorem panelCoroot_radial_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    panelCoroot P hP hdiamond F i
        (flagCentroid P F i - vertexCentroid P) =
      -1 := by
  have hnorm :
      ‖panelNormal P hP hdiamond F i‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (norm_ne_zero_iff.mpr
        (panelNormal_ne_zero P hP hdiamond F i))
  have hpair :=
    two_mul_inner_radial_panelNormal
      P hP hdiamond F i
  rw [panelCoroot_apply, real_inner_comm]
  calc
    (2 / ‖panelNormal P hP hdiamond F i‖ ^ 2) *
          inner ℝ
            (flagCentroid P F i - vertexCentroid P)
            (panelNormal P hP hdiamond F i) =
        (2 *
          inner ℝ
            (flagCentroid P F i - vertexCentroid P)
            (panelNormal P hP hdiamond F i)) /
          ‖panelNormal P hP hdiamond F i‖ ^ 2 := by
      ring
    _ = (-‖panelNormal P hP hdiamond F i‖ ^ 2) /
          ‖panelNormal P hP hdiamond F i‖ ^ 2 := by
      rw [hpair]
    _ = -1 := by
      rw [neg_div, div_self hnorm]

/-- A panel coroot vanishes on every other radial centroid direction. -/
theorem panelCoroot_radial_eq_zero_of_ne {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i k : Fin d} (hki : k ≠ i) :
    panelCoroot P hP hdiamond F i
        (flagCentroid P F k - vertexCentroid P) =
      0 := by
  rw [panelCoroot_apply,
    inner_panelNormal_radial_eq_zero
      P hP hdiamond F hki,
    mul_zero]

/-- Distinct simple panel normals have nonpositive Cartan pairing.  The
neighboring chamber across rank `j` retains the negative side of the
rank-`i` wall because it still has the rank-`i` centroid on its boundary. -/
theorem panelCartan_nonpos_of_ne {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    {i j : Fin d} (hij : i ≠ j) :
    panelCartan P hP hdiamond F i j ≤ 0 := by
  let A := adjacentFlag P hdiamond F j
  have hcentroidI :
      extendedFlagCentroid P A i.castSucc =
        extendedFlagCentroid P F i.castSucc := by
    simp only [extendedFlagCentroid_castSucc, flagCentroid]
    rw [(adjacentFlag_samePanelAt
      P hdiamond F j i hij).symm]
  have hsign :=
    panelCoroot_centered_weakSign_on_extendedFlagCentroid
      P hP hdiamond F i A
  have hnonpos :
      ∀ k : Fin (d + 1),
        panelCoroot P hP hdiamond F i
            (extendedFlagCentroid P A k - vertexCentroid P) ≤
          0 := by
    rcases hsign with hnonneg | hnonpos
    · have hi := hnonneg i.castSucc
      rw [hcentroidI, extendedFlagCentroid_castSucc,
        panelCoroot_radial_self] at hi
      linarith
    · exact hnonpos
  have hj := hnonpos j.castSucc
  let φ :=
    adjacentTransport P hP hdiamond F j
  let hφ : P.isSymmetry φ :=
    adjacentTransport_isSymmetry P hP hdiamond F j
  have hmap :
      φ (extendedFlagCentroid P F j.castSucc) =
        extendedFlagCentroid P A j.castSucc := by
    have h :=
      symmetry_extendedFlagCentroid P φ hφ F j.castSucc
    rw [adjacentTransport_mapFlag
      P hP hdiamond F j] at h
    exact h
  rw [← hmap, extendedFlagCentroid_castSucc] at hj
  have hdecomp :
      φ (flagCentroid P F j) - vertexCentroid P =
        (flagCentroid P F j - vertexCentroid P) +
          panelNormal P hP hdiamond F j := by
    simp only [panelNormal, φ]
    abel
  rw [hdecomp, map_add,
    panelCoroot_radial_eq_zero_of_ne
      P hP hdiamond F hij.symm,
    zero_add] at hj
  simpa only [panelCartan] using hj

/-- Radial centroids read off the corresponding coefficient in the panel
normal basis, up to their nonzero diagonal pairing. -/
theorem panelNormalBasis_repr_mul_inner_radial {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (v : E d) (k : Fin d) :
    (panelNormalBasis P hP hdiamond F).repr v k *
          inner ℝ
            (flagCentroid P F k - vertexCentroid P)
            (panelNormal P hP hdiamond F k) =
      inner ℝ
        (flagCentroid P F k - vertexCentroid P) v := by
  let b := panelNormalBasis P hP hdiamond F
  let r := flagCentroid P F k - vertexCentroid P
  conv_rhs =>
    rw [show v = ∑ j, (b.repr v j) • b j by
      exact (b.sum_repr v).symm]
  simp only [inner_sum, real_inner_smul_right,
    b, panelNormalBasis_apply]
  symm
  apply Finset.sum_eq_single k
  · intro j _hj hjk
    rw [inner_radial_panelNormal_eq_zero
      P hP hdiamond F hjk.symm,
      mul_zero]
  · simp

/-- The diagonal radial/normal pairing is strictly negative. -/
theorem inner_radial_panelNormal_neg {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (i : Fin d) :
    inner ℝ
        (flagCentroid P F i - vertexCentroid P)
        (panelNormal P hP hdiamond F i) <
      0 := by
  have hnormal :
      0 < ‖panelNormal P hP hdiamond F i‖ ^ 2 := by
    exact
      sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr
          (panelNormal_ne_zero P hP hdiamond F i))
  have hpair :=
    two_mul_inner_radial_panelNormal
      P hP hdiamond F i
  nlinarith

/-- Every symmetry image of a simple panel normal has coefficients of one
weak sign in the distinguished panel-normal basis.  This is the geometric
root-system sign property supplied by the disjoint flag chambers. -/
theorem panelNormalBasis_repr_symmetry_symm_hasSign {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (a : Symmetry P) (i : Fin d) :
    (∀ k : Fin d,
        0 ≤
          (panelNormalBasis P hP hdiamond F).repr
            ((symmetryLinearHom P a).symm
              (panelNormal P hP hdiamond F i)) k) ∨
      (∀ k : Fin d,
        (panelNormalBasis P hP hdiamond F).repr
            ((symmetryLinearHom P a).symm
              (panelNormal P hP hdiamond F i)) k ≤
          0) := by
  let L := symmetryLinearHom P a
  let A := symmetryToFlag P F a
  let n := panelNormal P hP hdiamond F i
  have hfactor :
      0 < 2 / ‖n‖ ^ 2 := by
    apply div_pos
    · norm_num
    · exact sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr
          (by
            simpa only [n] using
              panelNormal_ne_zero P hP hdiamond F i))
  have hcentered (k : Fin d) :
      L (flagCentroid P F k - vertexCentroid P) =
        extendedFlagCentroid P A k.castSucc -
          vertexCentroid P := by
    calc
      L (flagCentroid P F k - vertexCentroid P) =
          a.1 (flagCentroid P F k) -
            vertexCentroid P :=
        symmetry_centered_apply P a.1 a.2
          (flagCentroid P F k)
      _ =
          extendedFlagCentroid P A k.castSucc -
            vertexCentroid P := by
        congr 1
        simpa only [extendedFlagCentroid_castSucc, A,
          symmetryToFlag] using
          symmetry_extendedFlagCentroid
            P a.1 a.2 F k.castSucc
  have hpairing (k : Fin d) :
      panelCoroot P hP hdiamond F i
          (extendedFlagCentroid P A k.castSucc -
            vertexCentroid P) =
        (2 / ‖n‖ ^ 2) *
          inner ℝ
            (flagCentroid P F k - vertexCentroid P)
            (L.symm n) := by
    rw [← hcentered, panelCoroot_apply]
    change
      (2 / ‖n‖ ^ 2) *
          inner ℝ n
            (L (flagCentroid P F k - vertexCentroid P)) =
        _
    rw [real_inner_comm,
      L.inner_map_eq_flip]
  rcases
      panelCoroot_centered_weakSign_on_extendedFlagCentroid
        P hP hdiamond F i A with hnonneg | hnonpos
  · right
    intro k
    have hvalue := hnonneg k.castSucc
    rw [hpairing] at hvalue
    have hpair :
        0 ≤
          inner ℝ
            (flagCentroid P F k - vertexCentroid P)
            (L.symm n) := by
      nlinarith
    apply nonpos_of_mul_nonneg_left
      (show
        0 ≤
          (panelNormalBasis P hP hdiamond F).repr
              (L.symm n) k *
            inner ℝ
              (flagCentroid P F k - vertexCentroid P)
              (panelNormal P hP hdiamond F k) by
        rw [panelNormalBasis_repr_mul_inner_radial]
        exact hpair)
    exact inner_radial_panelNormal_neg
      P hP hdiamond F k
  · left
    intro k
    have hvalue := hnonpos k.castSucc
    rw [hpairing] at hvalue
    have hpair :
        inner ℝ
            (flagCentroid P F k - vertexCentroid P)
            (L.symm n) ≤
          0 :=
      nonpos_of_mul_nonpos_right hvalue hfactor
    apply nonneg_of_mul_nonpos_left
      (show
        (panelNormalBasis P hP hdiamond F).repr
              (L.symm n) k *
            inner ℝ
              (flagCentroid P F k - vertexCentroid P)
              (panelNormal P hP hdiamond F k) ≤
          0 by
        rw [panelNormalBasis_repr_mul_inner_radial]
        exact hpair)
    exact inner_radial_panelNormal_neg
      P hP hdiamond F k

/-- The same root-sign property for the forward linear action of a
symmetry. -/
theorem panelNormalBasis_repr_symmetry_hasSign {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsRegular)
    (hdiamond : HasDiamondPanels P) (F : P.Flag)
    (a : Symmetry P) (i : Fin d) :
    (∀ k : Fin d,
        0 ≤
          (panelNormalBasis P hP hdiamond F).repr
            (symmetryLinearHom P a
              (panelNormal P hP hdiamond F i)) k) ∨
      (∀ k : Fin d,
        (panelNormalBasis P hP hdiamond F).repr
            (symmetryLinearHom P a
              (panelNormal P hP hdiamond F i)) k ≤
          0) := by
  have hlinear :
      (symmetryLinearHom P a⁻¹).symm =
        symmetryLinearHom P a := by
    rw [map_inv]
    rfl
  simpa only [hlinear] using
    panelNormalBasis_repr_symmetry_symm_hasSign
      P hP hdiamond F a⁻¹ i

end Submission.ChamberReflections
