import Submission.FlagChambers
import Submission.PanelNormals

noncomputable section

namespace Submission.ReflectionRegularity

open LeanEval.Geometry.SchlafliClassification
open Module
open Submission.FlagChambers
open Submission.FlagInvariants
open Submission.PanelNormals
open Submission.SymmetryInvariants

/-- The radial vectors from the vertex barycenter to the centroids in a
complete flag form a basis; this version assumes only full-dimensionality. -/
noncomputable def fullRadialCentroidBasis {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) (F : P.Flag) :
    Basis (Fin d) ℝ (E d) :=
  ((flagAffineBasis P hP F).basisOf (Fin.last d)).reindex
    (radialIndexEquiv d).symm

@[simp]
theorem fullRadialCentroidBasis_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    fullRadialCentroidBasis P hP F i =
      flagCentroid P F i - vertexCentroid P := by
  simp [fullRadialCentroidBasis, radialIndexEquiv_apply_coe, extendedFlagCentroid_castSucc,
    flagAffineBasis_apply, vsub_eq_sub]

/-- The negative coordinate functional dual to a radial centroid vector. -/
noncomputable def radialCoroot {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    Module.Dual ℝ (E d) :=
  -(fullRadialCentroidBasis P hP F).coord i

@[simp]
theorem radialCoroot_apply {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin d) (x : E d) :
    radialCoroot P hP F i x =
      -(fullRadialCentroidBasis P hP F).repr x i := by
  simp [radialCoroot]

@[simp]
theorem radialCoroot_basis_self {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (i : Fin d) :
    radialCoroot P hP F i
        (fullRadialCentroidBasis P hP F i) = -1 := by
  simp only [radialCoroot, LinearMap.neg_apply, Basis.coord_apply,
    Basis.repr_self, Finsupp.single_eq_same]

/-- A finite reflection certificate for regularity.  Each listed symmetry
reflects in one coordinate wall of the base flag chamber. -/
structure FlagReflectionCertificate {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) (F : P.Flag) where
  generator : Fin d → Symmetry P
  normal : Fin d → E d
  normal_ne : ∀ i, normal i ≠ 0
  centered_apply : ∀ i x,
    (generator i).1 x - vertexCentroid P =
      (x - vertexCentroid P) -
        radialCoroot P hP F i (x - vertexCentroid P) • normal i
  coroot_apply : ∀ i x,
    radialCoroot P hP F i x =
      (2 / ‖normal i‖ ^ 2) * inner ℝ (normal i) x

/-- Agreement on the faces of one complete flag determines a symmetry of a
full-dimensional polytope. -/
theorem symmetry_eq_of_flag_faces_fullDim {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F G : P.Flag)
    (φ ψ : ConvexPolytope.Isom d)
    (hφ : P.isSymmetry φ) (hψ : P.isSymmetry ψ)
    (hφfaces :
      ∀ k : Fin d, (φ : E d → E d) '' F.face k = G.face k)
    (hψfaces :
      ∀ k : Fin d, (ψ : E d → E d) '' F.face k = G.face k) :
    φ = ψ := by
  have hφcentroids :
      ∀ k : Fin (d + 1),
        φ (extendedFlagCentroid P F k) =
          extendedFlagCentroid P G k := by
    refine Fin.lastCases ?_ ?_
    · simp [symmetry_vertexCentroid P φ hφ]
    · intro k
      simp only [extendedFlagCentroid_castSucc]
      exact symmetry_faceCentroid P φ hφ
        (F.isFace k) (hφfaces k)
  have hψcentroids :
      ∀ k : Fin (d + 1),
        ψ (extendedFlagCentroid P F k) =
          extendedFlagCentroid P G k := by
    refine Fin.lastCases ?_ ?_
    · simp [symmetry_vertexCentroid P ψ hψ]
    · intro k
      simp only [extendedFlagCentroid_castSucc]
      exact symmetry_faceCentroid P ψ hψ
        (F.isFace k) (hψfaces k)
  apply AffineIsometryEquiv.toAffineEquiv_injective
  apply AffineEquiv.ext_on (flagAffineBasis P hP F).tot
  rintro _ ⟨k, rfl⟩
  exact (hφcentroids k).trans (hψcentroids k).symm

private theorem generator_ne_one {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) (F : P.Flag)
    (C : FlagReflectionCertificate P hP F) (i : Fin d) :
    C.generator i ≠ 1 := by
  intro hone
  have hnSq : ‖C.normal i‖ ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (C.normal_ne i))
  have hf :
      radialCoroot P hP F i (C.normal i) = 2 := by
    rw [C.coroot_apply, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ 2 hnSq
  have hcenter :=
    C.centered_apply i (vertexCentroid P + C.normal i)
  rw [hone] at hcenter
  change
    (1 : ConvexPolytope.Isom d)
          (vertexCentroid P + C.normal i) -
        vertexCentroid P =
      (vertexCentroid P + C.normal i - vertexCentroid P) -
        radialCoroot P hP F i
            (vertexCentroid P + C.normal i - vertexCentroid P) •
          C.normal i at hcenter
  have heq :
      C.normal i =
        C.normal i - (2 : ℝ) • C.normal i := by
    simpa only [AffineIsometryEquiv.coe_one, id_eq,
      add_sub_cancel_left, hf] using hcenter
  have hnzero : C.normal i = 0 := by
    have htwo : (2 : ℝ) • C.normal i = 0 :=
      sub_eq_self.mp heq.symm
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact C.normal_ne i hnzero

private theorem generator_no_fixed_point_in_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (C : FlagReflectionCertificate P hP F)
    (i : Fin d) (G : P.Flag) {x : E d}
    (hx : x ∈ (flagFaceChain P hP G).positiveInterior) :
    (C.generator i).1 x ≠ x := by
  intro hfix
  let φ := C.generator i
  have hxImage :
      x ∈ (φ.1 : E d → E d) ''
        (flagFaceChain P hP G).positiveInterior :=
    ⟨x, hx, hfix⟩
  have hxTarget :
      x ∈
        (flagFaceChain P hP (mapFlag P φ.1 φ.2 G)).positiveInterior := by
    rw [← image_flagPositiveInterior P hP φ.1 φ.2 G]
    exact hxImage
  have hflag :
      G = mapFlag P φ.1 φ.2 G :=
    flag_eq_of_positiveInteriors_inter P hP
      ⟨x, hx, hxTarget⟩
  have hφone : φ.1 = (1 : Symmetry P).1 := by
    apply symmetry_eq_of_flag_faces_fullDim P hP G G
    · exact φ.2
    · exact (1 : Symmetry P).2
    · intro k
      calc
        (φ.1 : E d → E d) '' G.face k =
            (mapFlag P φ.1 φ.2 G).face k := rfl
        _ = G.face k := by rw [← hflag]
    · intro k
      simp
  have hφ : φ = 1 := Subtype.ext hφone
  exact generator_ne_one P hP F C i (by simpa only [φ] using hφ)

private theorem radialCoroot_ne_zero_on_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (C : FlagReflectionCertificate P hP F)
    (i : Fin d) (G : P.Flag) {x : E d}
    (hx : x ∈ (flagFaceChain P hP G).positiveInterior) :
    radialCoroot P hP F i (x - vertexCentroid P) ≠ 0 := by
  intro hzero
  have hcenter := C.centered_apply i x
  rw [hzero, zero_smul, sub_zero] at hcenter
  have hfix : (C.generator i).1 x = x := by
    have h :=
      congrArg (fun z : E d => z + vertexCentroid P) hcenter
    simpa only [sub_add_cancel] using h
  exact generator_no_fixed_point_in_flagPositiveInterior
    P hP F C i G hx hfix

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

private theorem radialCoroot_strictSign_on_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (C : FlagReflectionCertificate P hP F)
    (i : Fin d) (G : P.Flag) :
    (∀ x ∈ (flagFaceChain P hP G).positiveInterior,
        0 < radialCoroot P hP F i (x - vertexCentroid P)) ∨
      (∀ x ∈ (flagFaceChain P hP G).positiveInterior,
        radialCoroot P hP F i (x - vertexCentroid P) < 0) := by
  apply affineFunctional_strictSign_on_convex
    (convex_flagPositiveInterior P hP G)
    (flagPositiveInterior_nonempty P hP G)
  intro x hx
  exact radialCoroot_ne_zero_on_flagPositiveInterior
    P hP F C i G hx

private theorem radialCoroot_neg_on_base_flagPositiveInterior
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (C : FlagReflectionCertificate P hP F)
    (i : Fin d) {x : E d}
    (hx : x ∈ (flagFaceChain P hP F).positiveInterior) :
    radialCoroot P hP F i (x - vertexCentroid P) < 0 := by
  rcases radialCoroot_strictSign_on_flagPositiveInterior
      P hP F C i F with hpos | hneg
  · have hcontinuous :
        Continuous (fun z : E d =>
          radialCoroot P hP F i (z - vertexCentroid P)) :=
      (radialCoroot P hP F i).continuous_of_finiteDimensional.comp
        (continuous_id.sub continuous_const)
    have hclosed :
        IsClosed {z : E d |
          0 ≤ radialCoroot P hP F i (z - vertexCentroid P)} :=
      isClosed_Ici.preimage hcontinuous
    have hi :
        0 ≤ radialCoroot P hP F i
          (extendedFlagCentroid P F i.castSucc - vertexCentroid P) := by
      apply closure_minimal
        (fun z hz => (hpos z hz).le) hclosed
      exact extendedFlagCentroid_mem_closure_flagPositiveInterior
        P hP F i.castSucc
    rw [extendedFlagCentroid_castSucc,
      ← fullRadialCentroidBasis_apply P hP F i,
      radialCoroot_basis_self] at hi
    norm_num at hi
  · exact hneg x hx

private theorem flag_eq_of_all_radialCoroot_neg
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsFullDim)
    (hd : 0 < d) (F A : P.Flag) {x : E d}
    (hx : x ∈ (flagFaceChain P hP A).positiveInterior)
    (hneg : ∀ i : Fin d,
      radialCoroot P hP F i (x - vertexCentroid P) < 0) :
    A = F := by
  classical
  let c := vertexCentroid P
  let B := fullRadialCentroidBasis P hP F
  let coefficient : Fin d → ℝ :=
    fun i => -radialCoroot P hP F i (x - c)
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
  have hden : 1 + total ≠ 0 := by linarith
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have haOne : a < 1 := by
    dsimp only [a]
    rw [inv_lt_one₀ (by linarith : 0 < 1 + total)]
    linarith
  have hrepr (i : Fin d) :
      B.repr (x - c) i = coefficient i := by
    simp [B, coefficient, radialCoroot_apply]
  have hdecomp :
      x - c =
        ∑ i, coefficient i • (flagCentroid P F i - c) := by
    calc
      x - c = ∑ i, (B.repr (x - c) i) • B i :=
        (B.sum_repr (x - c)).symm
      _ = ∑ i, coefficient i • (flagCentroid P F i - c) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hrepr]
        dsimp only [B, c]
        rw [fullRadialCentroidBasis_apply]
  let w : Fin (d + 1) → ℝ :=
    Fin.lastCases a (fun i => a * coefficient i)
  have hsum : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last]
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
      z ∈ (flagFaceChain P hP F).positiveInterior := by
    refine ⟨w, hsum, hwpos, ?_⟩
    rw [Finset.univ.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one
      w (flagFaceChain P hP F).simplex.points hsum c,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_castSucc]
    simp only [flagFaceChain_simplex_points,
      extendedFlagCentroid_castSucc, extendedFlagCentroid_last,
      vsub_eq_sub, w, Fin.lastCases_castSucc, Fin.lastCases_last]
    simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← hdecomp]
    dsimp only [z, c]
    simp only [vadd_eq_add, sub_self, smul_zero, add_zero]
    abel
  have hzA :
      z ∈ (flagFaceChain P hP A).positiveInterior := by
    rw [flagPositiveInterior_eq_interior_convexHull P hP A] at hx ⊢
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
  exact flag_eq_of_positiveInteriors_inter P hP ⟨z, hzA, hzF⟩

private theorem dist_generator_lt
    {d : ℕ} (P : ConvexPolytope d) (hP : P.IsFullDim)
    (F : P.Flag) (C : FlagReflectionCertificate P hP F)
    (i : Fin d) (x y : E d)
    (hx : 0 < radialCoroot P hP F i (x - vertexCentroid P))
    (hy : radialCoroot P hP F i (y - vertexCentroid P) < 0) :
    dist ((C.generator i).1 x) y < dist x y := by
  let c := vertexCentroid P
  let n := C.normal i
  let f := radialCoroot P hP F i
  let t := f (x - c)
  have hn : n ≠ 0 := C.normal_ne i
  have hnNorm : ‖C.normal i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (C.normal_ne i)
  have hnSq : 0 < ‖n‖ ^ 2 := by positivity
  have ht : 0 < t := by simpa only [t, f, c] using hx
  have hpairX :
      t * ‖n‖ ^ 2 = 2 * inner ℝ n (x - c) := by
    dsimp only [t, f, n]
    rw [C.coroot_apply]
    field_simp [hnNorm]
  have hpairX' :
      t * ‖n‖ ^ 2 = 2 * inner ℝ (x - c) n := by
    calc
      t * ‖n‖ ^ 2 = 2 * inner ℝ n (x - c) := hpairX
      _ = 2 * inner ℝ (x - c) n := by rw [real_inner_comm]
  have hpairY : inner ℝ n (y - c) < 0 := by
    have hfactor : 0 < 2 / ‖n‖ ^ 2 :=
      div_pos (by norm_num) hnSq
    have hvalue :
        (2 / ‖n‖ ^ 2) * inner ℝ n (y - c) < 0 := by
      simpa only [f, c, C.coroot_apply] using hy
    nlinarith
  have hpairXExpanded :
      t * ‖n‖ ^ 2 =
        2 * (inner ℝ x n - inner ℝ c n) := by
    simpa only [inner_sub_left] using hpairX'
  have hpairYExpanded :
      inner ℝ n y - inner ℝ n c < 0 := by
    simpa only [inner_sub_right] using hpairY
  have hreflection :
      (C.generator i).1 x - c = (x - c) - t • n := by
    simpa only [c, n, f, t] using C.centered_apply i x
  have hsquare :
      ‖((x - c) - t • n) - (y - c)‖ ^ 2 <
        ‖(x - c) - (y - c)‖ ^ 2 := by
    simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht]
    nlinarith [hpairXExpanded,
      mul_neg_of_pos_of_neg ht hpairYExpanded]
  have hnorm :
      ‖((x - c) - t • n) - (y - c)‖ <
        ‖(x - c) - (y - c)‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsquare
  rw [dist_eq_norm, dist_eq_norm]
  calc
    ‖(C.generator i).1 x - y‖ =
        ‖((C.generator i).1 x - c) - (y - c)‖ := by
          congr 1
          abel
    _ = ‖((x - c) - t • n) - (y - c)‖ := by rw [hreflection]
    _ < ‖(x - c) - (y - c)‖ := hnorm
    _ = ‖x - y‖ := by
      congr 1
      abel

private noncomputable def reflectionSubgroup {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) (F : P.Flag)
    (C : FlagReflectionCertificate P hP F) :
    Subgroup (Symmetry P) :=
  Subgroup.closure (Set.range C.generator)

private theorem generator_mem_reflectionSubgroup {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) (F : P.Flag)
    (C : FlagReflectionCertificate P hP F) (i : Fin d) :
    C.generator i ∈ reflectionSubgroup P hP F C :=
  Subgroup.subset_closure (Set.mem_range_self i)

/-- A full-dimensional polytope admitting coordinate-wall reflections at one
complete flag is regular. -/
theorem isRegular_of_flagReflectionCertificate {d : ℕ}
    (P : ConvexPolytope d) (hP : P.IsFullDim) (hd : 0 < d)
    (F : P.Flag) (C : FlagReflectionCertificate P hP F) :
    P.IsRegular := by
  refine ⟨hP, ?_⟩
  have htoBase (G : P.Flag) :
      ∃ W : Symmetry P, mapFlag P W.1 W.2 G = F := by
    let H := reflectionSubgroup P hP F C
    let x₀ : E d :=
      Classical.choose (flagPositiveInterior_nonempty P hP F)
    have hx₀ :
        x₀ ∈ (flagFaceChain P hP F).positiveInterior :=
      Classical.choose_spec (flagPositiveInterior_nonempty P hP F)
    let xG : E d :=
      Classical.choose (flagPositiveInterior_nonempty P hP G)
    have hxG :
        xG ∈ (flagFaceChain P hP G).positiveInterior :=
      Classical.choose_spec (flagPositiveInterior_nonempty P hP G)
    letI : Finite (Symmetry P) := finite_symmetry P hP
    letI : Finite H :=
      Finite.of_injective Subtype.val Subtype.val_injective
    obtain ⟨w, hw⟩ :=
      Finite.exists_min (fun w : H => dist (w.1.1 xG) x₀)
    let W : Symmetry P := w.1
    let B := mapFlag P W.1 W.2 G
    let x := W.1 xG
    have hx :
        x ∈ (flagFaceChain P hP B).positiveInterior := by
      rw [← image_flagPositiveInterior P hP W.1 W.2 G]
      exact ⟨xG, hxG, rfl⟩
    have hB : B = F := by
      by_contra hBF
      have hpos :
          ∃ i : Fin d,
            0 < radialCoroot P hP F i
              (x - vertexCentroid P) := by
        by_contra h
        push Not at h
        have hneg :
            ∀ i : Fin d,
              radialCoroot P hP F i
                  (x - vertexCentroid P) < 0 := by
          intro i
          have hne :=
            radialCoroot_ne_zero_on_flagPositiveInterior
              P hP F C i B hx
          exact lt_of_le_of_ne (h i) hne
        exact hBF
          (flag_eq_of_all_radialCoroot_neg P hP hd F B hx hneg)
      rcases hpos with ⟨i, hi⟩
      let s := C.generator i
      let w' : H :=
        ⟨s * W,
          H.mul_mem
            (generator_mem_reflectionSubgroup P hP F C i) w.2⟩
      have hbase :
          radialCoroot P hP F i (x₀ - vertexCentroid P) < 0 :=
        radialCoroot_neg_on_base_flagPositiveInterior
          P hP F C i hx₀
      have hdecrease :
          dist (s.1 x) x₀ < dist x x₀ :=
        dist_generator_lt P hP F C i x x₀ hi hbase
      have hminimum := hw w'
      have hw'_apply :
          w'.1.1 xG = s.1 x := by
        dsimp only [w', s, W, x]
        change (((C.generator i).1 * w.1.1) :
            ConvexPolytope.Isom d) xG =
          (C.generator i).1 (w.1.1 xG)
        exact congrFun
          (AffineIsometryEquiv.coe_mul
            (C.generator i).1 w.1.1) xG
      have hminimum' :
          dist x x₀ ≤ dist (s.1 x) x₀ := by
        calc
          dist x x₀ = dist (w.1.1 xG) x₀ := by rfl
          _ ≤ dist (w'.1.1 xG) x₀ := hminimum
          _ = dist (s.1 x) x₀ :=
            congrArg (fun z => dist z x₀) hw'_apply
      exact (not_le_of_gt hdecrease) hminimum'
    exact ⟨W, hB⟩
  intro A G
  rcases htoBase A with ⟨u, hu⟩
  rcases htoBase G with ⟨v, hv⟩
  let φ : Symmetry P := v⁻¹ * u
  refine ⟨φ.1, φ.2, ?_⟩
  intro k
  have huface :
      (u.1 : E d → E d) '' A.face k = F.face k := by
    calc
      (u.1 : E d → E d) '' A.face k =
          (mapFlag P u.1 u.2 A).face k := rfl
      _ = F.face k := by rw [hu]
  have hvface :
      (v.1 : E d → E d) '' G.face k = F.face k := by
    calc
      (v.1 : E d → E d) '' G.face k =
          (mapFlag P v.1 v.2 G).face k := rfl
      _ = F.face k := by rw [hv]
  dsimp only [φ]
  change
    (fun x : E d => v.1.symm (u.1 x)) '' A.face k =
      G.face k
  calc
    (fun x : E d => v.1.symm (u.1 x)) '' A.face k =
        (v.1.symm : E d → E d) ''
          ((u.1 : E d → E d) '' A.face k) := by
      exact (Set.image_image _ _ _).symm
    _ = (v.1.symm : E d → E d) '' F.face k := by rw [huface]
    _ = (v.1.symm : E d → E d) ''
        ((v.1 : E d → E d) '' G.face k) := by rw [hvface]
    _ = G.face k := by
      rw [Set.image_image]
      simp

end Submission.ReflectionRegularity
