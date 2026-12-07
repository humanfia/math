import Submission.Obl.Surgery__localizedTetrahedronTori.LocalMotion

/-! Open embeddings of the two filled pages on an edge. In one chart the
complement of a thin axial tube approaches a meridian circle. In the other,
the complement of a thin spherical peg approaches its linked two-sphere.
The charts extend over the entire filling, including the axis and the peg. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori

open Submission.Lib.TetrahedronIntegral Set Metric
open scoped ContDiff Manifold

noncomputable section

namespace SmoothPlacement
variable {X Y Z X' Y' : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

def ofHomeomorph (f : X ≃ₜ Y) (h : ContDiff ℝ ∞ f) (hi : ContDiff ℝ ∞ f.symm) :
    SmoothPlacement X Y where
  chart := f.toOpenPartialHomeomorph
  source := rfl
  smooth := h
  smooth_inv := hi.contDiffOn

def trans (e : SmoothPlacement X Y) (f : SmoothPlacement Y Z) : SmoothPlacement X Z where
  chart := e.chart.trans f.chart
  source := by simp [e.source,f.source]
  smooth := f.smooth.comp e.smooth
  smooth_inv := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_target] at hz
    exact ((e.smoothAt_inverse hz.2).comp z (f.smoothAt_inverse hz.1)).contDiffWithinAt

def product (e : SmoothPlacement X Y) (f : SmoothPlacement X' Y') : SmoothPlacement (X × X') (Y × Y') where
  chart := e.chart.prod f.chart
  source := by change e.chart.source ×ˢ f.chart.source = univ; simp [e.source,f.source]
  smooth := (e.smooth.comp contDiff_fst).prodMk (f.smooth.comp contDiff_snd)
  smooth_inv := by
    intro z hz
    exact (((e.smoothAt_inverse hz.1).comp z contDiffAt_fst).prodMk
      ((f.smoothAt_inverse hz.2).comp z contDiffAt_snd)).contDiffWithinAt

def scale (k : ℝ) (hk : k ≠ 0) : SmoothPlacement X X :=
  ofHomeomorph (Homeomorph.smulOfNeZero k hk) (contDiff_id.const_smul k) (contDiff_id.const_smul k⁻¹)

def unitBall (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] : SmoothPlacement F F where
  chart := OpenPartialHomeomorph.univUnitBall
  source := rfl
  smooth := OpenPartialHomeomorph.contDiff_univUnitBall
  smooth_inv := OpenPartialHomeomorph.contDiffOn_univUnitBall_symm

end SmoothPlacement

namespace HopfPlacement

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)

private def tailPack (z : Plane × Plane) : E :=
  WithLp.toLp 2 ![(2+z.1 0)/16,z.2 0/128,z.2 1/128,z.1 1/16]

private def tailUnpack (y : E) : Plane × Plane :=
  (WithLp.toLp 2 ![16*y 0-2,16*y 3],WithLp.toLp 2 ![128*y 1,128*y 2])

private def headPack (z : Space × ℝ) : E :=
  WithLp.toLp 2 ![z.1 0/8,z.1 1/8,z.1 2/8,z.2/128]

private def headUnpack (y : E) : Space × ℝ :=
  (WithLp.toLp 2 ![8*y 0,8*y 1,8*y 2],128*y 3)

private def tailCoordinates : (Plane × Plane) ≃ₘ[ℝ] E where
  toFun := tailPack
  invFun := tailUnpack
  left_inv z := by
    ext i <;> fin_cases i <;> simp [tailPack,tailUnpack] <;> ring
  right_inv y := by
    ext i
    fin_cases i <;> simp [tailPack,tailUnpack]
  contMDiff_toFun := ContDiff.contMDiff (by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp [tailPack] <;> fun_prop)
  contMDiff_invFun := ContDiff.contMDiff (by
    apply ContDiff.prodMk <;> apply contDiff_euclidean.mpr <;> intro i <;> fin_cases i <;>
      simp <;> fun_prop)

private def headCoordinates : (Space × ℝ) ≃ₘ[ℝ] E where
  toFun := headPack
  invFun := headUnpack
  left_inv z := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [headPack,headUnpack] <;> ring
    · simp [headPack,headUnpack]; ring
  right_inv y := by
    ext i
    fin_cases i <;> simp [headPack,headUnpack]
  contMDiff_toFun := ContDiff.contMDiff (by
    apply contDiff_euclidean.mpr
    intro i
    fin_cases i <;> simp [headPack] <;> fun_prop)
  contMDiff_invFun := ContDiff.contMDiff (by
    apply ContDiff.prodMk
    · apply contDiff_euclidean.mpr
      intro i
      fin_cases i <;> simp <;> fun_prop
    · change ContDiff ℝ ∞ (fun y : E ↦ 128*y 3)
      fun_prop)

private def radial {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : ℝ) (hr : 0 < r) : SmoothPlacement F F :=
  (SmoothPlacement.scale (2/r) (div_ne_zero (by norm_num) hr.ne')).trans (SmoothPlacement.unitBall F)

/-- The entire meridian filling, in a chart whose axial coordinate is the first plane. -/
def tail (r : ℝ) (hr : 0 < r) : SmoothPlacement (Plane × Plane) E :=
  ((radial r hr).product (SmoothPlacement.unitBall Plane)).trans
    (SmoothPlacement.ofHomeomorph tailCoordinates.toHomeomorph tailCoordinates.contDiff tailCoordinates.symm.contDiff)

/-- The entire spherical filling, centered on the origin of the first three coordinates. -/
def head (s : ℝ) (hs : 0 < s) : SmoothPlacement (Space × ℝ) E :=
  ((radial s hs).product (SmoothPlacement.unitBall ℝ)).trans
    (SmoothPlacement.ofHomeomorph headCoordinates.toHomeomorph headCoordinates.contDiff headCoordinates.symm.contDiff)

private def squash {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) : F :=
  OpenPartialHomeomorph.univUnitBall x

private theorem norm_squash_lt {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) :
    ‖squash x‖ < 1 := mem_ball_zero_iff.mp ((SmoothPlacement.unitBall F).in_target x)

private theorem norm_squash_large {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℝ} (hr : 0 < r) {x : F} (hx : r ≤ ‖x‖) : 7/8 ≤ ‖squash ((2/r) • x)‖ := by
  let n := ‖(2/r) • x‖
  have hn : 2 ≤ n := by
    dsimp [n]
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 2/r)]
    calc
      2 = (2/r)*r := by field_simp
      _ ≤ (2/r)*‖x‖ := mul_le_mul_of_nonneg_left hx (by positivity)
  have hd : 0 < Real.sqrt (1+n^2) := Real.sqrt_pos.mpr (by positivity)
  change 7/8 ≤ ‖(Real.sqrt (1+n^2))⁻¹ • ((2/r) • x)‖
  rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
  change 7/8 ≤ (Real.sqrt (1+n^2))⁻¹*n
  rw [← div_eq_inv_mul,le_div_iff₀ hd]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+n^2),sq_nonneg (n-2),
    mul_nonneg (by linarith : 0 ≤ n-2) (by linarith : 0 ≤ n+2),
    sq_le_sq₀ (by positivity : 0 ≤ 7/8*Real.sqrt (1+n^2)) (by linarith : 0 ≤ n)]

theorem tail_apply (r : ℝ) (hr : 0 < r) (z : Plane × Plane) :
    (tail r hr).chart z = tailPack (squash ((2/r) • z.1),squash z.2) := rfl

theorem head_apply (s : ℝ) (hs : 0 < s) (z : Space × ℝ) :
    (head s hs).chart z = headPack (squash ((2/s) • z.1),squash z.2) := rfl

private theorem components {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (h : ‖x‖ ≤ 1) (i : Fin d) :
    -1 ≤ x i ∧ x i ≤ 1 := abs_le.mp ((PiLp.norm_apply_le x i).trans h)

private theorem norm_four (x : E) : ‖x‖^2 = x 0^2 + x 1^2 + x 2^2 + x 3^2 := by
  simpa [Fin.sum_univ_four] using EuclideanSpace.real_norm_sq_eq x

theorem tail_bounded (r : ℝ) (hr : 0 < r) (z : Plane × Plane) : ‖(tail r hr).chart z‖ ≤ 1/2 := by
  let u := squash ((2/r) • z.1)
  let n := squash z.2
  have hu := components (norm_squash_lt ((2/r) • z.1)).le
  have hn := components (norm_squash_lt z.2).le
  have hsq := norm_four (tailPack (u,n))
  change ‖tailPack (u,n)‖^2 = ((2+u 0)/16)^2 + (n 0/128)^2 + (n 1/128)^2 + (u 1/16)^2 at hsq
  have hs := sq_le_sq' (by linarith [(hu 0).1] : -(3:ℝ) ≤ 2+u 0) (by linarith [(hu 0).2] : 2+u 0 ≤ 3)
  change ‖tailPack (u,n)‖ ≤ _
  have hn0 : n 0 ^2 ≤ 1^2 := sq_le_sq' (hn 0).1 (hn 0).2
  have hn1 : n 1 ^2 ≤ 1^2 := sq_le_sq' (hn 1).1 (hn 1).2
  have hu1 : u 1 ^2 ≤ 1^2 := sq_le_sq' (hu 1).1 (hu 1).2
  nlinarith [norm_nonneg (tailPack (u,n))]

theorem head_bounded (s : ℝ) (hs : 0 < s) (z : Space × ℝ) : ‖(head s hs).chart z‖ ≤ 1/2 := by
  let v := squash ((2/s) • z.1)
  let m := squash z.2
  have hv (i : Fin 3) : v i ^2 ≤ 1^2 := sq_le_sq' (components (norm_squash_lt _).le i).1
    (components (norm_squash_lt _).le i).2
  have hm : |m| ≤ 1 := (norm_squash_lt z.2).le
  have hsq := norm_four (headPack (v,m))
  change ‖headPack (v,m)‖^2 = (v 0/8)^2+(v 1/8)^2+(v 2/8)^2+(m/128)^2 at hsq
  change ‖headPack (v,m)‖ ≤ _
  nlinarith [norm_nonneg (headPack (v,m)),hv 0,hv 1,hv 2,sq_le_sq' (abs_le.mp hm).1 (abs_le.mp hm).2]

private theorem separated {u n : Plane} {v : Space} {m : ℝ} (hu : 7/8 ≤ ‖u‖)
    (hu' : ‖u‖ ≤ 1) (hn : ‖n‖ ≤ 1) (hv : 7/8 ≤ ‖v‖) (hv' : ‖v‖ ≤ 1) (hm : |m| ≤ 1) :
    tailPack (u,n) ≠ headPack (v,m) := by
  intro he
  have h (i : Fin 4) := congrArg (fun x : E ↦ x i) he
  have h₀ : (2+u 0)/16 = v 0/8 := h 0
  have h₁ : n 0/128 = v 1/8 := h 1
  have h₂ : n 1/128 = v 2/8 := h 2
  have h₃ : u 1/16 = m/128 := h 3
  have u₁ := sq_le_sq' (by linarith [(abs_le.mp hm).1] : -(1/8) ≤ u 1)
    (by linarith [(abs_le.mp hm).2] : u 1 ≤ 1/8)
  have un := EuclideanSpace.real_norm_sq_eq u
  have vn := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_two] at un
  rw [Fin.sum_univ_three] at vn
  have hU := (sq_le_sq₀ (by norm_num : 0 ≤ (7/8:ℝ)) (norm_nonneg u)).mpr hu
  have hV := (sq_le_sq₀ (by norm_num : 0 ≤ (7/8:ℝ)) (norm_nonneg v)).mpr hv
  have u₀ : u 0 ≤ -(3/4) := by
    by_contra! hpos
    have hs := sq_le_sq' hpos.le (by linarith [(components hv' 0).2] : u 0 ≤ 3/4)
    linarith
  have v₀ := sq_le_sq' (by linarith [(components hu' 0).1] : -(5/8) ≤ v 0)
    (by linarith : v 0 ≤ 5/8)
  have v₁ := sq_le_sq' (by linarith [(components hn 0).1] : -(1/16) ≤ v 1)
    (by linarith [(components hn 0).2] : v 1 ≤ 1/16)
  have v₂ := sq_le_sq' (by linarith [(components hn 1).1] : -(1/16) ≤ v 2)
    (by linarith [(components hn 1).2] : v 2 ≤ 1/16)
  linarith

/-- The unfilled pieces avoid each other everywhere. The two filled charts
can cross on the axial or spherical filling disks. -/
theorem disjoint_pages {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Disjoint ((tail r hr).chart '' {z : Plane × Plane | r ≤ ‖z.1‖})
      ((head s hs).chart '' {z : Space × ℝ | s ≤ ‖z.1‖}) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,h⟩
  rw [head_apply,tail_apply] at h
  exact separated (norm_squash_large hr hx) (norm_squash_lt _).le (norm_squash_lt _).le
    (norm_squash_large hs hy) (norm_squash_lt _).le (norm_squash_lt y.2).le h.symm

/-- Suspended motions fixed inside the chosen tunnel and peg have commuting
endpoints in linked positions. Both ambient isotopies have the same disk collar. -/
theorem placed_motions {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (F : CompactMotion (Plane × Plane)) (G : CompactMotion (Space × ℝ))
    (hf : ∀ x, ‖x.1‖ < r → F.path 1 x = x) (hg : ∀ x, ‖x.1‖ < s → G.path 1 x = x) :
    let A := (tail r hr).placeMotion F
    let B := (head s hs).placeMotion G
    Function.Commute (A.path 1) (B.path 1) ∧
      Nonempty (MonodromyIsotopy (A.path 1)) ∧ Nonempty (MonodromyIsotopy (B.path 1)) :=
  ⟨(tail r hr).commute_endpoints (head s hs) F G (fun x hx ↦ hf x (lt_of_not_ge hx))
      (fun x hx ↦ hg x (lt_of_not_ge hx)) (disjoint_pages hr hs),
    (tail r hr).isotopy_of_bounded_chart F (by norm_num) (tail_bounded _ _),
    (head s hs).isotopy_of_bounded_chart G (by norm_num) (head_bounded _ _)⟩


/-- The core disk and sphere are both parametrized in the original linear
coordinates. Their boundary circles and spheres lie on the placed pages. -/
def meridianDisk (u : Plane) : E := tailPack ((12/13:ℝ) • u,0)
def sphericalBall (v : Space) : E := headPack ((12/13:ℝ) • v,0)

private theorem squash_core {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {r : ℝ} (hr : 0 < r) {u : F} (hu : ‖u‖ = 1) :
    squash ((2/r) • ((6*r/5) • u)) = (12/13:ℝ) • u := by
  rw [smul_smul,show 2/r*(6*r/5) = 12/5 by field_simp; ring]
  change (Real.sqrt (1+‖(12/5:ℝ) • u‖^2))⁻¹ • ((12/5:ℝ) • u) = _
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (12/5:ℝ)),hu,mul_one,
    show 1+(12/5:ℝ)^2 = (13/5)^2 by norm_num,Real.sqrt_sq (by norm_num : 0 ≤ (13/5:ℝ)),smul_smul]
  norm_num

theorem meridian_on_page {r : ℝ} (hr : 0 < r) {u : Plane} (hu : ‖u‖ = 1) :
    (tail r hr).chart ((6*r/5) • u,0) = meridianDisk u := by
  rw [tail_apply,squash_core hr hu]
  simp [meridianDisk,squash,OpenPartialHomeomorph.univUnitBall_apply_zero]

theorem sphere_on_page {s : ℝ} (hs : 0 < s) {v : Space} (hv : ‖v‖ = 1) :
    (head s hs).chart ((6*s/5) • v,0) = sphericalBall v := by
  rw [head_apply,squash_core hs hv]
  simp [sphericalBall,squash,OpenPartialHomeomorph.univUnitBall_apply_zero]

def meridianHit : Plane := WithLp.toLp 2 ![-1,0]
def ballHit : Space := WithLp.toLp 2 ![7/12,0,0]

/-- The meridian circle meets the bounding three-ball in precisely one point. -/
theorem meridian_intersection {u : Plane} (hu : ‖u‖ = 1) {v : Space} (hv : ‖v‖ ≤ 1) :
    meridianDisk u = sphericalBall v ↔ u = meridianHit ∧ v = ballHit := by
  constructor
  · intro he
    have h (i : Fin 4) := congrArg (fun y : E ↦ y i) he
    have h₀ : (2+12/13*u 0)/16 = (12/13*v 0)/8 := h 0
    have h₁ : (0:ℝ)/128 = (12/13*v 1)/8 := h 1
    have h₂ : (0:ℝ)/128 = (12/13*v 2)/8 := h 2
    have h₃ : (12/13*u 1)/16 = (0:ℝ)/128 := h 3
    have un := EuclideanSpace.real_norm_sq_eq u
    rw [hu,Fin.sum_univ_two] at un
    have hu₁ : u 1 = 0 := by linarith
    rw [hu₁] at un
    have huv : u 0 < 1 := by linarith [(components hv 0).2]
    have hu₀ : u 0 = -1 := by nlinarith [mul_self_pos.mpr (sub_ne_zero.mpr huv.ne)]
    constructor
    · ext i
      fin_cases i
      · exact hu₀
      · exact hu₁
    · ext i
      fin_cases i
      · change v 0 = 7/12
        linarith
      · change v 1 = 0
        linarith
      · change v 2 = 0
        linarith
  · rintro ⟨rfl,rfl⟩
    ext i
    fin_cases i <;> norm_num [meridianDisk,sphericalBall,tailPack,headPack,meridianHit,ballHit,PiLp.smul_apply]

/-- The fourth component is the normal coordinate to the bounding ball. Its
derivative at the unique crossing gives the oriented meridian sign. -/
theorem meridian_crossing_derivative :
    deriv (fun t : ℝ ↦ meridianDisk (WithLp.toLp 2 ![Real.cos t,Real.sin t]) 3) Real.pi = -3/52 := by
  change deriv (fun t : ℝ ↦ (12/13*Real.sin t)/16) Real.pi = _
  rw [(((Real.hasDerivAt_sin Real.pi).const_mul (12/13)).div_const 16).deriv,Real.cos_pi]
  norm_num

end HopfPlacement
end
end Submission.Obl.Surgery__localizedTetrahedronTori
