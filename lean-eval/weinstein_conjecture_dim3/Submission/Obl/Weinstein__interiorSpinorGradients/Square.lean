import Submission.Obl.Weinstein__interiorSpinorGradients.Frame

noncomputable section
namespace Submission.Obl.Weinstein__interiorSpinorGradients
open Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Metric Set Complex
open scoped ContDiff Topology

variable {τ N K r : ℝ} {q : BoxFrame} {u : Field}

def comm (A : Potential) (f : BoxSpace → ℂ) (X Y : BoxSpace → BoxSpace) (x : BoxSpace) :=
  cd A (cd A f Y) X x - cd A (cd A f X) Y x

private lemma comm_eq {A : Potential} {f : BoxSpace → ℂ} {X Y : BoxSpace → BoxSpace} {x : BoxSpace}
    (ha : DifferentiableAt ℝ A x) (hf : ContDiffAt ℝ ∞ f x)
    (hx : DifferentiableAt ℝ X x) (hy : DifferentiableAt ℝ Y x) :
    comm A f X Y x = cov A f x (fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)) +
      I * (curv A x (X x) (Y x) : ℂ) * f x := by
  have df := hf.differentiableAt (by simp)
  have dd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt_one
  have eval_cd (V : BoxSpace → BoxSpace) (hV : DifferentiableAt ℝ V x) (v : BoxSpace) :
      fderiv ℝ (cd A f V) x v = fderiv ℝ f x (fderiv ℝ V x v) +
        fderiv ℝ (fderiv ℝ f) x v (V x) + I * (A x (V x) : ℂ) * fderiv ℝ f x v +
        I * ((A x (fderiv ℝ V x v) + fderiv ℝ A x v (V x) : ℝ) : ℂ) * f x := by
    have hd := (dd.hasFDerivAt.clm_apply hV.hasFDerivAt).add
      (((Complex.ofRealCLM.hasFDerivAt.comp x (ha.hasFDerivAt.clm_apply hV.hasFDerivAt)).const_mul I).mul df.hasFDerivAt)
    rw [show fderiv ℝ (cd A f V) x = _ from hd.fderiv]
    simp; ring
  unfold comm cd
  -- Restore the inner directional derivatives before expanding the outer connection.
  change fderiv ℝ (cd A f Y) x (X x) + I * _ * cd A f Y x -
    (fderiv ℝ (cd A f X) x (Y x) + I * _ * cd A f X x) = _
  rw [eval_cd _ hy, eval_cd _ hx, hf.isSymmSndFDerivAt (by simp) (X x) (Y x)]
  simp [cd, cov, curv]
  ring

private lemma comm_le (b : FrameBounds τ q N) {x : BoxSpace} (xmem : x ∈ region)
    {A : Potential} {f : BoxSpace → ℂ} (ha : ContDiffOn ℝ ∞ A wideBox)
    (hf : ContDiffOn ℝ ∞ f wideBox) (i j : Fin 3) :
    ‖comm A f (vec τ q i) (vec τ q j) x‖ ≤ 2 * N^2 * ‖cdMap A f x‖ +
        |curv A x (vec τ q i x) (vec τ q j x)| * ‖f x‖ := by
  have hn := isOpen_ball.mem_nhds (region_wide xmem)
  have dv (i j : Fin 3) :
      ‖fderiv ℝ (vec τ q i) x (vec τ q j x)‖ ≤ N*N :=
    ((fderiv ℝ (vec τ q i) x).le_opNorm _).trans
      (mul_le_mul (b.derivative i x xmem) (b.vec_le xmem j) (norm_nonneg _) (by linarith [b.one]))
  rw [comm_eq (ha.contDiffAt hn |>.differentiableAt (by simp)) (hf.contDiffAt hn)
    ((vec_smooth τ q i).contDiffAt hn |>.differentiableAt (by simp))
    ((vec_smooth τ q j).contDiffAt hn |>.differentiableAt (by simp))]
  apply (norm_add_le ..).trans
  rw [norm_mul, norm_mul, norm_I, norm_real, Real.norm_eq_abs, one_mul, ← cdMap_apply]
  apply add_le_add_left
  apply ((cdMap A f x).le_opNorm _).trans
  calc
    _ ≤ ‖cdMap A f x‖ * (N*N + N*N) := by
      gcongr; exact (norm_sub_le ..).trans (add_le_add (dv j i) (dv i j))
    _ = _ := by ring

private lemma cov_lin {A : Potential} {a b c : BoxSpace → ℂ} {x : BoxSpace}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x)
    (s t w : ℂ) (v : BoxSpace) :
    cov A (fun y ↦ s*a y + t*b y + w*c y) x v =
      s*cov A a x v + t*cov A b x v + w*cov A c x v := by
  have hh := ((ha.hasFDerivAt.const_mul s).add (hb.hasFDerivAt.const_mul t)).add (hc.hasFDerivAt.const_mul w)
  unfold cov
  rw [show fderiv ℝ (fun y ↦ s*a y + t*b y + w*c y) x = _ from hh.fderiv]
  simp; ring

private lemma square {x : BoxSpace} (hx : x ∈ wideBox) (h : FieldEquations τ q K r u) :
    let V := vec τ q
    let T := cd u.A (diracTop τ q u)
    let S := cd u.A (diracBot τ q u)
    let a := comm u.A u.α
    let b := comm u.A u.β
    covLap V u.A u.α x = -I*T (V 0) x + S (V 1) x - I*S (V 2) x -
      I*a (V 1) (V 2) x - I*b (V 0) (V 1) x - b (V 0) (V 2) x ∧
    covLap V u.A u.β x = -T (V 1) x - I*T (V 2) x + I*S (V 0) x +
      I*b (V 1) (V 2) x - I*a (V 0) (V 1) x + a (V 0) (V 2) x := by
  let V := vec τ q
  have a i := (cd_smooth h.2.2.1 h.1 (vec_smooth τ q i)).contDiffAt
    (isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)
  have b i := (cd_smooth h.2.2.1 h.2.1 (vec_smooth τ q i)).contDiffAt
    (isOpen_ball.mem_nhds hx) |>.differentiableAt (by simp)
  have eqt (i : Fin 3) := cov_lin (A := u.A) (a 0) (b 1) (b 2) I (-1) I (V i x)
  have eqs (i : Fin 3) := cov_lin (A := u.A) (a 1) (a 2) (b 0) 1 I (-I) (V i x)
  have t (i : Fin 3) : cd u.A (diracTop τ q u) (V i) x =
      I*cd u.A (cd u.A u.α (V 0)) (V i) x - cd u.A (cd u.A u.β (V 1)) (V i) x +
      I*cd u.A (cd u.A u.β (V 2)) (V i) x := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using! eqt i
  have s (i : Fin 3) : cd u.A (diracBot τ q u) (V i) x =
      cd u.A (cd u.A u.α (V 1)) (V i) x + I*cd u.A (cd u.A u.α (V 2)) (V i) x -
      I*cd u.A (cd u.A u.β (V 0)) (V i) x := by
    simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using! eqs i
  dsimp only [V] at t s ⊢
  simp only [covLap, Fin.sum_univ_three, t, s, comm]
  constructor <;> ring_nf <;> simp [I_sq] <;> ring



private lemma curvature_from_axes (b : FrameBounds τ q N) (ht : 0 < τ) {x : BoxSpace} (hx : x ∈ region)
    (A : Potential) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i j, |curv A x (vec τ q i x) (vec τ q j x)| ≤ B) (v w : BoxSpace) :
    |curv A x v w| ≤ ((3*N)^2 * B) * ‖v‖ * ‖w‖ := by
  let F := fderiv ℝ A x - (fderiv ℝ A x).flip
  have pos : 0 ≤ 3*N := by linarith [b.one]
  have hv i := b.from_axes ht hx (F (vec τ q i x)) hB (h i) w
  have h₂ := b.from_axes ht hx (F.flip w) (mul_nonneg (mul_nonneg pos hB) (norm_nonneg _)) hv v
  exact le_trans h₂ (by ring_nf; rfl)

structure PointEstimates (V : Fin 3 → BoxSpace → BoxSpace) (u : Field) (s C : ℝ) (x : BoxSpace) : Prop where
  alpha : ‖u.α x‖ ≤ C
  beta : s * ‖u.β x‖ ≤ C
  curvature : ∀ v w, |curv u.A x v w| ≤ C * s^2 * ‖v‖ * ‖w‖
  lap : ∀ G, 0 ≤ G → ‖cdMap u.A u.α x‖ ≤ G → ‖cdMap u.A u.β x‖ ≤ G →
    ‖covLap V u.A u.α x‖ ≤ C*(s^2 + G) ∧ ‖covLap V u.A u.β x‖ ≤ C*(s + G)

set_option maxHeartbeats 800000 in
/-- The off-diagonal commutators in the Dirac square involve only mixed curvature. -/
theorem square_estimates (b : FrameBounds τ q N) (ht : 0 < τ) (hk : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ℝ) (u : Field), 1 ≤ s → FieldEquations τ q K (s^2) u →
      ∀ x ∈ region, PointEstimates (vec τ q) u s C x := by
  let U := 1 + K
  let B := K + 2*U^2 + 1
  let C := 1 + U + (3*N)^2*B + 6*(2*N^2 + B*U + 2*K*N)
  have n := b.one
  have n₀ : 0 ≤ N := by linarith
  have u₀ : 0 < U := by dsimp [U]; positivity
  have b₀ : 0 < B := by dsimp [B]; positivity
  have bk : K ≤ B := by dsimp [B]; nlinarith [sq_nonneg U]
  have uC : U ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (3*N), mul_nonneg (sq_nonneg (3*N)) b₀.le,
      mul_nonneg b₀.le u₀.le, mul_nonneg hk.le n₀, sq_nonneg N]
  refine ⟨C, (show 1 ≤ U from by dsimp [U]; linarith).trans uC, ?_⟩
  intro s u hs h x hx
  have sx : 0 < s := by linarith
  have ss : 1 ≤ s^2 := by nlinarith [sq_nonneg (s-1)]
  have ss' : s ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) sx.le]
  let V := vec τ q
  let F := fun i j ↦ curv u.A x (V i x) (V j x)
  obtain ⟨ha, hb, _, _, hxy, hyw, hwx, hdir⟩ := h.2.2.2 x (region_wide hx)
  have au : ‖u.α x‖ ≤ U := by
    exact ha.trans (add_le_add_right (div_le_self hk.le ss) _)
  rw [Real.sqrt_sq sx.le] at hb hyw hwx
  have bs : s * ‖u.β x‖ ≤ K := by linarith [(le_div_iff₀ sx).mp hb]
  have bu : ‖u.β x‖ ≤ U := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (norm_nonneg (u.β x)), show K ≤ U by dsimp [U]; linarith]
  have bound_xy : |F 1 2| ≤ B*s^2 := by
    change |F 1 2 - s^2 * (‖u.α x‖^2 - ‖u.β x‖^2 - 1)| ≤ K at hxy
    obtain ⟨lo, hi⟩ := abs_le.mp hxy
    have a2 := pow_le_pow_left₀ (norm_nonneg _) au 2
    have b2 := pow_le_pow_left₀ (norm_nonneg _) bu 2
    have k2 := mul_le_mul_of_nonneg_left ss hk.le
    dsimp [B]
    apply abs_le.mpr
    constructor <;> nlinarith only [lo,hi,k2,
      mul_nonneg (sq_nonneg s) (sq_nonneg ‖u.α x‖), mul_nonneg (sq_nonneg s) (sq_nonneg ‖u.β x‖),
      mul_nonneg (sq_nonneg s) (sq_nonneg U), sq_nonneg s,
      mul_le_mul_of_nonneg_left a2 (sq_nonneg s), mul_le_mul_of_nonneg_left b2 (sq_nonneg s)]
  have mix₁ : |F 0 1| ≤ K*s := hwx
  have skew (i j : Fin 3) : |F i j| = |F j i| := abs_sub_comm ..
  have mix₂ : |F 0 2| ≤ K*s := (skew 0 2).le.trans hyw
  have ks : K*s ≤ B*s^2 := mul_le_mul bk ss' sx.le b₀.le
  have allF (i j : Fin 3) : |F i j| ≤ B*s^2 := by
    have diag i : F i i = 0 := sub_self _
    have d i : |F i i| ≤ B*s^2 := by rw [diag, abs_zero]; positivity
    fin_cases i <;> fin_cases j
    exacts [d 0, mix₁.trans ks, mix₂.trans ks, (skew 1 0).le.trans (mix₁.trans ks), d 1,
      bound_xy, (skew 2 0).le.trans (mix₂.trans ks), (skew 2 1).le.trans bound_xy, d 2]
  refine ⟨au.trans uC, bs.trans ((by dsimp [U]; linarith : K ≤ U).trans uC), ?_, ?_⟩
  · intro v w
    apply (curvature_from_axes b ht hx _ (mul_nonneg b₀.le (sq_nonneg s)) allF v w).trans
    rw [← mul_assoc]
    gcongr
    dsimp [C]
    nlinarith [mul_nonneg b₀.le u₀.le, mul_nonneg hk.le n₀, sq_nonneg N]
  intro G hG haG hbG
  let R := K*N*(1+2*G)
  have res (i : Fin 3) : ‖cd u.A (diracTop τ q u) (V i) x‖ ≤ R ∧
      ‖cd u.A (diracBot τ q u) (V i) x‖ ≤ R := by
    have hh := hdir (V i x)
    have ia := (cdMap u.A u.α x).le_opNorm (V i x)
    have ib := (cdMap u.A u.β x).le_opNorm (V i x)
    rw [cdMap_apply] at ia ib
    have pa := mul_le_mul haG (b.vec_le hx i) (norm_nonneg _) hG
    have pb := mul_le_mul hbG (b.vec_le hx i) (norm_nonneg _) hG
    have H : ‖cov u.A (diracTop τ q u) x (V i x)‖ + ‖cov u.A (diracBot τ q u) x (V i x)‖ ≤ R := by
      apply hh.trans
      dsimp [R]
      nlinarith [mul_le_mul_of_nonneg_left (b.vec_le hx i) hk.le,
        mul_le_mul_of_nonneg_left (ia.trans pa) hk.le, mul_le_mul_of_nonneg_left (ib.trans pb) hk.le]
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans H, (le_add_of_nonneg_left (norm_nonneg _)).trans H⟩
  let P := 2*N^2*G
  have ca i j : ‖comm u.A u.α (V i) (V j) x‖ ≤ P + |F i j| * ‖u.α x‖ :=
    (comm_le b hx h.2.2.1 h.1 i j).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left haG (by positivity)) _)
  have cb i j : ‖comm u.A u.β (V i) (V j) x‖ ≤ P + |F i j| * ‖u.β x‖ :=
    (comm_le b hx h.2.2.1 h.2.1 i j).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left hbG (by positivity)) _)
  have axy : ‖comm u.A u.α (V 1) (V 2) x‖ ≤ P+B*s^2*U :=
    (ca 1 2).trans (add_le_add_right (mul_le_mul bound_xy au (norm_nonneg _) (by positivity)) _)
  have bxy : ‖comm u.A u.β (V 1) (V 2) x‖ ≤ P+B*s*U := by
    apply (cb 1 2).trans (add_le_add_right _ _)
    calc
      _ ≤ (B*s^2)*‖u.β x‖ := by gcongr
      _ = B*s*(s*‖u.β x‖) := by ring
      _ ≤ B*s*U := by gcongr; exact bs.trans (by dsimp [U]; linarith)
  have am (j) (hj : |F 0 j| ≤ K*s) : ‖comm u.A u.α (V 0) (V j) x‖ ≤ P+B*s*U :=
    (ca 0 j).trans (add_le_add_right (mul_le_mul (hj.trans (by gcongr)) au (norm_nonneg _) (by positivity)) _)
  have bm (j) (hj : |F 0 j| ≤ K*s) : ‖comm u.A u.β (V 0) (V j) x‖ ≤ P+B*s^2*U :=
    (cb 0 j).trans (add_le_add_right (mul_le_mul (hj.trans ks) bu (norm_nonneg _) (by positivity)) _)
  have arithmetic (y : ℝ) (hy : 1 ≤ y) : 3*R + 3*(P+B*y*U) ≤ C*(y+G) := by
    have cy : 3*K*N+3*B*U ≤ C := by
      dsimp [C]
      linarith only [u₀, mul_nonneg (sq_nonneg (3*N)) b₀.le, sq_nonneg N, mul_nonneg b₀.le u₀.le,
        mul_nonneg hk.le n₀]
    have cg : 6*K*N+6*N^2 ≤ C := by
      dsimp [C]
      linarith only [u₀, mul_nonneg (sq_nonneg (3*N)) b₀.le, sq_nonneg N, mul_nonneg b₀.le u₀.le,
        mul_nonneg hk.le n₀]
    dsimp [R,P]
    nlinarith only [mul_le_mul_of_nonneg_right cy (by linarith : 0 ≤ y), mul_le_mul_of_nonneg_right cg hG,
      mul_le_mul_of_nonneg_left hy (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (3:ℝ)) hk.le) n₀)]
  obtain ⟨sa, sb⟩ := square (region_wide hx) h
  constructor
  · rw [sa]
    apply le_trans _ (arithmetic _ ss)
    repeat grw [norm_sub_le]
    repeat grw [norm_add_le]
    simp only [norm_mul, norm_neg, norm_I, one_mul]
    linarith only [(res 0).1, (res 1).2, (res 2).2, axy, bm 1 mix₁, bm 2 mix₂]
  · rw [sb]
    apply le_trans _ (arithmetic _ hs)
    repeat first | grw [norm_sub_le] | grw [norm_add_le]
    simp only [norm_mul, norm_neg, norm_I, one_mul]
    linarith only [(res 1).1, (res 2).1, (res 0).2, bxy, am 1 mix₁, am 2 mix₂]

end Submission.Obl.Weinstein__interiorSpinorGradients
