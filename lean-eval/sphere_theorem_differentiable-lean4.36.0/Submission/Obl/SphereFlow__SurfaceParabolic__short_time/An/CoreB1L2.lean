import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.An.CoreB1Ibp

/-!
# The `L²` difference estimate in a chart (worker CoreB1)
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time
namespace B1

theorem nD1_mul_le {T : Set R2} (hT : IsOpen T) {f g : R2 → ℝ} (hf : ContDiffOn ℝ ∞ f T)
    (hg : ContDiffOn ℝ ∞ g T) {z : R2} (hz : z ∈ T) :
    nD 1 (fun y => f y * g y) z ≤ nD 0 f z * nD 1 g z + nD 1 f z * nD 0 g z := by
  have := nD_mul_le hT hf hg hz 1
  simpa [Finset.sum_range_succ] using this

theorem Qf_sub {T : Set R2} (hT : IsOpen T) (a : Fin 2 → Fin 2 → R2 → ℝ) (b : Fin 2 → R2 → ℝ)
    (Kf : R2 → ℝ) {u v : R2 → ℝ} (hu : ContDiffOn ℝ ∞ u T) (hv : ContDiffOn ℝ ∞ v T) {z : R2}
    (hz : z ∈ T) :
    Qf a b Kf u z - Qf a b Kf v z =
      ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) (fun y => u y - v y)) z +
        ∑ j, b j z * pd (eb j) (fun y => u y - v y) z := by
  have hn := hT.mem_nhds hz
  have d1 : ∀ y ∈ T, ∀ l : Fin 2, pd (eb l) (fun y => u y - v y) y = pd (eb l) u y - pd (eb l) v y :=
    fun y hy l => pd_sub ((hu.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp))
      ((hv.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)) _
  have d2 : ∀ j l : Fin 2, pd (eb j) (pd (eb l) (fun y => u y - v y)) z =
      pd (eb j) (pd (eb l) u) z - pd (eb j) (pd (eb l) v) z := by
    intro j l
    have e : pd (eb l) (fun y => u y - v y) =ᶠ[𝓝 z] fun y => pd (eb l) u y - pd (eb l) v y := by
      filter_upwards [hn] with y hy using d1 y hy l
    rw [pd_congr e]
    exact pd_sub (((pd_contDiffOn hT hu _).contDiffAt hn).differentiableAt (by simp))
      (((pd_contDiffOn hT hv _).contDiffAt hn).differentiableAt (by simp)) _
  simp only [Qf, d2, d1 z hz, mul_sub, Finset.sum_sub_distrib]
  ring

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas M)

/-- A copy of the nonlinearity `F f = k + e^{-2f} (L f - K)`. -/
noncomputable def Fx (P : EllOp A) (K : M → ℝ) (k : ℝ) (f : M → ℝ) (x : M) : ℝ :=
  k + Real.exp (-2 * f x) * (P.op f x - K x)

theorem Fx_smooth (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k : ℝ)
    {u : M → ℝ} (hu : A.Smooth u) : A.Smooth (Fx A P K k u) :=
  Fop_smooth A P hP hK k hu

theorem Fx_chart (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (k : ℝ) {u : M → ℝ}
    (hu : A.Smooth u) (i : A.ι) {z : R2} (hz : z ∈ (A.ch i).target) :
    A.hat i (Fx A P K k u) z = Ff k (ca A P i) (cb A P i) (A.hat i K) (A.hat i u) z :=
  Fop_chart A P hP K k hu i hz

theorem hat_sub (i : A.ι) (u v : M → ℝ) :
    A.hat i (u - v) = fun y => A.hat i u y - A.hat i v y := rfl

theorem l2_integrand (P : EllOp A) (hP : P.Compatible) (K : M → ℝ) (k : ℝ) {u v : M → ℝ}
    (hu : A.Smooth u) (hv : A.Smooth v) (i : A.ι) {z : R2} (hz : z ∈ (A.ch i).target) :
    A.hat i ((u - v) * (Fx A P K k u - Fx A P K k v)) z =
      A.hat i (u - v) z * (Real.exp (-2 * A.hat i u z) *
        ∑ j, ∑ l, ca A P i j l z * pd (eb j) (pd (eb l) (A.hat i (u - v))) z) +
      A.hat i (u - v) z * (Real.exp (-2 * A.hat i u z) *
        ∑ j, cb A P i j z * pd (eb j) (A.hat i (u - v)) z +
        (Real.exp (-2 * A.hat i u z) - Real.exp (-2 * A.hat i v z)) *
          Qf (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z) := by
  have e1 : A.hat i ((u - v) * (Fx A P K k u - Fx A P K k v)) z =
      A.hat i (u - v) z * (A.hat i (Fx A P K k u) z - A.hat i (Fx A P K k v) z) := rfl
  rw [e1, Fx_chart A P hP K k hu i hz, Fx_chart A P hP K k hv i hz]
  have hq : Qf (ca A P i) (cb A P i) (A.hat i K) (A.hat i u) z -
      Qf (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z =
      ∑ j, ∑ l, ca A P i j l z * pd (eb j) (pd (eb l) fun y => A.hat i u y - A.hat i v y) z +
        ∑ j, cb A P i j z * pd (eb j) (fun y => A.hat i u y - A.hat i v y) z :=
    Qf_sub (A.ch i).open_target (ca A P i) (cb A P i) (A.hat i K) (hu i) (hv i) hz
  rw [hat_sub]
  simp only [Ff]
  rw [show Qf (ca A P i) (cb A P i) (A.hat i K) (A.hat i u) z =
    Qf (ca A P i) (cb A P i) (A.hat i K) (A.hat i v) z +
      (∑ j, ∑ l, ca A P i j l z * pd (eb j) (pd (eb l) fun y => A.hat i u y - A.hat i v y) z +
        ∑ j, cb A P i j z * pd (eb j) (fun y => A.hat i u y - A.hat i v y) z) by linarith]
  ring

theorem sh_abs_le_one (i : A.ι) (z : R2) : |sh A i z| ≤ 1 := by
  have h := sh_sq_le_one A i z
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (sh A i z)]

theorem l2_real {X Y ξ0 ξ1 m C₁ C₃ EB T1 T2 T3 : ℝ} (hm : 0 < m)
    (hT1 : T1 ≤ -(m * X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2)))
    (hT2 : |T2| ≤ 2 * C₁ * X * Y * (|ξ0| + |ξ1|))
    (hT3 : T3 ≤ EB * X * Y * (|ξ0| + |ξ1|) + C₃ * Y ^ 2) :
    T1 - T2 + T3 ≤ ((2 * C₁ + EB) ^ 2 / m + C₃) * Y ^ 2 := by
  have hAM := amgm2 (m := m) (C := 2 * C₁ + EB) (X := X) (Y := Y) (a := ξ0) (b := ξ1) hm
  have hΛ : 0 ≤ X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2) := by positivity
  have h2 := neg_abs_le T2
  have e : (2 * C₁ + EB) * X * Y * (|ξ0| + |ξ1|) = 2 * C₁ * X * Y * (|ξ0| + |ξ1|) +
      EB * X * Y * (|ξ0| + |ξ1|) := by ring
  have e2 : (2 * C₁ + EB) ^ 2 / m * Y ^ 2 + C₃ * Y ^ 2 =
      ((2 * C₁ + EB) ^ 2 / m + C₃) * Y ^ 2 := by ring
  have e3 : m / 2 * X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2) = m / 2 * (X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2)) := by ring
  have e4 : m * X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2) = m * (X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2)) := by ring
  have h5 : 0 ≤ m / 2 * (X ^ 2 * (ξ0 ^ 2 + ξ1 ^ 2)) := by positivity
  rw [e3] at hAM
  rw [e4] at hT1
  linarith

/-- The dissipative term. -/
theorem l2_T1 (P : EllOp A) {lam L : ℝ} (hlam : 0 < lam)
    (hell : ∀ i, ∀ z ∈ Kc A i, ∀ ξ : Fin 2 → ℝ,
      lam * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ ∑ j, ∑ l, P.a i z j l * ξ j * ξ l)
    (i : A.ι) {z : R2} (hzK : z ∈ Kc A i) (ρ : R2 → ℝ) (hρ : 0 ≤ ρ z) (u d : R2 → ℝ)
    (hu0 : |u z| ≤ L) :
    -(wgt A i ρ z * Real.exp (-2 * u z) *
      ∑ j, ∑ l, ca A P i j l z * pd (eb j) d z * pd (eb l) d z) ≤
      -(Real.exp (-2 * L) * lam * ρ z * |sh A i z| ^ 2 *
        (pd (eb 0) d z ^ 2 + pd (eb 1) d z ^ 2)) := by
  have hzT := Kc_sub A i hzK
  have hq := hell i z hzK (fun j => pd (eb j) d z)
  have hGz : Real.exp (-2 * L) ≤ Real.exp (-2 * u z) :=
    Real.exp_le_exp.2 (by have := le_abs_self (u z); linarith)
  have h1 : 0 ≤ lam * (pd (eb 0) d z ^ 2 + pd (eb 1) d z ^ 2) := by positivity
  have h2 : Real.exp (-2 * L) * (lam * (pd (eb 0) d z ^ 2 + pd (eb 1) d z ^ 2)) ≤
      Real.exp (-2 * u z) * ∑ j, ∑ l, ca A P i j l z * pd (eb j) d z * pd (eb l) d z :=
    mul_le_mul hGz hq h1 (Real.exp_pos _).le
  have h3 : 0 ≤ ρ z * |sh A i z| ^ 2 := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  rw [wgt_eq A ρ hzT, ← sq_abs (sh A i z)]
  have e1 : |sh A i z| ^ 2 * ρ z * Real.exp (-2 * u z) *
      ∑ j, ∑ l, ca A P i j l z * pd (eb j) d z * pd (eb l) d z =
      ρ z * |sh A i z| ^ 2 * (Real.exp (-2 * u z) *
      ∑ j, ∑ l, ca A P i j l z * pd (eb j) d z * pd (eb l) d z) := by ring
  have e2 : Real.exp (-2 * L) * lam * ρ z * |sh A i z| ^ 2 *
      (pd (eb 0) d z ^ 2 + pd (eb 1) d z ^ 2) =
      ρ z * |sh A i z| ^ 2 * (Real.exp (-2 * L) *
      (lam * (pd (eb 0) d z ^ 2 + pd (eb 1) d z ^ 2))) := by ring
  rw [e1, e2]
  linarith

/-- The cutoff derivative bound. -/
theorem cut_bound (i : A.ι) {ρ V : R2 → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (A.ch i).target)
    (hV : ContDiffOn ℝ ∞ V (A.ch i).target) {z : R2} (hzK : z ∈ Kc A i) (j : Fin 2)
    {Bs B0 B1 : ℝ} (hBs : nD 1 (sh A i) z ≤ Bs) (h0 : |ρ z * V z| ≤ B0)
    (h1 : nD 1 (fun y => ρ y * V y) z ≤ B1) (hBs0 : 0 ≤ Bs) (hB00 : 0 ≤ B0) :
    |pd (eb j) (fun y => wgt A i ρ y * V y) z| ≤ |sh A i z| * (2 * Bs * B0 + B1) := by
  have hzT := Kc_sub A i hzK
  refine (pd_wgt_mul_le A hρ hV hzT (eb j)).trans ?_
  have hX1 : |sh A i z| ≤ 1 := by
    have h := sh_sq_le_one A i z
    rw [← sq_abs] at h
    nlinarith [abs_nonneg (sh A i z)]
  have hs1 : |pd (eb j) (sh A i) z| ≤ Bs := (abs_pd_eb_le j _ z).trans hBs
  have hp1 : |pd (eb j) (fun y => ρ y * V y) z| ≤ B1 := (abs_pd_eb_le j _ z).trans h1
  have hB10 : 0 ≤ B1 := (abs_nonneg _).trans hp1
  gcongr
  calc |sh A i z| * |pd (eb j) (fun y => ρ y * V y) z| ≤ 1 * B1 := by gcongr
    _ = B1 := one_mul _

theorem sum2_bound {p : Fin 2 → Fin 2 → ℝ} {dz : ℝ} {ξ : Fin 2 → ℝ} {X C : ℝ}
    (hp : ∀ j l, |p j l| ≤ X * C) :
    |∑ j, ∑ l, p j l * dz * ξ l| ≤ 2 * C * X * |dz| * (|ξ 0| + |ξ 1|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |∑ l, p j l * dz * ξ l| ≤ ∑ j : Fin 2, ∑ l : Fin 2, X * C * |dz| * |ξ l| := by
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_mul]
        gcongr
        exact hp j l
    _ = 2 * C * X * |dz| * (|ξ 0| + |ξ 1|) := by simp only [Fin.sum_univ_two]; ring

theorem l2_T3_real {X dz Gz Gvz Qz bsum E B CQ s : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hG0 : 0 < Gz) (hGE : Gz ≤ E) (hb : |bsum| ≤ B * s) (hs : 0 ≤ s)
    (hGG : |Gz - Gvz| ≤ 2 * E * |dz|) (hQ : |Qz| ≤ CQ) (hB : 0 ≤ B) :
    X ^ 2 * (dz * (Gz * bsum + (Gz - Gvz) * Qz)) ≤
      E * B * X * |dz| * s + 2 * E * CQ * dz ^ 2 := by
  have hE0 : 0 < E := hG0.trans_le hGE
  have hCQ : 0 ≤ CQ := (abs_nonneg _).trans hQ
  have h1 : |Gz * bsum + (Gz - Gvz) * Qz| ≤ E * (B * s) + 2 * E * |dz| * CQ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hG0]
    gcongr
  have h2 : X ^ 2 * (dz * (Gz * bsum + (Gz - Gvz) * Qz)) ≤
      X ^ 2 * (|dz| * (E * (B * s) + 2 * E * |dz| * CQ)) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hX0]
    gcongr
  have hX2 : X ^ 2 ≤ X := by nlinarith
  have hX3 : X ^ 2 ≤ 1 := by nlinarith
  have h3 : 0 ≤ |dz| * (E * (B * s)) := by positivity
  have h4 : 0 ≤ |dz| * (2 * E * |dz| * CQ) := by positivity
  have e : X ^ 2 * (|dz| * (E * (B * s) + 2 * E * |dz| * CQ)) =
      X ^ 2 * (|dz| * (E * (B * s))) + X ^ 2 * (|dz| * (2 * E * |dz| * CQ)) := by ring
  have h5 : X ^ 2 * (|dz| * (E * (B * s))) ≤ X * (|dz| * (E * (B * s))) :=
    mul_le_mul_of_nonneg_right hX2 h3
  have h6 : X ^ 2 * (|dz| * (2 * E * |dz| * CQ)) ≤ 1 * (|dz| * (2 * E * |dz| * CQ)) :=
    mul_le_mul_of_nonneg_right hX3 h4
  have e2 : 1 * (|dz| * (2 * E * |dz| * CQ)) = 2 * E * CQ * dz ^ 2 := by
    rw [one_mul, ← sq_abs dz]; ring
  have e3 : X * (|dz| * (E * (B * s))) = E * B * X * |dz| * s := by ring
  linarith

theorem l2_chart (P : EllOp A) (hP : P.Compatible) {K : M → ℝ} (hK : A.Smooth K) (k R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u v : M → ℝ, A.Smooth u → A.Smooth v → A.energy 10 u ≤ R →
      A.energy 10 v ≤ R → ∀ i,
      ∫ z, wgt A i (fun _ => 1) z * A.hat i ((u - v) * (Fx A P K k u - Fx A P K k v)) z ≤
        C * ∫ z, (Kc A i).indicator (fun z => hs2 0 (A.hat i (u - v)) z) z := by
  obtain ⟨L, hL0, hL⟩ := low_bound A 2 10 (by norm_num) R
  obtain ⟨B, hB0, hB⟩ := coef_bound A P hK 1
  obtain ⟨Bs, hBs0, hBs⟩ := fin_bound (fun i B => ∀ z ∈ Kc A i, ∀ m ≤ 1, nD m (sh A i) z ≤ B)
    (fun i B B' hBB h z hz m hm => (h z hz m hm).trans hBB)
    (fun i => by
      obtain ⟨B, _, h⟩ := bound_on (A.ch i).open_target (Kc_compact A i) (Kc_sub A i)
        (sh_smooth A i) 1
      exact ⟨B, h⟩)
  obtain ⟨lam, hlam, hell⟩ := ellip A P
  obtain ⟨CG, hCG, hG⟩ := exp_tame 2 hL0 1 (by norm_num)
  obtain ⟨CQ, hCQ, hQ⟩ := Q_bound 0 hB0
  have hE0 : 0 < Real.exp (2 * L) := Real.exp_pos _
  have hm0 : 0 < Real.exp (-2 * L) * lam * 1 := by have := Real.exp_pos (-2 * L); positivity
  refine ⟨(2 * (2 * Bs * (Real.exp (2 * L) * B) + (Real.exp (2 * L) * B + CG * (1 + 3 * L) * B))
      + Real.exp (2 * L) * B) ^ 2 / (Real.exp (-2 * L) * lam * 1) +
      2 * Real.exp (2 * L) * (CQ * (1 + 3 * L)), by positivity, ?_⟩
  intro u v hu hv hRu hRv i
  have hT : IsOpen (A.ch i).target := (A.ch i).open_target
  have huu : ContDiffOn ℝ ∞ (A.hat i u) (A.ch i).target := hu i
  have hvv : ContDiffOn ℝ ∞ (A.hat i v) (A.ch i).target := hv i
  have hd : ContDiffOn ℝ ∞ (A.hat i (u - v)) (A.ch i).target := huu.sub hvv
  have hom : ContDiff ℝ ∞ (wgt A i (fun _ => 1)) := wgt_smooth A contDiffOn_const
  have hom0 : ∀ z, z ∉ Kc A i → wgt A i (fun _ => 1) z = 0 := fun z hz => wgt_zero A _ hz
  have hGs : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * A.hat i u y)) (A.ch i).target :=
    exp_contDiffOn huu
  have hGvs : ContDiffOn ℝ ∞ (fun y => Real.exp (-2 * A.hat i v y)) (A.ch i).target :=
    exp_contDiffOn hvv
  have hok := coef_ok A P hK i
  have ha : ∀ j l, ContDiffOn ℝ ∞ (ca A P i j l) (A.ch i).target := hok.1
  have hb : ∀ j, ContDiffOn ℝ ∞ (cb A P i j) (A.ch i).target := hok.2.1
  have hQs : ContDiffOn ℝ ∞ (Qf (ca A P i) (cb A P i) (A.hat i K) (A.hat i v))
      (A.ch i).target := Qf_contDiffOn hT hok hvv
  have hint : ∀ h : R2 → ℝ, ContinuousOn h (A.ch i).target → (∀ z, z ∉ Kc A i → h z = 0) →
      Integrable h :=
    fun h hc h0 => integrable_of_on hT (Kc_compact A i) (Kc_sub A i) hc h0
  set om := wgt A i (fun _ => 1) with hom_def
  set d := A.hat i (u - v) with hd_def
  set G := fun y => Real.exp (-2 * A.hat i u y) with hG_def
  set Gv := fun y => Real.exp (-2 * A.hat i v y) with hGv_def
  set a := ca A P i with ha_def
  set b := cb A P i with hb_def
  set Q := Qf a b (A.hat i K) (A.hat i v) with hQ_def
  set X1 := fun z => om z * d z * (G z * ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) d) z)
    with hX1
  set X2 := fun z => om z * (d z * (G z * ∑ j, b j z * pd (eb j) d z + (G z - Gv z) * Q z))
    with hX2
  have hsplit : (fun z => om z * A.hat i ((u - v) * (Fx A P K k u - Fx A P K k v)) z) =
      fun z => X1 z + X2 z := by
    funext z
    by_cases hz : z ∈ (A.ch i).target
    · rw [l2_integrand A P hP K k hu hv i hz]
      simp only [X1, X2]
      ring
    · have : om z = 0 := by simp [om, wgt, Set.indicator_of_notMem hz]
      simp [X1, X2, this]
  have hd1 : ∀ l, ContDiffOn ℝ ∞ (pd (eb l) d) (A.ch i).target := fun l => pd_contDiffOn hT hd _
  have iX1 : Integrable X1 := by
    apply hint
    · exact ((hom.contDiffOn.mul hd).mul (hGs.mul (ContDiffOn.sum fun j _ => ContDiffOn.sum
        fun l _ => (ha j l).mul (pd_contDiffOn hT (hd1 l) _)))).continuousOn
    · intro z hz; simp [X1, hom0 z hz]
  have iX2 : Integrable X2 := by
    apply hint
    · exact (hom.contDiffOn.mul (hd.mul ((hGs.mul (ContDiffOn.sum fun j _ =>
        (hb j).mul (hd1 j))).add ((hGs.sub hGvs).mul hQs)))).continuousOn
    · intro z hz; simp [X2, hom0 z hz]
  have hibp := ell_ibp hT (Kc_compact A i) (Kc_sub A i) hom hom0 hGs ha hd
  set Y1 := fun z => (-(om z * G z * ∑ j, ∑ l, a j l z * pd (eb j) d z * pd (eb l) d z) -
    ∑ j, ∑ l, pd (eb j) (fun y => om y * G y * a j l y) z * d z * pd (eb l) d z) with hY1
  have hc0 : ∀ j l z, z ∉ Kc A i → om z * G z * a j l z = 0 := fun j l z hz => by
    simp [hom0 z hz]
  have hY10 : ∀ z, z ∉ Kc A i → Y1 z = 0 := by
    intro z hz
    simp only [Y1, hom0 z hz, zero_mul, neg_zero, zero_sub]
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
    rw [pd_zero_of_not_mem (Kc_compact A i).isClosed (hc0 j l) hz]
    ring
  have iY1 : Integrable Y1 := by
    apply hint _ _ hY10
    have hcs : ∀ j l, ContDiffOn ℝ ∞ (fun y => om y * G y * a j l y) (A.ch i).target :=
      fun j l => (hom.contDiffOn.mul hGs).mul (ha j l)
    exact ((((hom.contDiffOn.mul hGs).mul (ContDiffOn.sum fun j _ => ContDiffOn.sum
      fun l _ => ((ha j l).mul (hd1 j)).mul (hd1 l)))).neg.sub
      (ContDiffOn.sum fun j _ => ContDiffOn.sum fun l _ =>
        ((pd_contDiffOn hT (hcs j l) _).mul hd).mul (hd1 l))).continuousOn
  have iI : Integrable (fun z => (Kc A i).indicator (fun z => hs2 0 d z) z) := by
    apply IntegrableOn.integrable_indicator _ (Kc_compact A i).isClosed.measurableSet
    apply ContinuousOn.integrableOn_compact (Kc_compact A i)
    have : ContinuousOn (fun z => d z ^ 2) (A.ch i).target := (hd.continuousOn.pow 2)
    exact (this.mono (Kc_sub A i)).congr fun z _ => hs2_zero d z
  set CC := (2 * (2 * Bs * (Real.exp (2 * L) * B) + (Real.exp (2 * L) * B +
      CG * (1 + 3 * L) * B)) + Real.exp (2 * L) * B) ^ 2 / (Real.exp (-2 * L) * lam * 1) +
      2 * Real.exp (2 * L) * (CQ * (1 + 3 * L)) with hCC
  -- the pointwise bound
  have hpt : ∀ z, Y1 z + X2 z ≤ CC * (Kc A i).indicator (fun z => hs2 0 d z) z := by
    intro z
    by_cases hzK : z ∈ Kc A i
    swap
    · rw [Set.indicator_of_notMem hzK, mul_zero, hY10 z hzK]
      have h2 : X2 z = 0 := by simp [X2, hom0 z hzK]
      rw [h2, add_zero]
    have hzT : z ∈ (A.ch i).target := Kc_sub A i hzK
    rw [Set.indicator_of_mem hzK, hs2_zero]
    have hlu := hL u hu hRu i z hzK
    have hlv := hL v hv hRv i z hzK
    have hu0 : |A.hat i u z| ≤ L := by have := hlu 0 (by norm_num); rwa [nD_zero] at this
    have hv0 : |A.hat i v z| ≤ L := by have := hlv 0 (by norm_num); rwa [nD_zero] at this
    have hGpos : 0 < G z := Real.exp_pos _
    have hGz' : G z ≤ Real.exp (2 * L) :=
      Real.exp_le_exp.2 (by have := neg_abs_le (A.hat i u z); linarith)
    have hcb := hB i z hzK
    have ha0 : ∀ j l, |a j l z| ≤ B := fun j l => by
      have := (hcb 0 (by norm_num)).1 j l; rwa [nD_zero] at this
    have hb0 : ∀ j, |b j z| ≤ B := fun j => by
      have := (hcb 0 (by norm_num)).2.1 j; rwa [nD_zero] at this
    -- term 1
    have hT1 := l2_T1 A P hlam hell i hzK (fun _ => 1) zero_le_one (A.hat i u) d hu0
    -- term 2
    have hG1 : nD 1 G z ≤ CG * (1 + 3 * L) := by
      refine (hG _ hT _ huu z hzT (fun j hj => hlu j hj) 1 le_rfl).trans ?_
      gcongr
      have := Sd_le_of_low (s := 2) (N := 1) (by norm_num) (A.hat i u) z hlu
      push_cast at this
      linarith
    have hpdc : ∀ j l, |pd (eb j) (fun y => om y * G y * a j l y) z| ≤
        |sh A i z| * (2 * Bs * (Real.exp (2 * L) * B) +
          (Real.exp (2 * L) * B + CG * (1 + 3 * L) * B)) := by
      intro j l
      have e : (fun y => om y * G y * a j l y) =
          fun y => wgt A i (fun _ => 1) y * (G y * a j l y) := by
        funext y; simp only [om]; ring
      rw [e]
      have hV : ContDiffOn ℝ ∞ (fun y => G y * a j l y) (A.ch i).target := hGs.mul (ha j l)
      have e2 : (fun y => (fun _ => (1 : ℝ)) y * (G y * a j l y)) = fun y => G y * a j l y := by
        funext y; ring
      apply cut_bound A i (ρ := fun _ => 1) (V := fun y => G y * a j l y) contDiffOn_const hV hzK j
        (hBs i z hzK 1 le_rfl) _ _ hBs0 (by positivity)
      · rw [one_mul, abs_mul, abs_of_pos hGpos]
        exact mul_le_mul hGz' (ha0 j l) (abs_nonneg _) hE0.le
      · rw [e2]
        refine (nD1_mul_le hT hGs (ha j l) hzT).trans ?_
        have hG0 : nD 0 G z ≤ Real.exp (2 * L) := by rw [nD_zero, abs_of_pos hGpos]; exact hGz'
        have ha0' : nD 0 (a j l) z ≤ B := by rw [nD_zero]; exact ha0 j l
        have ha1 : nD 1 (a j l) z ≤ B := (hcb 1 le_rfl).1 j l
        have h1 := mul_le_mul hG0 ha1 (nD_nonneg _ _ _) hE0.le
        have h2 := mul_le_mul hG1 ha0' (nD_nonneg _ _ _) (by positivity)
        linarith
    have hT2 := sum2_bound (dz := d z) (ξ := fun l => pd (eb l) d z) hpdc
    -- term 3
    have hQz : |Q z| ≤ CQ * (1 + 3 * L) := by
      have hcb0 : CoefBd a b (A.hat i K) z 0 B := fun i' hi' => hcb i' (by omega)
      have := hQ _ hT a b (A.hat i K) hok (A.hat i v) hvv z hzT hcb0 0 le_rfl
      rw [nD_zero] at this
      refine this.trans ?_
      gcongr
      have := Sd_le_of_low (s := 2) (N := 2) le_rfl (A.hat i v) z hlv
      push_cast at this
      linarith
    have hGG : |G z - Gv z| ≤ 2 * Real.exp (2 * L) * |d z| := abs_exp_sub_exp_le hu0 hv0
    have hbsum : |∑ j, b j z * pd (eb j) d z| ≤ B * (|pd (eb 0) d z| + |pd (eb 1) d z|) := by
      simp only [Fin.sum_univ_two]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h0 := mul_le_mul_of_nonneg_right (hb0 0) (abs_nonneg (pd (eb 0) d z))
      have h1 := mul_le_mul_of_nonneg_right (hb0 1) (abs_nonneg (pd (eb 1) d z))
      linarith
    have homz : om z = |sh A i z| ^ 2 := by
      rw [hom_def, wgt_eq A _ hzT, sq_abs]; ring
    have hT3 : X2 z ≤ Real.exp (2 * L) * B * |sh A i z| * |d z| *
        (|pd (eb 0) d z| + |pd (eb 1) d z|) + 2 * Real.exp (2 * L) * (CQ * (1 + 3 * L)) * d z ^ 2 := by
      simp only [X2]
      rw [homz]
      exact l2_T3_real (abs_nonneg _) (sh_abs_le_one A i z) hGpos hGz' hbsum (by positivity) hGG
        hQz hB0
    have hT1' : -(om z * G z * ∑ j, ∑ l, a j l z * pd (eb j) d z * pd (eb l) d z) ≤
        -(Real.exp (-2 * L) * lam * 1 * |sh A i z| ^ 2 *
          (pd (eb 0) d z ^ 2 + pd (eb 1) d z ^ 2)) := hT1
    have hT3' : X2 z ≤ Real.exp (2 * L) * B * |sh A i z| * |d z| *
        (|pd (eb 0) d z| + |pd (eb 1) d z|) +
        2 * Real.exp (2 * L) * (CQ * (1 + 3 * L)) * |d z| ^ 2 := by
      rw [sq_abs]; exact hT3
    have key : (-(om z * G z * ∑ j, ∑ l, a j l z * pd (eb j) d z * pd (eb l) d z)) -
        (∑ j, ∑ l, pd (eb j) (fun y => om y * G y * a j l y) z * d z * pd (eb l) d z) +
        X2 z ≤ CC * |d z| ^ 2 :=
      l2_real hm0 hT1' hT2 hT3'
    rw [sq_abs] at key
    exact key
  calc ∫ z, om z * A.hat i ((u - v) * (Fx A P K k u - Fx A P K k v)) z
      = ∫ z, X1 z + X2 z := by rw [hsplit]
    _ = (∫ z, X1 z) + ∫ z, X2 z := MeasureTheory.integral_add iX1 iX2
    _ = (∫ z, Y1 z) + ∫ z, X2 z := by
        congr 1
    _ = ∫ z, Y1 z + X2 z := (MeasureTheory.integral_add iY1 iX2).symm
    _ ≤ ∫ z, CC * (Kc A i).indicator (fun z => hs2 0 d z) z :=
        MeasureTheory.integral_mono (iY1.add iX2) (iI.const_mul _) hpt
    _ = CC * ∫ z, (Kc A i).indicator (fun z => hs2 0 d z) z :=
        integral_const_mul _ _

end B1
end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
