import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Chart

/-!
# Integration by parts of the elliptic term in a chart (layer B1)

Port of o071's `An/CoreB1Ibp.lean` to `Rn d`, for a general smooth coefficient matrix
`a : Fin d → Fin d → Rn d → ℝ` (to be applied with `a c e = Aco (P.a i) V c e`, i.e.
`z ↦ P.a i z V(z) c e`; the factor `G = e^{-2u}` of o071 is absorbed in `a`).

* `ell_ibp hT hK hKT hom hom0 ha hψ` (`om` smooth, vanishing outside the compact `K ⊆ T`,
  `a c e` and `ψ` smooth on the open `T`):
  `∫ z, om z * ψ z * ∑ c, ∑ e, a c e z * pd (eb c) (pd (eb e) ψ) z =
    ∫ z, (-(om z * ∑ c, ∑ e, a c e z * pd (eb c) ψ z * pd (eb e) ψ z) -
      ∑ c, ∑ e, pd (eb c) (fun y => om y * a c e y) z * ψ z * pd (eb e) ψ z)`.
* Elementary inequalities: `amgm1`, `amgm2`, and the `d`-dimensional
  `amgm_sum : C X Y ∑ c, |ξ c| ≤ m/2 X² ∑ c, ξ c² + d (C²/(2m)) Y²`; `sum_abs_bound`.
* Derivatives of weighted coefficients: `pd_wgt_mul_le`, `cut_bound`
  (`|∂_j (wgt A i ρ · V)| ≤ |sh A i| (2 Bs B0 + B1)` on `Kc A i`).
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1

variable {d : ℕ}

/-- Integration by parts of `∫ om ψ ∑ a_{ce} ∂_c ∂_e ψ`. -/
theorem ell_ibp {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {om : Rn d → ℝ} (hom : ContDiff ℝ ∞ om) (hom0 : ∀ z, z ∉ K → om z = 0)
    {a : Fin d → Fin d → Rn d → ℝ} (ha : ∀ c e, ContDiffOn ℝ ∞ (a c e) T)
    {ψ : Rn d → ℝ} (hψ : ContDiffOn ℝ ∞ ψ T) :
    ∫ z, om z * ψ z * ∑ c, ∑ e, a c e z * pd (eb c) (pd (eb e) ψ) z =
      ∫ z, (-(om z * ∑ c, ∑ e, a c e z * pd (eb c) ψ z * pd (eb e) ψ z) -
        ∑ c, ∑ e, pd (eb c) (fun y => om y * a c e y) z * ψ z * pd (eb e) ψ z) := by
  have hint : ∀ h : Rn d → ℝ, ContinuousOn h T → (∀ z, z ∉ K → h z = 0) → Integrable h :=
    fun h hc h0 => integrable_of_on hT hK hKT hc h0
  set c : Fin d → Fin d → Rn d → ℝ := fun j l y => om y * a j l y with hc_def
  have hcs : ∀ j l, ContDiffOn ℝ ∞ (c j l) T := fun j l => hom.contDiffOn.mul (ha j l)
  have hc0 : ∀ j l z, z ∉ K → c j l z = 0 := fun j l z hz => by simp [hc_def, hom0 z hz]
  have hψ1 : ∀ l, ContDiffOn ℝ ∞ (pd (eb l) ψ) T := fun l => pd_contDiffOn hT hψ _
  have hψ2 : ∀ j l, ContDiffOn ℝ ∞ (pd (eb j) (pd (eb l) ψ)) T :=
    fun j l => pd_contDiffOn hT (hψ1 l) _
  have hpdc : ∀ j l, ContDiffOn ℝ ∞ (pd (eb j) (c j l)) T :=
    fun j l => pd_contDiffOn hT (hcs j l) _
  have hpdc0 : ∀ j l z, z ∉ K → pd (eb j) (c j l) z = 0 := fun j l z hz =>
    pd_zero_of_not_mem hK.isClosed (hc0 j l) hz _
  have hF0 : ∀ j l z, z ∉ K → c j l z * ψ z = 0 := fun j l z hz => by simp [hc0 j l z hz]
  have hpdF : ∀ j l z, pd (eb j) (fun y => c j l y * ψ y) z =
      pd (eb j) (c j l) z * ψ z + c j l z * pd (eb j) ψ z := by
    intro j l z
    by_cases hz : z ∈ T
    · have hn := hT.mem_nhds hz
      exact pd_mul (((hcs j l).contDiffAt hn).differentiableAt (by simp))
        ((hψ.contDiffAt hn).differentiableAt (by simp)) _
    · have hzK : z ∉ K := fun h => hz (hKT h)
      rw [pd_zero_of_not_mem hK.isClosed (hF0 j l) hzK, hpdc0 j l z hzK, hc0 j l z hzK]
      ring
  have hterm : ∀ j l, ∫ z, c j l z * ψ z * pd (eb j) (pd (eb l) ψ) z =
      ∫ z, -(pd (eb j) (c j l) z * ψ z * pd (eb l) ψ z +
        c j l z * pd (eb j) ψ z * pd (eb l) ψ z) := by
    intro j l
    have := ibp hT hK hKT (F := fun y => c j l y * ψ y) (g := pd (eb l) ψ)
      (((hcs j l).mul hψ).of_le (by exact_mod_cast le_top)) (hF0 j l)
      ((hψ1 l).of_le (by exact_mod_cast le_top)) (eb j)
    simp only [pd] at this hpdF ⊢
    rw [this, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [hpdF j l z]
    ring
  have e1 : (fun z => om z * ψ z * ∑ j, ∑ l, a j l z * pd (eb j) (pd (eb l) ψ) z) =
      fun z => ∑ j, ∑ l, c j l z * ψ z * pd (eb j) (pd (eb l) ψ) z := by
    funext z
    simp only [hc_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have e2 : (fun z => (-(om z * ∑ j, ∑ l, a j l z * pd (eb j) ψ z * pd (eb l) ψ z) -
        ∑ j, ∑ l, pd (eb j) (fun y => om y * a j l y) z * ψ z * pd (eb l) ψ z)) =
      fun z => ∑ j, ∑ l,
        -(pd (eb j) (c j l) z * ψ z * pd (eb l) ψ z +
          c j l z * pd (eb j) ψ z * pd (eb l) ψ z) := by
    funext z
    simp only [hc_def, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have i1 : ∀ j l, Integrable (fun z => c j l z * ψ z * pd (eb j) (pd (eb l) ψ) z) := by
    intro j l
    apply hint
    · exact (((hcs j l).mul hψ).mul (hψ2 j l)).continuousOn
    · intro z hz; simp [hc0 j l z hz]
  have i2 : ∀ j l, Integrable (fun z =>
      -(pd (eb j) (c j l) z * ψ z * pd (eb l) ψ z +
        c j l z * pd (eb j) ψ z * pd (eb l) ψ z)) := by
    intro j l
    apply hint
    · exact ((((hpdc j l).mul hψ).mul (hψ1 l)).add
        (((hcs j l).mul (pd_contDiffOn hT hψ _)).mul (hψ1 l))).neg.continuousOn
    · intro z hz; simp [hc0 j l z hz, hpdc0 j l z hz]
  rw [e1, e2, integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => i1 j l,
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => i2 j l]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun l _ => i1 j l, integral_finsetSum _ fun l _ => i2 j l]
  exact Finset.sum_congr rfl fun l _ => hterm j l

/-! ### Elementary inequalities -/

theorem amgm1 {m C X Y a : ℝ} (hm : 0 < m) :
    C * X * Y * |a| ≤ m / 2 * X ^ 2 * a ^ 2 + C ^ 2 / (2 * m) * Y ^ 2 := by
  have e0 : (m * X * |a|) ^ 2 = m ^ 2 * X ^ 2 * a ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have h : 2 * m * (C * X * Y * |a|) ≤ m ^ 2 * X ^ 2 * a ^ 2 + C ^ 2 * Y ^ 2 := by
    nlinarith [sq_nonneg (m * X * |a| - C * Y), e0]
  have e : m / 2 * X ^ 2 * a ^ 2 + C ^ 2 / (2 * m) * Y ^ 2 =
      (m ^ 2 * X ^ 2 * a ^ 2 + C ^ 2 * Y ^ 2) / (2 * m) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  linarith

theorem amgm2 {m C X Y a b : ℝ} (hm : 0 < m) :
    C * X * Y * (|a| + |b|) ≤ m / 2 * X ^ 2 * (a ^ 2 + b ^ 2) + C ^ 2 / m * Y ^ 2 := by
  have h1 := amgm1 (C := C) (X := X) (Y := Y) (a := a) hm
  have h2 := amgm1 (C := C) (X := X) (Y := Y) (a := b) hm
  have e : C ^ 2 / m * Y ^ 2 = C ^ 2 / (2 * m) * Y ^ 2 + C ^ 2 / (2 * m) * Y ^ 2 := by
    field_simp; ring
  rw [e]
  nlinarith

/-- The `d`-dimensional version of `amgm2`. -/
theorem amgm_sum {m C X Y : ℝ} (hm : 0 < m) (ξ : Fin d → ℝ) :
    C * X * Y * ∑ c, |ξ c| ≤
      m / 2 * X ^ 2 * ∑ c, ξ c ^ 2 + d * (C ^ 2 / (2 * m)) * Y ^ 2 := by
  calc C * X * Y * ∑ c, |ξ c| = ∑ c, C * X * Y * |ξ c| := by rw [Finset.mul_sum]
    _ ≤ ∑ c, (m / 2 * X ^ 2 * ξ c ^ 2 + C ^ 2 / (2 * m) * Y ^ 2) :=
        Finset.sum_le_sum fun c _ => amgm1 hm
    _ = m / 2 * X ^ 2 * ∑ c, ξ c ^ 2 + d * (C ^ 2 / (2 * m)) * Y ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The `d`-dimensional version of o071's `sum2_bound`. -/
theorem sum_abs_bound {p : Fin d → Fin d → ℝ} {dz : ℝ} {ξ : Fin d → ℝ} {X C : ℝ}
    (hp : ∀ j l, |p j l| ≤ X * C) :
    |∑ j, ∑ l, p j l * dz * ξ l| ≤ d * C * X * |dz| * ∑ l, |ξ l| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |∑ l, p j l * dz * ξ l| ≤ ∑ _j : Fin d, ∑ l : Fin d, X * C * |dz| * |ξ l| := by
        refine Finset.sum_le_sum fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul, abs_mul]
        gcongr
        exact hp j l
    _ = d * C * X * |dz| * ∑ l, |ξ l| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring

/-! ### Derivatives of weighted coefficients -/

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)

theorem pd_wgt_mul_le {i : A.ι} {ρ V : Rn d → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (A.ch i).target)
    (hV : ContDiffOn ℝ ∞ V (A.ch i).target) {z : Rn d} (hz : z ∈ (A.ch i).target) (v : Rn d) :
    |pd v (fun y => wgt A i ρ y * V y) z| ≤
      |sh A i z| * (2 * |pd v (sh A i) z| * |ρ z * V z| +
        |sh A i z| * |pd v (fun y => ρ y * V y) z|) := by
  have hT := (A.ch i).open_target
  have hn := hT.mem_nhds hz
  have e : (fun y => wgt A i ρ y * V y) =ᶠ[𝓝 z]
      fun y => sh A i y * (sh A i y * (ρ y * V y)) := by
    filter_upwards [hn] with y hy
    rw [wgt_eq A ρ hy]; ring
  have hs : DifferentiableAt ℝ (sh A i) z :=
    ((sh_smooth A i).contDiffAt hn).differentiableAt (by simp)
  have hW : DifferentiableAt ℝ (fun y => ρ y * V y) z :=
    ((hρ.mul hV).contDiffAt hn).differentiableAt (by simp)
  have hsW : DifferentiableAt ℝ (fun y => sh A i y * (ρ y * V y)) z := hs.mul hW
  rw [pd_congr e, pd_mul hs hsW, pd_mul hs hW]
  have : pd v (sh A i) z * (sh A i z * (ρ z * V z)) +
      sh A i z * (pd v (sh A i) z * (ρ z * V z) + sh A i z * pd v (fun y => ρ y * V y) z) =
      sh A i z * (2 * pd v (sh A i) z * (ρ z * V z) +
        sh A i z * pd v (fun y => ρ y * V y) z) := by ring
  rw [this, abs_mul]
  gcongr
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]

/-- The cutoff derivative bound. -/
theorem cut_bound (i : A.ι) {ρ V : Rn d → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (A.ch i).target)
    (hV : ContDiffOn ℝ ∞ V (A.ch i).target) {z : Rn d} (hzK : z ∈ Kc A i) (j : Fin d)
    {Bs B0 B1 : ℝ} (hBs : nD 1 (sh A i) z ≤ Bs) (h0 : |ρ z * V z| ≤ B0)
    (h1 : nD 1 (fun y => ρ y * V y) z ≤ B1) (hBs0 : 0 ≤ Bs) (_hB00 : 0 ≤ B0) :
    |pd (eb j) (fun y => wgt A i ρ y * V y) z| ≤ |sh A i z| * (2 * Bs * B0 + B1) := by
  have hzT := Kc_sub A i hzK
  refine (pd_wgt_mul_le A hρ hV hzT (eb j)).trans ?_
  have hX1 : |sh A i z| ≤ 1 := sh_abs_le_one A i z
  have hs1 : |pd (eb j) (sh A i) z| ≤ Bs := (abs_pd_eb_le j _ z).trans hBs
  have hp1 : |pd (eb j) (fun y => ρ y * V y) z| ≤ B1 := (abs_pd_eb_le j _ z).trans h1
  have hB10 : 0 ≤ B1 := (abs_nonneg _).trans hp1
  gcongr
  calc |sh A i z| * |pd (eb j) (fun y => ρ y * V y) z| ≤ 1 * B1 := by gcongr
    _ = B1 := one_mul _

end B1
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
