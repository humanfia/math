import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1Gen

/-!
# Pointwise tame estimates for quasilinear systems (layer B1)

Port of the generic part of o071's `An/CoreB1Tame.lean` to `Rn d`, the tame composition lemma
replacing `exp_tame`, and the bounds for the chart expression `Ff` of the vector operator.
All statements are about functions on `Rn d` (no atlas); the constants depend only on the data
fixed before the `∃ C`.

PART 1 (generic, ported). `nD j g z = ‖D^j g z‖`, `Sd N g z = ∑_{j ≤ N} nD j g z`, linearity of
`dw` (`dw_add`, `dw_sub`, `dw_sum`, `dw_const_mul`), `nD_add_le`, `nD_sub_le`, `nD_sum_le`,
`nD_pd_le`, `nD_pd_eb_le`, `nD_pd_pd_le`, the Leibniz bounds `nD_mul_le`, `nD_smul_le`,
`nD1_mul_le`, `dw_mul_sub_le` (Leibniz without the zeroth-order term of the coefficient),
`Sd_pd_le`, congruence lemmas `nD_congr`, `dw_congr`, `hs2_congr`, `Sd_congr`, first-order
calculus `pd_mul`, `pd_sub`, `pd_congr`, `pdpd_sub`, `abs_pd_eb_le`, `abs_pdpd_le`, and
* `nD_succ_le : ContDiffAt ℝ ∞ G z → nD (n + 1) G z ≤ ∑ c, nD n (pd (eb c) G) z`;
* `d`-dimensional norm/`hs2` comparisons: `nD_sq_le_hs2`, `Sd_sq_le`, `Sd2_sq_le`,
  `one_add_Sd_sq_le : (1 + Sd m g z)² ≤ 2 (m+1) (d+1)^m (1 + ∑_{j ≤ m} hs2 j g z)` and the
  tuple version `one_add_SdV_sq_le`.

PART 2 (tame composition). For `T` open, `K ⊆ T` compact and `Ψ : Rn d → (ι → ℝ) → ℝ` with
`hΨ : ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ)` (`ι` a finite type):

* `tame_comp hT hK hKT hΨ s L : ∃ C, 0 ≤ C ∧ ∀ V : ι → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
    ∀ z ∈ K, ∑ β, Sd s (V β) z ≤ L → ∀ n ≤ 2 * s + 1,
    nD n (fun y => Ψ y (fun β => V β y)) z ≤ C * (1 + ∑ β, Sd n (V β) z)`
  (`tame_comp_fam`: the same, uniformly for a finite family `Ψ j`);
* `bound_comp`: `|Ψ z U| ≤ C` for `z ∈ K`, `∀ β, |U β| ≤ L` (only continuity needed);
* `lip_comp`: `|Ψ z U - Ψ z U'| ≤ C * ∑ β, |U β - U' β|` for `z ∈ K`, `|U β|, |U' β| ≤ L`.

PART 3 (the operator in a chart). For `a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ` and
`b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ`:
`Ff a b V α z = ∑ c, ∑ e, a z (fun β => V β z) c e * fderiv ℝ (fun y => fderiv ℝ (V α) y (eb e)) z (eb c)
  + b z (fun β => V β z) (fun β c => fderiv ℝ (V β) z (eb c)) α` (the expression of `QOp.loc`;
`Ff_eq_pd` gives the `pd` form). `CoefOK T a b` is the smoothness of `a`, `b` on `T ×ˢ univ`
(as in `QOp.a_smooth`, `QOp.b_smooth`); `Ff_contDiffOn`; `Aco a V c e = fun y => a y V(y) c e`.
For `hT : IsOpen T`, `hK : IsCompact K`, `hKT : K ⊆ T`, `hc : CoefOK T a b`, writing
`Σ_j := ∑ β, Sd j (V β) z` and "`V` smooth" for `∀ β, ContDiffOn ℝ ∞ (V β) T`:

* `F_bound hT hK hKT hc s L : ∃ C, 0 ≤ C ∧ ∀ V, V smooth → ∀ z ∈ K, Σ_s ≤ L →
    ∀ α m, m + 1 ≤ 2 * s → nD m (Ff a b V α) z ≤ C * (1 + Σ_{m+2})`;
* `R_bound hT hK hKT hc s L : ∃ C, 0 ≤ C ∧ ∀ V, V smooth → ∀ z ∈ K, Σ_s ≤ L →
    ∀ α (n : ℕ) (w : Fin n → Fin d), n + 1 ≤ 2 * s →
    |dw w (Ff a b V α) z - ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (dw w (V α))) z|
      ≤ C * (1 + Σ_{n+1})`;
* `Fdiff_pt hT hK hKT hc L : ∃ C, 0 ≤ C ∧ ∀ V W, V smooth → W smooth → ∀ z ∈ K,
    ∑ β, Sd 2 (V β) z ≤ L → ∑ β, Sd 2 (W β) z ≤ L → ∀ α,
    |Ff a b V α z - Ff a b W α z -
        ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z|
      ≤ C * ∑ β, (|V β z - W β z| + ∑ c, |pd (eb c) (fun y => V β y - W β y) z|)`;
* `Fdiff_pt_nD`: the same with `nD 1 (fun y => V β y - W β y) z` in place of
  `∑ c, |pd (eb c) (fun y => V β y - W β y) z|`;
* `Fdiff_full hT hK hKT hc L`: same hypotheses,
  `|Ff a b V α z - Ff a b W α z| ≤ C * ∑ β, Sd 2 (fun y => V β y - W β y) z`;
* `coef_tame hT hK hKT hc s L : ∃ C, 0 ≤ C ∧ ∀ V, V smooth → ∀ z ∈ K, Σ_s ≤ L →
    ∀ n ≤ 2 * s + 1, ∀ c e, nD n (Aco a V c e) z ≤ C * (1 + Σ_n)`;
* `coef_bd hK hKT hc L : ∃ B, 0 ≤ B ∧ ∀ z ∈ K, ∀ U, (∀ β, |U β| ≤ L) → ∀ c e, |a z U c e| ≤ B`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
namespace B1

variable {d : ℕ}

/-! ## Part 1: generic Leibniz bounds -/

/-- The norm of the `j`-th derivative at a point. -/
noncomputable def nD (j : ℕ) (g : Rn d → ℝ) (z : Rn d) : ℝ := ‖iteratedFDeriv ℝ j g z‖

/-- The sum of the norms of the derivatives of order `≤ N`. -/
noncomputable def Sd (N : ℕ) (g : Rn d → ℝ) (z : Rn d) : ℝ :=
  ∑ j ∈ Finset.range (N + 1), nD j g z

theorem nD_nonneg (j : ℕ) (g : Rn d → ℝ) (z : Rn d) : 0 ≤ nD j g z := norm_nonneg _

theorem Sd_nonneg (N : ℕ) (g : Rn d → ℝ) (z : Rn d) : 0 ≤ Sd N g z :=
  Finset.sum_nonneg fun _ _ => nD_nonneg _ _ _

theorem nD_le_Sd {j N : ℕ} (h : j ≤ N) (g : Rn d → ℝ) (z : Rn d) : nD j g z ≤ Sd N g z :=
  Finset.single_le_sum (f := fun j => nD j g z) (fun _ _ => nD_nonneg _ _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem Sd_mono {N N' : ℕ} (h : N ≤ N') (g : Rn d → ℝ) (z : Rn d) : Sd N g z ≤ Sd N' g z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
    fun _ _ _ => nD_nonneg _ _ _

theorem Sd_le_of_low {s N : ℕ} (hN : N ≤ s) {L : ℝ} (g : Rn d → ℝ) (z : Rn d)
    (hlow : ∀ j ≤ s, nD j g z ≤ L) : Sd N g z ≤ (s + 1) * L := by
  have hL : 0 ≤ L := (nD_nonneg 0 g z).trans (hlow 0 (Nat.zero_le _))
  calc Sd N g z ≤ ∑ _j ∈ Finset.range (N + 1), L :=
        Finset.sum_le_sum fun j hj => hlow j (by simp at hj; omega)
    _ = (N + 1) * L := by simp
    _ ≤ (s + 1) * L := by gcongr

theorem nD_zero (g : Rn d → ℝ) (z : Rn d) : nD 0 g z = |g z| := by
  simp [nD, norm_iteratedFDeriv_zero]

theorem abs_dw_le_nD {j : ℕ} (wd : Fin j → Fin d) (g : Rn d → ℝ) (z : Rn d) :
    |dw wd g z| ≤ nD j g z := abs_dw_le wd g z

/-! ### Congruence -/

theorem hs2_congr {f g : Rn d → ℝ} {z : Rn d} (h : f =ᶠ[𝓝 z] g) (j : ℕ) :
    hs2 j f z = hs2 j g z := by
  unfold hs2
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem nD_congr {f g : Rn d → ℝ} {z : Rn d} (h : f =ᶠ[𝓝 z] g) (j : ℕ) :
    nD j f z = nD j g z := by
  unfold nD
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem dw_congr {f g : Rn d → ℝ} {z : Rn d} (h : f =ᶠ[𝓝 z] g) {j : ℕ} (wd : Fin j → Fin d) :
    dw wd f z = dw wd g z := by
  unfold dw
  rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]

theorem Sd_congr {f g : Rn d → ℝ} {z : Rn d} (h : f =ᶠ[𝓝 z] g) (N : ℕ) :
    Sd N f z = Sd N g z :=
  Finset.sum_congr rfl fun j _ => nD_congr h j

/-! ### Linearity of word derivatives -/

theorem dw_add {f g : Rn d → ℝ} {z : Rn d} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    {j : ℕ} (wd : Fin j → Fin d) :
    dw wd (fun y => f y + g y) z = dw wd f z + dw wd g z := by
  have := iteratedFDeriv_add_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [show (fun y => f y + g y) = f + g from rfl, this]
  rfl

theorem dw_sub {f g : Rn d → ℝ} {z : Rn d} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    {j : ℕ} (wd : Fin j → Fin d) :
    dw wd (fun y => f y - g y) z = dw wd f z - dw wd g z := by
  have := iteratedFDeriv_sub_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [show (fun y => f y - g y) = f - g from rfl, this]
  rfl

theorem dw_const_mul {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (c : ℝ)
    {j : ℕ} (wd : Fin j → Fin d) :
    dw wd (fun y => c * g y) z = c * dw wd g z := by
  have := iteratedFDeriv_const_smul_apply' (i := j) (a := c)
    (hg.of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [show (fun y => c * g y) = fun y => c • g y from rfl, this]
  rfl

theorem dw_sum {ι : Type*} (s : Finset ι) {f : ι → Rn d → ℝ} {z : Rn d}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) z) {j : ℕ} (wd : Fin j → Fin d) :
    dw wd (fun y => ∑ i ∈ s, f i y) z = ∑ i ∈ s, dw wd (f i) z := by
  have := iteratedFDeriv_fun_sum_apply (n := j) (u := s) (x := z) (f := f)
    (fun i hi => (hf i hi).of_le (by exact_mod_cast le_top))
  simp only [dw]
  rw [this]
  simp

theorem dw_const {j : ℕ} (wd : Fin j → Fin d) (c : ℝ) (z : Rn d) :
    |dw wd (fun _ => c) z| ≤ |c| := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [dw]
  · simp [dw, iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj)]

/-! ### Norm bounds -/

theorem nD_add_le {f g : Rn d → ℝ} {z : Rn d} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (j : ℕ) : nD j (fun y => f y + g y) z ≤ nD j f z + nD j g z := by
  have := iteratedFDeriv_add_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [show (fun y => f y + g y) = f + g from rfl, this]
  exact norm_add_le _ _

theorem nD_sub_le {f g : Rn d → ℝ} {z : Rn d} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) (j : ℕ) : nD j (fun y => f y - g y) z ≤ nD j f z + nD j g z := by
  have := iteratedFDeriv_sub_apply (i := j) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [show (fun y => f y - g y) = f - g from rfl, this]
  exact norm_sub_le _ _

theorem nD_sum_le {ι : Type*} (s : Finset ι) {f : ι → Rn d → ℝ} {z : Rn d}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) z) (j : ℕ) :
    nD j (fun y => ∑ i ∈ s, f i y) z ≤ ∑ i ∈ s, nD j (f i) z := by
  have := iteratedFDeriv_fun_sum_apply (n := j) (u := s) (x := z) (f := f)
    (fun i hi => (hf i hi).of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [this]
  exact norm_sum_le _ _

theorem nD_const_le (j : ℕ) (c : ℝ) (z : Rn d) : nD j (fun _ => c) z ≤ |c| := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [nD_zero]
  · simp [nD, iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.1 hj)]

theorem nD_const_mul {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (c : ℝ) (j : ℕ) :
    nD j (fun y => c * g y) z = |c| * nD j g z := by
  have := iteratedFDeriv_const_smul_apply' (i := j) (a := c)
    (hg.of_le (by exact_mod_cast le_top))
  simp only [nD]
  rw [show (fun y => c * g y) = fun y => c • g y from rfl, this, norm_smul, Real.norm_eq_abs]

theorem nD_pd_le {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (v : Rn d) (j : ℕ) :
    nD j (pd v g) z ≤ ‖v‖ * nD (j + 1) g z := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) z := hg.fderiv_right (by simp)
  have := norm_iteratedFDeriv_clm_apply_const (c := v) (n := j) h1 (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at this
  exact this

theorem nD_pd_eb_le {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (a : Fin d) (j : ℕ) :
    nD j (pd (eb a) g) z ≤ nD (j + 1) g z := by
  have := nD_pd_le hg (eb a) j
  rwa [norm_eb, one_mul] at this

theorem nD_pd_pd_le {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (a b : Fin d) (j : ℕ) :
    nD j (pd (eb a) (pd (eb b) g)) z ≤ nD (j + 2) g z :=
  (nD_pd_eb_le (pd_contDiffAt hg (eb b)) a j).trans (nD_pd_eb_le hg b (j + 1))

/-- Leibniz bound at a point of an open set. -/
theorem nD_mul_le {T : Set (Rn d)} (hT : IsOpen T) {f g : Rn d → ℝ} (hf : ContDiffOn ℝ ∞ f T)
    (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T) (n : ℕ) :
    nD n (fun y => f y * g y) z ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * nD i f z * nD (n - i) g z := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hT.uniqueDiffOn hz (n := n)
    (by exact_mod_cast le_top)
  have e : ∀ (m : ℕ) (F : Rn d → ℝ), iteratedFDerivWithin ℝ m F T z = iteratedFDeriv ℝ m F z :=
    fun m F => iteratedFDerivWithin_of_isOpen m hT hz
  simp only [e] at h
  exact h

theorem nD_smul_le {T : Set (Rn d)} (hT : IsOpen T) {f : Rn d → ℝ}
    {g : Rn d → (Rn d →L[ℝ] ℝ)}
    (hf : ContDiffOn ℝ ∞ f T) (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y => f y • g y) z‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * nD i f z *
        ‖iteratedFDeriv ℝ (n - i) g z‖ := by
  have h := norm_iteratedFDerivWithin_smul_le hf hg hT.uniqueDiffOn hz (n := n)
    (by exact_mod_cast le_top)
  have e : ∀ (m : ℕ) (F : Rn d → ℝ), iteratedFDerivWithin ℝ m F T z = iteratedFDeriv ℝ m F z :=
    fun m F => iteratedFDerivWithin_of_isOpen m hT hz
  have e' : ∀ (m : ℕ) (F : Rn d → (Rn d →L[ℝ] ℝ)),
      iteratedFDerivWithin ℝ m F T z = iteratedFDeriv ℝ m F z :=
    fun m F => iteratedFDerivWithin_of_isOpen m hT hz
  simp only [e, e'] at h
  exact h

/-- A product with a coefficient whose derivatives are bounded by `B`. -/
theorem nD_coef_mul_le {T : Set (Rn d)} (hT : IsOpen T) {c g : Rn d → ℝ}
    (hc : ContDiffOn ℝ ∞ c T) (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T) (n : ℕ)
    {B : ℝ} (hB : ∀ i ≤ n, nD i c z ≤ B) :
    nD n (fun y => c y * g y) z ≤ 2 ^ n * B * Sd n g z := by
  have hB0 : 0 ≤ B := (nD_nonneg 0 c z).trans (hB 0 (Nat.zero_le _))
  refine (nD_mul_le hT hc hg hz n).trans ?_
  calc ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * nD i c z * nD (n - i) g z
      ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B * Sd n g z) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ n := by simp at hi; omega
        have h2 := hB i hi'
        have h3 : nD (n - i) g z ≤ Sd n g z := nD_le_Sd (by omega) g z
        have := nD_nonneg i c z
        have := nD_nonneg (n - i) g z
        rw [mul_assoc]
        gcongr
    _ = 2 ^ n * B * Sd n g z := by
        rw [← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]; ring

/-- Leibniz with the zeroth-order term of the coefficient removed. -/
theorem dw_mul_sub_le {T : Set (Rn d)} (hT : IsOpen T) {c g : Rn d → ℝ}
    (hc : ContDiffOn ℝ ∞ c T) (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T) {N : ℕ}
    (wd : Fin N → Fin d) :
    |dw wd (fun y => c y * g y) z - c z * dw wd g z| ≤
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (if i = 0 then 0 else nD i c z) *
        nD (N - i) g z := by
  have hcz : ContDiffAt ℝ ∞ c z := hc.contDiffAt (hT.mem_nhds hz)
  have hgz : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hT.mem_nhds hz)
  have e : dw wd (fun y => c y * g y) z - c z * dw wd g z =
      dw wd (fun y => (c y - c z) * g y) z := by
    have : (fun y => (c y - c z) * g y) = fun y => c y * g y - c z * g y := by
      funext y; ring
    rw [this, dw_sub (hcz.mul hgz) (contDiffAt_const.mul hgz), dw_const_mul hgz]
  rw [e]
  refine (abs_dw_le_nD wd _ z).trans ?_
  have hc' : ContDiffOn ℝ ∞ (fun y => c y - c z) T := hc.sub contDiffOn_const
  refine (nD_mul_le hT hc' hg hz N).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  split_ifs with hi
  · subst hi; simp [nD_zero]
  · have := iteratedFDeriv_sub_apply (i := i) (x := z) (hcz.of_le (by exact_mod_cast le_top))
      (contDiffAt_const (c := c z))
    simp only [nD]
    rw [show (fun y => c y - c z) = c - fun _ => c z from rfl, this,
      iteratedFDeriv_const_of_ne hi, Pi.zero_apply, sub_zero]

theorem dw_coef_mul_sub_le {T : Set (Rn d)} (hT : IsOpen T) {c g : Rn d → ℝ}
    (hc : ContDiffOn ℝ ∞ c T) (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T) {N : ℕ}
    (wd : Fin N → Fin d) {B : ℝ} (hB : ∀ i ≤ N, nD i c z ≤ B) :
    |dw wd (fun y => c y * g y) z - c z * dw wd g z| ≤ 2 ^ N * B * Sd (N - 1) g z := by
  have hB0 : 0 ≤ B := (nD_nonneg 0 c z).trans (hB 0 (Nat.zero_le _))
  refine (dw_mul_sub_le hT hc hg hz wd).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (if i = 0 then 0 else nD i c z) *
        nD (N - i) g z
      ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (B * Sd (N - 1) g z) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ N := by simp at hi; omega
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        split_ifs with h0
        · rw [zero_mul]; exact mul_nonneg hB0 (Sd_nonneg _ _ _)
        · exact mul_le_mul (hB i hi') (nD_le_Sd (by omega) g z) (nD_nonneg _ _ _) hB0
    _ = 2 ^ N * B * Sd (N - 1) g z := by
        rw [← Finset.sum_mul]
        have : (∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ)) = 2 ^ N := by
          exact_mod_cast Nat.sum_range_choose N
        rw [this]; ring

theorem Sd_pd_le {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (a : Fin d) (m : ℕ) :
    Sd m (pd (eb a) g) z ≤ Sd (m + 1) g z := by
  unfold Sd
  rw [Finset.sum_range_succ' (fun j => nD j g z) (m + 1)]
  have h1 : ∑ j ∈ Finset.range (m + 1), nD j (pd (eb a) g) z ≤
      ∑ j ∈ Finset.range (m + 1), nD (j + 1) g z :=
    Finset.sum_le_sum fun j _ => nD_pd_eb_le hg a j
  have h2 := nD_nonneg 0 g z
  linarith

/-! ### First derivatives and coordinates -/

theorem norm_proj_le (c : Fin d) : ‖(EuclideanSpace.proj c : Rn d →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact PiLp.norm_apply_le v c

/-- The derivative in the coordinates of the standard basis. -/
theorem fderiv_eq_sum_pd (G : Rn d → ℝ) (y : Rn d) :
    fderiv ℝ G y = ∑ c, pd (eb c) G y • (EuclideanSpace.proj c : Rn d →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  conv_lhs => rw [eq_sum_eb v]
  simp [pd, map_sum, map_smul, mul_comm]

/-- One derivative more is controlled by the derivatives of the first partials. -/
theorem nD_succ_le {G : Rn d → ℝ} {z : Rn d} (hG : ContDiffAt ℝ ∞ G z) (n : ℕ) :
    nD (n + 1) G z ≤ ∑ c, nD n (pd (eb c) G) z := by
  have hfd : fderiv ℝ G =
      fun y => ∑ c, pd (eb c) G y • (EuclideanSpace.proj c : Rn d →L[ℝ] ℝ) :=
    funext fun y => fderiv_eq_sum_pd G y
  have hpd : ∀ c, ContDiffAt ℝ n (pd (eb c) G) z := fun c =>
    (pd_contDiffAt hG (eb c)).of_le (by exact_mod_cast le_top)
  rw [nD, ← norm_iteratedFDeriv_fderiv, hfd,
    iteratedFDeriv_fun_sum_apply (fun c _ => (hpd c).smul_const _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [iteratedFDeriv_smul_const_apply (hpd c)]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  have h1 : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight
      (EuclideanSpace.proj c : Rn d →L[ℝ] ℝ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    calc ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖(EuclideanSpace.proj c : Rn d →L[ℝ] ℝ)‖ ≤ 1 * 1 :=
          mul_le_mul ContinuousLinearMap.norm_id_le (norm_proj_le c) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  calc _ ≤ 1 * ‖iteratedFDeriv ℝ n (pd (eb c) G) z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = nD n (pd (eb c) G) z := one_mul _

theorem nD_one_le_sum_pd {G : Rn d → ℝ} {z : Rn d} (hG : ContDiffAt ℝ ∞ G z) :
    nD 1 G z ≤ ∑ c, |pd (eb c) G z| := by
  refine (nD_succ_le hG 0).trans (le_of_eq ?_)
  simp [nD_zero]

theorem abs_pd_le (v : Rn d) (X : Rn d → ℝ) (z : Rn d) : |pd v X z| ≤ ‖v‖ * nD 1 X z := by
  have h := (fderiv ℝ X z).le_opNorm v
  have e : ‖fderiv ℝ X z‖ = nD 1 X z := by
    rw [nD, ← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]
  rw [e, mul_comm] at h
  simpa [pd, Real.norm_eq_abs] using h

theorem abs_pd_eb_le (j : Fin d) (X : Rn d → ℝ) (z : Rn d) : |pd (eb j) X z| ≤ nD 1 X z := by
  have := abs_pd_le (eb j) X z
  rwa [norm_eb, one_mul] at this

theorem pd_mul {f g : Rn d → ℝ} {z : Rn d} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Rn d) :
    pd v (fun y => f y * g y) z = pd v f z * g z + f z * pd v g z := by
  simp only [pd]
  rw [fderiv_fun_mul hf hg]
  simp [smul_eq_mul]
  ring

theorem pd_sub {f g : Rn d → ℝ} {z : Rn d} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) (v : Rn d) :
    pd v (fun y => f y - g y) z = pd v f z - pd v g z := by
  simp only [pd]
  rw [fderiv_fun_sub hf hg]
  simp

theorem pd_congr {f g : Rn d → ℝ} {z : Rn d} (h : f =ᶠ[𝓝 z] g) (v : Rn d) :
    pd v f z = pd v g z := by
  simp only [pd]; rw [h.fderiv_eq]

theorem pd_zero_of_not_mem {K : Set (Rn d)} (hK : IsClosed K) {h : Rn d → ℝ}
    (h0 : ∀ z, z ∉ K → h z = 0) {z : Rn d} (hz : z ∉ K) (v : Rn d) : pd v h z = 0 := by
  simp [pd, fderiv_zero_of_not_mem hK h0 hz]

/-- Second derivatives of a difference. -/
theorem pdpd_sub {T : Set (Rn d)} (hT : IsOpen T) {f g : Rn d → ℝ} (hf : ContDiffOn ℝ ∞ f T)
    (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T) (a b : Rn d) :
    pd a (pd b (fun y => f y - g y)) z = pd a (pd b f) z - pd a (pd b g) z := by
  have hn := hT.mem_nhds hz
  have e : pd b (fun y => f y - g y) =ᶠ[𝓝 z] fun y => pd b f y - pd b g y := by
    filter_upwards [hn] with y hy
    exact pd_sub ((hf.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp))
      ((hg.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)) b
  rw [pd_congr e]
  exact pd_sub (((pd_contDiffOn hT hf b).contDiffAt hn).differentiableAt (by simp))
    (((pd_contDiffOn hT hg b).contDiffAt hn).differentiableAt (by simp)) a

theorem pdpd_contDiffOn {T : Set (Rn d)} (hT : IsOpen T) {g : Rn d → ℝ}
    (hg : ContDiffOn ℝ ∞ g T) (c e : Fin d) : ContDiffOn ℝ ∞ (pd (eb c) (pd (eb e) g)) T :=
  pd_contDiffOn hT (pd_contDiffOn hT hg _) _

theorem abs_pdpd_le {g : Rn d → ℝ} {z : Rn d} (hg : ContDiffAt ℝ ∞ g z) (c e : Fin d) :
    |pd (eb c) (pd (eb e) g) z| ≤ nD 2 g z :=
  (abs_pd_eb_le c _ z).trans (nD_pd_eb_le hg e 1)

theorem nD1_mul_le {T : Set (Rn d)} (hT : IsOpen T) {f g : Rn d → ℝ} (hf : ContDiffOn ℝ ∞ f T)
    (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T) :
    nD 1 (fun y => f y * g y) z ≤ nD 0 f z * nD 1 g z + nD 1 f z * nD 0 g z := by
  have := nD_mul_le hT hf hg hz 1
  simpa [Finset.sum_range_succ] using this

/-! ### Norms versus `hs2` sums -/

theorem nD_sq_le_hs2 {j m : ℕ} (hj : j ≤ m) (g : Rn d → ℝ) (z : Rn d) :
    nD j g z ^ 2 ≤ ((d : ℝ) + 1) ^ m * hs2 j g z := by
  refine (norm_sq_le_hs2 j g z).trans (mul_le_mul_of_nonneg_right ?_ (hs2_nonneg _ _ _))
  calc (d : ℝ) ^ j ≤ ((d : ℝ) + 1) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg d) (by linarith) j
    _ ≤ ((d : ℝ) + 1) ^ m := pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) hj

theorem Sd_sq_le (m : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    Sd m g z ^ 2 ≤ (m + 1) * ((d : ℝ) + 1) ^ m * ∑ j ∈ Finset.range (m + 1), hs2 j g z := by
  have h1 : Sd m g z ^ 2 ≤ (m + 1) * ∑ j ∈ Finset.range (m + 1), nD j g z ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.range (m + 1)) (f := fun j => nD j g z)
    simpa [Sd] using this
  have h3 : ∑ j ∈ Finset.range (m + 1), nD j g z ^ 2 ≤
      ((d : ℝ) + 1) ^ m * ∑ j ∈ Finset.range (m + 1), hs2 j g z := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj => nD_sq_le_hs2 (by simp at hj; omega) g z
  calc Sd m g z ^ 2 ≤ (m + 1) * ∑ j ∈ Finset.range (m + 1), nD j g z ^ 2 := h1
    _ ≤ (m + 1) * (((d : ℝ) + 1) ^ m * ∑ j ∈ Finset.range (m + 1), hs2 j g z) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `d`-dimensional version of o071's `one_add_Sd_sq_le`. -/
theorem one_add_Sd_sq_le (m : ℕ) (g : Rn d → ℝ) (z : Rn d) :
    (1 + Sd m g z) ^ 2 ≤
      2 * (m + 1) * ((d : ℝ) + 1) ^ m * (1 + ∑ j ∈ Finset.range (m + 1), hs2 j g z) := by
  have h5 := Sd_sq_le m g z
  have hS : 0 ≤ ∑ j ∈ Finset.range (m + 1), hs2 j g z :=
    Finset.sum_nonneg fun j _ => hs2_nonneg _ _ _
  have hp : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ m :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hm : (0 : ℝ) ≤ m := by positivity
  have h4 : (1 + Sd m g z) ^ 2 ≤ 2 + 2 * Sd m g z ^ 2 := by
    nlinarith [sq_nonneg (1 - Sd m g z)]
  have h6 : (2 : ℝ) ≤ 2 * ((m : ℝ) + 1) * ((d : ℝ) + 1) ^ m := by nlinarith
  nlinarith

/-- `d`-dimensional version of o071's `Sd2_sq_le`. -/
theorem Sd2_sq_le (g : Rn d → ℝ) (z : Rn d) :
    Sd 2 g z ^ 2 ≤ 3 * ((d : ℝ) + 1) ^ 2 * (hs2 0 g z + hs2 1 g z + hs2 2 g z) := by
  have h := Sd_sq_le 2 g z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  push_cast at h
  linarith

/-- The vector version of `one_add_Sd_sq_le`. -/
theorem one_add_SdV_sq_le {ι : Type*} [Fintype ι] (m : ℕ) (V : ι → Rn d → ℝ) (z : Rn d) :
    (1 + ∑ β, Sd m (V β) z) ^ 2 ≤ 2 * ((Fintype.card ι : ℝ) + 1) * (m + 1) *
      ((d : ℝ) + 1) ^ m * (1 + ∑ β, ∑ j ∈ Finset.range (m + 1), hs2 j (V β) z) := by
  set Q := ∑ β, ∑ j ∈ Finset.range (m + 1), hs2 j (V β) z with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun β _ => Finset.sum_nonneg fun j _ => hs2_nonneg _ _ _
  have hk : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hp : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ m :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hm : (0 : ℝ) ≤ m := by positivity
  have h1 : (∑ β, Sd m (V β) z) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ β, Sd m (V β) z ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := fun β => Sd m (V β) z)
    simpa [Finset.card_univ] using this
  have h2 : ∑ β, Sd m (V β) z ^ 2 ≤ (m + 1) * ((d : ℝ) + 1) ^ m * Q := by
    rw [hQ, Finset.mul_sum]
    exact Finset.sum_le_sum fun β _ => Sd_sq_le m (V β) z
  have h3 : (1 + ∑ β, Sd m (V β) z) ^ 2 ≤ 2 + 2 * (∑ β, Sd m (V β) z) ^ 2 := by
    nlinarith [sq_nonneg (1 - ∑ β, Sd m (V β) z)]
  have h4 : (∑ β, Sd m (V β) z) ^ 2 ≤ (Fintype.card ι : ℝ) * ((m + 1) * ((d : ℝ) + 1) ^ m * Q) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hk)
  have h5 : 0 ≤ (m + 1) * ((d : ℝ) + 1) ^ m * Q := by positivity
  have h6 : (1 : ℝ) ≤ (m + 1) * ((d : ℝ) + 1) ^ m := by nlinarith
  nlinarith

/-! ## Part 2: tame composition -/

section Tame

variable {ι : Type*} [Fintype ι]

theorem SdV_nonneg (j : ℕ) (V : ι → Rn d → ℝ) (z : Rn d) : 0 ≤ ∑ β, Sd j (V β) z :=
  Finset.sum_nonneg fun _ _ => Sd_nonneg _ _ _

theorem SdV_mono {j k : ℕ} (h : j ≤ k) (V : ι → Rn d → ℝ) (z : Rn d) :
    ∑ β, Sd j (V β) z ≤ ∑ β, Sd k (V β) z :=
  Finset.sum_le_sum fun β _ => Sd_mono h (V β) z

theorem Sd_le_SdV (j : ℕ) (V : ι → Rn d → ℝ) (z : Rn d) (β : ι) :
    Sd j (V β) z ≤ ∑ β, Sd j (V β) z :=
  Finset.single_le_sum (f := fun β => Sd j (V β) z) (fun _ _ => Sd_nonneg _ _ _)
    (Finset.mem_univ β)

theorem nD_le_SdV {j k : ℕ} (h : j ≤ k) (V : ι → Rn d → ℝ) (z : Rn d) (β : ι) :
    nD j (V β) z ≤ ∑ β, Sd k (V β) z :=
  (nD_le_Sd h (V β) z).trans (Sd_le_SdV k V z β)

theorem abs_le_SdV (k : ℕ) (V : ι → Rn d → ℝ) (z : Rn d) (β : ι) :
    |V β z| ≤ ∑ β, Sd k (V β) z := by
  rw [← nD_zero]; exact nD_le_SdV (Nat.zero_le k) V z β

/-- The product of two factors one of which is of low order. -/
theorem mul_le_of_cases {x y X Y C L S : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hy0 : 0 ≤ y) (hx : x ≤ C * (1 + X)) (hy : y ≤ Y)
    (h : (X ≤ L ∧ Y ≤ S) ∨ (X ≤ S ∧ Y ≤ L)) : x * y ≤ C * (1 + L) * (1 + S) := by
  rcases h with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · have h1 : x ≤ C * (1 + L) := hx.trans (by gcongr)
    calc x * y ≤ C * (1 + L) * y := mul_le_mul_of_nonneg_right h1 hy0
      _ ≤ C * (1 + L) * S := mul_le_mul_of_nonneg_left (hy.trans hY) (by positivity)
      _ ≤ C * (1 + L) * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have h1 : x ≤ C * (1 + S) := hx.trans (by gcongr)
    calc x * y ≤ C * (1 + S) * y := mul_le_mul_of_nonneg_right h1 hy0
      _ ≤ C * (1 + S) * L := mul_le_mul_of_nonneg_left (hy.trans hY) (by positivity)
      _ ≤ C * (1 + L) * (1 + S) := by nlinarith [mul_nonneg hC hS, mul_nonneg hC hL]

theorem comp_contDiffOn {T : Set (Rn d)} {Ψ : Rn d → (ι → ℝ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ))
    {V : ι → Rn d → ℝ} (hV : ∀ β, ContDiffOn ℝ ∞ (V β) T) :
    ContDiffOn ℝ ∞ (fun y => Ψ y (fun β => V β y)) T := by
  have h1 : ContDiffOn ℝ ∞ (fun y => (y, fun β => V β y)) T :=
    contDiffOn_id.prodMk (contDiffOn_pi.2 hV)
  exact hΨ.comp h1 (fun y hy => ⟨hy, mem_univ _⟩)

theorem mem_closedBall_of_abs_le {U : ι → ℝ} {L : ℝ} (hU : ∀ β, |U β| ≤ L) :
    U ∈ Metric.closedBall (0 : ι → ℝ) |L| := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg L)]
  intro β; rw [Real.norm_eq_abs]; exact (hU β).trans (le_abs_self L)

/-- A function continuous on `T × univ` is bounded on `K × {|U| ≤ L}`. -/
theorem bound_comp {T K : Set (Rn d)} (hK : IsCompact K) (hKT : K ⊆ T)
    {Ψ : Rn d → (ι → ℝ) → ℝ}
    (hΨ : ContinuousOn (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ)) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ U : ι → ℝ, (∀ β, |U β| ≤ L) → |Ψ z U| ≤ C := by
  have hc : IsCompact (K ×ˢ Metric.closedBall (0 : ι → ℝ) |L|) :=
    hK.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hΨ.mono (Set.prod_mono hKT (subset_univ _)))
  refine ⟨max C 0, le_max_right _ _, fun z hz U hU => ?_⟩
  have := hC (z, U) ⟨hz, mem_closedBall_of_abs_le hU⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- A function smooth on `T × univ` is Lipschitz in the value on `K × {|U| ≤ L}`. -/
theorem lip_comp {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {Ψ : Rn d → (ι → ℝ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ)) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ U U' : ι → ℝ, (∀ β, |U β| ≤ L) → (∀ β, |U' β| ≤ L) →
      |Ψ z U - Ψ z U'| ≤ C * ∑ β, |U β - U' β| := by
  set Ψ' : Rn d × (ι → ℝ) → ℝ := fun p => Ψ p.1 p.2 with hΨ'
  have hO : IsOpen (T ×ˢ (univ : Set (ι → ℝ))) := hT.prod isOpen_univ
  have hc : IsCompact (K ×ˢ Metric.closedBall (0 : ι → ℝ) |L|) :=
    hK.prod (isCompact_closedBall _ _)
  have hcont : ContinuousOn (fun p => fderiv ℝ Ψ' p) (T ×ˢ univ) :=
    hΨ.continuousOn_fderiv_of_isOpen hO (by simp)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn
    (hcont.mono (Set.prod_mono hKT (subset_univ _)))
  refine ⟨max C 0, le_max_right _ _, fun z hz U U' hU hU' => ?_⟩
  have hderiv : ∀ W ∈ Metric.closedBall (0 : ι → ℝ) |L|,
      HasFDerivWithinAt (fun W => Ψ z W)
        ((fderiv ℝ Ψ' (z, W)).comp (ContinuousLinearMap.inr ℝ (Rn d) (ι → ℝ)))
        (Metric.closedBall (0 : ι → ℝ) |L|) W := by
    intro W _
    have hmem : (z, W) ∈ T ×ˢ (univ : Set (ι → ℝ)) := ⟨hKT hz, mem_univ _⟩
    have hd : DifferentiableAt ℝ Ψ' (z, W) :=
      (hΨ.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp W (hasFDerivAt_prodMk_right z W)).hasFDerivWithinAt
  have hbound : ∀ W ∈ Metric.closedBall (0 : ι → ℝ) |L|,
      ‖(fderiv ℝ Ψ' (z, W)).comp (ContinuousLinearMap.inr ℝ (Rn d) (ι → ℝ))‖ ≤ max C 0 := by
    intro W hW
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := hC (z, W) ⟨hz, hW⟩
    calc ‖fderiv ℝ Ψ' (z, W)‖ * ‖ContinuousLinearMap.inr ℝ (Rn d) (ι → ℝ)‖ ≤ max C 0 * 1 :=
          mul_le_mul (h1.trans (le_max_left _ _))
            (ContinuousLinearMap.norm_inr_le_one ℝ (Rn d) (ι → ℝ)) (norm_nonneg _) (le_max_right _ _)
      _ = max C 0 := mul_one _
  have hmv := (convex_closedBall (0 : ι → ℝ) |L|).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound (mem_closedBall_of_abs_le hU') (mem_closedBall_of_abs_le hU)
  rw [Real.norm_eq_abs] at hmv
  refine hmv.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
  rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun β _ => abs_nonneg _)]
  intro β
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun β => |U β - U' β|) (fun β _ => abs_nonneg _)
    (Finset.mem_univ β)

variable [DecidableEq ι]

/-- The partial derivative of `Ψ` in the point variable, along `eb c`. -/
noncomputable def dPz (Ψ : Rn d → (ι → ℝ) → ℝ) (c : Fin d) : Rn d → (ι → ℝ) → ℝ :=
  fun z U => fderiv ℝ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (z, U) (eb c, 0)

/-- The partial derivative of `Ψ` in the value variable `U β`. -/
noncomputable def dPU (Ψ : Rn d → (ι → ℝ) → ℝ) (β : ι) : Rn d → (ι → ℝ) → ℝ :=
  fun z U => fderiv ℝ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (z, U) (0, Pi.single β 1)

omit [DecidableEq ι] in
theorem dPz_smooth {T : Set (Rn d)} (hT : IsOpen T) {Ψ : Rn d → (ι → ℝ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ)) (c : Fin d) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => dPz Ψ c p.1 p.2) (T ×ˢ univ) :=
  (hΨ.fderiv_of_isOpen (hT.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const

theorem dPU_smooth {T : Set (Rn d)} (hT : IsOpen T) {Ψ : Rn d → (ι → ℝ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ)) (β : ι) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => dPU Ψ β p.1 p.2) (T ×ˢ univ) :=
  (hΨ.fderiv_of_isOpen (hT.prod isOpen_univ) (by simp)).clm_apply contDiffOn_const

/-- The chain rule for `y ↦ Ψ y (V y)`. -/
theorem pd_comp_eq {T : Set (Rn d)} (hT : IsOpen T) {Ψ : Rn d → (ι → ℝ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ))
    {V : ι → Rn d → ℝ} (hV : ∀ β, ContDiffOn ℝ ∞ (V β) T) {y : Rn d} (hy : y ∈ T)
    (c : Fin d) :
    pd (eb c) (fun y => Ψ y (fun β => V β y)) y =
      dPz Ψ c y (fun β => V β y) + ∑ β, dPU Ψ β y (fun β => V β y) * pd (eb c) (V β) y := by
  have hO : IsOpen (T ×ˢ (univ : Set (ι → ℝ))) := hT.prod isOpen_univ
  have hmem : (y, fun β => V β y) ∈ T ×ˢ (univ : Set (ι → ℝ)) := ⟨hy, mem_univ _⟩
  have hΨd : DifferentiableAt ℝ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (y, fun β => V β y) :=
    (hΨ.contDiffAt (hO.mem_nhds hmem)).differentiableAt (by simp)
  have hVd : ∀ β, DifferentiableAt ℝ (V β) y := fun β =>
    ((hV β).contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)
  have hφ : HasFDerivAt (fun y : Rn d => (y, fun β => V β y))
      ((ContinuousLinearMap.id ℝ (Rn d)).prod
        (ContinuousLinearMap.pi fun β => fderiv ℝ (V β) y)) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_pi.2 fun β => (hVd β).hasFDerivAt)
  have hcomp := hΨd.hasFDerivAt.comp y hφ
  have e1 : pd (eb c) (fun y => Ψ y (fun β => V β y)) y =
      fderiv ℝ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (y, fun β => V β y)
        (eb c, fun β => pd (eb c) (V β) y) := by
    simp only [pd]
    rw [show (fun y => Ψ y (fun β => V β y)) = (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) ∘
      (fun y : Rn d => (y, fun β => V β y)) from rfl, hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply]
    rfl
  have e2 : ((eb c, fun β => pd (eb c) (V β) y) : Rn d × (ι → ℝ)) =
      (eb c, 0) + ∑ β, pd (eb c) (V β) y • ((0 : Rn d), (Pi.single β (1 : ℝ) : ι → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · funext j
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [e1, e2, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, dPz, dPU]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  ring

/-- The tame composition estimate, for all orders `≤ n` (induction on `n`). -/
theorem tame_aux {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (s : ℕ) (L : ℝ) : ∀ n : ℕ, n ≤ 2 * s + 1 → ∀ Ψ : Rn d → (ι → ℝ) → ℝ,
    ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ι → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      ∀ z ∈ K, ∑ β, Sd s (V β) z ≤ L → ∀ j ≤ n,
      nD j (fun y => Ψ y (fun β => V β y)) z ≤ C * (1 + ∑ β, Sd j (V β) z) := by
  intro n
  induction n with
  | zero =>
    intro _ Ψ hΨ
    obtain ⟨C, hC0, hC⟩ := bound_comp hK hKT hΨ.continuousOn L
    refine ⟨C, hC0, fun V hV z hz hlow j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [nD_zero]
    have hU : ∀ β, |V β z| ≤ L := fun β => (abs_le_SdV s V z β).trans hlow
    have h1 := hC z hz _ hU
    have h2 := SdV_nonneg 0 V z
    nlinarith
  | succ n ih =>
    intro hn Ψ hΨ
    obtain ⟨C0, hC00, hC0⟩ := ih (by omega) Ψ hΨ
    choose Cz hCz0 hCz using fun c : Fin d => ih (by omega) (dPz Ψ c) (dPz_smooth hT hΨ c)
    choose Cu hCu0 hCu using fun β : ι => ih (by omega) (dPU Ψ β) (dPU_smooth hT hΨ β)
    set C1 := ∑ c, Cz c + ∑ β, Cu β with hC1
    have hCz' : 0 ≤ ∑ c, Cz c := Finset.sum_nonneg fun c _ => hCz0 c
    have hCu' : 0 ≤ ∑ β, Cu β := Finset.sum_nonneg fun β _ => hCu0 β
    have hC10 : 0 ≤ C1 := add_nonneg hCz' hCu'
    have hCzC1 : ∀ c, Cz c ≤ C1 := fun c =>
      le_add_of_le_of_nonneg (Finset.single_le_sum (fun c _ => hCz0 c) (Finset.mem_univ c)) hCu'
    have hCuC1 : ∀ β, Cu β ≤ C1 := fun β =>
      le_add_of_nonneg_of_le hCz' (Finset.single_le_sum (fun β _ => hCu0 β) (Finset.mem_univ β))
    set L' := |L| with hL'
    have hL'0 : 0 ≤ L' := abs_nonneg L
    set D := (d : ℝ) * (C1 * (1 + (Fintype.card ι : ℝ) * 2 ^ n * (1 + L'))) with hD
    have hD0 : 0 ≤ D := by positivity
    refine ⟨C0 + D, by positivity, fun V hV z hz hlow j hj => ?_⟩
    have hzT : z ∈ T := hKT hz
    have hlow' : ∑ β, Sd s (V β) z ≤ L' := hlow.trans (le_abs_self L)
    rcases Nat.lt_or_ge j (n + 1) with hjn | hjn
    · refine (hC0 V hV z hz hlow j (by omega)).trans ?_
      have := SdV_nonneg j V z
      nlinarith
    have hj1 : j = n + 1 := by omega
    subst hj1
    set S := ∑ β, Sd (n + 1) (V β) z with hS
    have hS0 : 0 ≤ S := SdV_nonneg _ V z
    have hG : ContDiffOn ℝ ∞ (fun y => Ψ y (fun β => V β y)) T := comp_contDiffOn hΨ hV
    have hzn := hT.mem_nhds hzT
    have hUs : ∀ β, ContDiffOn ℝ ∞ (fun y => dPU Ψ β y (fun β => V β y)) T := fun β =>
      comp_contDiffOn (dPU_smooth hT hΨ β) hV
    have hZs : ∀ c, ContDiffOn ℝ ∞ (fun y => dPz Ψ c y (fun β => V β y)) T := fun c =>
      comp_contDiffOn (dPz_smooth hT hΨ c) hV
    have hVd : ∀ β c, ContDiffOn ℝ ∞ (pd (eb c) (V β)) T := fun β c =>
      pd_contDiffOn hT (hV β) _
    have hPs : ∀ c β, ContDiffOn ℝ ∞
        (fun y => dPU Ψ β y (fun β => V β y) * pd (eb c) (V β) y) T := fun c β =>
      (hUs β).mul (hVd β c)
    have hper : ∀ c, nD n (pd (eb c) (fun y => Ψ y (fun β => V β y))) z ≤
        C1 * (1 + (Fintype.card ι : ℝ) * 2 ^ n * (1 + L')) * (1 + S) := by
      intro c
      have e : pd (eb c) (fun y => Ψ y (fun β => V β y)) =ᶠ[𝓝 z]
          fun y => dPz Ψ c y (fun β => V β y) +
            ∑ β, dPU Ψ β y (fun β => V β y) * pd (eb c) (V β) y := by
        filter_upwards [hzn] with y hy using pd_comp_eq hT hΨ hV hy c
      rw [nD_congr e]
      refine (nD_add_le ((hZs c).contDiffAt hzn)
        ((ContDiffOn.sum fun β _ => hPs c β).contDiffAt hzn) n).trans ?_
      refine (add_le_add_right (nD_sum_le Finset.univ
        (fun β _ => (hPs c β).contDiffAt hzn) n) _).trans ?_
      have h1 : nD n (fun y => dPz Ψ c y (fun β => V β y)) z ≤ C1 * (1 + S) := by
        refine (hCz c V hV z hz hlow n le_rfl).trans ?_
        have := SdV_mono (Nat.le_succ n) V z
        have := SdV_nonneg n V z
        exact mul_le_mul (hCzC1 c) (by linarith) (by linarith) hC10
      have h2 : ∀ β, nD n (fun y => dPU Ψ β y (fun β => V β y) * pd (eb c) (V β) y) z ≤
          2 ^ n * (C1 * (1 + L') * (1 + S)) := by
        intro β
        refine (nD_mul_le hT (hUs β) (hVd β c) hzT n).trans ?_
        have hterm : ∀ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * nD k (fun y => dPU Ψ β y (fun β => V β y)) z *
              nD (n - k) (pd (eb c) (V β)) z ≤
            (n.choose k : ℝ) * (C1 * (1 + L') * (1 + S)) := by
          intro k hk
          have hk' : k ≤ n := by simp at hk; omega
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hx : nD k (fun y => dPU Ψ β y (fun β => V β y)) z ≤
              C1 * (1 + ∑ β, Sd k (V β) z) :=
            (hCu β V hV z hz hlow k hk').trans (mul_le_mul_of_nonneg_right (hCuC1 β)
              (by have := SdV_nonneg k V z; linarith))
          have hy : nD (n - k) (pd (eb c) (V β)) z ≤ nD (n - k + 1) (V β) z :=
            nD_pd_eb_le ((hV β).contDiffAt hzn) c _
          refine mul_le_of_cases hC10 hL'0 hS0 (nD_nonneg _ _ _) hx hy ?_
          rcases Nat.lt_or_ge s k with hsk | hsk
          · right
            exact ⟨SdV_mono (by omega) V z, (nD_le_SdV (by omega) V z β).trans hlow'⟩
          · left
            exact ⟨(SdV_mono hsk V z).trans hlow', nD_le_SdV (by omega) V z β⟩
        refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
        rw [← Finset.sum_mul]
        have : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = 2 ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [this]
      calc nD n (fun y => dPz Ψ c y (fun β => V β y)) z +
            ∑ β, nD n (fun y => dPU Ψ β y (fun β => V β y) * pd (eb c) (V β) y) z
          ≤ C1 * (1 + S) + ∑ _β : ι, 2 ^ n * (C1 * (1 + L') * (1 + S)) :=
            add_le_add h1 (Finset.sum_le_sum fun β _ => h2 β)
        _ = C1 * (1 + (Fintype.card ι : ℝ) * 2 ^ n * (1 + L')) * (1 + S) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc nD (n + 1) (fun y => Ψ y (fun β => V β y)) z
        ≤ ∑ c, nD n (pd (eb c) (fun y => Ψ y (fun β => V β y))) z :=
          nD_succ_le (hG.contDiffAt hzn) n
      _ ≤ ∑ _c : Fin d, C1 * (1 + (Fintype.card ι : ℝ) * 2 ^ n * (1 + L')) * (1 + S) :=
          Finset.sum_le_sum fun c _ => hper c
      _ = D * (1 + S) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]; ring
      _ ≤ (C0 + D) * (1 + S) := by nlinarith

omit [DecidableEq ι] in
/-- **Tame composition.** For `Ψ` smooth on `T × univ` and `K ⊆ T` compact, the derivatives of
order `n ≤ 2 s + 1` of `y ↦ Ψ y (V y)` at `z ∈ K` are bounded by `C (1 + ∑ β, Sd n (V β) z)`,
once the derivatives of order `≤ s` of `V` at `z` are bounded by `L`. -/
theorem tame_comp {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    {Ψ : Rn d → (ι → ℝ) → ℝ}
    (hΨ : ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ p.1 p.2) (T ×ˢ univ)) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ι → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      ∀ z ∈ K, ∑ β, Sd s (V β) z ≤ L → ∀ n ≤ 2 * s + 1,
      nD n (fun y => Ψ y (fun β => V β y)) z ≤ C * (1 + ∑ β, Sd n (V β) z) := by
  classical
  exact tame_aux hT hK hKT s L (2 * s + 1) le_rfl Ψ hΨ

omit [DecidableEq ι] in
/-- The tame composition estimate, uniformly for a finite family. -/
theorem tame_comp_fam {J : Type*} [Fintype J] {T K : Set (Rn d)} (hT : IsOpen T)
    (hK : IsCompact K) (hKT : K ⊆ T) {Ψ : J → Rn d → (ι → ℝ) → ℝ}
    (hΨ : ∀ j, ContDiffOn ℝ ∞ (fun p : Rn d × (ι → ℝ) => Ψ j p.1 p.2) (T ×ˢ univ))
    (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ι → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      ∀ z ∈ K, ∑ β, Sd s (V β) z ≤ L → ∀ n ≤ 2 * s + 1, ∀ j,
      nD n (fun y => Ψ j y (fun β => V β y)) z ≤ C * (1 + ∑ β, Sd n (V β) z) := by
  choose C hC0 hC using fun j => tame_comp hT hK hKT (hΨ j) s L
  refine ⟨∑ j, C j, Finset.sum_nonneg fun j _ => hC0 j, fun V hV z hz hlow n hn j => ?_⟩
  refine (hC j V hV z hz hlow n hn).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ j)
  · have := SdV_nonneg n V z; linarith

end Tame

/-! ### Products with a tame coefficient -/

section Prod

variable {ι : Type*} [Fintype ι]

/-- Leibniz for `A * g` with a tame coefficient `A` and `g` a second derivative of `V β₀`. -/
theorem nD_coef_pdpd_le {T : Set (Rn d)} (hT : IsOpen T) {A g : Rn d → ℝ}
    (hA : ContDiffOn ℝ ∞ A T) (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T)
    {V : ι → Rn d → ℝ} {s m : ℕ} {Ca L : ℝ} (hCa : 0 ≤ Ca) (hL : 0 ≤ L)
    (hlow : ∑ β, Sd s (V β) z ≤ L)
    (hAb : ∀ k ≤ m, nD k A z ≤ Ca * (1 + ∑ β, Sd k (V β) z))
    (β₀ : ι) (hgb : ∀ k ≤ m, nD k g z ≤ nD (k + 2) (V β₀) z) (hm : m + 1 ≤ 2 * s) :
    nD m (fun y => A y * g y) z ≤ 2 ^ m * (Ca * (1 + L) * (1 + ∑ β, Sd (m + 2) (V β) z)) := by
  set S := ∑ β, Sd (m + 2) (V β) z with hS
  have hS0 : 0 ≤ S := SdV_nonneg _ V z
  refine (nD_mul_le hT hA hg hz m).trans ?_
  have hterm : ∀ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * nD k A z * nD (m - k) g z ≤
      (m.choose k : ℝ) * (Ca * (1 + L) * (1 + S)) := by
    intro k hk
    have hk' : k ≤ m := by simp at hk; omega
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine mul_le_of_cases hCa hL hS0 (nD_nonneg _ _ _) (hAb k hk') (hgb (m - k) (by omega)) ?_
    rcases Nat.lt_or_ge s k with hsk | hsk
    · right
      exact ⟨SdV_mono (by omega) V z, (nD_le_SdV (by omega) V z β₀).trans hlow⟩
    · left
      exact ⟨(SdV_mono hsk V z).trans hlow, nD_le_SdV (by omega) V z β₀⟩
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ)) = 2 ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  rw [this]

/-- Leibniz without the zeroth-order term, for `A * g` with a tame coefficient `A` and `g` a
second derivative of `V β₀`. -/
theorem dw_coef_pdpd_sub_le {T : Set (Rn d)} (hT : IsOpen T) {A g : Rn d → ℝ}
    (hA : ContDiffOn ℝ ∞ A T) (hg : ContDiffOn ℝ ∞ g T) {z : Rn d} (hz : z ∈ T)
    {V : ι → Rn d → ℝ} {s n : ℕ} {Ca L : ℝ} (hCa : 0 ≤ Ca) (hL : 0 ≤ L)
    (hlow : ∑ β, Sd s (V β) z ≤ L)
    (hAb : ∀ k ≤ n, nD k A z ≤ Ca * (1 + ∑ β, Sd k (V β) z))
    (β₀ : ι) (hgb : ∀ k ≤ n, nD k g z ≤ nD (k + 2) (V β₀) z) (hn : n + 1 ≤ 2 * s)
    (w : Fin n → Fin d) :
    |dw w (fun y => A y * g y) z - A z * dw w g z| ≤
      2 ^ n * (Ca * (1 + L) * (1 + ∑ β, Sd (n + 1) (V β) z)) := by
  set S := ∑ β, Sd (n + 1) (V β) z with hS
  have hS0 : 0 ≤ S := SdV_nonneg _ V z
  refine (dw_mul_sub_le hT hA hg hz w).trans ?_
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (if k = 0 then 0 else nD k A z) * nD (n - k) g z ≤
        (n.choose k : ℝ) * (Ca * (1 + L) * (1 + S)) := by
    intro k hk
    have hk' : k ≤ n := by simp at hk; omega
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    split_ifs with h0
    · rw [zero_mul]; positivity
    · refine mul_le_of_cases hCa hL hS0 (nD_nonneg _ _ _) (hAb k hk') (hgb (n - k) (by omega)) ?_
      rcases Nat.lt_or_ge s k with hsk | hsk
      · right
        exact ⟨SdV_mono (by omega) V z, (nD_le_SdV (by omega) V z β₀).trans hlow⟩
      · left
        exact ⟨(SdV_mono hsk V z).trans hlow, nD_le_SdV (by omega) V z β₀⟩
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  have : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [this]

end Prod

/-! ## Part 3: the operator in a chart -/

section Op

variable {N : ℕ}

/-- The quasilinear operator in a chart: the expression of `QOp.loc`, for the chart
representations `V β` of the unknowns, at the point `z` of the chart. -/
noncomputable def Ff (a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ)
    (b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ)
    (V : Fin N → Rn d → ℝ) (α : Fin N) (z : Rn d) : ℝ :=
  ∑ c, ∑ e, a z (fun β => V β z) c e * fderiv ℝ (fun y => fderiv ℝ (V α) y (eb e)) z (eb c) +
    b z (fun β => V β z) (fun β c => fderiv ℝ (V β) z (eb c)) α

theorem Ff_eq_pd (a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ)
    (b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ)
    (V : Fin N → Rn d → ℝ) (α : Fin N) (z : Rn d) :
    Ff a b V α z = ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (V α)) z +
      b z (fun β => V β z) (fun β c => pd (eb c) (V β) z) α := rfl

/-- Smoothness of the coefficients of the operator on `T × univ`. -/
def CoefOK (T : Set (Rn d)) (a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ)
    (b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ) : Prop :=
  (∀ c e, ContDiffOn ℝ ∞ (fun p : Rn d × (Fin N → ℝ) => a p.1 p.2 c e) (T ×ˢ univ)) ∧
  (∀ α, ContDiffOn ℝ ∞
    (fun p : Rn d × (Fin N → ℝ) × (Fin N → Fin d → ℝ) => b p.1 p.2.1 p.2.2 α) (T ×ˢ univ))

/-- The principal coefficient along `V`: `y ↦ a y V(y) c e`. -/
noncomputable def Aco (a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ) (V : Fin N → Rn d → ℝ)
    (c e : Fin d) : Rn d → ℝ :=
  fun y => a y (fun β => V β y) c e

/-- The values and first derivatives of `V`, as one tuple. -/
noncomputable def VD (V : Fin N → Rn d → ℝ) : Fin N ⊕ (Fin N × Fin d) → Rn d → ℝ :=
  Sum.elim V (fun p => pd (eb p.2) (V p.1))

/-- The lower-order term as a function of the point and of the tuple of values and first
derivatives. -/
noncomputable def bP (b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ) (α : Fin N) :
    Rn d → (Fin N ⊕ (Fin N × Fin d) → ℝ) → ℝ :=
  fun z W => b z (fun β => W (Sum.inl β)) (fun β c => W (Sum.inr (β, c))) α

/-- The lower-order term along `V`. -/
noncomputable def Bco (b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ)
    (V : Fin N → Rn d → ℝ) (α : Fin N) : Rn d → ℝ :=
  fun y => b y (fun β => V β y) (fun β c => pd (eb c) (V β) y) α

theorem Bco_eq (b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ)
    (V : Fin N → Rn d → ℝ) (α : Fin N) :
    Bco b V α = fun y => bP b α y (fun ι => VD V ι y) := rfl

theorem Ff_eq (a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ)
    (b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ)
    (V : Fin N → Rn d → ℝ) (α : Fin N) :
    Ff a b V α = fun y => (∑ c, ∑ e, Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) +
      Bco b V α y := rfl

variable {a : Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ}
  {b : Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ}

theorem bP_smooth {T : Set (Rn d)} (hc : CoefOK T a b) (α : Fin N) :
    ContDiffOn ℝ ∞ (fun p : Rn d × (Fin N ⊕ (Fin N × Fin d) → ℝ) => bP b α p.1 p.2)
      (T ×ˢ univ) := by
  have hlin : ContDiff ℝ ∞ (fun p : Rn d × (Fin N ⊕ (Fin N × Fin d) → ℝ) =>
      (p.1, ((fun β => p.2 (Sum.inl β)), (fun β c => p.2 (Sum.inr (β, c)))))) := by
    fun_prop
  exact (hc.2 α).comp hlin.contDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)

theorem Aco_smooth {T : Set (Rn d)} (hc : CoefOK T a b) {V : Fin N → Rn d → ℝ}
    (hV : ∀ β, ContDiffOn ℝ ∞ (V β) T) (c e : Fin d) : ContDiffOn ℝ ∞ (Aco a V c e) T :=
  comp_contDiffOn (Ψ := fun z U => a z U c e) (hc.1 c e) hV

theorem VD_smooth {T : Set (Rn d)} (hT : IsOpen T) {V : Fin N → Rn d → ℝ}
    (hV : ∀ β, ContDiffOn ℝ ∞ (V β) T) : ∀ ι, ContDiffOn ℝ ∞ (VD V ι) T
  | Sum.inl β => hV β
  | Sum.inr p => pd_contDiffOn hT (hV p.1) _

theorem Bco_smooth {T : Set (Rn d)} (hT : IsOpen T) (hc : CoefOK T a b)
    {V : Fin N → Rn d → ℝ} (hV : ∀ β, ContDiffOn ℝ ∞ (V β) T) (α : Fin N) :
    ContDiffOn ℝ ∞ (Bco b V α) T := by
  rw [Bco_eq]; exact comp_contDiffOn (bP_smooth hc α) (VD_smooth hT hV)

theorem Ff_contDiffOn {T : Set (Rn d)} (hT : IsOpen T) (hc : CoefOK T a b)
    {V : Fin N → Rn d → ℝ} (hV : ∀ β, ContDiffOn ℝ ∞ (V β) T) (α : Fin N) :
    ContDiffOn ℝ ∞ (Ff a b V α) T := by
  rw [Ff_eq]
  exact (ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ =>
    (Aco_smooth hc hV c e).mul (pdpd_contDiffOn hT (hV α) c e)).add (Bco_smooth hT hc hV α)

theorem SdV_VD_le {T : Set (Rn d)} (hT : IsOpen T) {V : Fin N → Rn d → ℝ}
    (hV : ∀ β, ContDiffOn ℝ ∞ (V β) T) {z : Rn d} (hz : z ∈ T) (k : ℕ) :
    ∑ ι, Sd k (VD V ι) z ≤ (1 + d) * ∑ β, Sd (k + 1) (V β) z := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have h1 : ∑ β, Sd k (VD V (Sum.inl β)) z ≤ ∑ β, Sd (k + 1) (V β) z :=
    SdV_mono (Nat.le_succ k) V z
  have h2 : ∑ β, ∑ c, Sd k (VD V (Sum.inr (β, c))) z ≤
      ∑ β, ∑ _c : Fin d, Sd (k + 1) (V β) z :=
    Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun c _ =>
      Sd_pd_le ((hV β).contDiffAt (hT.mem_nhds hz)) c k
  have h3 : ∑ β, ∑ _c : Fin d, Sd (k + 1) (V β) z = d * ∑ β, Sd (k + 1) (V β) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

theorem abs_VD_le {V : Fin N → Rn d → ℝ} {z : Rn d} (k : ℕ) (hk : 1 ≤ k) :
    ∀ ι, |VD V ι z| ≤ ∑ β, Sd k (V β) z
  | Sum.inl β => abs_le_SdV k V z β
  | Sum.inr p => (abs_pd_eb_le p.2 (V p.1) z).trans (nD_le_SdV hk V z p.1)

/-- The tame bound for the principal coefficients along `V`. -/
theorem coef_tame {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : CoefOK T a b) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      ∀ z ∈ K, ∑ β, Sd s (V β) z ≤ L → ∀ n ≤ 2 * s + 1, ∀ c e,
      nD n (Aco a V c e) z ≤ C * (1 + ∑ β, Sd n (V β) z) := by
  obtain ⟨C, hC0, hC⟩ := tame_comp_fam (J := Fin d × Fin d) hT hK hKT
    (Ψ := fun p z U => a z U p.1 p.2) (fun p => hc.1 p.1 p.2) s L
  exact ⟨C, hC0, fun V hV z hz hlow n hn c e => hC V hV z hz hlow n hn (c, e)⟩

/-- The tame bound for the lower-order term along `V` (one derivative is lost). -/
theorem Bco_tame {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : CoefOK T a b) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      ∀ z ∈ K, ∑ β, Sd (s + 1) (V β) z ≤ L → ∀ n ≤ 2 * s + 1, ∀ α,
      nD n (Bco b V α) z ≤ C * (1 + ∑ β, Sd (n + 1) (V β) z) := by
  obtain ⟨C, hC0, hC⟩ := tame_comp_fam (J := Fin N) hT hK hKT
    (Ψ := fun α => bP b α) (fun α => bP_smooth hc α) s ((1 + d) * |L|)
  refine ⟨C * (1 + d), by positivity, fun V hV z hz hlow n hn α => ?_⟩
  have hzT := hKT hz
  have hlowVD : ∑ ι, Sd s (VD V ι) z ≤ (1 + d) * |L| :=
    (SdV_VD_le hT hV hzT s).trans (by gcongr; exact hlow.trans (le_abs_self L))
  have h := hC (VD V) (VD_smooth hT hV) z hz hlowVD n hn α
  rw [Bco_eq]
  refine h.trans ?_
  have h2 := SdV_VD_le hT hV hzT n
  have h3 := SdV_nonneg (n + 1) V z
  calc C * (1 + ∑ ι, Sd n (VD V ι) z) ≤ C * (1 + (1 + d) * ∑ β, Sd (n + 1) (V β) z) := by
        gcongr
    _ ≤ C * (1 + d) * (1 + ∑ β, Sd (n + 1) (V β) z) := by
        have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith

/-- A bound for the principal coefficients on `K × {|U| ≤ L}`. -/
theorem coef_bd {T K : Set (Rn d)} (hK : IsCompact K) (hKT : K ⊆ T) (hc : CoefOK T a b)
    (L : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K, ∀ U : Fin N → ℝ, (∀ β, |U β| ≤ L) → ∀ c e,
      |a z U c e| ≤ B := by
  choose B hB0 hB using fun p : Fin d × Fin d =>
    bound_comp hK hKT (Ψ := fun z U => a z U p.1 p.2) (hc.1 p.1 p.2).continuousOn L
  refine ⟨∑ p, B p, Finset.sum_nonneg fun p _ => hB0 p, fun z hz U hU c e => ?_⟩
  exact (hB (c, e) z hz U hU).trans
    (Finset.single_le_sum (fun p _ => hB0 p) (Finset.mem_univ (c, e)))

/-- **The tame bound for the operator.** -/
theorem F_bound {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : CoefOK T a b) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      ∀ z ∈ K, ∑ β, Sd s (V β) z ≤ L → ∀ α m, m + 1 ≤ 2 * s →
      nD m (Ff a b V α) z ≤ C * (1 + ∑ β, Sd (m + 2) (V β) z) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨0, le_rfl, fun V _ z _ _ α m hm => absurd hm (by omega)⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨Ca, hCa0, hCa⟩ := coef_tame hT hK hKT hc (s' + 1) L
  obtain ⟨Cb, hCb0, hCb⟩ := Bco_tame hT hK hKT hc s' L
  set L' := |L| with hL'
  have hL'0 : 0 ≤ L' := abs_nonneg L
  refine ⟨(d : ℝ) * d * (2 ^ (2 * (s' + 1)) * (Ca * (1 + L'))) + Cb, by positivity, ?_⟩
  intro V hV z hz hlow α m hm
  have hzT := hKT hz
  have hzn := hT.mem_nhds hzT
  have hlow' : ∑ β, Sd (s' + 1) (V β) z ≤ L' := hlow.trans (le_abs_self L)
  set S := ∑ β, Sd (m + 2) (V β) z with hS
  have hS0 : 0 ≤ S := SdV_nonneg _ V z
  have hAs := fun c e => Aco_smooth hc hV c e
  have hWs := fun c e => pdpd_contDiffOn hT (hV α) c e
  have hprod : ∀ c e, ContDiffOn ℝ ∞
      (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) T :=
    fun c e => (hAs c e).mul (hWs c e)
  have hsum : ContDiffOn ℝ ∞
      (fun y => ∑ c, ∑ e, Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) T :=
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ => hprod c e
  have hterm : ∀ c e, nD m (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z ≤
      2 ^ (2 * (s' + 1)) * (Ca * (1 + L') * (1 + S)) := by
    intro c e
    refine (nD_coef_pdpd_le hT (hAs c e) (hWs c e) hzT hCa0 hL'0 hlow'
      (fun k hk => hCa V hV z hz hlow k (by omega) c e) α
      (fun k _ => nD_pd_pd_le ((hV α).contDiffAt hzn) c e k) hm).trans ?_
    have h2 : (2 : ℝ) ^ m ≤ 2 ^ (2 * (s' + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ Ca * (1 + L') * (1 + S) := by positivity
    exact mul_le_mul_of_nonneg_right h2 h3
  have hB : nD m (Bco b V α) z ≤ Cb * (1 + S) := by
    refine (hCb V hV z hz hlow m (by omega) α).trans ?_
    have := SdV_mono (show m + 1 ≤ m + 2 by omega) V z
    exact mul_le_mul_of_nonneg_left (by linarith) hCb0
  rw [Ff_eq]
  calc nD m (fun y => (∑ c, ∑ e, Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) +
        Bco b V α y) z
      ≤ nD m (fun y => ∑ c, ∑ e, Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z +
          nD m (Bco b V α) z :=
        nD_add_le (hsum.contDiffAt hzn) ((Bco_smooth hT hc hV α).contDiffAt hzn) m
    _ ≤ (∑ c, ∑ e, nD m (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z) +
          nD m (Bco b V α) z := by
        refine add_le_add_left ((nD_sum_le Finset.univ (fun c _ =>
          (ContDiffOn.sum fun e _ => hprod c e).contDiffAt hzn) m).trans
            (Finset.sum_le_sum fun c _ => ?_)) _
        exact nD_sum_le Finset.univ (fun e _ => (hprod c e).contDiffAt hzn) m
    _ ≤ (∑ _c : Fin d, ∑ _e : Fin d, 2 ^ (2 * (s' + 1)) * (Ca * (1 + L') * (1 + S))) +
          Cb * (1 + S) :=
        add_le_add (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => hterm c e) hB
    _ = ((d : ℝ) * d * (2 ^ (2 * (s' + 1)) * (Ca * (1 + L'))) + Cb) * (1 + S) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The remainder bound**: a word derivative of the operator, minus its top-order part. -/
theorem R_bound {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : CoefOK T a b) (s : ℕ) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      ∀ z ∈ K, ∑ β, Sd s (V β) z ≤ L → ∀ α (n : ℕ) (w : Fin n → Fin d), n + 1 ≤ 2 * s →
      |dw w (Ff a b V α) z -
        ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (dw w (V α))) z| ≤
        C * (1 + ∑ β, Sd (n + 1) (V β) z) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨0, le_rfl, fun V _ z _ _ α n w hn => absurd hn (by omega)⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨Ca, hCa0, hCa⟩ := coef_tame hT hK hKT hc (s' + 1) L
  obtain ⟨Cb, hCb0, hCb⟩ := Bco_tame hT hK hKT hc s' L
  set L' := |L| with hL'
  have hL'0 : 0 ≤ L' := abs_nonneg L
  refine ⟨(d : ℝ) * d * (2 ^ (2 * (s' + 1)) * (Ca * (1 + L'))) + Cb, by positivity, ?_⟩
  intro V hV z hz hlow α n w hn
  have hzT := hKT hz
  have hzn := hT.mem_nhds hzT
  have hlow' : ∑ β, Sd (s' + 1) (V β) z ≤ L' := hlow.trans (le_abs_self L)
  set S := ∑ β, Sd (n + 1) (V β) z with hS
  have hS0 : 0 ≤ S := SdV_nonneg _ V z
  have hAs := fun c e => Aco_smooth hc hV c e
  have hWs := fun c e => pdpd_contDiffOn hT (hV α) c e
  have hprod : ∀ c e, ContDiffOn ℝ ∞
      (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) T :=
    fun c e => (hAs c e).mul (hWs c e)
  have hsum : ContDiffOn ℝ ∞
      (fun y => ∑ c, ∑ e, Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) T :=
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun e _ => hprod c e
  have eF : dw w (Ff a b V α) z =
      (∑ c, ∑ e, dw w (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z) +
        dw w (Bco b V α) z := by
    rw [Ff_eq, dw_add (hsum.contDiffAt hzn) ((Bco_smooth hT hc hV α).contDiffAt hzn),
      dw_sum _ (fun c _ => (ContDiffOn.sum fun e _ => hprod c e).contDiffAt hzn)]
    congr 1
    exact Finset.sum_congr rfl fun c _ => dw_sum _ (fun e _ => (hprod c e).contDiffAt hzn) w
  have eA : ∀ c e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (dw w (V α))) z =
      Aco a V c e z * dw w (pd (eb c) (pd (eb e) (V α))) z := by
    intro c e
    rw [dw_pd_pd hT (hV α) _ _ w hzT]; rfl
  have hterm : ∀ c e, |dw w (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z -
      Aco a V c e z * dw w (pd (eb c) (pd (eb e) (V α))) z| ≤
        2 ^ (2 * (s' + 1)) * (Ca * (1 + L') * (1 + S)) := by
    intro c e
    refine (dw_coef_pdpd_sub_le hT (hAs c e) (hWs c e) hzT hCa0 hL'0 hlow'
      (fun k hk => hCa V hV z hz hlow k (by omega) c e) α
      (fun k _ => nD_pd_pd_le ((hV α).contDiffAt hzn) c e k) hn w).trans ?_
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ (2 * (s' + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : 0 ≤ Ca * (1 + L') * (1 + S) := by positivity
    exact mul_le_mul_of_nonneg_right h2 h3
  have hB : |dw w (Bco b V α) z| ≤ Cb * (1 + S) :=
    (abs_dw_le_nD w _ z).trans (hCb V hV z hz hlow n (by omega) α)
  have key : dw w (Ff a b V α) z -
      ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (dw w (V α))) z =
      (∑ c, ∑ e, (dw w (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z -
        Aco a V c e z * dw w (pd (eb c) (pd (eb e) (V α))) z)) + dw w (Bco b V α) z := by
    rw [eF]
    simp only [eA, Finset.sum_sub_distrib]
    ring
  rw [key]
  calc |(∑ c, ∑ e, (dw w (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z -
          Aco a V c e z * dw w (pd (eb c) (pd (eb e) (V α))) z)) + dw w (Bco b V α) z|
      ≤ (∑ c, ∑ e, |dw w (fun y => Aco a V c e y * pd (eb c) (pd (eb e) (V α)) y) z -
          Aco a V c e z * dw w (pd (eb c) (pd (eb e) (V α))) z|) + |dw w (Bco b V α) z| := by
        refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
        exact (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ _c : Fin d, ∑ _e : Fin d, 2 ^ (2 * (s' + 1)) * (Ca * (1 + L') * (1 + S))) +
          Cb * (1 + S) :=
        add_le_add (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun e _ => hterm c e) hB
    _ = ((d : ℝ) * d * (2 ^ (2 * (s' + 1)) * (Ca * (1 + L'))) + Cb) * (1 + S) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **The pointwise difference bound** (for the `L²` estimate): the difference of the operator at
two tuples, minus the principal part of the difference with the coefficient of the first tuple. -/
theorem Fdiff_pt {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : CoefOK T a b) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V W : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      (∀ β, ContDiffOn ℝ ∞ (W β) T) → ∀ z ∈ K, ∑ β, Sd 2 (V β) z ≤ L →
      ∑ β, Sd 2 (W β) z ≤ L → ∀ α,
      |Ff a b V α z - Ff a b W α z -
        ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z| ≤
        C * ∑ β, (|V β z - W β z| + ∑ c, |pd (eb c) (fun y => V β y - W β y) z|) := by
  obtain ⟨Ca, hCa0, hCa⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ c e, ∀ z ∈ K, ∀ U U' : Fin N → ℝ,
      (∀ β, |U β| ≤ L) → (∀ β, |U' β| ≤ L) →
      |a z U c e - a z U' c e| ≤ C * ∑ β, |U β - U' β| := by
    choose C hC0 hC using fun p : Fin d × Fin d =>
      lip_comp hT hK hKT (Ψ := fun z U => a z U p.1 p.2) (hc.1 p.1 p.2) L
    refine ⟨∑ p, C p, Finset.sum_nonneg fun p _ => hC0 p,
      fun c e z hz U U' hU hU' => (hC (c, e) z hz U U' hU hU').trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun p _ => hC0 p) (Finset.mem_univ (c, e)))
      (Finset.sum_nonneg fun β _ => abs_nonneg _)
  obtain ⟨Cb, hCb0, hCb⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ α, ∀ z ∈ K,
      ∀ U U' : Fin N ⊕ (Fin N × Fin d) → ℝ, (∀ ι, |U ι| ≤ L) → (∀ ι, |U' ι| ≤ L) →
      |bP b α z U - bP b α z U'| ≤ C * ∑ ι, |U ι - U' ι| := by
    choose C hC0 hC using fun α : Fin N => lip_comp hT hK hKT (bP_smooth hc α) L
    refine ⟨∑ α, C α, Finset.sum_nonneg fun α _ => hC0 α,
      fun α z hz U U' hU hU' => (hC α z hz U U' hU hU').trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun α _ => hC0 α) (Finset.mem_univ α))
      (Finset.sum_nonneg fun β _ => abs_nonneg _)
  set L' := |L| with hL'
  have hL'0 : 0 ≤ L' := abs_nonneg L
  refine ⟨(d : ℝ) * d * Ca * L' + Cb, by positivity, ?_⟩
  intro V W hV hW z hz hVl hWl α
  have hzT := hKT hz
  have hzn := hT.mem_nhds hzT
  have hVz : ∀ β, |V β z| ≤ L := fun β => (abs_le_SdV 2 V z β).trans hVl
  have hWz : ∀ β, |W β z| ≤ L := fun β => (abs_le_SdV 2 W z β).trans hWl
  have hVD : ∀ ι, |VD V ι z| ≤ L := fun ι => (abs_VD_le 2 (by norm_num) ι).trans hVl
  have hWD : ∀ ι, |VD W ι z| ≤ L := fun ι => (abs_VD_le 2 (by norm_num) ι).trans hWl
  have hW2 : ∀ c e, |pd (eb c) (pd (eb e) (W α)) z| ≤ L' := fun c e =>
    (abs_pdpd_le ((hW α).contDiffAt hzn) c e).trans
      ((nD_le_SdV le_rfl W z α).trans (hWl.trans (le_abs_self L)))
  have hdd : ∀ c e, pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z =
      pd (eb c) (pd (eb e) (V α)) z - pd (eb c) (pd (eb e) (W α)) z :=
    fun c e => pdpd_sub hT (hV α) (hW α) hzT _ _
  have hd1 : ∀ β c, pd (eb c) (fun y => V β y - W β y) z =
      pd (eb c) (V β) z - pd (eb c) (W β) z := fun β c =>
    pd_sub (((hV β).contDiffAt hzn).differentiableAt (by simp))
      (((hW β).contDiffAt hzn).differentiableAt (by simp)) _
  have ebV : bP b α z (fun ι => VD V ι z) =
      b z (fun β => V β z) (fun β c => pd (eb c) (V β) z) α := rfl
  have ebW : bP b α z (fun ι => VD W ι z) =
      b z (fun β => W β z) (fun β c => pd (eb c) (W β) z) α := rfl
  have key : Ff a b V α z - Ff a b W α z -
      ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z =
      (∑ c, ∑ e, (a z (fun β => V β z) c e - a z (fun β => W β z) c e) *
        pd (eb c) (pd (eb e) (W α)) z) +
        (bP b α z (fun ι => VD V ι z) - bP b α z (fun ι => VD W ι z)) := by
    rw [Ff_eq_pd, Ff_eq_pd, ebV, ebW]
    simp only [hdd, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [key]
  set X := ∑ β, (|V β z - W β z| + ∑ c, |pd (eb c) (fun y => V β y - W β y) z|) with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun β _ =>
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun c _ => abs_nonneg _)
  have hD0 : ∑ β, |V β z - W β z| ≤ X := Finset.sum_le_sum fun β _ =>
    le_add_of_nonneg_right (Finset.sum_nonneg fun c _ => abs_nonneg _)
  have hVDX : ∑ ι, |VD V ι z - VD W ι z| = X := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hX, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hd1]; rfl
  have h1 : |∑ c, ∑ e, (a z (fun β => V β z) c e - a z (fun β => W β z) c e) *
      pd (eb c) (pd (eb e) (W α)) z| ≤ (d : ℝ) * d * Ca * L' * X := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c, |∑ e, (a z (fun β => V β z) c e - a z (fun β => W β z) c e) *
          pd (eb c) (pd (eb e) (W α)) z|
        ≤ ∑ _c : Fin d, ∑ _e : Fin d, Ca * X * L' := by
          refine Finset.sum_le_sum fun c _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun e _ => ?_)
          rw [abs_mul]
          refine mul_le_mul ?_ (hW2 c e) (abs_nonneg _) (by positivity)
          exact (hCa c e z hz _ _ hVz hWz).trans (mul_le_mul_of_nonneg_left hD0 hCa0)
      _ = (d : ℝ) * d * Ca * L' * X := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h2 : |bP b α z (fun ι => VD V ι z) - bP b α z (fun ι => VD W ι z)| ≤ Cb * X := by
    refine (hCb α z hz _ _ hVD hWD).trans (le_of_eq ?_)
    rw [hVDX]
  calc |(∑ c, ∑ e, (a z (fun β => V β z) c e - a z (fun β => W β z) c e) *
          pd (eb c) (pd (eb e) (W α)) z) +
        (bP b α z (fun ι => VD V ι z) - bP b α z (fun ι => VD W ι z))|
      ≤ (d : ℝ) * d * Ca * L' * X + Cb * X := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ = ((d : ℝ) * d * Ca * L' + Cb) * X := by ring

/-- `Fdiff_pt` with the first derivatives of the difference measured by `nD 1`. -/
theorem Fdiff_pt_nD {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : CoefOK T a b) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V W : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      (∀ β, ContDiffOn ℝ ∞ (W β) T) → ∀ z ∈ K, ∑ β, Sd 2 (V β) z ≤ L →
      ∑ β, Sd 2 (W β) z ≤ L → ∀ α,
      |Ff a b V α z - Ff a b W α z -
        ∑ c, ∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z| ≤
        C * ∑ β, (|V β z - W β z| + nD 1 (fun y => V β y - W β y) z) := by
  obtain ⟨C, hC0, hC⟩ := Fdiff_pt hT hK hKT hc L
  refine ⟨C * (1 + d), by positivity, fun V W hV hW z hz hVl hWl α => ?_⟩
  refine (hC V W hV hW z hz hVl hWl α).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  have h1 : ∑ c, |pd (eb c) (fun y => V β y - W β y) z| ≤
      d * nD 1 (fun y => V β y - W β y) z := by
    calc ∑ c, |pd (eb c) (fun y => V β y - W β y) z| ≤
          ∑ _c : Fin d, nD 1 (fun y => V β y - W β y) z :=
          Finset.sum_le_sum fun c _ => abs_pd_eb_le c _ z
      _ = d * nD 1 (fun y => V β y - W β y) z := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := nD_nonneg 1 (fun y => V β y - W β y) z
  have h3 := abs_nonneg (V β z - W β z)
  have h4 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- The full pointwise difference bound. -/
theorem Fdiff_full {T K : Set (Rn d)} (hT : IsOpen T) (hK : IsCompact K) (hKT : K ⊆ T)
    (hc : CoefOK T a b) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ V W : Fin N → Rn d → ℝ, (∀ β, ContDiffOn ℝ ∞ (V β) T) →
      (∀ β, ContDiffOn ℝ ∞ (W β) T) → ∀ z ∈ K, ∑ β, Sd 2 (V β) z ≤ L →
      ∑ β, Sd 2 (W β) z ≤ L → ∀ α,
      |Ff a b V α z - Ff a b W α z| ≤ C * ∑ β, Sd 2 (fun y => V β y - W β y) z := by
  obtain ⟨C1, hC10, hC1⟩ := Fdiff_pt hT hK hKT hc L
  obtain ⟨Ba, hBa0, hBa⟩ := coef_bd hK hKT hc L
  refine ⟨C1 * (1 + d) + d * d * Ba, by positivity, ?_⟩
  intro V W hV hW z hz hVl hWl α
  have hzT := hKT hz
  have hzn := hT.mem_nhds hzT
  set D : Fin N → Rn d → ℝ := fun β y => V β y - W β y with hDdef
  have hDs : ∀ β, ContDiffAt ℝ ∞ (D β) z := fun β => ((hV β).sub (hW β)).contDiffAt hzn
  set S2 := ∑ β, Sd 2 (D β) z with hS2
  have hS20 : 0 ≤ S2 := SdV_nonneg _ D z
  have hX : ∑ β, (|V β z - W β z| + ∑ c, |pd (eb c) (fun y => V β y - W β y) z|) ≤
      (1 + d) * S2 := by
    rw [hS2, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    have h0 : |V β z - W β z| ≤ Sd 2 (D β) z := by
      have := nD_le_Sd (show 0 ≤ 2 by norm_num) (D β) z
      rwa [nD_zero] at this
    have h1 : ∑ c, |pd (eb c) (fun y => V β y - W β y) z| ≤ d * Sd 2 (D β) z := by
      calc ∑ c, |pd (eb c) (fun y => V β y - W β y) z| ≤ ∑ _c : Fin d, Sd 2 (D β) z :=
            Finset.sum_le_sum fun c _ => (abs_pd_eb_le c (D β) z).trans
              (nD_le_Sd (show 1 ≤ 2 by norm_num) (D β) z)
        _ = d * Sd 2 (D β) z := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith
  have hVz : ∀ β, |V β z| ≤ L := fun β => (abs_le_SdV 2 V z β).trans hVl
  have hP : |∑ c, ∑ e, a z (fun β => V β z) c e *
      pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z| ≤ d * d * Ba * S2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c, |∑ e, a z (fun β => V β z) c e * pd (eb c) (pd (eb e) (D α)) z|
        ≤ ∑ _c : Fin d, ∑ _e : Fin d, Ba * S2 := by
          refine Finset.sum_le_sum fun c _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun e _ => ?_)
          rw [abs_mul]
          refine mul_le_mul (hBa z hz _ hVz c e) ?_ (abs_nonneg _) hBa0
          exact (abs_pdpd_le (hDs α) c e).trans (nD_le_SdV le_rfl D z α)
      _ = d * d * Ba * S2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h1 := hC1 V W hV hW z hz hVl hWl α
  calc |Ff a b V α z - Ff a b W α z|
      ≤ |Ff a b V α z - Ff a b W α z - ∑ c, ∑ e, a z (fun β => V β z) c e *
          pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z| +
        |∑ c, ∑ e, a z (fun β => V β z) c e *
          pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z| := by
        have := abs_add_le (Ff a b V α z - Ff a b W α z - ∑ c, ∑ e, a z (fun β => V β z) c e *
          pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z) (∑ c, ∑ e, a z (fun β => V β z) c e *
          pd (eb c) (pd (eb e) (fun y => V α y - W α y)) z)
        rwa [sub_add_cancel] at this
    _ ≤ C1 * ((1 + d) * S2) + d * d * Ba * S2 :=
        add_le_add (h1.trans (mul_le_mul_of_nonneg_left hX hC10)) hP
    _ = (C1 * (1 + d) + d * d * Ba) * S2 := by ring

end Op

end B1
end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
