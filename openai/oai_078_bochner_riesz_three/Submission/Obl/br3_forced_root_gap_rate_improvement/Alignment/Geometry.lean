import Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment.Entropy
import Submission.Obl.br3_forced_root_gap_rate_improvement.StripIntersection
import Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.Cells

/-!
# Geometric lists of the alignment lemma

In local coordinates (the smaller endpoint depth subtracted), endpoint apertures have
depths `(0, e)`, assigned caps depths `(j, l)` with `j ≤ e ≤ l`, and the isotropic cells
have side `ε^j`.  From the cap upper bound of the atom set and the literal memberships we
derive the counts used by `alignment_gap_of_counts`:

* two misaligned normal strips (angle at least `ε^d`) meet in an isotropic cap of depth
  `e - d - log(6K)/ℓ`;
* the atoms of one cap of depths `(j, l)` meet at most `7⁴` cells of side `ε^j`;
* the atoms whose cell meets an aperture lie in the aperture's cap of depths `(0, j)`
  enlarged by the fixed factor `K + 2`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment

open Submission.Lib.BR3Transport (InRectangle)

/-- Two-column cap membership: velocity and position lie in the rectangles of frame `r`,
centers `z, w`, tangent half-width `B` and normal half-width `A`. -/
def InCap (r z w : ℂ) (B A : ℝ) (v x : ℂ) : Prop :=
  InRectangle v z r B A ∧ InRectangle x w r B A

open Classical in
/-- **Cap upper bound** of a finite atom set. -/
def CapBound {X : Type*} (S : Finset X) (V P : X → ℂ) (ε γ G err : ℝ) : Prop :=
  ∀ (r z w : ℂ) (b' a' : ℝ), ‖r‖ = 1 → 0 ≤ b' → b' ≤ a' →
    ((S.filter fun t => InCap r z w (ε ^ b') (ε ^ a') (V t) (P t)).card : ℝ) ≤
      ε ^ (-(G - ((1 + γ) * b' + (1 - γ) * a') + err))

theorem norm_le_of_inRectangle {v z r : ℂ} {B A : ℝ} (hr : ‖r‖ = 1)
    (h : InRectangle v z r B A) : ‖v - z‖ ≤ B + A := by
  have h1 : ‖v - z‖ = ‖(v - z) * r‖ := by rw [norm_mul, hr, mul_one]
  rw [h1]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h.1 h.2)

theorem inRectangle_one_of_norm_le {v z : ℂ} {B : ℝ} (h : ‖v - z‖ ≤ B) :
    InRectangle v z 1 B B := by
  constructor
  · rw [mul_one]; exact (Complex.abs_re_le_norm _).trans h
  · rw [mul_one]; exact (Complex.abs_im_le_norm _).trans h

/-- The rpow form of a fixed factor: `ε^(a - log c / ℓ) = c ε^a`. -/
theorem rpow_sub_log_div {ε a c : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) :
    ε ^ (a - Real.log c / Real.log (1 / ε)) = c * ε ^ a := by
  have hℓ : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
  have hlogε : Real.log ε < 0 := Real.log_neg hε hε1
  rw [Real.rpow_sub hε, hℓ]
  have : ε ^ (Real.log c / -Real.log ε) = c⁻¹ := by
    rw [Real.rpow_def_of_pos hε]
    have : Real.log ε * (Real.log c / -Real.log ε) = -Real.log c := by
      rw [div_neg, mul_neg, mul_div_assoc', mul_comm, mul_div_assoc, div_self hlogε.ne,
        mul_one]
    rw [this, Real.exp_neg, Real.exp_log hc]
  rw [this]
  field_simp

/-! ## Misaligned intersections -/

/-- Two points in two normal strips of separated frames, in both columns, lie in a common
isotropic cap of half-width `6 K ε^(a-d)` around either of them. -/
theorem inCap_one_of_two_strips {ε a d K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hd : 0 ≤ d)
    (hK : 0 ≤ K) {r₁ r₂ z₁ z₂ w₁ w₂ v v' x x' : ℂ} (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : ε ^ d ≤ |(r₂ / r₁).im|)
    (hv₁ : |((v - z₁) * r₁).im| ≤ K * ε ^ a) (hv'₁ : |((v' - z₁) * r₁).im| ≤ K * ε ^ a)
    (hv₂ : |((v - z₂) * r₂).im| ≤ K * ε ^ a) (hv'₂ : |((v' - z₂) * r₂).im| ≤ K * ε ^ a)
    (hx₁ : |((x - w₁) * r₁).im| ≤ K * ε ^ a) (hx'₁ : |((x' - w₁) * r₁).im| ≤ K * ε ^ a)
    (hx₂ : |((x - w₂) * r₂).im| ≤ K * ε ^ a) (hx'₂ : |((x' - w₂) * r₂).im| ≤ K * ε ^ a) :
    InCap 1 v x (6 * K * ε ^ (a - d)) (6 * K * ε ^ (a - d)) v' x' := by
  have hv := normal_strips_difference_bound hε hε1 hd hK hr₁ hr₂ hangle hv'₁ hv₁ hv'₂ hv₂
  have hx := normal_strips_difference_bound hε hε1 hd hK hr₁ hr₂ hangle hx'₁ hx₁ hx'₂ hx₂
  exact ⟨inRectangle_one_of_norm_le hv, inRectangle_one_of_norm_le hx⟩

open Classical in
/-- **Misaligned fiber count.** A set of atoms in two separated normal strips (both
columns, normal half-width `K ε^e`) has at most `(6K)² ε^-(G - 2(e - d) + err)` elements. -/
theorem card_two_strips_le {X : Type*} {S F : Finset X} {V P : X → ℂ} {ε γ G err e d K : ℝ}
    (hcap : CapBound S V P ε γ G err) (hε : 0 < ε) (hε1 : ε < 1) (hd : 0 ≤ d)
    (hK : 1 ≤ 6 * K) (hdepth : Real.log (6 * K) / Real.log (1 / ε) ≤ e - d)
    (hFS : F ⊆ S) {r₁ r₂ z₁ z₂ w₁ w₂ : ℂ} (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : ε ^ d ≤ |(r₂ / r₁).im|)
    (hstrips : ∀ t ∈ F, |((V t - z₁) * r₁).im| ≤ K * ε ^ e ∧
      |((V t - z₂) * r₂).im| ≤ K * ε ^ e ∧ |((P t - w₁) * r₁).im| ≤ K * ε ^ e ∧
      |((P t - w₂) * r₂).im| ≤ K * ε ^ e) :
    (F.card : ℝ) ≤ (6 * K) ^ 2 * ε ^ (-(G - 2 * (e - d) + err)) := by
  rcases F.eq_empty_or_nonempty with hF | ⟨t₀, ht₀⟩
  · rw [hF, Finset.card_empty, Nat.cast_zero]
    positivity
  set δ := e - d - Real.log (6 * K) / Real.log (1 / ε) with hδ
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith
  have hεδ : ε ^ δ = 6 * K * ε ^ (e - d) := by
    rw [hδ, rpow_sub_log_div hε hε1 (by linarith)]
  have hsub : F ⊆ S.filter fun t => InCap 1 (V t₀) (P t₀) (ε ^ δ) (ε ^ δ) (V t) (P t) := by
    intro t ht
    rw [Finset.mem_filter]
    refine ⟨hFS ht, ?_⟩
    rw [hεδ]
    obtain ⟨a1, a2, a3, a4⟩ := hstrips t₀ ht₀
    obtain ⟨b1, b2, b3, b4⟩ := hstrips t ht
    exact inCap_one_of_two_strips hε hε1.le hd (by linarith) hr₁ hr₂ hangle a1 b1 a2 b2 a3 b3 a4 b4
  have hcount := hcap 1 (V t₀) (P t₀) δ δ (by simp) hδ0 le_rfl
  have hw : (1 + γ) * δ + (1 - γ) * δ = 2 * δ := by ring
  rw [hw] at hcount
  have hpow : ε ^ (-(G - 2 * δ + err)) = (6 * K) ^ 2 * ε ^ (-(G - 2 * (e - d) + err)) := by
    have h1 : -(G - 2 * δ + err) = -(G - 2 * (e - d) + err) -
        2 * (Real.log (6 * K) / Real.log (1 / ε)) := by rw [hδ]; ring
    rw [h1, show -(G - 2 * (e - d) + err) - 2 * (Real.log (6 * K) / Real.log (1 / ε)) =
      (-(G - 2 * (e - d) + err) - Real.log (6 * K) / Real.log (1 / ε)) -
        Real.log (6 * K) / Real.log (1 / ε) by ring,
      rpow_sub_log_div hε hε1 (by linarith), rpow_sub_log_div hε hε1 (by linarith)]
    ring
  calc (F.card : ℝ) ≤ _ := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := hcount
    _ = _ := hpow

/-! ## Covering an enlarged tangent width -/

/-- Shifting the center along the tangent direction of a unit frame. -/
theorem shift_center_mul {v z r : ℂ} (hr : ‖r‖ = 1) (k : ℝ) :
    (v - (z + (k : ℂ) * (starRingEnd ℂ) r)) * r = (v - z) * r - k := by
  have hrr : (starRingEnd ℂ) r * r = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr]
    simp
  have : (v - (z + (k : ℂ) * (starRingEnd ℂ) r)) * r =
      (v - z) * r - (k : ℂ) * ((starRingEnd ℂ) r * r) := by ring
  rw [this, hrr, mul_one]

open Classical in
/-- **Tangent covering.** A cap of tangent half-width `M ≥ 1` (an integer) and normal depth
`a'` is covered by `(2M+1)²` caps of depths `(0, a')`. -/
theorem card_tangent_cover_le {X : Type*} {S : Finset X} {V P : X → ℂ} {ε γ G err : ℝ}
    (hcap : CapBound S V P ε γ G err) (M : ℕ) {a' : ℝ} (ha' : 0 ≤ a')
    {r z w : ℂ} (hr : ‖r‖ = 1) :
    ((S.filter fun t => InCap r z w (M : ℝ) (ε ^ a') (V t) (P t)).card : ℝ) ≤
      ((2 * M + 1) ^ 2 : ℕ) * ε ^ (-(G - (1 - γ) * a' + err)) := by
  set grid := (Finset.Icc (-(M : ℤ)) M) ×ˢ (Finset.Icc (-(M : ℤ)) M) with hgrid
  have hgridcard : grid.card = (2 * M + 1) ^ 2 := by
    rw [hgrid, Finset.card_product, Int.card_Icc]
    have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
    rw [this]; ring
  let sub (k : ℤ × ℤ) := S.filter fun t => InCap r (z + ((k.1 : ℝ) : ℂ) * (starRingEnd ℂ) r)
    (w + ((k.2 : ℝ) : ℂ) * (starRingEnd ℂ) r) (ε ^ (0 : ℝ)) (ε ^ a') (V t) (P t)
  have hround : ∀ τ : ℝ, |τ| ≤ M → ∃ k : ℤ, k ∈ Finset.Icc (-(M : ℤ)) M ∧ |τ - k| ≤ 1 := by
    intro τ hτ
    refine ⟨round τ, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have h1 := abs_sub_round τ
      rw [abs_le] at hτ
      have h2 : ((round τ : ℤ) : ℝ) ≤ M + 1 / 2 := by
        have := abs_le.mp ((abs_sub_comm _ _).trans_le h1)
        linarith [this.2]
      have h3 : -(M : ℝ) - 1 / 2 ≤ ((round τ : ℤ) : ℝ) := by
        have := abs_le.mp ((abs_sub_comm _ _).trans_le h1)
        linarith [this.1]
      constructor
      · have : (-(M : ℤ) : ℝ) - 1 < ((round τ : ℤ) : ℝ) := by push_cast; linarith
        have h4 : -(M : ℤ) - 1 < round τ := by exact_mod_cast this
        omega
      · have : ((round τ : ℤ) : ℝ) < (M : ℝ) + 1 := by linarith
        have h4 : round τ < (M : ℤ) + 1 := by exact_mod_cast this
        omega
    · exact (abs_sub_round τ).trans (by norm_num)
  have hcover : (S.filter fun t => InCap r z w (M : ℝ) (ε ^ a') (V t) (P t)) ⊆
      grid.biUnion sub := by
    intro t ht
    obtain ⟨htS, ⟨hv1, hv2⟩, ⟨hx1, hx2⟩⟩ := Finset.mem_filter.mp ht
    obtain ⟨kv, hkv, hkv'⟩ := hround _ hv1
    obtain ⟨kx, hkx, hkx'⟩ := hround _ hx1
    rw [Finset.mem_biUnion]
    refine ⟨(kv, kx), Finset.mem_product.mpr ⟨hkv, hkx⟩, Finset.mem_filter.mpr ⟨htS, ?_, ?_⟩⟩
    · refine ⟨?_, ?_⟩
      · rw [shift_center_mul hr, Real.rpow_zero, Complex.sub_re, Complex.ofReal_re]
        exact hkv'
      · rw [shift_center_mul hr, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hv2
    · refine ⟨?_, ?_⟩
      · rw [shift_center_mul hr, Real.rpow_zero, Complex.sub_re, Complex.ofReal_re]
        exact hkx'
      · rw [shift_center_mul hr, Complex.sub_im, Complex.ofReal_im, sub_zero]
        exact hx2
  have hsubcount : ∀ k ∈ grid, ((sub k).card : ℝ) ≤ ε ^ (-(G - (1 - γ) * a' + err)) := by
    intro k _
    have h := hcap r (z + ((k.1 : ℝ) : ℂ) * (starRingEnd ℂ) r)
      (w + ((k.2 : ℝ) : ℂ) * (starRingEnd ℂ) r) 0 a' hr le_rfl ha'
    have hw : (1 + γ) * 0 + (1 - γ) * a' = (1 - γ) * a' := by ring
    rw [hw] at h
    exact h
  calc ((S.filter fun t => InCap r z w (M : ℝ) (ε ^ a') (V t) (P t)).card : ℝ)
      ≤ ((grid.biUnion sub).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ k ∈ grid, ((sub k).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ grid, ε ^ (-(G - (1 - γ) * a' + err)) := Finset.sum_le_sum hsubcount
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hgridcard]

/-! ## Isotropic cells -/

/-- The grid cell of mesh `h` of a complex number. -/
noncomputable def cellC (h : ℝ) (v : ℂ) : ℤ × ℤ := (⌊v.re / h⌋, ⌊v.im / h⌋)

/-- The two-column cell of mesh `h`. -/
noncomputable def cellKeyC (h : ℝ) (v x : ℂ) : (ℤ × ℤ) × (ℤ × ℤ) := (cellC h v, cellC h x)

theorem cellC_close {h : ℝ} (hh : 0 < h) {v z : ℂ} (hvz : ‖v - z‖ ≤ 2 * h) :
    |(cellC h v).1 - (cellC h z).1| ≤ 2 ∧ |(cellC h v).2 - (cellC h z).2| ≤ 2 := by
  have hre : |v.re / h - z.re / h| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hvz
  have him : |v.im / h - z.im / h| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hvz
  have h1 := Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.abs_floor_sub_le
    (N := 2) hre (by norm_num)
  have h2 := Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.abs_floor_sub_le
    (N := 2) him (by norm_num)
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Points of a cap of depths `(j, l)`, `j ≤ l`, have cells within `2` of the cell of its
centers, at mesh `ε^j`. -/
theorem cellKeyC_mem_closeKeys {ε j l : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hjl : j ≤ l)
    {r z w v x : ℂ} (hr : ‖r‖ = 1) (hcap : InCap r z w (ε ^ j) (ε ^ l) v x) :
    cellKeyC (ε ^ j) v x ∈
      Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.closeKeys 2
        (cellKeyC (ε ^ j) z w) := by
  have hh : 0 < ε ^ j := Real.rpow_pos_of_pos hε _
  have hlj : ε ^ l ≤ ε ^ j := Real.rpow_le_rpow_of_exponent_ge hε hε1 hjl
  have hv := norm_le_of_inRectangle hr hcap.1
  have hx := norm_le_of_inRectangle hr hcap.2
  obtain ⟨a1, a2⟩ := cellC_close hh (show ‖v - z‖ ≤ 2 * ε ^ j by linarith)
  obtain ⟨b1, b2⟩ := cellC_close hh (show ‖x - w‖ ≤ 2 * ε ^ j by linarith)
  rw [Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.mem_closeKeys]
  exact ⟨⟨a1, a2⟩, b1, b2⟩

/-- Two points with the same cell of mesh `h` are within `2h`. -/
theorem norm_sub_lt_of_cellC_eq {h : ℝ} (hh : 0 < h) {v v' : ℂ} (hc : cellC h v = cellC h v') :
    ‖v - v'‖ ≤ 2 * h := by
  have h1 : ⌊v.re / h⌋ = ⌊v'.re / h⌋ := congrArg Prod.fst hc
  have h2 : ⌊v.im / h⌋ = ⌊v'.im / h⌋ := congrArg Prod.snd hc
  have hre : |v.re - v'.re| ≤ h := by
    have a := Int.floor_le (v.re / h); have b := Int.lt_floor_add_one (v.re / h)
    have c := Int.floor_le (v'.re / h); have d := Int.lt_floor_add_one (v'.re / h)
    rw [h1] at a b
    have : |v.re / h - v'.re / h| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rwa [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, one_mul] at this
  have him : |v.im - v'.im| ≤ h := by
    have a := Int.floor_le (v.im / h); have b := Int.lt_floor_add_one (v.im / h)
    have c := Int.floor_le (v'.im / h); have d := Int.lt_floor_add_one (v'.im / h)
    rw [h2] at a b
    have : |v.im / h - v'.im / h| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rwa [← sub_div, abs_div, abs_of_pos hh, div_le_iff₀ hh, one_mul] at this
  calc ‖v - v'‖ ≤ |(v - v').re| + |(v - v').im| := Complex.norm_le_abs_re_add_abs_im _
    _ = |v.re - v'.re| + |v.im - v'.im| := by rw [Complex.sub_re, Complex.sub_im]
    _ ≤ 2 * h := by linarith

/-- Enlarging both half-widths keeps cap membership. -/
theorem InCap.mono {r z w v x : ℂ} {B A B' A' : ℝ} (h : InCap r z w B A v x)
    (hB : B ≤ B') (hA : A ≤ A') : InCap r z w B' A' v x :=
  ⟨⟨h.1.1.trans hB, h.1.2.trans hA⟩, ⟨h.2.1.trans hB, h.2.2.trans hA⟩⟩

/-- A point within `δ` of a cap point lies in the cap enlarged by `δ` in both widths. -/
theorem InCap.enlarge {r z w v x v' x' : ℂ} {B A δ : ℝ} (hr : ‖r‖ = 1)
    (h : InCap r z w B A v' x') (hv : ‖v - v'‖ ≤ δ) (hx : ‖x - x'‖ ≤ δ) :
    InCap r z w (B + δ) (A + δ) v x := by
  have key : ∀ (u u' c : ℂ), ‖u - u'‖ ≤ δ → InRectangle u' c r B A →
      InRectangle u c r (B + δ) (A + δ) := by
    intro u u' c hu hin
    have hid : (u - c) * r = (u' - c) * r + (u - u') * r := by ring
    have hn : ‖(u - u') * r‖ ≤ δ := by rw [norm_mul, hr, mul_one]; exact hu
    constructor
    · rw [hid, Complex.add_re]
      exact (abs_add_le _ _).trans (add_le_add hin.1 ((Complex.abs_re_le_norm _).trans hn))
    · rw [hid, Complex.add_im]
      exact (abs_add_le _ _).trans (add_le_add hin.2 ((Complex.abs_im_le_norm _).trans hn))
  exact ⟨key _ _ _ hv h.1, key _ _ _ hx h.2⟩

/-! ## Natural-number counts from real bounds -/

theorem nat_floor_count {n : ℕ} {c : ℝ} (hn : (n : ℝ) ≤ c) (hn1 : 1 ≤ n) :
    n ≤ ⌊c⌋₊ ∧ 0 < ⌊c⌋₊ ∧ Real.log ⌊c⌋₊ ≤ Real.log c := by
  have hc : 1 ≤ c := le_trans (by exact_mod_cast hn1) hn
  have h1 : n ≤ ⌊c⌋₊ := Nat.le_floor hn
  refine ⟨h1, lt_of_lt_of_le hn1 h1, ?_⟩
  apply Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le hn1 h1)) (Nat.floor_le (by linarith))

theorem log_rpow_neg {ε x : ℝ} (hε : 0 < ε) :
    Real.log (ε ^ (-x)) = x * Real.log (1 / ε) := by
  rw [Real.log_rpow hε, one_div, Real.log_inv]
  ring

/-! ## The alignment lemma from geometry -/

section Assembly

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

variable {Ω X Y A : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] [Nonempty X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [Nonempty Y]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

/-- **Lemma 11.3 from geometry** (local coordinates: endpoint apertures of depths
`(0, e)` enlarged by `K`, assigned caps of depths `(j, l)` with `j ≤ e ≤ l ≤ e + h + η`,
misalignment angle at least `ε^d`, cells of side `ε^j`). The inputs are the cap upper
bound of the atom set, the literal memberships, the count of assigned caps and the two
entropy bounds of the score comparison. -/
theorem alignment_gap_of_geometry (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hpsum : ∑ ω, p ω = 1)
    (atom : Ω → X) (aperture : Ω → Y) (S : Finset X) (V P : X → ℂ) (assign : X → A)
    (frameD zD wD : Y → ℂ) (frameE zE wE : A → ℂ)
    {ε γ e j l h η g δ d K N Nall errT errTD errE errCap : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 ≤ γ) (hγ : γ < 1)
    (hj : 0 ≤ j) (hje : j ≤ e) (hel : e ≤ l) (hshape : l ≤ e + h + η) (hd : 0 ≤ d)
    (hK : 1 ≤ K)
    (hdepthI : Real.log (6 * K) / Real.log (1 / ε) ≤ e - d)
    (hdepthU : Real.log (K + 2) / Real.log (1 / ε) ≤ j)
    (hN : 0 < N) (hNall : 0 < Nall)
    (hT : Real.log N / Real.log (1 / ε) - δ - errT ≤
      entropy (tableMeasure p) atom / Real.log (1 / ε))
    (hTD : g - (1 - γ) * e - 2 * δ - errTD ≤
      conditional (tableMeasure p) atom aperture / Real.log (1 / ε))
    (sE : Finset A) {nE : ℕ} (hnE : 0 < nE) (hsE : ∀ ω, 0 < p ω → assign (atom ω) ∈ sE)
    (hsEcard : sE.card ≤ nE)
    (hlogE : Real.log nE ≤ (Real.log Nall / Real.log (1 / ε) - g +
      ((1 + γ) * j + (1 - γ) * l) + errE) * Real.log (1 / ε))
    (hcap : CapBound S V P ε γ g errCap) (hS : ∀ ω, 0 < p ω → atom ω ∈ S)
    (hframeD : ∀ y, ‖frameD y‖ = 1) (hframeE : ∀ a, ‖frameE a‖ = 1)
    (hD : ∀ ω, 0 < p ω → InCap (frameD (aperture ω)) (zD (aperture ω)) (wD (aperture ω))
      K (K * ε ^ e) (V (atom ω)) (P (atom ω)))
    (hE : ∀ t ∈ S, InCap (frameE (assign t)) (zE (assign t)) (wE (assign t))
      (ε ^ j) (ε ^ l) (V t) (P t))
    (hmis : ∀ ω, 0 < p ω →
      ε ^ d ≤ |(frameE (assign (atom ω)) / frameD (aperture ω)).im|) :
    2 * γ * (e - j) ≤ Real.log (Nall / N) / Real.log (1 / ε) + 3 * δ + (errT + errE) +
      (2 * d + errCap + 2 * Real.log (6 * K) / Real.log (1 / ε)) +
      (errCap + Real.log (((2 * (⌈K⌉₊ + 2) + 1) ^ 2 : ℕ) * (K + 2)) / Real.log (1 / ε) +
        errTD + Real.log (1 : ℕ) / Real.log (1 / ε)) +
      Real.log (625 : ℕ) / Real.log (1 / ε) + (1 - γ) * (h + η) := by
  classical
  set ℓ := Real.log (1 / ε) with hℓdef
  have hℓ : 0 < ℓ := by
    rw [hℓdef, one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε hε1)
  have hεle : ε ≤ 1 := hε1.le
  -- a positive sample
  obtain ⟨ω₀, -, hω₀⟩ : ∃ ω ∈ Finset.univ, 0 < p ω := by
    by_contra hcon
    push Not at hcon
    have : (∑ ω, p ω) ≤ 0 := Finset.sum_nonpos (fun ω hω => hcon ω hω)
    linarith
  -- (I) misaligned intersections
  let listI : Y × A → Finset X := fun ya => S.filter fun t =>
    InCap (frameD ya.1) (zD ya.1) (wD ya.1) K (K * ε ^ e) (V t) (P t) ∧ assign t = ya.2 ∧
      ε ^ d ≤ |(frameE ya.2 / frameD ya.1).im|
  set cI := (6 * K) ^ 2 * ε ^ (-(g - 2 * (e - d) + errCap)) with hcI
  have hcardI : ∀ ya, ((listI ya).card : ℝ) ≤ cI := by
    rintro ⟨y, a⟩
    by_cases hang : ε ^ d ≤ |(frameE a / frameD y).im|
    · apply card_two_strips_le hcap hε hε1 hd (by linarith) hdepthI
        (Finset.filter_subset _ _) (hframeD y) (hframeE a) hang
      intro t ht
      obtain ⟨htS, hDt, hat, -⟩ := Finset.mem_filter.mp ht
      have hEt := hE t htS
      rw [hat] at hEt
      have hle : ε ^ l ≤ K * ε ^ e := by
        have h1 : ε ^ l ≤ ε ^ e := Real.rpow_le_rpow_of_exponent_ge hε hεle hel
        nlinarith [Real.rpow_pos_of_pos hε e]
      exact ⟨hDt.1.2, hEt.1.2.trans hle, hDt.2.2, hEt.2.2.trans hle⟩
    · have : listI (y, a) = ∅ := by
        apply Finset.filter_false_of_mem
        intro t _ ht
        exact hang ht.2.2
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
  have hmemI : ∀ ω, 0 < p ω → atom ω ∈ listI (aperture ω, assign (atom ω)) := by
    intro ω hω
    exact Finset.mem_filter.mpr ⟨hS ω hω, hD ω hω, rfl, hmis ω hω⟩
  have hI1 : 1 ≤ (listI (aperture ω₀, assign (atom ω₀))).card :=
    Finset.card_pos.mpr ⟨_, hmemI ω₀ hω₀⟩
  obtain ⟨-, hnI, hlogI'⟩ := nat_floor_count (hcardI _) hI1
  have hlogI : Real.log ⌊cI⌋₊ ≤ (g - 2 * e + (2 * d + errCap + 2 * Real.log (6 * K) / ℓ)) * ℓ := by
    refine hlogI'.trans (le_of_eq ?_)
    rw [hcI, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hε _).ne', log_rpow_neg hε,
      Real.log_pow]
    field_simp
    ring
  -- (EM) cells of an assigned cap
  let cellK : X → (ℤ × ℤ) × (ℤ × ℤ) := fun t => cellKeyC (ε ^ j) (V t) (P t)
  let Mset := Finset.univ.image cellK
  let cell : X → Mset := fun t => ⟨cellK t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  have : Nonempty Mset := ⟨cell (Classical.arbitrary X)⟩
  let listEM : A → Finset Mset := fun a => Finset.univ.filter fun k =>
    k.1 ∈ Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.closeKeys 2
      (cellKeyC (ε ^ j) (zE a) (wE a))
  have hEMcard : ∀ a, (listEM a).card ≤ 625 := by
    intro a
    have h1 : (listEM a).card ≤ (Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.closeKeys
        2 (cellKeyC (ε ^ j) (zE a) (wE a))).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro k hk; exact (Finset.mem_filter.mp hk).2
      · intro k _ k' _ hkk; exact Subtype.ext hkk
    rw [Submission.Obl.br3_forced_root_gap_rate_improvement.RootCut.card_closeKeys] at h1
    simpa using h1
  have hmemEM : ∀ ω, 0 < p ω → cell (atom ω) ∈ listEM (assign (atom ω)) := by
    intro ω hω
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, cellKeyC_mem_closeKeys hε hεle (hje.trans hel)
      (hframeE _) (hE _ (hS ω hω))⟩
  -- (K) the coarsened aperture is the aperture itself
  -- (U) atoms of the cells meeting an aperture
  set c := Real.log (K + 2) / ℓ with hc
  let listU : Y → Finset X := fun y => S.filter fun t =>
    InCap (frameD y) (zD y) (wD y) ((⌈K⌉₊ + 2 : ℕ) : ℝ) (ε ^ (j - c)) (V t) (P t)
  set cU := (((2 * (⌈K⌉₊ + 2) + 1) ^ 2 : ℕ) : ℝ) * (K + 2) * ε ^ (-(g - (1 - γ) * j + errCap)) with hcU
  have hεjc : ε ^ (j - c) = (K + 2) * ε ^ j := by
    rw [hc, rpow_sub_log_div hε hε1 (by linarith)]
  have hcardU : ∀ y, ((listU y).card : ℝ) ≤ cU := by
    intro y
    have h1 := card_tangent_cover_le hcap (⌈K⌉₊ + 2) (a' := j - c) (by linarith) (hframeD y)
      (z := zD y) (w := wD y)
    refine h1.trans ?_
    rw [hcU, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 : ε ^ (-(g - (1 - γ) * (j - c) + errCap)) =
        ε ^ (-(1 - γ) * c) * ε ^ (-(g - (1 - γ) * j + errCap)) := by
      rw [← Real.rpow_add hε]; congr 1; ring
    have h3 : ε ^ (-(1 - γ) * c) ≤ K + 2 := by
      have hc0 : 0 ≤ c := by
        rw [hc]; exact div_nonneg (Real.log_nonneg (by linarith)) hℓ.le
      have h4 : ε ^ (-(1 - γ) * c) ≤ ε ^ (-c) :=
        Real.rpow_le_rpow_of_exponent_ge hε hεle (by nlinarith)
      have h5 : ε ^ (-c) = K + 2 := by
        have := rpow_sub_log_div hε hε1 (a := 0) (show (0 : ℝ) < K + 2 by linarith)
        rw [Real.rpow_zero, mul_one, zero_sub] at this
        rw [hc]; exact this
      linarith
    rw [h2]
    exact mul_le_mul_of_nonneg_right h3 (Real.rpow_pos_of_pos hε _).le
  have hmemU : ∀ ω ω', 0 < p ω → 0 < p ω' → cell (atom ω') = cell (atom ω) →
      atom ω ∈ listU (aperture ω') := by
    intro ω ω' hω hω' hcell
    rw [Finset.mem_filter]
    refine ⟨hS ω hω, ?_⟩
    have hkey : cellK (atom ω) = cellK (atom ω') := (congrArg Subtype.val hcell).symm
    have hh : 0 < ε ^ j := Real.rpow_pos_of_pos hε _
    have hv := norm_sub_lt_of_cellC_eq hh (congrArg Prod.fst hkey)
    have hx := norm_sub_lt_of_cellC_eq hh (congrArg Prod.snd hkey)
    have henl := (hD ω' hω').enlarge (hframeD _) hv hx
    apply henl.mono
    · have h1 : ε ^ j ≤ 1 := Real.rpow_le_one hε.le hεle hj
      have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
      push_cast; linarith
    · rw [hεjc]
      have h1 : ε ^ e ≤ ε ^ j := Real.rpow_le_rpow_of_exponent_ge hε hεle hje
      nlinarith
  have hU1 : 1 ≤ (listU (aperture ω₀)).card :=
    Finset.card_pos.mpr ⟨_, hmemU ω₀ ω₀ hω₀ hω₀ rfl⟩
  obtain ⟨-, hnU, hlogU'⟩ := nat_floor_count (hcardU _) hU1
  have hlogU : Real.log ⌊cU⌋₊ ≤ (g - (1 - γ) * j +
      (errCap + Real.log (((2 * (⌈K⌉₊ + 2) + 1) ^ 2 : ℕ) * (K + 2)) / ℓ)) * ℓ := by
    refine hlogU'.trans (le_of_eq ?_)
    rw [hcU, Real.log_mul (by positivity) (Real.rpow_pos_of_pos hε _).ne', log_rpow_neg hε,
      ← hℓdef]
    field_simp
    ring
  -- assembly
  have h := alignment_gap_of_counts p hp hpsum atom aperture assign cell aperture
    (ℓ := ℓ) (e := e) (j := j) (l := l) (h := h) (η := η) (g := g) (δ := δ) (N := N)
    (Nall := Nall) (errT := errT) (errTD := errTD) (errE := errE)
    (errI := 2 * d + errCap + 2 * Real.log (6 * K) / ℓ)
    (errU := errCap + Real.log (((2 * (⌈K⌉₊ + 2) + 1) ^ 2 : ℕ) * (K + 2)) / ℓ)
    hℓ hγ hshape hN hNall hT hTD sE hnE hsE hsEcard hlogE
    listI hnI hmemI (fun ya => Nat.le_floor (hcardI ya)) hlogI
    listEM (by norm_num : 0 < 625) hmemEM hEMcard
    (fun y => {y}) one_pos (fun ω _ => Finset.mem_singleton_self _)
    (fun _ => (Finset.card_singleton _).le)
    listU hnU hmemU (fun y => Nat.le_floor (hcardU y)) hlogU
  simpa [add_assoc] using h

end Assembly

end Submission.Obl.br3_forced_root_gap_rate_improvement.Alignment
