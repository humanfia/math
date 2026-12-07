import Mathlib

/-!
# Applying the planar Ren–Wang estimate to a uniform separated configuration

`RWHyp` is the frozen Ren–Wang hypothesis of `o022`.  `rw_apply` applies it to a
finite `ρ`-separated point set `P ⊆ [-1,1]²`, tags `B` with `ρ`-separated slopes
`a b ∈ [-1,1]`, and for each point `x` a set `F x ⊆ B` of exactly `m` tags, under
normalized Frostman bounds with loss `C ρ^(-κ)`, `ρ^κ #B ≤ C m`, and with every tag's
incidences covered by at most `M` intercepts to vertical error `ρ`.  The conclusion is
`ρ^(-χ+α) ≤ M`.

Proof: points `x ↦ x/4`, tubes `(a b, c/4)` for an intercept witness `c`, RW at scale
`ρ/4` with output loss `α/2`; the union of tubes has at most `#B * M` elements.
-/

namespace Submission.Obl.br3_weighted_projection_of_ren_wang

/-- The plane. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- The frozen Ren–Wang hypothesis of `o022`. -/
def RWHyp : Prop :=
  ∀ s d α : ℝ, 0 < s → s ≤ 1 → 0 < d → d ≤ 2 → 0 < α → ∃ η₀ ρ₀ c : ℝ, 0 < η₀ ∧ 0 < ρ₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty → (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) → (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ d * P.card) → ∀ (M : ℝ) (T : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2))), (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧ (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧ (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧ (∀ (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ), ρ ≤ r → r ≤ 1 → (((T x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤ ρ ^ (-η₀) * r ^ s * (T x).card) ∧ (∀ l ∈ T x, |x 1 - l 0 * x 0 - l 1| ≤ ρ)) → c * ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) * M ≤ ((P.biUnion T).card : ℝ)

theorem abs_sub_apply_le_dist (x y : Pt) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  have := PiLp.dist_apply_le x y i
  rwa [Real.dist_eq] at this

/-- Small powers of a small `ρ` beat any fixed positive constant. -/
theorem eventually_rpow_le {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ ρ₃ : ℝ, 0 < ρ₃ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₃ → ρ ^ ε ≤ c := by
  refine ⟨c ^ ε⁻¹, Real.rpow_pos_of_pos hc _, fun ρ hρ hρ₃ => ?_⟩
  have h := Real.rpow_lt_rpow hρ.le hρ₃ hε
  rw [Real.rpow_inv_rpow hc.le hε.ne'] at h
  exact h.le

/-- Negative powers of a small `ρ` exceed any fixed constant. -/
theorem eventually_le_rpow_neg {ε K : ℝ} (hε : 0 < ε) :
    ∃ ρ₃ : ℝ, 0 < ρ₃ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₃ → K ≤ ρ ^ (-ε) := by
  obtain ⟨ρ₃, hρ₃, h⟩ := eventually_rpow_le hε (inv_pos.mpr (lt_max_of_lt_right one_pos :
    (0 : ℝ) < max K 1))
  refine ⟨ρ₃, hρ₃, fun ρ hρ hρρ => ?_⟩
  have h1 := h ρ hρ hρρ
  have hpos : 0 < ρ ^ ε := Real.rpow_pos_of_pos hρ ε
  rw [Real.rpow_neg hρ.le]
  have hK : max K 1 ≤ (ρ ^ ε)⁻¹ := by
    rw [le_inv_comm₀ (lt_max_of_lt_right one_pos) hpos]
    exact h1
  exact (le_max_left _ _).trans hK

theorem smul_quarter_smul (x : Pt) : (4 : ℝ) • ((4 : ℝ)⁻¹ • x) = x := by
  rw [smul_smul]; norm_num

theorem quarter_smul_smul (x : Pt) : (4 : ℝ)⁻¹ • ((4 : ℝ) • x) = x := by
  rw [smul_smul]; norm_num

theorem quarter_injective : Function.Injective (fun x : Pt => (4 : ℝ)⁻¹ • x) := by
  intro x y hxy
  have := congrArg (fun z : Pt => (4 : ℝ) • z) hxy
  simpa only [smul_quarter_smul] using this

theorem dist_quarter (x y : Pt) :
    dist ((4 : ℝ)⁻¹ • x) ((4 : ℝ)⁻¹ • y) = dist x y / 4 := by
  rw [dist_smul₀]; norm_num; ring

/-- `(4r)^d ≤ 16 r^d` for `0 ≤ d ≤ 2`. -/
theorem four_mul_rpow_le {r d : ℝ} (hr : 0 ≤ r) (hd2 : d ≤ 2) :
    (4 * r) ^ d ≤ 16 * r ^ d := by
  rw [Real.mul_rpow (by norm_num) hr]
  have h1 : (4 : ℝ) ^ d ≤ 4 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
  have h16 : (4 : ℝ) ^ (2 : ℝ) = 16 := by norm_num
  have h2 : 0 ≤ r ^ d := Real.rpow_nonneg hr d
  rw [h16] at h1
  exact mul_le_mul_of_nonneg_right h1 h2

/-- Rescaled point counts. -/
theorem card_filter_quarter_le (P : Finset Pt) (z : Pt) (r : ℝ) :
    ((P.image (fun x => (4 : ℝ)⁻¹ • x)).filter (fun y => dist y z ≤ r)).card ≤
      (P.filter (fun x => dist x ((4 : ℝ) • z) ≤ 4 * r)).card := by
  rw [Finset.filter_image]
  refine Finset.card_image_le.trans (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, ?_⟩
  have h := dist_quarter x ((4 : ℝ) • z)
  rw [quarter_smul_smul] at h
  have := hx.2
  linarith

/-- The point Frostman bound survives the rescaling to `ρ/4`, with a constant `16(C+1)`. -/
theorem quarter_point_frostman {ρ κ C d : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hρ1 : ρ ≤ 1)
    (hC : 0 < C) (hd : 0 < d) (hd2 : d ≤ 2) {P : Finset Pt}
    (hPfr : ∀ (z : Pt) (r : ℝ), ρ ≤ r → r ≤ 1 →
      ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * ρ ^ (-κ) * r ^ d * P.card)
    (z : Pt) (r : ℝ) (hr : ρ / 4 ≤ r) :
    (((P.image (fun x => (4 : ℝ)⁻¹ • x)).filter (fun y => dist y z ≤ r)).card : ℝ) ≤
      16 * (C + 1) * ρ ^ (-κ) * r ^ d * P.card := by
  have hcard : (((P.image (fun x => (4 : ℝ)⁻¹ • x)).filter (fun y => dist y z ≤ r)).card : ℝ) ≤
      (P.filter (fun x => dist x ((4 : ℝ) • z) ≤ 4 * r)).card := by
    exact_mod_cast card_filter_quarter_le P z r
  refine hcard.trans ?_
  have hr0 : 0 < r := by linarith
  have h4r := four_mul_rpow_le hr0.le hd2
  have hPc : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hrd : 0 ≤ r ^ d := Real.rpow_nonneg hr0.le d
  have hκ1 : 1 ≤ ρ ^ (-κ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith)
  by_cases h4 : 4 * r ≤ 1
  · have h1 := hPfr ((4 : ℝ) • z) (4 * r) (by linarith) h4
    have h2 : C * ρ ^ (-κ) * (4 * r) ^ d * P.card ≤ C * ρ ^ (-κ) * (16 * r ^ d) * P.card := by
      gcongr
    have h3 : C * ρ ^ (-κ) * (16 * r ^ d) * P.card ≤ 16 * (C + 1) * ρ ^ (-κ) * r ^ d * P.card := by
      have h0 : 0 ≤ ρ ^ (-κ) * r ^ d * P.card := by positivity
      have : C * ρ ^ (-κ) * (16 * r ^ d) * P.card = 16 * C * (ρ ^ (-κ) * r ^ d * P.card) := by
        ring
      rw [this]
      have : 16 * (C + 1) * ρ ^ (-κ) * r ^ d * P.card =
          16 * (C + 1) * (ρ ^ (-κ) * r ^ d * P.card) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) h0
    linarith
  · push Not at h4
    have h1 : (1 : ℝ) ≤ (4 * r) ^ d := Real.one_le_rpow h4.le hd.le
    have h2 : ((P.filter (fun x => dist x ((4 : ℝ) • z) ≤ 4 * r)).card : ℝ) ≤ P.card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h3 : (P.card : ℝ) ≤ 16 * r ^ d * P.card := by
      have : (1 : ℝ) ≤ 16 * r ^ d := h1.trans h4r
      have := mul_le_mul_of_nonneg_right this hPc
      linarith
    have h5 : 16 * r ^ d * P.card ≤ 16 * (C + 1) * ρ ^ (-κ) * r ^ d * P.card := by
      have h0 : 0 ≤ 16 * r ^ d * P.card := by positivity
      have hC1 : 1 ≤ (C + 1) * ρ ^ (-κ) := by
        have := mul_le_mul (show 1 ≤ C + 1 by linarith) hκ1 zero_le_one (by linarith)
        linarith
      have := mul_le_mul_of_nonneg_left hC1 h0
      have e : 16 * (C + 1) * ρ ^ (-κ) * r ^ d * P.card =
          16 * r ^ d * P.card * ((C + 1) * ρ ^ (-κ)) := by ring
      rw [e]; linarith
    linarith

/-- `(max r ρ)^s ≤ 4 r^s` for `ρ ≤ 4r` and `0 < s ≤ 1`. -/
theorem max_rpow_le_four {r ρ s : ℝ} (hr : ρ / 4 ≤ r) (hρ : 0 < ρ) (hs : 0 < s) (hs1 : s ≤ 1) :
    (max r ρ) ^ s ≤ 4 * r ^ s := by
  have hr0 : 0 < r := by linarith
  have h1 : max r ρ ≤ 4 * r := max_le (by linarith) (by linarith)
  calc (max r ρ) ^ s ≤ (4 * r) ^ s :=
        Real.rpow_le_rpow (le_max_of_le_right hρ.le) h1 hs.le
    _ = 4 ^ s * r ^ s := Real.mul_rpow (by norm_num) hr0.le
    _ ≤ 4 * r ^ s := by
        have h2 : (4 : ℝ) ^ s ≤ 4 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1
        rw [Real.rpow_one] at h2
        exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hr0.le s)

/-- The comparison of losses used for both Frostman conditions. -/
theorem loss_le {ρ κ η₀ C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hκη : κ ≤ η₀ / 4) (hη₀ : 0 < η₀)
    (hA : 16 * (C + 1) ≤ ρ ^ (-(η₀ / 2))) :
    16 * (C + 1) * ρ ^ (-κ) ≤ (ρ / 4) ^ (-η₀) := by
  have h2 : ρ ^ (-κ) ≤ ρ ^ (-(η₀ / 2)) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
  have h3 : ρ ^ (-(η₀ / 2)) * ρ ^ (-(η₀ / 2)) = ρ ^ (-η₀) := by
    rw [← Real.rpow_add hρ]; ring_nf
  have h4 : ρ ^ (-η₀) ≤ (ρ / 4) ^ (-η₀) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  calc 16 * (C + 1) * ρ ^ (-κ) ≤ ρ ^ (-(η₀ / 2)) * ρ ^ (-(η₀ / 2)) :=
        mul_le_mul hA h2 (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hρ.le _)
    _ = ρ ^ (-η₀) := h3
    _ ≤ (ρ / 4) ^ (-η₀) := h4

/-- The final exponent bookkeeping. -/
theorem final_bound {ρ κ α χ c₀ C M : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hC : 0 < C)
    (hκα : κ ≤ α / 4)
    (hkey : c₀ * (ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2)) * ρ ^ κ ≤ C * M)
    (hB : ρ ^ (α / 4) ≤ c₀ / (4 : ℝ) ^ (-χ + α / 2) / C) :
    ρ ^ (-χ + α) ≤ M := by
  set e : ℝ := -χ + α / 2 with he
  have hsplit : ρ ^ (-χ + α) = ρ ^ e * ρ ^ κ * ρ ^ (α / 2 - κ) := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]; congr 1; rw [he]; ring
  have hsmall : ρ ^ (α / 2 - κ) ≤ c₀ / 4 ^ e / C := by
    have h1 : ρ ^ (α / 2 - κ) ≤ ρ ^ (α / 4) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1 (by linarith)
    exact h1.trans hB
  rw [hsplit]
  have hCM : c₀ * (ρ ^ e / 4 ^ e) * ρ ^ κ / C ≤ M := by
    rw [div_le_iff₀ hC]; linarith
  have hρe : 0 ≤ ρ ^ e * ρ ^ κ := by positivity
  calc ρ ^ e * ρ ^ κ * ρ ^ (α / 2 - κ) ≤ ρ ^ e * ρ ^ κ * (c₀ / 4 ^ e / C) :=
        mul_le_mul_of_nonneg_left hsmall hρe
    _ = c₀ * (ρ ^ e / 4 ^ e) * ρ ^ κ / C := by ring
    _ ≤ M := hCM

theorem rw_apply (hRW : RWHyp) (d s α : ℝ) (hd : 0 < d) (hd2 : d ≤ 2) (hs : 0 < s)
    (hs1 : s ≤ 1) (hα : 0 < α) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ C : ℝ, 0 < C → ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₂ →
    ∀ (P : Finset Pt) (B : Finset ℕ) (a : ℕ → ℝ) (F : Pt → Finset ℕ) (m M : ℕ),
      P.Nonempty →
      (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
      (∀ b ∈ B, |a b| ≤ 1) →
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ρ ≤ |a b - a b'|) →
      (∀ (z : Pt) (r : ℝ), ρ ≤ r → r ≤ 1 →
        ((P.filter (fun x => dist x z ≤ r)).card : ℝ) ≤ C * ρ ^ (-κ) * r ^ d * P.card) →
      (∀ x ∈ P, F x ⊆ B ∧ (F x).card = m) →
      (∀ x ∈ P, ∀ t r : ℝ, ρ ≤ r → r ≤ 1 →
        (((F x).filter (fun b => |a b - t| ≤ r)).card : ℝ) ≤ C * ρ ^ (-κ) * r ^ s * m) →
      0 < m →
      ρ ^ κ * (B.card : ℝ) ≤ C * m →
      (∀ b ∈ B, ∃ S : Finset ℝ, S.card ≤ M ∧
        ∀ x ∈ P, b ∈ F x → ∃ c ∈ S, |x 1 - a b * x 0 - c| ≤ ρ) →
      ρ ^ (-(min 1 (min d ((d + s) / 2))) + α) ≤ (M : ℝ) := by
  obtain ⟨η₀, ρ₀, c₀, hη₀, hρ₀, hc₀, hRW'⟩ := hRW s d (α / 2) hs hs1 hd hd2 (by positivity)
  obtain ⟨χ, hχ⟩ : ∃ χ : ℝ, χ = min 1 (min d ((d + s) / 2)) := ⟨_, rfl⟩
  rw [← hχ] at hRW'
  rw [← hχ]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = min (η₀ / 4) (α / 4) := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκ]; positivity
  have hκη : κ ≤ η₀ / 4 := hκ ▸ min_le_left _ _
  have hκα : κ ≤ α / 4 := hκ ▸ min_le_right _ _
  refine ⟨κ, hκpos, fun C hC => ?_⟩
  have h4e : 0 < (4 : ℝ) ^ (-χ + α / 2) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨ρa, hρa, hA⟩ := eventually_le_rpow_neg (K := 16 * (C + 1)) (show 0 < η₀ / 2 by
    positivity)
  obtain ⟨ρb, hρb, hB⟩ := eventually_rpow_le (show 0 < α / 4 by positivity)
    (show 0 < c₀ / (4 : ℝ) ^ (-χ + α / 2) / C by positivity)
  refine ⟨min (min ρ₀ ρa) (min ρb (1 / 2)), by positivity, ?_⟩
  intro ρ hρ hρ₂ P B a F m M hPne hPbd hPsep hab hasep hPfr hF hFfr hm hBm hS
  have hρ₀' : ρ < ρ₀ := hρ₂.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρa' : ρ < ρa := hρ₂.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρb' : ρ < ρb := hρ₂.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρh : ρ < 1 / 2 := hρ₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hρ1 : ρ ≤ 1 := by linarith
  have hloss := loss_le hρ hρ1 hκη hη₀ (hA ρ hρ hρa')
  -- intercept sets and witnesses
  choose! S hScard hSwit using hS
  have hw : ∀ x ∈ P, ∀ b ∈ F x, ∃ c, c ∈ S b ∧ |x 1 - a b * x 0 - c| ≤ ρ := by
    intro x hx b hb
    obtain ⟨c, hc, hc'⟩ := hSwit b ((hF x hx).1 hb) x hx hb
    exact ⟨c, hc, hc'⟩
  choose! w hwS hwinc using hw
  -- the rescaled configuration
  obtain ⟨tube, htube⟩ : ∃ tube : Pt → ℕ → Pt, tube = fun x b => !₂[a b, w x b / 4] :=
    ⟨_, rfl⟩
  have htube0 : ∀ x b, tube x b 0 = a b := by intro x b; simp [htube]
  have htube1 : ∀ x b, tube x b 1 = w x b / 4 := by intro x b; simp [htube]
  obtain ⟨T, hT⟩ : ∃ T : Pt → Finset Pt,
      T = fun y => (F ((4 : ℝ) • y)).image (tube ((4 : ℝ) • y)) := ⟨_, rfl⟩
  have hTx : ∀ x : Pt, T ((4 : ℝ)⁻¹ • x) = (F x).image (tube x) := by
    intro x; rw [hT]; simp only [smul_quarter_smul]
  have hP'card : (P.image (fun x => (4 : ℝ)⁻¹ • x)).card = P.card :=
    Finset.card_image_of_injective _ quarter_injective
  have htube_inj : ∀ x ∈ P, Set.InjOn (tube x) (F x) := by
    intro x hx b hb b' hb' hbb
    by_contra hne
    have h1 := hasep b ((hF x hx).1 hb) b' ((hF x hx).1 hb') hne
    have h2 : a b = a b' := by
      have := congrArg (fun l : Pt => l 0) hbb
      simpa only [htube0] using this
    rw [h2, sub_self, abs_zero] at h1
    linarith
  have hTcard : ∀ x ∈ P, (T ((4 : ℝ)⁻¹ • x)).card = m := by
    intro x hx
    rw [hTx, Finset.card_image_of_injOn (htube_inj x hx)]
    exact (hF x hx).2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the fiber conditions of RW
  have hfiber : ∀ y ∈ P.image (fun x => (4 : ℝ)⁻¹ • x),
      (m : ℝ) ≤ ((T y).card : ℝ) ∧ ((T y).card : ℝ) ≤ 2 * (m : ℝ) ∧
      (∀ l ∈ T y, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
      (∀ l ∈ T y, ∀ l' ∈ T y, l ≠ l' → ρ / 4 ≤ dist l l') ∧
      (∀ (z : Pt) (r : ℝ), ρ / 4 ≤ r → r ≤ 1 →
        (((T y).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          (ρ / 4) ^ (-η₀) * r ^ s * (T y).card) ∧
      (∀ l ∈ T y, |y 1 - l 0 * y 0 - l 1| ≤ ρ / 4) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    refine ⟨by rw [hTcard x hx], by rw [hTcard x hx]; linarith, ?_, ?_, ?_, ?_⟩
    · intro l hl
      rw [hTx] at hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      have hbB := (hF x hx).1 hb
      rw [htube0, htube1]
      refine ⟨hab b hbB, ?_⟩
      have hwb := hwinc x hx b hb
      obtain ⟨h0, h1⟩ := hPbd x hx
      have hab' := hab b hbB
      have hprod : |a b * x 0| ≤ 1 := by
        rw [abs_mul]
        calc |a b| * |x 0| ≤ 1 * 1 := mul_le_mul hab' h0 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), div_le_one (by norm_num)]
      have h6 := abs_sub (x 1 - a b * x 0) (x 1 - a b * x 0 - w x b)
      have h5 : |x 1 - a b * x 0| ≤ 2 := (abs_sub _ _).trans (by linarith)
      rw [show x 1 - a b * x 0 - (x 1 - a b * x 0 - w x b) = w x b by ring] at h6
      linarith
    · intro l hl l' hl' hne
      rw [hTx] at hl hl'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hl'
      have hbb : b ≠ b' := fun h => hne (by rw [h])
      have h1 := hasep b ((hF x hx).1 hb) b' ((hF x hx).1 hb') hbb
      have h2 := abs_sub_apply_le_dist (tube x b) (tube x b') 0
      rw [htube0, htube0] at h2
      linarith
    · intro z r hr hr1
      have hsub : (T ((4 : ℝ)⁻¹ • x)).filter (fun l => dist l z ≤ r) ⊆
          ((F x).filter (fun b => |a b - z 0| ≤ max r ρ)).image (tube x) := by
        intro l hl
        rw [Finset.mem_filter, hTx] at hl
        obtain ⟨hl1, hlz⟩ := hl
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl1
        refine Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, ?_⟩, rfl⟩
        have h2 := abs_sub_apply_le_dist (tube x b) z 0
        rw [htube0] at h2
        exact (h2.trans hlz).trans (le_max_left _ _)
      have hcard : (((T ((4 : ℝ)⁻¹ • x)).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
          ((F x).filter (fun b => |a b - z 0| ≤ max r ρ)).card := by
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
      have hr0 : 0 < r := by linarith
      have hfr := hFfr x hx (z 0) (max r ρ) (le_max_right _ _) (max_le hr1 hρ1)
      have hms := max_rpow_le_four hr hρ hs hs1
      have hrs : 0 ≤ r ^ s := Real.rpow_nonneg hr0.le s
      have hκ0 : 0 ≤ ρ ^ (-κ) := Real.rpow_nonneg hρ.le _
      rw [hTcard x hx]
      have h1 : C * ρ ^ (-κ) * (max r ρ) ^ s * m ≤ C * ρ ^ (-κ) * (4 * r ^ s) * m := by
        gcongr
      have h2 : C * ρ ^ (-κ) * (4 * r ^ s) * m ≤ 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m := by
        have h0 : 0 ≤ ρ ^ (-κ) * r ^ s * m := by positivity
        have e1 : C * ρ ^ (-κ) * (4 * r ^ s) * m = 4 * C * (ρ ^ (-κ) * r ^ s * m) := by ring
        have e2 : 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m =
            16 * (C + 1) * (ρ ^ (-κ) * r ^ s * m) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right (by linarith) h0
      have h3 : 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m ≤ (ρ / 4) ^ (-η₀) * r ^ s * m := by
        have h0 : 0 ≤ r ^ s * m := by positivity
        have e1 : 16 * (C + 1) * ρ ^ (-κ) * r ^ s * m = 16 * (C + 1) * ρ ^ (-κ) * (r ^ s * m) := by
          ring
        have e2 : (ρ / 4) ^ (-η₀) * r ^ s * m = (ρ / 4) ^ (-η₀) * (r ^ s * m) := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right hloss h0
      linarith
    · intro l hl
      rw [hTx] at hl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hl
      rw [htube0, htube1]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have := hwinc x hx b hb
      rw [show (4 : ℝ)⁻¹ * x 1 - a b * ((4 : ℝ)⁻¹ * x 0) - w x b / 4 =
        (x 1 - a b * x 0 - w x b) / 4 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
  -- the point conditions of RW
  have hpt_bd : ∀ y ∈ P.image (fun x => (4 : ℝ)⁻¹ • x), |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨h0, h1⟩ := hPbd x hx
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]
    constructor <;> norm_num <;> linarith
  have hpt_sep : ∀ y ∈ P.image (fun x => (4 : ℝ)⁻¹ • x),
      ∀ y' ∈ P.image (fun x => (4 : ℝ)⁻¹ • x), y ≠ y' → ρ / 4 ≤ dist y y' := by
    intro y hy y' hy' hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy'
    have hxx : x ≠ x' := fun h => hne (by rw [h])
    rw [dist_quarter]
    have := hPsep x hx x' hx' hxx
    linarith
  have hpt_fr : ∀ (z : Pt) (r : ℝ), ρ / 4 ≤ r → r ≤ 1 →
      (((P.image (fun x => (4 : ℝ)⁻¹ • x)).filter (fun y => dist y z ≤ r)).card : ℝ) ≤
        (ρ / 4) ^ (-η₀) * r ^ d * (P.image (fun x => (4 : ℝ)⁻¹ • x)).card := by
    intro z r hr hr1
    have h1 := quarter_point_frostman hρ hκpos.le hρ1 hC hd hd2 hPfr z r hr
    rw [hP'card]
    have hr0 : 0 < r := by linarith
    have h0 : 0 ≤ r ^ d * P.card := by positivity
    have e1 : 16 * (C + 1) * ρ ^ (-κ) * r ^ d * P.card =
        16 * (C + 1) * ρ ^ (-κ) * (r ^ d * P.card) := by ring
    have e2 : (ρ / 4) ^ (-η₀) * r ^ d * P.card = (ρ / 4) ^ (-η₀) * (r ^ d * P.card) := by ring
    rw [e1] at h1
    rw [e2]
    exact h1.trans (mul_le_mul_of_nonneg_right hloss h0)
  have hRWapp := hRW' (ρ / 4) (by positivity) (by linarith) (P.image (fun x => (4 : ℝ)⁻¹ • x))
    (hPne.image _) hpt_bd hpt_sep hpt_fr (m : ℝ) T hfiber
  -- the union of tubes
  have hunion : (P.image (fun x => (4 : ℝ)⁻¹ • x)).biUnion T ⊆
      B.biUnion (fun b => (S b).image (fun c => !₂[a b, c / 4])) := by
    intro l hl
    obtain ⟨y, hy, hly⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [hTx] at hly
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hly
    refine Finset.mem_biUnion.mpr ⟨b, (hF x hx).1 hb, Finset.mem_image.mpr
      ⟨w x b, hwS x hx b hb, ?_⟩⟩
    rw [htube]
  have hunion_card : (((P.image (fun x => (4 : ℝ)⁻¹ • x)).biUnion T).card : ℝ) ≤
      B.card * M := by
    have h1 := (Finset.card_le_card hunion).trans Finset.card_biUnion_le
    have h2 : ∑ b ∈ B, ((S b).image (fun c => !₂[a b, c / 4])).card ≤ ∑ b ∈ B, M :=
      Finset.sum_le_sum fun b hb => Finset.card_image_le.trans (hScard b hb)
    rw [Finset.sum_const, smul_eq_mul] at h2
    exact_mod_cast h1.trans h2
  -- the final comparison
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmain : c₀ * (ρ / 4) ^ (-χ + α / 2) * m ≤ B.card * M := hRWapp.trans hunion_card
  have hρ4 : (ρ / 4) ^ (-χ + α / 2) = ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2) :=
    Real.div_rpow hρ.le (by norm_num) _
  have hρκ : 0 < ρ ^ κ := Real.rpow_pos_of_pos hρ κ
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hkey : c₀ * (ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2)) * ρ ^ κ ≤ C * M := by
    have h1 : c₀ * (ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2)) * m * ρ ^ κ ≤ B.card * M * ρ ^ κ := by
      rw [← hρ4]; exact mul_le_mul_of_nonneg_right hmain hρκ.le
    have h2 : (B.card : ℝ) * M * ρ ^ κ ≤ C * m * M := by
      have := mul_le_mul_of_nonneg_right hBm hM0
      linarith
    have h3 : c₀ * (ρ ^ (-χ + α / 2) / 4 ^ (-χ + α / 2)) * ρ ^ κ * m ≤ C * M * m := by
      linarith
    exact le_of_mul_le_mul_right h3 hm0'
  exact final_bound hρ hρ1 hC hκα hkey (hB ρ hρ hρb')

end Submission.Obl.br3_weighted_projection_of_ren_wang
