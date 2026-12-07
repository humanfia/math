import Mathlib

open RingHom Set Nat

-- True
/--
Let $X$ be the square $[0, 1] \times [0, 1]$, and let $f : X \to \mathbb{R}$ be continuous. If $\int_Y f(x, y) \, dx \, dy = 0$ for all squares $Y$ such that
\begin{itemize}
\item[(1)] $Y \subseteq X$,
\item[(2)] $Y$ has sides parallel to those of $X$,
\item[(3)] at least one of $Y$'s sides is contained in the boundary of $X$,
\end{itemize}
is it true that $f(x, y) = 0$ for all $x, y$?
-/
theorem putnam_1977_a6
(X : Set (ℝ × ℝ))
(hX : X = Set.prod (Icc 0 1) (Icc 0 1))
(room : (ℝ × ℝ) → ℝ)
(hroom : room = fun (a,b) ↦ min (min a (1 - a)) (min b (1 - b)))
: ((∀ f : (ℝ × ℝ) → ℝ, Continuous f → (∀ P ∈ X, ∫ x in (P.1 - room P)..(P.1 + room P), ∫ y in (P.2 - room P)..(P.2 + room P), f (x, y) = 0) → (∀ P ∈ X, f P = 0)) ↔ ((True) : Prop )) := by
  constructor
  · intro _
    trivial
  · intro _
    intro f hf hsq P hPX
    let F : ℝ → ℝ → ℝ := fun x y ↦ ∫ u in (0 : ℝ)..x, ∫ v in (0 : ℝ)..y, f (u, v)
    have hF_cont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) := by
      dsimp [F]
      fun_prop
    have hF_zero_left : ∀ y : ℝ, F 0 y = 0 := by
      intro y
      simp [F]
    have hF_zero_bot : ∀ x : ℝ, F x 0 = 0 := by
      intro x
      simp [F]
    have hbottom :
        ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → F (x + y) y = F x y := by
      intro x y hx hy hxy
      have hy1 : y ≤ 1 := by linarith
      let C : ℝ × ℝ := (x + y / 2, y / 2)
      have hCmem : C ∈ X := by
        rw [hX]
        constructor <;> dsimp [C] <;> constructor <;> linarith
      have hroomC : room C = y / 2 := by
        rw [hroom]
        dsimp [C]
        have h1 : y / 2 ≤ x + y / 2 := by linarith
        have h2 : y / 2 ≤ 1 - (x + y / 2) := by linarith
        have h3 : y / 2 ≤ 1 - y / 2 := by linarith
        have hleftmin : y / 2 ≤ min (x + y / 2) (1 - (x + y / 2)) := le_min h1 h2
        have hrightmin : min (y / 2) (1 - y / 2) = y / 2 := min_eq_left h3
        rw [hrightmin, min_eq_right hleftmin]
      have hsqC := hsq C hCmem
      have hsqC' :
          (∫ u in x..(x + y), ∫ v in (0 : ℝ)..y, f (u, v)) = 0 := by
        convert hsqC using 1 <;> simp [C, hroomC] <;> ring_nf
      have hcont_y : Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..y, f (u, v)) := by
        fun_prop
      have hdiff :
          F (x + y) y - F x y =
            ∫ u in x..(x + y), ∫ v in (0 : ℝ)..y, f (u, v) := by
        dsimp [F]
        exact intervalIntegral.integral_interval_sub_left
          (hcont_y.intervalIntegrable _ _) (hcont_y.intervalIntegrable _ _)
      have : F (x + y) y - F x y = 0 := by
        rw [hdiff, hsqC']
      linarith
    have hleft :
        ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → F x (x + y) = F x y := by
      intro x y hx hy hxy
      have hx1 : x ≤ 1 := by linarith
      let C : ℝ × ℝ := (x / 2, y + x / 2)
      have hCmem : C ∈ X := by
        rw [hX]
        constructor <;> dsimp [C] <;> constructor <;> linarith
      have hroomC : room C = x / 2 := by
        rw [hroom]
        dsimp [C]
        have h1 : x / 2 ≤ 1 - x / 2 := by linarith
        have h2 : x / 2 ≤ y + x / 2 := by linarith
        have h3 : x / 2 ≤ 1 - (y + x / 2) := by linarith
        have hrightmin : x / 2 ≤ min (y + x / 2) (1 - (y + x / 2)) := le_min h2 h3
        rw [min_eq_left h1, min_eq_left hrightmin]
      have hsqC := hsq C hCmem
      have hsqC' :
          (∫ u in (0 : ℝ)..x, ∫ v in y..(y + x), f (u, v)) = 0 := by
        simpa [C, hroomC, add_comm, add_left_comm, add_assoc] using hsqC
      have hsquare_eq :
          (∫ u in (0 : ℝ)..x, ∫ v in y..(y + x), f (u, v)) =
            F x (y + x) - F x y := by
        dsimp [F]
        rw [← intervalIntegral.integral_sub]
        · apply intervalIntegral.integral_congr
          intro u hu
          change (∫ v in y..(y + x), f (u, v)) =
            (∫ v in (0 : ℝ)..(y + x), f (u, v)) - ∫ v in (0 : ℝ)..y, f (u, v)
          rw [← intervalIntegral.integral_interval_sub_left]
          · exact (by fun_prop : Continuous (fun v : ℝ ↦ f (u, v))).intervalIntegrable _ _
          · exact (by fun_prop : Continuous (fun v : ℝ ↦ f (u, v))).intervalIntegrable _ _
        · exact (by fun_prop :
            Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..(y + x), f (u, v))).intervalIntegrable _ _
        · exact (by fun_prop :
            Continuous (fun u : ℝ ↦ ∫ v in (0 : ℝ)..y, f (u, v))).intervalIntegrable _ _
      have : F x (y + x) - F x y = 0 := by
        rw [← hsquare_eq, hsqC']
      have hthis : F x (y + x) = F x y := sub_eq_zero.mp this
      simpa [add_comm] using hthis
    have hnat :
        ∀ D p q : ℕ, D ≠ 0 → p ≤ D → q ≤ D →
          F ((p : ℝ) / (D : ℝ)) ((q : ℝ) / (D : ℝ)) = 0 := by
      intro D
      let Q : ℕ → Prop := fun n ↦
        ∀ p q : ℕ, p + q = n → D ≠ 0 → p ≤ D → q ≤ D →
          F ((p : ℝ) / (D : ℝ)) ((q : ℝ) / (D : ℝ)) = 0
      have hQ : ∀ n : ℕ, Q n := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro p q hpq hD hpD hqD
          by_cases hp0 : p = 0
          · subst p
            simp [hF_zero_left]
          · by_cases hq0 : q = 0
            · subst q
              simp [hF_zero_bot]
            · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
              have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
              have hDposR : (0 : ℝ) < (D : ℝ) := by
                exact_mod_cast Nat.pos_of_ne_zero hD
              by_cases hpqle : p ≤ q
              · have hsum_lt : p + (q - p) < n := by
                  omega
                have hq_sub_le : q - p ≤ D := by omega
                have hprev := ih (p + (q - p)) hsum_lt p (q - p) rfl hD hpD hq_sub_le
                have hsum_eq :
                    (p : ℝ) / (D : ℝ) + ((q - p : ℕ) : ℝ) / (D : ℝ) =
                      (q : ℝ) / (D : ℝ) := by
                  have hsub : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := by
                    exact_mod_cast (Nat.sub_eq_iff_eq_add hpqle).2 (Nat.sub_add_cancel hpqle).symm
                  rw [hsub]
                  field_simp [ne_of_gt hDposR]
                  ring
                have hle_one :
                    (p : ℝ) / (D : ℝ) + ((q - p : ℕ) : ℝ) / (D : ℝ) ≤ 1 := by
                  rw [hsum_eq]
                  have hqDR : (q : ℝ) ≤ (D : ℝ) := by exact_mod_cast hqD
                  have hdiv := div_le_div_of_nonneg_right hqDR (le_of_lt hDposR)
                  simpa [div_self (ne_of_gt hDposR)] using hdiv
                have hrel := hleft ((p : ℝ) / (D : ℝ)) (((q - p : ℕ) : ℝ) / (D : ℝ))
                  (by positivity) (by positivity) hle_one
                have hrel' :
                    F ((p : ℝ) / (D : ℝ)) ((q : ℝ) / (D : ℝ)) =
                      F ((p : ℝ) / (D : ℝ)) (((q - p : ℕ) : ℝ) / (D : ℝ)) := by
                  simpa [hsum_eq] using hrel
                rw [hrel', hprev]
              · have hqple : q ≤ p := le_of_not_ge hpqle
                have hsum_lt : (p - q) + q < n := by
                  omega
                have hp_sub_le : p - q ≤ D := by omega
                have hprev := ih ((p - q) + q) hsum_lt (p - q) q rfl hD hp_sub_le hqD
                have hsum_eq :
                    ((p - q : ℕ) : ℝ) / (D : ℝ) + (q : ℝ) / (D : ℝ) =
                      (p : ℝ) / (D : ℝ) := by
                  have hsub : ((p - q : ℕ) : ℝ) = (p : ℝ) - (q : ℝ) := by
                    exact_mod_cast (Nat.sub_eq_iff_eq_add hqple).2 (Nat.sub_add_cancel hqple).symm
                  rw [hsub]
                  field_simp [ne_of_gt hDposR]
                  ring
                have hle_one :
                    ((p - q : ℕ) : ℝ) / (D : ℝ) + (q : ℝ) / (D : ℝ) ≤ 1 := by
                  rw [hsum_eq]
                  have hpDR : (p : ℝ) ≤ (D : ℝ) := by exact_mod_cast hpD
                  have hdiv := div_le_div_of_nonneg_right hpDR (le_of_lt hDposR)
                  simpa [div_self (ne_of_gt hDposR)] using hdiv
                have hrel := hbottom (((p - q : ℕ) : ℝ) / (D : ℝ)) ((q : ℝ) / (D : ℝ))
                  (by positivity) (by positivity) hle_one
                have hrel' :
                    F ((p : ℝ) / (D : ℝ)) ((q : ℝ) / (D : ℝ)) =
                      F (((p - q : ℕ) : ℝ) / (D : ℝ)) ((q : ℝ) / (D : ℝ)) := by
                  simpa [hsum_eq] using hrel
                rw [hrel', hprev]
      intro p q hD hpD hqD
      exact hQ (p + q) p q rfl hD hpD hqD
    have hrat :
        ∀ a b : ℚ, 0 ≤ (a : ℝ) → (a : ℝ) ≤ 1 →
          0 ≤ (b : ℝ) → (b : ℝ) ≤ 1 → F (a : ℝ) (b : ℝ) = 0 := by
      intro a b ha0 ha1 hb0 hb1
      let D : ℕ := a.den * b.den
      let p : ℕ := a.num.natAbs * b.den
      let q : ℕ := b.num.natAbs * a.den
      have hD : D ≠ 0 := by
        dsimp [D]
        exact Nat.mul_ne_zero (Rat.den_nz a) (Rat.den_nz b)
      have ha0q : 0 ≤ a := by exact_mod_cast ha0
      have hb0q : 0 ≤ b := by exact_mod_cast hb0
      have ha_repr : (a : ℝ) = (p : ℝ) / (D : ℝ) := by
        dsimp [p, D]
        have ha_abs : (a : ℝ) = (a.num.natAbs : ℝ) / (a.den : ℝ) := by
          rw [Rat.cast_def]
          have hn : 0 ≤ a.num := Rat.num_nonneg.mpr ha0q
          have hcast : ((a.num.natAbs : ℕ) : ℝ) = (a.num : ℝ) := by
            change (((a.num.natAbs : ℕ) : ℤ) : ℝ) = (a.num : ℝ)
            exact congrArg (fun z : ℤ ↦ (z : ℝ)) (Int.ofNat_natAbs_of_nonneg hn)
          rw [hcast]
        rw [ha_abs]
        have ha_den_ne : (a.den : ℝ) ≠ 0 := by exact_mod_cast Rat.den_nz a
        have hb_den_ne : (b.den : ℝ) ≠ 0 := by exact_mod_cast Rat.den_nz b
        field_simp [ha_den_ne, hb_den_ne]
        norm_num [Nat.cast_mul]
        ring
      have hb_repr : (b : ℝ) = (q : ℝ) / (D : ℝ) := by
        dsimp [q, D]
        have hb_abs : (b : ℝ) = (b.num.natAbs : ℝ) / (b.den : ℝ) := by
          rw [Rat.cast_def]
          have hn : 0 ≤ b.num := Rat.num_nonneg.mpr hb0q
          have hcast : ((b.num.natAbs : ℕ) : ℝ) = (b.num : ℝ) := by
            change (((b.num.natAbs : ℕ) : ℤ) : ℝ) = (b.num : ℝ)
            exact congrArg (fun z : ℤ ↦ (z : ℝ)) (Int.ofNat_natAbs_of_nonneg hn)
          rw [hcast]
        rw [hb_abs]
        have ha_den_ne : (a.den : ℝ) ≠ 0 := by exact_mod_cast Rat.den_nz a
        have hb_den_ne : (b.den : ℝ) ≠ 0 := by exact_mod_cast Rat.den_nz b
        field_simp [ha_den_ne, hb_den_ne]
        norm_num [Nat.cast_mul]
        ring
      have hDposR : (0 : ℝ) < (D : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hD
      have hpD : p ≤ D := by
        have hpDR : (p : ℝ) ≤ (D : ℝ) := by
          have hpa := ha1
          rw [ha_repr] at hpa
          have hmul := mul_le_mul_of_nonneg_right hpa (le_of_lt hDposR)
          field_simp [ne_of_gt hDposR] at hmul
          simpa using hmul
        exact_mod_cast hpDR
      have hqD : q ≤ D := by
        have hqDR : (q : ℝ) ≤ (D : ℝ) := by
          have hqb := hb1
          rw [hb_repr] at hqb
          have hmul := mul_le_mul_of_nonneg_right hqb (le_of_lt hDposR)
          field_simp [ne_of_gt hDposR] at hmul
          simpa using hmul
        exact_mod_cast hqDR
      have hz := hnat D p q hD hpD hqD
      simpa [ha_repr, hb_repr] using hz
    let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
    let clampQ : ℚ → ℚ := fun t ↦ max 0 (min 1 t)
    have hclamp_cast : ∀ t : ℚ, (clampQ t : ℝ) = clamp (t : ℝ) := by
      intro t
      simp [clamp, clampQ, Rat.cast_max, Rat.cast_min]
    have hclamp_bounds : ∀ t : ℚ, 0 ≤ (clampQ t : ℝ) ∧ (clampQ t : ℝ) ≤ 1 := by
      intro t
      have h0q : (0 : ℚ) ≤ clampQ t := by
        dsimp [clampQ]
        exact le_max_left _ _
      have h1q : clampQ t ≤ (1 : ℚ) := by
        dsimp [clampQ]
        exact max_le zero_le_one (min_le_left _ _)
      constructor <;> exact_mod_cast ‹_›
    have hclamp_rat_zero : ∀ a b : ℚ, F (clamp (a : ℝ)) (clamp (b : ℝ)) = 0 := by
      intro a b
      have ha := hclamp_bounds a
      have hb := hclamp_bounds b
      have hz := hrat (clampQ a) (clampQ b) ha.1 ha.2 hb.1 hb.2
      simpa [hclamp_cast] using hz
    have hclosed_clamp :
        IsClosed {p : ℝ × ℝ | F (clamp p.1) (clamp p.2) = 0} := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ F (clamp p.1) (clamp p.2)) := by
        dsimp [F, clamp]
        fun_prop
      simpa using isClosed_eq hc continuous_const
    have hclamp_all : ∀ x y : ℝ, F (clamp x) (clamp y) = 0 := by
      intro x y
      exact DenseRange.induction_on₂ Rat.denseRange_cast hclosed_clamp
        hclamp_rat_zero x y
    have hF_zero_Icc :
        ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → F x y = 0 := by
      intro x y hx0 hx1 hy0 hy1
      have hxclamp : clamp x = x := by
        dsimp [clamp]
        rw [min_eq_right hx1, max_eq_right hx0]
      have hyclamp : clamp y = y := by
        dsimp [clamp]
        rw [min_eq_right hy1, max_eq_right hy0]
      simpa [hxclamp, hyclamp] using hclamp_all x y
    have hline :
        ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
          (∫ v in (0 : ℝ)..y, f (x, v)) = 0 := by
      intro x y hx0 hx1 hy0 hy1
      let G : ℝ → ℝ := fun t ↦ F t y
      have hG_ev : G =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx0, Iio_mem_nhds hx1] with t ht0 ht1
        exact hF_zero_Icc t y (le_of_lt ht0) (le_of_lt ht1) hy0.le hy1.le
      have hG_deriv0 : HasDerivAt G 0 x :=
        (hasDerivAt_const (𝕜 := ℝ) x (0 : ℝ)).congr_of_eventuallyEq hG_ev
      have hcont_y : Continuous (fun t : ℝ ↦ ∫ v in (0 : ℝ)..y, f (t, v)) := by
        fun_prop
      have hG_deriv :
          HasDerivAt G (∫ v in (0 : ℝ)..y, f (x, v)) x := by
        dsimp [G, F]
        simpa using (hcont_y.integral_hasStrictDerivAt (0 : ℝ) x).hasDerivAt
      exact hG_deriv.unique hG_deriv0
    have hinterior_zero :
        ∀ Q : ℝ × ℝ, Q ∈ Set.prod (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1) → f Q = 0 := by
      intro Q hQ
      have hx0 : 0 < Q.1 := hQ.1.1
      have hx1 : Q.1 < 1 := hQ.1.2
      have hy0 : 0 < Q.2 := hQ.2.1
      have hy1 : Q.2 < 1 := hQ.2.2
      let K : ℝ → ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, f (Q.1, v)
      have hK_ev : K =ᶠ[nhds Q.2] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hy0, Iio_mem_nhds hy1] with t ht0 ht1
        exact hline Q.1 t hx0 hx1 ht0 ht1
      have hK_deriv0 : HasDerivAt K 0 Q.2 :=
        (hasDerivAt_const (𝕜 := ℝ) Q.2 (0 : ℝ)).congr_of_eventuallyEq hK_ev
      have hcont_x : Continuous (fun t : ℝ ↦ f (Q.1, t)) := by
        fun_prop
      have hK_deriv : HasDerivAt K (f Q) Q.2 := by
        dsimp [K]
        simpa using (hcont_x.integral_hasStrictDerivAt (0 : ℝ) Q.2).hasDerivAt
      exact hK_deriv.unique hK_deriv0
    have hzero_closed : IsClosed {Q : ℝ × ℝ | f Q = 0} := by
      simpa using isClosed_eq hf continuous_const
    have hclosure_subset :
        closure (Set.prod (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)) ⊆ {Q : ℝ × ℝ | f Q = 0} := by
      exact (hzero_closed.closure_subset_iff).2 hinterior_zero
    have hPclosure : P ∈ closure (Set.prod (Ioo (0 : ℝ) 1) (Ioo (0 : ℝ) 1)) := by
      change P ∈ closure ((Ioo (0 : ℝ) 1) ×ˢ (Ioo (0 : ℝ) 1))
      rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      have hPprod : P.1 ∈ Icc (0 : ℝ) 1 ∧ P.2 ∈ Icc (0 : ℝ) 1 := by
        rw [hX] at hPX
        exact hPX
      exact hPprod
    exact hclosure_subset hPclosure
