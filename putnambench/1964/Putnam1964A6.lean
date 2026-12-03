import Mathlib

open Set Function Filter Topology

private lemma putnam_1964_a6_value_constant
    (S : Finset ℝ)
    (pairs : Set (ℝ × ℝ))
    (hpairs : pairs = {(a, b) | (a ∈ S) ∧ (b ∈ S) ∧ (a < b)})
    (distance : ℝ × ℝ → ℝ)
    (hdistance : distance = fun (a, b) ↦ b - a)
    (hrepdist :
      ∀ p ∈ pairs, (∃ m ∈ pairs, distance m > distance p) →
        ∃ q ∈ pairs, q ≠ p ∧ distance p = distance q)
    {lo hi : ℝ}
    (hloS : lo ∈ S) (hhiS : hi ∈ S)
    (hlo_le : ∀ x ∈ S, lo ≤ x)
    (hle_hi : ∀ x ∈ S, x ≤ hi)
    (val : ℝ → ℚ)
    (hval_sub :
      ∀ {a b c d : ℝ}, d - c = b - a → val d - val c = val b - val a)
    (hval_lo_hi : val lo = val hi) :
    ∀ x ∈ S, val x = val lo := by
  classical
  have hcontr :
      ∀ (w : ℝ → ℚ) (a b : ℝ),
        (∀ {a b c d : ℝ}, d - c = b - a → w d - w c = w b - w a) →
        w lo = w hi →
        a ∈ S → b ∈ S →
        (∀ x ∈ S, w a ≤ w x) →
        (∀ x ∈ S, w x ≤ w b) →
        (∀ x ∈ S, w x = w a → a ≤ x) →
        (∀ x ∈ S, w x = w b → x ≤ b) →
        a < b → w a < w b → False := by
    intro w a b hw_sub hw_lo_hi haS hbS ha_min hb_max ha_left hb_right hab hwlt
    have hlo_lt_hi : lo < hi := by
      exact lt_of_le_of_lt (hlo_le a haS) (lt_of_lt_of_le hab (hle_hi b hbS))
    have hdiam_lt : b - a < hi - lo := by
      have hle : b - a ≤ hi - lo := by
        linarith [hlo_le a haS, hle_hi b hbS]
      refine lt_of_le_of_ne hle ?_
      intro heq
      have haeq : a = lo := by linarith [hlo_le a haS, hle_hi b hbS, heq]
      have hbeq : b = hi := by linarith [hlo_le a haS, hle_hi b hbS, heq]
      have : w a = w b := by simpa [haeq, hbeq] using hw_lo_hi
      exact (ne_of_lt hwlt) this
    have hp_mem : (a, b) ∈ pairs := by
      rw [hpairs]
      exact ⟨haS, hbS, hab⟩
    have hm_mem : (lo, hi) ∈ pairs := by
      rw [hpairs]
      exact ⟨hloS, hhiS, hlo_lt_hi⟩
    have hlarger : distance (lo, hi) > distance (a, b) := by
      rw [hdistance]
      exact hdiam_lt
    rcases hrepdist (a, b) hp_mem ⟨(lo, hi), hm_mem, hlarger⟩ with
      ⟨q, hq_mem, hq_ne, hdist_eq⟩
    rcases q with ⟨c, d⟩
    rw [hpairs] at hq_mem
    rcases hq_mem with ⟨hcS, hdS, hcd⟩
    have hcd_eq : d - c = b - a := by
      rw [hdistance] at hdist_eq
      exact hdist_eq.symm
    have hscore : w d - w c = w b - w a := hw_sub hcd_eq
    have hc_val : w c = w a := by
      have hc_ge := ha_min c hcS
      have hd_le := hb_max d hdS
      linarith
    have hd_val : w d = w b := by
      have hc_ge := ha_min c hcS
      have hd_le := hb_max d hdS
      linarith
    have hac : a ≤ c := ha_left c hcS hc_val
    have hdb : d ≤ b := hb_right d hdS hd_val
    have hc_eq : c = a := by linarith
    have hd_eq : d = b := by linarith
    exact hq_ne (by simp [hc_eq, hd_eq])
  by_contra hconst
  push_neg at hconst
  rcases hconst with ⟨x, hxS, hx_ne⟩
  rcases Finset.exists_min_image S val ⟨lo, hloS⟩ with ⟨xmin, hxminS, hxmin_le⟩
  rcases Finset.exists_max_image S val ⟨lo, hloS⟩ with ⟨xmax, hxmaxS, hx_le_xmax⟩
  have hmin_lt_max : val xmin < val xmax := by
    have hxmin_le_lo := hxmin_le lo hloS
    have hxmin_le_x := hxmin_le x hxS
    have hlo_le_xmax := hx_le_xmax lo hloS
    have hx_le_xmax' := hx_le_xmax x hxS
    rcases lt_or_gt_of_ne hx_ne with hxlt | hxgt
    · linarith
    · linarith
  let A : Finset ℝ := S.filter fun y => val y = val xmin
  have hAne : A.Nonempty := ⟨xmin, by simp [A, hxminS]⟩
  let amin : ℝ := A.min' hAne
  let amax : ℝ := A.max' hAne
  have haminA : amin ∈ A := Finset.min'_mem A hAne
  have hamaxA : amax ∈ A := Finset.max'_mem A hAne
  have haminS : amin ∈ S := (Finset.mem_filter.mp haminA).1
  have hamaxS : amax ∈ S := (Finset.mem_filter.mp hamaxA).1
  have hval_amin : val amin = val xmin := (Finset.mem_filter.mp haminA).2
  have hval_amax : val amax = val xmin := (Finset.mem_filter.mp hamaxA).2
  have hamin_min_val : ∀ y ∈ S, val amin ≤ val y := by
    intro y hyS
    rw [hval_amin]
    exact hxmin_le y hyS
  have hamax_min_val : ∀ y ∈ S, val amax ≤ val y := by
    intro y hyS
    rw [hval_amax]
    exact hxmin_le y hyS
  have hamin_real_min : ∀ y ∈ S, val y = val amin → amin ≤ y := by
    intro y hyS hy
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨hyS, by rw [hy, hval_amin]⟩
  have hamax_real_max : ∀ y ∈ S, val y = val amax → y ≤ amax := by
    intro y hyS hy
    apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨hyS, by rw [hy, hval_amax]⟩
  let B : Finset ℝ := S.filter fun y => val y = val xmax
  have hBne : B.Nonempty := ⟨xmax, by simp [B, hxmaxS]⟩
  let bmin : ℝ := B.min' hBne
  let bmax : ℝ := B.max' hBne
  have hbminB : bmin ∈ B := Finset.min'_mem B hBne
  have hbmaxB : bmax ∈ B := Finset.max'_mem B hBne
  have hbminS : bmin ∈ S := (Finset.mem_filter.mp hbminB).1
  have hbmaxS : bmax ∈ S := (Finset.mem_filter.mp hbmaxB).1
  have hval_bmin : val bmin = val xmax := (Finset.mem_filter.mp hbminB).2
  have hval_bmax : val bmax = val xmax := (Finset.mem_filter.mp hbmaxB).2
  have hbmin_max_val : ∀ y ∈ S, val y ≤ val bmin := by
    intro y hyS
    rw [hval_bmin]
    exact hx_le_xmax y hyS
  have hbmax_max_val : ∀ y ∈ S, val y ≤ val bmax := by
    intro y hyS
    rw [hval_bmax]
    exact hx_le_xmax y hyS
  have hbmin_real_min : ∀ y ∈ S, val y = val bmin → bmin ≤ y := by
    intro y hyS hy
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨hyS, by rw [hy, hval_bmin]⟩
  have hbmax_real_max : ∀ y ∈ S, val y = val bmax → y ≤ bmax := by
    intro y hyS hy
    apply Finset.le_max'
    exact Finset.mem_filter.mpr ⟨hyS, by rw [hy, hval_bmax]⟩
  by_cases hab : amin < bmax
  · exact hcontr val amin bmax hval_sub hval_lo_hi haminS hbmaxS
      hamin_min_val hbmax_max_val hamin_real_min hbmax_real_max hab
      (by simpa [hval_amin, hval_bmax] using hmin_lt_max)
  · have hbmax_lt_amin : bmax < amin := by
      have hne : amin ≠ bmax := by
        intro h
        have : val xmin = val xmax := by
          have hv : val amin = val bmax := by simp [h]
          simpa [hval_amin, hval_bmax] using hv
        exact (ne_of_lt hmin_lt_max) this
      exact lt_of_le_of_ne (le_of_not_gt hab) (Ne.symm hne)
    have hbmin_lt_amax : bmin < amax := by
      have hbmin_le_bmax : bmin ≤ bmax := Finset.min'_le B bmax hbmaxB
      have hamin_le_amax : amin ≤ amax := Finset.le_max' A amin haminA
      linarith
    have hneg_sub :
        ∀ {a b c d : ℝ}, d - c = b - a →
          (-val d) - (-val c) = (-val b) - (-val a) := by
      intro a b c d h
      have h' := hval_sub h
      linarith
    have hneg_lo_hi : (-val lo) = (-val hi) := by
      simpa using congrArg Neg.neg hval_lo_hi
    exact hcontr (fun y => -val y) bmin amax hneg_sub hneg_lo_hi hbminS hamaxS
      (by
        intro y hyS
        have := hbmin_max_val y hyS
        linarith)
      (by
        intro y hyS
        have := hamax_min_val y hyS
        linarith)
      (by
        intro y hyS hy
        apply hbmin_real_min y hyS
        linarith)
      (by
        intro y hyS hy
        apply hamax_real_max y hyS
        linarith)
      hbmin_lt_amax
      (by
        have h1 : val amax = val xmin := hval_amax
        have h2 : val bmin = val xmax := hval_bmin
        linarith)

/--
Let $S$ be a finite set of collinear points. Let $k$ be the maximum distance between any two points of $S$. Given a pair of points of $S$ a distance $d < k$ apart, we can find another pair of points of $S$ also a distance $d$ apart. Prove that if two pairs of points of $S$ are distances $a$ and $b$ apart, then $\frac{a}{b}$ is rational.
-/
theorem putnam_1964_a6
(S : Finset ℝ)
(pairs : Set (ℝ × ℝ))
(hpairs : pairs = {(a, b) | (a ∈ S) ∧ (b ∈ S) ∧ (a < b)})
(distance : ℝ × ℝ → ℝ)
(hdistance : distance = fun (a, b) ↦ b - a)
(hrepdist : ∀ p ∈ pairs, (∃ m ∈ pairs, distance m > distance p) → ∃ q ∈ pairs, q ≠ p ∧ distance p = distance q)
: (∀ p q : pairs, q ≠ p → ∃ r : ℚ, distance p / distance q = r) :=
by
  classical
  rintro ⟨⟨a, b⟩, hp_mem⟩ ⟨⟨c, d⟩, hq_mem⟩ _hpq
  rw [hpairs] at hp_mem hq_mem
  rcases hp_mem with ⟨haS, hbS, hab⟩
  rcases hq_mem with ⟨hcS, hdS, hcd⟩
  have hSne : S.Nonempty := ⟨a, haS⟩
  let lo : ℝ := S.min' hSne
  let hi : ℝ := S.max' hSne
  have hloS : lo ∈ S := Finset.min'_mem S hSne
  have hhiS : hi ∈ S := Finset.max'_mem S hSne
  have hlo_le : ∀ x ∈ S, lo ≤ x := by
    intro x hx
    exact Finset.min'_le S x hx
  have hle_hi : ∀ x ∈ S, x ≤ hi := by
    intro x hx
    exact Finset.le_max' S x hx
  have hDpos : 0 < hi - lo := by
    have hloa := hlo_le a haS
    have hbhi := hle_hi b hbS
    linarith
  let V : Submodule ℚ ℝ := ℚ ∙ (hi - lo)
  have hall : ∀ x ∈ S, x - lo ∈ V := by
    intro x hxS
    by_contra hxV
    let Q := ℝ ⧸ V
    let π : ℝ →ₗ[ℚ] Q := Submodule.mkQ V
    have hvne : π (x - lo) ≠ 0 := by
      dsimp [π]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hxV
    obtain ⟨φ, hφ⟩ :=
      Module.exists_dual_forall_apply_ne_zero
        (K := ℚ) (M := Q) (ι := Fin 1)
        (fun _ => π (x - lo)) (by intro _; exact hvne)
    let val : ℝ → ℚ := fun y => φ (π (y - lo))
    have hval_lo : val lo = 0 := by
      simp [val, π]
    have hval_hi : val hi = 0 := by
      have hmem : hi - lo ∈ V := Submodule.mem_span_singleton_self (hi - lo)
      have hzero : π (hi - lo) = 0 := by
        dsimp [π]
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hmem
      change φ (π (hi - lo)) = 0
      rw [hzero]
      simp
    have hval_sub :
        ∀ {a b c d : ℝ}, d - c = b - a →
          val d - val c = val b - val a := by
      intro a b c d h
      have hdc : π (d - lo) - π (c - lo) = π (d - c) := by
        rw [← map_sub]
        congr 1
        ring
      have hba : π (b - lo) - π (a - lo) = π (b - a) := by
        rw [← map_sub]
        congr 1
        ring
      calc
        val d - val c = φ (π (d - lo) - π (c - lo)) := by simp [val]
        _ = φ (π (d - c)) := by rw [hdc]
        _ = φ (π (b - a)) := by rw [h]
        _ = φ (π (b - lo) - π (a - lo)) := by rw [hba]
        _ = val b - val a := by simp [val]
    have hconst :=
      putnam_1964_a6_value_constant S pairs hpairs distance hdistance hrepdist
        hloS hhiS hlo_le hle_hi val hval_sub (by rw [hval_lo, hval_hi])
    have hxval : val x ≠ val lo := by
      rw [hval_lo]
      simpa [val] using hφ 0
    exact hxval (hconst x hxS)
  have haV := hall a haS
  have hbV := hall b hbS
  have hcV := hall c hcS
  have hdV := hall d hdS
  rw [Submodule.mem_span_singleton] at haV hbV hcV hdV
  rcases haV with ⟨ra, hra⟩
  rcases hbV with ⟨rb, hrb⟩
  rcases hcV with ⟨rc, hrc⟩
  rcases hdV with ⟨rd, hrd⟩
  have haeq : a - lo = (ra : ℝ) * (hi - lo) := by
    simpa [smul_eq_mul] using hra.symm
  have hbeq : b - lo = (rb : ℝ) * (hi - lo) := by
    simpa [smul_eq_mul] using hrb.symm
  have hceq : c - lo = (rc : ℝ) * (hi - lo) := by
    simpa [smul_eq_mul] using hrc.symm
  have hdeq : d - lo = (rd : ℝ) * (hi - lo) := by
    simpa [smul_eq_mul] using hrd.symm
  have hpdist : b - a = ((rb - ra : ℚ) : ℝ) * (hi - lo) := by
    rw [show b - a = (b - lo) - (a - lo) by ring, hbeq, haeq]
    norm_num
    ring
  have hqdist : d - c = ((rd - rc : ℚ) : ℝ) * (hi - lo) := by
    rw [show d - c = (d - lo) - (c - lo) by ring, hdeq, hceq]
    norm_num
    ring
  have hcoef_ne : rd - rc ≠ 0 := by
    intro hzero
    have : d - c = 0 := by
      rw [hqdist]
      simp [hzero]
    linarith
  refine ⟨(rb - ra) / (rd - rc), ?_⟩
  rw [hdistance]
  change (b - a) / (d - c) = (((rb - ra) / (rd - rc) : ℚ) : ℝ)
  rw [hpdist, hqdist]
  have hcoef_real_ne : ((rd - rc : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hcoef_ne
  have hDne : hi - lo ≠ 0 := ne_of_gt hDpos
  calc
    ((rb - ra : ℚ) : ℝ) * (hi - lo) / (((rd - rc : ℚ) : ℝ) * (hi - lo)) =
        ((rb - ra : ℚ) : ℝ) / ((rd - rc : ℚ) : ℝ) := by
      field_simp [hcoef_real_ne, hDne]
    _ = (((rb - ra) / (rd - rc) : ℚ) : ℝ) := by
      norm_num [Rat.cast_div]
