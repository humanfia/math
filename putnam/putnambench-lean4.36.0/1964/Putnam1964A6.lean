import Mathlib

open Set Function Filter Topology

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
: (∀ p q : pairs, q ≠ p → ∃ r : ℚ, distance p / distance q = r) := by
  classical
  intro p q hpq
  have hpinfo : p.1.1 ∈ S ∧ p.1.2 ∈ S ∧ p.1.1 < p.1.2 := by
    simpa [hpairs] using p.2
  have hqinfo : q.1.1 ∈ S ∧ q.1.2 ∈ S ∧ q.1.1 < q.1.2 := by
    simpa [hpairs] using q.2
  have hS : S.Nonempty := ⟨p.1.1, hpinfo.1⟩
  let lo : ℝ := S.min' hS
  let hi : ℝ := S.max' hS
  let diam : ℝ := hi - lo
  have hlo_mem : lo ∈ S := by
    simpa [lo] using S.min'_mem hS
  have hhi_mem : hi ∈ S := by
    simpa [hi] using S.max'_mem hS
  have hlo_le_left : lo ≤ p.1.1 := by
    simpa [lo] using S.min'_le p.1.1 hpinfo.1
  have hright_le_hi : p.1.2 ≤ hi := by
    simpa [hi] using S.le_max' p.1.2 hpinfo.2.1
  have hlo_lt_hi : lo < hi := lt_of_le_of_lt hlo_le_left (lt_of_lt_of_le hpinfo.2.2 hright_le_hi)
  have hdiam_pos : 0 < diam := by
    simpa [diam] using sub_pos.mpr hlo_lt_hi
  have hdiam_ne : diam ≠ 0 := ne_of_gt hdiam_pos
  let W : Submodule ℚ ℝ := ℚ ∙ diam
  have hdiam_mem : diam ∈ W := by
    simp [W]
  have hdiam_pair_mem : (lo, hi) ∈ pairs := by
    simpa [hpairs] using (show lo ∈ S ∧ hi ∈ S ∧ lo < hi from ⟨hlo_mem, hhi_mem, hlo_lt_hi⟩)
  have hdiam_dist : distance (lo, hi) = diam := by
    simp [hdistance, diam]
  have diff_mem_span : ∀ ⦃x y : ℝ⦄, x ∈ S → y ∈ S → y - x ∈ W := by
    intro x y hx hy
    by_contra hnot
    obtain ⟨f, hfxy, hfW⟩ :=
      Submodule.exists_le_ker_of_notMem (K := ℚ) (V := ℝ) (p := W) hnot
    have hfdiam : f diam = 0 := hfW hdiam_mem
    have hfx_ne_fy : f x ≠ f y := by
      intro hxy
      apply hfxy
      simp [map_sub, hxy]
    let F : ℝ → ℚ ×ₗ ℝ := fun z ↦ toLex (f z, z)
    obtain ⟨u, huS, hu_min⟩ := Finset.exists_min_image S F hS
    obtain ⟨v, hvS, hv_max⟩ := Finset.exists_max_image S F hS
    have hfu_le (z : ℝ) (hz : z ∈ S) : f u ≤ f z := by
      exact Prod.Lex.monotone_fst _ _ (hu_min z hz)
    have hfv_ge (z : ℝ) (hz : z ∈ S) : f z ≤ f v := by
      exact Prod.Lex.monotone_fst _ _ (hv_max z hz)
    have hfu_ne_fv : f u ≠ f v := by
      intro huv
      have hfxu : f x = f u := by
        exact le_antisymm (by simpa [huv] using hfv_ge x hx) (hfu_le x hx)
      have hfyu : f y = f u := by
        exact le_antisymm (by simpa [huv] using hfv_ge y hy) (hfu_le y hy)
      exact hfx_ne_fy (hfxu.trans hfyu.symm)
    have hfu_lt_fv : f u < f v := lt_of_le_of_ne (hfu_le v hvS) hfu_ne_fv
    have hFuv_ne : F u ≠ F v := by
      intro huv
      exact hfu_ne_fv (by
        have := congrArg (fun t : ℚ ×ₗ ℝ => (ofLex t).1) huv
        simpa [F] using this)
    have huv_ne : u ≠ v := by
      intro huv
      exact hFuv_ne (by simp [F, huv])
    have full_range_pos
        {a b : ℝ} (haS : a ∈ S) (hbS : b ∈ S)
        (hdiff : F b - F a = F v - F u) :
        a = u ∧ b = v := by
      have hmax_le_b : F v ≤ F b := by
        calc
          F v = F u + (F v - F u) := by abel
          _ = F u + (F b - F a) := by rw [← hdiff]
          _ ≤ F a + (F b - F a) := by
            exact add_le_add_left (hu_min a haS) (F b - F a)
          _ = F b := by abel
      have hb_eq : F b = F v := le_antisymm (hv_max b hbS) hmax_le_b
      have ha_eq : F a = F u := by
        have hsub : F b - F a = F v - F u := hdiff
        rw [hb_eq] at hsub
        exact (sub_right_injective (b := F v)) hsub
      constructor
      · have := congrArg (fun t : ℚ ×ₗ ℝ => (ofLex t).2) ha_eq
        simpa [F] using this
      · have := congrArg (fun t : ℚ ×ₗ ℝ => (ofLex t).2) hb_eq
        simpa [F] using this
    have full_range_neg
        {a b : ℝ} (haS : a ∈ S) (hbS : b ∈ S)
        (hdiff : F b - F a = F u - F v) :
        a = v ∧ b = u := by
      have hb_le_min : F b ≤ F u := by
        calc
          F b = F a + (F b - F a) := by abel
          _ = F a + (F u - F v) := by rw [hdiff]
          _ ≤ F v + (F u - F v) := by
            exact add_le_add_left (hv_max a haS) (F u - F v)
          _ = F u := by abel
      have hb_eq : F b = F u := le_antisymm hb_le_min (hu_min b hbS)
      have ha_eq : F a = F v := by
        have hsub : F b - F a = F u - F v := hdiff
        rw [hb_eq] at hsub
        exact (sub_right_injective (b := F u)) hsub
      constructor
      · have := congrArg (fun t : ℚ ×ₗ ℝ => (ofLex t).2) ha_eq
        simpa [F] using this
      · have := congrArg (fun t : ℚ ×ₗ ℝ => (ofLex t).2) hb_eq
        simpa [F] using this
    rcases lt_or_gt_of_ne huv_ne with huv | hvu
    · have hf_vu_ne : f (v - u) ≠ 0 := by
        have : f v - f u ≠ 0 := sub_ne_zero.mpr hfu_ne_fv.symm
        simpa [map_sub] using this
      have huv_mem : (u, v) ∈ pairs := by
        simpa [hpairs] using (show u ∈ S ∧ v ∈ S ∧ u < v from ⟨huS, hvS, huv⟩)
      have huv_dist_lt : distance (u, v) < diam := by
        rw [hdistance]
        have hle : v - u ≤ diam := by
          have hlu : lo ≤ u := by simpa [lo] using S.min'_le u huS
          have hvh : v ≤ hi := by simpa [hi] using S.le_max' v hvS
          linarith
        exact lt_of_le_of_ne hle (by
          intro hEq
          exact hf_vu_ne (by simpa [hEq] using hfdiam))
      have hlarger : ∃ m ∈ pairs, distance m > distance (u, v) := by
        refine ⟨(lo, hi), hdiam_pair_mem, ?_⟩
        simpa [hdiam_dist] using huv_dist_lt
      obtain ⟨rpair, hrpair_mem, hrpair_ne, hdist_eq⟩ := hrepdist (u, v) huv_mem hlarger
      have hrinfo : rpair.1 ∈ S ∧ rpair.2 ∈ S ∧ rpair.1 < rpair.2 := by
        simpa [hpairs] using hrpair_mem
      have hsub : rpair.2 - rpair.1 = v - u := by
        have h' : v - u = rpair.2 - rpair.1 := by
          simpa [hdistance] using hdist_eq
        exact h'.symm
      have hFsub : F rpair.2 - F rpair.1 = F v - F u := by
        dsimp [F]
        rw [← toLex_sub, ← toLex_sub]
        apply congrArg toLex
        ext
        · have hfsub := congrArg f hsub
          simpa [map_sub] using hfsub
        · exact hsub
      rcases full_range_pos hrinfo.1 hrinfo.2.1 hFsub with ⟨hr1, hr2⟩
      exact hrpair_ne (Prod.ext hr1 hr2)
    · have hf_uv_ne : f (u - v) ≠ 0 := by
        have : f u - f v ≠ 0 := sub_ne_zero.mpr hfu_ne_fv
        simpa [map_sub] using this
      have hvu_mem : (v, u) ∈ pairs := by
        simpa [hpairs] using (show v ∈ S ∧ u ∈ S ∧ v < u from ⟨hvS, huS, hvu⟩)
      have hvu_dist_lt : distance (v, u) < diam := by
        rw [hdistance]
        have hle : u - v ≤ diam := by
          have hlv : lo ≤ v := by simpa [lo] using S.min'_le v hvS
          have huh : u ≤ hi := by simpa [hi] using S.le_max' u huS
          linarith
        exact lt_of_le_of_ne hle (by
          intro hEq
          exact hf_uv_ne (by simpa [hEq] using hfdiam))
      have hlarger : ∃ m ∈ pairs, distance m > distance (v, u) := by
        refine ⟨(lo, hi), hdiam_pair_mem, ?_⟩
        simpa [hdiam_dist] using hvu_dist_lt
      obtain ⟨rpair, hrpair_mem, hrpair_ne, hdist_eq⟩ := hrepdist (v, u) hvu_mem hlarger
      have hrinfo : rpair.1 ∈ S ∧ rpair.2 ∈ S ∧ rpair.1 < rpair.2 := by
        simpa [hpairs] using hrpair_mem
      have hsub : rpair.2 - rpair.1 = u - v := by
        have h' : u - v = rpair.2 - rpair.1 := by
          simpa [hdistance] using hdist_eq
        exact h'.symm
      have hFsub : F rpair.2 - F rpair.1 = F u - F v := by
        dsimp [F]
        rw [← toLex_sub, ← toLex_sub]
        apply congrArg toLex
        ext
        · have hfsub := congrArg f hsub
          simpa [map_sub] using hfsub
        · exact hsub
      rcases full_range_neg hrinfo.1 hrinfo.2.1 hFsub with ⟨hr1, hr2⟩
      exact hrpair_ne (Prod.ext hr1 hr2)
  have hpdist_span : distance p.1 ∈ W := by
    rw [hdistance]
    exact diff_mem_span hpinfo.1 hpinfo.2.1
  have hqdist_span : distance q.1 ∈ W := by
    rw [hdistance]
    exact diff_mem_span hqinfo.1 hqinfo.2.1
  obtain ⟨rp, hrp⟩ := (Submodule.mem_span_singleton.mp hpdist_span)
  obtain ⟨rq, hrq⟩ := (Submodule.mem_span_singleton.mp hqdist_span)
  have hqdist_pos : 0 < distance q.1 := by
    rw [hdistance]
    exact sub_pos.mpr hqinfo.2.2
  have hqdist_ne : distance q.1 ≠ 0 := ne_of_gt hqdist_pos
  have hrq_ne : rq ≠ 0 := by
    intro hrq0
    apply hqdist_ne
    simpa [hrq0] using hrq.symm
  refine ⟨rp / rq, ?_⟩
  rw [← hrp, ← hrq, Rat.smul_def, Rat.smul_def, Rat.cast_div]
  field_simp [hdiam_ne, Rat.cast_ne_zero.mpr hrq_ne]
