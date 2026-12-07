import Mathlib

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def badHeight (S : Finset Plane) : Finset ℝ :=
  ((S.product S).filter fun pq : Plane × Plane => pq.1 0 ≠ pq.2 0).image
    fun pq : Plane × Plane => -((pq.1 1 - pq.2 1) / (pq.1 0 - pq.2 0))

private def height (c : ℝ) (p : Plane) : ℝ :=
  p 1 + c * p 0

private lemma exists_height_inj (S : Finset Plane) :
    ∃ c : ℝ, Set.InjOn (height c) (S : Set Plane) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ∉ badHeight S :=
    Finset.exists_not_mem_of_card_lt_enatCard (s := badHeight S) (by simp)
  refine ⟨c, ?_⟩
  intro p hp q hq heq
  by_contra hpq
  have hpq0 : p 0 ≠ q 0 := by
    intro h0
    have h1 : p 1 = q 1 := by
      dsimp [height] at heq
      rw [h0] at heq
      linarith
    apply hpq
    ext i
    fin_cases i <;> simp [h0, h1]
  have hc_bad : c ∈ badHeight S := by
    refine Finset.mem_image.mpr ?_
    refine ⟨(p, q), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq0⟩
    · dsimp [height] at heq ⊢
      field_simp [sub_ne_zero.mpr hpq0]
      linarith
  exact hc hc_bad

private def fanX (a p : Plane) : ℝ :=
  p 0 - a 0

private def fanY (c : ℝ) (a p : Plane) : ℝ :=
  height c p - height c a

private noncomputable def fanSlope (c : ℝ) (a p : Plane) : ℝ :=
  fanX a p / fanY c a p

private lemma fanX_lineMap (a p q : Plane) (t : ℝ) :
    fanX a ((AffineMap.lineMap p q) t) = (1 - t) * fanX a p + t * fanX a q := by
  simp [fanX, AffineMap.lineMap_apply_module, sub_eq_add_neg]
  ring

private lemma fanY_lineMap (c : ℝ) (a p q : Plane) (t : ℝ) :
    fanY c a ((AffineMap.lineMap p q) t) = (1 - t) * fanY c a p + t * fanY c a q := by
  simp [fanY, height, AffineMap.lineMap_apply_module, sub_eq_add_neg]
  ring

private lemma fanSlope_lineMap_radial
    {c : ℝ} {a p : Plane} {t : ℝ}
    (hpY : fanY c a p ≠ 0) (ht : t ≠ 0) :
    fanSlope c a ((AffineMap.lineMap a p) t) = fanSlope c a p := by
  have htY : fanY c a ((AffineMap.lineMap a p) t) = t * fanY c a p := by
    rw [fanY_lineMap]
    simp [fanY]
  have htX : fanX a ((AffineMap.lineMap a p) t) = t * fanX a p := by
    rw [fanX_lineMap]
    simp [fanX]
  rw [fanSlope, fanSlope, htX, htY]
  field_simp [ht, hpY]

private lemma fanSlope_lineMap_radial_rev
    {c : ℝ} {a p : Plane} {t : ℝ}
    (hpY : fanY c a p ≠ 0) (ht : t ≠ 1) :
    fanSlope c a ((AffineMap.lineMap p a) t) = fanSlope c a p := by
  rw [← AffineMap.lineMap_apply_one_sub]
  exact fanSlope_lineMap_radial hpY (sub_ne_zero.mpr (Ne.symm ht))

private lemma fanSlope_lineMap_lt_right
    {c : ℝ} {a p q : Plane} {t : ℝ}
    (hpY : 0 < fanY c a p) (hqY : 0 < fanY c a q)
    (hsl : fanSlope c a p < fanSlope c a q)
    (ht0 : 0 < t) (ht1 : t < 1) :
    fanSlope c a ((AffineMap.lineMap p q) t) < fanSlope c a q := by
  have h1t : 0 < 1 - t := by linarith
  have hpYne : fanY c a p ≠ 0 := ne_of_gt hpY
  have hqYne : fanY c a q ≠ 0 := ne_of_gt hqY
  have hXp : fanX a p = fanSlope c a p * fanY c a p := by
    rw [fanSlope]
    field_simp [hpYne]
  have hXq : fanX a q = fanSlope c a q * fanY c a q := by
    rw [fanSlope]
    field_simp [hqYne]
  rw [fanSlope, fanX_lineMap, fanY_lineMap, hXp, hXq]
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos h1t hpY, mul_pos ht0 hqY, hsl]

private lemma fanSlope_lineMap_gt_left
    {c : ℝ} {a p q : Plane} {t : ℝ}
    (hpY : 0 < fanY c a p) (hqY : 0 < fanY c a q)
    (hsl : fanSlope c a p < fanSlope c a q)
    (ht0 : 0 < t) (ht1 : t < 1) :
    fanSlope c a p < fanSlope c a ((AffineMap.lineMap p q) t) := by
  have h1t : 0 < 1 - t := by linarith
  have hpYne : fanY c a p ≠ 0 := ne_of_gt hpY
  have hqYne : fanY c a q ≠ 0 := ne_of_gt hqY
  have hXp : fanX a p = fanSlope c a p * fanY c a p := by
    rw [fanSlope]
    field_simp [hpYne]
  have hXq : fanX a q = fanSlope c a q * fanY c a q := by
    rw [fanSlope]
    field_simp [hqYne]
  unfold fanSlope
  rw [fanX_lineMap, fanY_lineMap, hXp, hXq]
  rw [lt_div_iff₀ (by positivity)]
  field_simp [hpYne]
  nlinarith [mul_pos h1t hpY, mul_pos ht0 hqY, hsl]

private lemma eq_lineMap_of_fanSlope_eq
    {c : ℝ} {a p q : Plane}
    (hpY : fanY c a p ≠ 0) (hqY : fanY c a q ≠ 0)
    (hsl : fanSlope c a p = fanSlope c a q) :
    p = (AffineMap.lineMap a q) (fanY c a p / fanY c a q) := by
  let r : ℝ := fanY c a p / fanY c a q
  have hcross : fanX a p * fanY c a q = fanX a q * fanY c a p := by
    unfold fanSlope at hsl
    field_simp [hpY, hqY] at hsl
    linarith
  have hxscale : p 0 - a 0 = r * (q 0 - a 0) := by
    dsimp [r, fanX] at hcross ⊢
    field_simp [hqY]
    linarith
  have hYscale : fanY c a p = r * fanY c a q := by
    dsimp [r]
    field_simp [hqY]
  have hyscale : p 1 - a 1 = r * (q 1 - a 1) := by
    dsimp [fanY, height] at hYscale
    linear_combination hYscale - c * hxscale
  ext i
  fin_cases i
  · simp [AffineMap.lineMap_apply_module]
    nlinarith
  · simp [AffineMap.lineMap_apply_module]
    nlinarith

private lemma collinear_of_fanSlope_eq
    {c : ℝ} {a p q : Plane}
    (hpY : fanY c a p ≠ 0) (hqY : fanY c a q ≠ 0)
    (hsl : fanSlope c a p = fanSlope c a q) :
    Collinear ℝ ({p, a, q} : Set Plane) := by
  have hp_line : p ∈ affineSpan ℝ ({a, q} : Set Plane) := by
    rw [eq_lineMap_of_fanSlope_eq hpY hqY hsl]
    exact AffineMap.lineMap_mem_affineSpan_pair _ _ _
  exact collinear_insert_of_mem_affineSpan_pair hp_line

private lemma not_collinear_triple_of_hS
    {S : Finset Plane} (hS : ∀ s ⊆ S, s.card = 3 → ¬Collinear ℝ (s : Set Plane))
    {p a q : Plane} (hp : p ∈ S) (ha : a ∈ S) (hq : q ∈ S)
    (hpa : p ≠ a) (hpq : p ≠ q) (haq : a ≠ q) :
    ¬Collinear ℝ ({p, a, q} : Set Plane) := by
  let s : Finset Plane := {p, a, q}
  have hs_sub : s ⊆ S := by
    intro x hx
    simp [s] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact ha
    · exact hq
  have hs_card : s.card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨p, a, q, hpa, hpq, haq, by ext x; simp [s]⟩
  simpa [s] using hS s hs_sub hs_card

private def fanVertex {m : ℕ} (a : Plane) (v : Fin m → Plane) (e : Fin (m + 1)) : Plane :=
  if h0 : e.val = 0 then a else v ⟨e.val - 1, by omega⟩

private def fanSucc {m : ℕ} (e : Fin (m + 1)) : Fin (m + 1) :=
  if hlast : e.val = m then ⟨0, by omega⟩ else ⟨e.val + 1, by omega⟩

private def fanEdgeCell {m : ℕ} (hmpos : 0 < m) (r : Fin m → ℝ)
    (e : Fin (m + 1)) (x : ℝ) : Prop :=
  if h0 : e.val = 0 then
    x = r ⟨0, hmpos⟩
  else if hm : e.val = m then
    x = r ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩
  else
    r ⟨e.val - 1, by omega⟩ < x ∧ x < r ⟨e.val, by omega⟩

private lemma fanEdgeCell_disjoint_lt {m : ℕ} (hm2 : 2 ≤ m) {r : Fin m → ℝ}
    (hr : StrictMono r) {e f : Fin (m + 1)} {x : ℝ}
    (hlt : e.val < f.val) (he : fanEdgeCell (by omega : 0 < m) r e x)
    (hf : fanEdgeCell (by omega : 0 < m) r f x) : False := by
  have hmpos : 0 < m := by omega
  have hmne : m ≠ 0 := by omega
  unfold fanEdgeCell at he hf
  by_cases he0 : e.val = 0
  · simp [he0] at he
    by_cases hflast : f.val = m
    · simp [hflast, hmne] at hf
      have h0ltlast :
          (⟨0, hmpos⟩ : Fin m) < ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩ := by
        rw [Fin.lt_def]
        change (0 : ℕ) < m - 1
        omega
      have hrneq : r ⟨0, hmpos⟩ ≠ r ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩ :=
        ne_of_lt (hr h0ltlast)
      exact hrneq (he.symm.trans hf)
    · have hf0 : f.val ≠ 0 := by omega
      simp [hf0, hflast] at hf
      have hle : r ⟨0, hmpos⟩ ≤ r ⟨f.val - 1, by omega⟩ := by
        by_cases hf1 : f.val = 1
        · have hfin : (⟨f.val - 1, by omega⟩ : Fin m) = ⟨0, hmpos⟩ := by
            apply Fin.ext
            simp [hf1]
          rw [hfin]
        · exact hr.monotone (by
            rw [Fin.le_def]
            change (0 : ℕ) ≤ f.val - 1
            omega)
      linarith
  · by_cases helast : e.val = m
    · omega
    · simp [he0, helast] at he
      by_cases hflast : f.val = m
      · simp [hflast, hmne] at hf
        have hle : r ⟨e.val, by omega⟩ ≤ r ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩ := by
          exact hr.monotone (by
            rw [Fin.le_def]
            change e.val ≤ m - 1
            omega)
        linarith
      · have hf0 : f.val ≠ 0 := by omega
        simp [hf0, hflast] at hf
        have hle : r ⟨e.val, by omega⟩ ≤ r ⟨f.val - 1, by omega⟩ := by
          exact hr.monotone (by
            rw [Fin.le_def]
            change e.val ≤ f.val - 1
            omega)
        linarith

private lemma fanEdgeCell_disjoint {m : ℕ} (hm2 : 2 ≤ m) {r : Fin m → ℝ}
    (hr : StrictMono r) {e f : Fin (m + 1)} {x : ℝ}
    (hef : e ≠ f) (he : fanEdgeCell (by omega : 0 < m) r e x)
    (hf : fanEdgeCell (by omega : 0 < m) r f x) : False := by
  have hne : e.val ≠ f.val := by intro h; exact hef (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact fanEdgeCell_disjoint_lt hm2 hr hlt he hf
  · exact fanEdgeCell_disjoint_lt hm2 hr hgt hf he

private lemma fanEdge_cell_of_mem_segment_not_endpoints
    {m : ℕ} (hm2 : 2 ≤ m) {c : ℝ} {a : Plane} {v : Fin m → Plane}
    {r : Fin m → ℝ} (hvY : ∀ k, 0 < fanY c a (v k))
    (hvslope : ∀ k, fanSlope c a (v k) = r k) (hr : StrictMono r)
    {e : Fin (m + 1)} {I : Plane}
    (hI : I ∈ segment ℝ (fanVertex a v e) (fanVertex a v (fanSucc e)))
    (hneStart : I ≠ fanVertex a v e)
    (hneEnd : I ≠ fanVertex a v (fanSucc e)) :
    fanEdgeCell (by omega : 0 < m) r e (fanSlope c a I) := by
  have hmpos : 0 < m := by omega
  rw [segment_eq_image_lineMap] at hI
  rcases hI with ⟨t, ht, htI⟩
  by_cases he0 : e.val = 0
  · have hstart : fanVertex a v e = a := by
      simp [fanVertex, he0]
    have hend : fanVertex a v (fanSucc e) = v ⟨0, hmpos⟩ := by
      simp [fanSucc, fanVertex, he0, show ¬(0 = m) by omega]
    have htne : t ≠ 0 := by
      intro ht0
      exact hneStart (by simpa [hstart, hend, ht0] using htI.symm)
    unfold fanEdgeCell
    simp [he0]
    rw [← hvslope ⟨0, hmpos⟩]
    rw [← htI, hstart, hend]
    exact fanSlope_lineMap_radial (ne_of_gt (hvY ⟨0, hmpos⟩)) htne
  · by_cases helast : e.val = m
    · have hstart :
          fanVertex a v e = v ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩ := by
        simp [fanVertex, helast, show ¬(m = 0) by omega]
      have hend : fanVertex a v (fanSucc e) = a := by
        simp [fanSucc, fanVertex, helast]
      have htne : t ≠ 1 := by
        intro ht1
        exact hneEnd (by simpa [hstart, hend, ht1] using htI.symm)
      unfold fanEdgeCell
      simp [helast, show ¬(m = 0) by omega]
      rw [← hvslope ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩]
      rw [← htI, hstart, hend]
      exact fanSlope_lineMap_radial_rev
        (ne_of_gt (hvY ⟨m - 1, Nat.sub_lt hmpos Nat.zero_lt_one⟩)) htne
    · let ip : Fin m := ⟨e.val - 1, by omega⟩
      let iq : Fin m := ⟨e.val, by omega⟩
      have hstart : fanVertex a v e = v ip := by
        simp [fanVertex, he0, ip]
      have hend : fanVertex a v (fanSucc e) = v iq := by
        simp [fanSucc, fanVertex, helast, iq]
      have hltidx : ip < iq := by
        rw [Fin.lt_def]
        dsimp [ip, iq]
        omega
      have hsl : fanSlope c a (v ip) < fanSlope c a (v iq) := by
        rw [hvslope ip, hvslope iq]
        exact hr hltidx
      have htne0 : t ≠ 0 := by
        intro ht0
        exact hneStart (by simpa [hstart, hend, ht0] using htI.symm)
      have htne1 : t ≠ 1 := by
        intro ht1
        exact hneEnd (by simpa [hstart, hend, ht1] using htI.symm)
      have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm htne0)
      have ht1 : t < 1 := lt_of_le_of_ne ht.2 htne1
      unfold fanEdgeCell
      simp [he0, helast]
      rw [← htI, hstart, hend]
      constructor
      · rw [← hvslope ip]
        exact fanSlope_lineMap_gt_left (hvY ip) (hvY iq) hsl ht0 ht1
      · rw [← hvslope iq]
        exact fanSlope_lineMap_lt_right (hvY ip) (hvY iq) hsl ht0 ht1

private lemma zmod_val_add_one_of_lt {n : ℕ} [NeZero n] (hn2 : 1 < n)
    (z : ZMod n) (h : z.val + 1 < n) :
    (z + 1).val = z.val + 1 := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt h]

private lemma zmod_val_add_one_of_last {n : ℕ} [NeZero n] (hn2 : 1 < n)
    (z : ZMod n) (h : z.val + 1 = n) :
    (z + 1).val = 0 := by
  rw [ZMod.val_add, ZMod.val_one'' (by omega), h, Nat.mod_self]

/--
Prove that any set of $n \ge 3$ distinct points in the Euclidean plane, no three of which are collinear, forms the vertex set of some simple (non-self-intersecting) closed polygon.
-/
theorem putnam_1966_b5
(S : Finset (EuclideanSpace ℝ (Fin 2)))
(hcard : S.card ≥ 3)
(hS : ∀ s ⊆ S, s.card = 3 → ¬Collinear ℝ (s : Set (EuclideanSpace ℝ (Fin 2))))
: ∃ L : ZMod S.card → (EuclideanSpace ℝ (Fin 2)), (∀ p ∈ S, ∃! i : ZMod S.card, p = L i) ∧
∀ i j : ZMod S.card, i ≠ j → (∀ I : EuclideanSpace ℝ (Fin 2),
(I ∈ segment ℝ (L i) (L (i + 1)) ∧ I ∈ segment ℝ (L j) (L (j + 1))) →
I = L i ∨ I = L (i + 1) ∨ I = L j ∨ I = L (j + 1)) :=
by
  classical
  have hnzS : NeZero S.card := ⟨by omega⟩
  letI : NeZero S.card := hnzS
  obtain ⟨c, hcinj⟩ := exists_height_inj S
  let H : Finset ℝ := S.image (height c)
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hHne : H.Nonempty := by
    rcases hSne with ⟨p, hp⟩
    exact ⟨height c p, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  have hmin_mem : H.min' hHne ∈ H := Finset.min'_mem H hHne
  rcases Finset.mem_image.mp hmin_mem with ⟨a, ha, haeq⟩
  have ha_min : ∀ p ∈ S, height c a ≤ height c p := by
    intro p hp
    have hpH : height c p ∈ H := Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hle : H.min' hHne ≤ height c p := by
      simpa using Finset.min'_le H (height c p) hpH
    simpa [haeq] using hle
  have ha_strict : ∀ p ∈ S, p ≠ a → height c a < height c p := by
    intro p hp hpa
    exact lt_of_le_of_ne (ha_min p hp) (by
      intro heq
      exact hpa (hcinj hp ha heq.symm))
  let T : Finset Plane := S.erase a
  let m : ℕ := S.card - 1
  have hm2 : 2 ≤ m := by
    dsimp [m]
    omega
  have hmpos : 0 < m := by omega
  have hTcard : T.card = m := by
    dsimp [T, m]
    rw [Finset.card_erase_of_mem ha]
  have hslope_inj : Set.InjOn (fanSlope c a) (T : Set Plane) := by
    intro p hp q hq hsl
    rcases Finset.mem_erase.mp hp with ⟨hpa, hpS⟩
    rcases Finset.mem_erase.mp hq with ⟨hqa, hqS⟩
    by_cases hpq : p = q
    · exact hpq
    exfalso
    have hpY : 0 < fanY c a p := by
      dsimp [fanY]
      linarith [ha_strict p hpS hpa]
    have hqY : 0 < fanY c a q := by
      dsimp [fanY]
      linarith [ha_strict q hqS hqa]
    have hS' : ∀ s ⊆ S, s.card = 3 → ¬Collinear ℝ (s : Set Plane) := by
      intro s hs hc
      simpa using hS s hs hc
    exact (not_collinear_triple_of_hS hS' hpS ha hqS hpa hpq (Ne.symm hqa))
      (collinear_of_fanSlope_eq (ne_of_gt hpY) (ne_of_gt hqY) hsl)
  let R : Finset ℝ := T.image (fanSlope c a)
  have hRcard : R.card = m := by
    dsimp [R]
    rw [Finset.card_image_of_injOn hslope_inj, hTcard]
  let r : Fin m → ℝ := R.orderEmbOfFin hRcard
  have hr : StrictMono r := (R.orderEmbOfFin hRcard).strictMono
  have hrexists : ∀ k : Fin m, ∃! p : Plane, p ∈ T ∧ fanSlope c a p = r k := by
    intro k
    have hrmem : r k ∈ R := by
      dsimp [r]
      exact Finset.orderEmbOfFin_mem R hRcard k
    rcases Finset.mem_image.mp hrmem with ⟨p, hpT, hpSlope⟩
    refine ⟨p, ⟨hpT, hpSlope⟩, ?_⟩
    intro q hq
    exact hslope_inj hq.1 hpT (by rw [hq.2, hpSlope])
  let v : Fin m → Plane := fun k => Classical.choose (ExistsUnique.exists (hrexists k))
  have hv_prop : ∀ k : Fin m, v k ∈ T ∧ fanSlope c a (v k) = r k := by
    intro k
    dsimp [v]
    exact Classical.choose_spec (ExistsUnique.exists (hrexists k))
  have hv_mem : ∀ k : Fin m, v k ∈ T := fun k => (hv_prop k).1
  have hv_slope : ∀ k : Fin m, fanSlope c a (v k) = r k := fun k => (hv_prop k).2
  have hvY : ∀ k : Fin m, 0 < fanY c a (v k) := by
    intro k
    rcases Finset.mem_erase.mp (hv_mem k) with ⟨hva, hvS⟩
    dsimp [fanY]
    linarith [ha_strict (v k) hvS hva]
  have hv_inj : Function.Injective v := by
    intro k l hkl
    apply (R.orderEmbOfFin hRcard).injective
    change r k = r l
    rw [← hv_slope k, ← hv_slope l, hkl]
  let eOf : ZMod S.card → Fin (m + 1) := fun z =>
    ⟨z.val, by
      have hzlt := ZMod.val_lt z
      dsimp [m]
      omega⟩
  let L : ZMod S.card → Plane := fun z => fanVertex a v (eOf z)
  have hLsucc : ∀ z : ZMod S.card, L (z + 1) = fanVertex a v (fanSucc (eOf z)) := by
    intro z
    by_cases hlast : z.val = m
    · have hwrap : (z + 1).val = 0 := by
        exact zmod_val_add_one_of_last (by omega : 1 < S.card) z (by
          dsimp [m] at hlast ⊢
          omega)
      dsimp [L, eOf]
      simp [fanSucc, hlast, hwrap]
    · have hnowrap : (z + 1).val = z.val + 1 := by
        exact zmod_val_add_one_of_lt (by omega : 1 < S.card) z (by
          have hzlt := ZMod.val_lt z
          dsimp [m] at hlast
          omega)
      dsimp [L, eOf]
      simp [fanSucc, hlast, hnowrap]
  have hL_mem : ∀ z : ZMod S.card, L z ∈ S := by
    intro z
    by_cases hz0 : z.val = 0
    · have hz_eq0 : z = 0 := (ZMod.val_eq_zero z).mp hz0
      simpa [L, eOf, fanVertex, hz_eq0] using ha
    · let k : Fin m := ⟨z.val - 1, by
        have hzlt := ZMod.val_lt z
        dsimp [m] at hz0 ⊢
        omega⟩
      have hz_ne0 : z ≠ 0 := by
        intro hz
        exact hz0 ((ZMod.val_eq_zero z).mpr hz)
      have hkT : v k ∈ T := hv_mem k
      have hkS : v k ∈ S := (Finset.mem_erase.mp hkT).2
      simpa [L, eOf, fanVertex, hz_ne0, k] using hkS
  have hL_inj : Function.Injective L := by
    intro x y hxy
    apply ZMod.val_injective S.card
    by_cases hx0 : x.val = 0
    · by_cases hy0 : y.val = 0
      · omega
      · let ky : Fin m := ⟨y.val - 1, by
          have hylt := ZMod.val_lt y
          dsimp [m] at hy0 ⊢
          omega⟩
        have hx_eq0 : x = 0 := (ZMod.val_eq_zero x).mp hx0
        have hy_ne0 : y ≠ 0 := by
          intro hy
          exact hy0 ((ZMod.val_eq_zero y).mpr hy)
        have hxL : L x = a := by
          simp [L, eOf, fanVertex, hx_eq0]
        have hyL : L y = v ky := by
          simp [L, eOf, fanVertex, hy_ne0, ky]
        have hya : v ky = a := by
          rw [← hyL, ← hxy, hxL]
        exact False.elim ((Finset.mem_erase.mp (hv_mem ky)).1 hya)
    · by_cases hy0 : y.val = 0
      · let kx : Fin m := ⟨x.val - 1, by
          have hxlt := ZMod.val_lt x
          dsimp [m] at hx0 ⊢
          omega⟩
        have hx_ne0 : x ≠ 0 := by
          intro hx
          exact hx0 ((ZMod.val_eq_zero x).mpr hx)
        have hy_eq0 : y = 0 := (ZMod.val_eq_zero y).mp hy0
        have hxL : L x = v kx := by
          simp [L, eOf, fanVertex, hx_ne0, kx]
        have hyL : L y = a := by
          simp [L, eOf, fanVertex, hy_eq0]
        have hxa : v kx = a := by
          rw [← hxL, hxy, hyL]
        exact False.elim ((Finset.mem_erase.mp (hv_mem kx)).1 hxa)
      · let kx : Fin m := ⟨x.val - 1, by
          have hxlt := ZMod.val_lt x
          dsimp [m] at hx0 ⊢
          omega⟩
        let ky : Fin m := ⟨y.val - 1, by
          have hylt := ZMod.val_lt y
          dsimp [m] at hy0 ⊢
          omega⟩
        have hx_ne0 : x ≠ 0 := by
          intro hx
          exact hx0 ((ZMod.val_eq_zero x).mpr hx)
        have hy_ne0 : y ≠ 0 := by
          intro hy
          exact hy0 ((ZMod.val_eq_zero y).mpr hy)
        have hxL : L x = v kx := by
          simp [L, eOf, fanVertex, hx_ne0, kx]
        have hyL : L y = v ky := by
          simp [L, eOf, fanVertex, hy_ne0, ky]
        have hvxy : v kx = v ky := by
          rw [← hxL, hxy, hyL]
        have hkxy : kx = ky := hv_inj hvxy
        have hvals : x.val = y.val := by
          have := congrArg Fin.val hkxy
          dsimp [kx, ky] at this
          omega
        exact hvals
  have hImage_eq : Finset.image L Finset.univ = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨z, -, rfl⟩
      exact hL_mem z
    · have hcardImage : (Finset.image L Finset.univ).card = S.card := by
        rw [Finset.card_image_of_injOn]
        · simp [ZMod.card]
        · intro x _ y _ hxy
          exact hL_inj hxy
      simp [hcardImage]
  refine ⟨L, ?_, ?_⟩
  · intro p hp
    have hpImage : p ∈ Finset.image L Finset.univ := by
      simpa [hImage_eq] using hp
    rcases Finset.mem_image.mp hpImage with ⟨i, -, hi⟩
    refine ⟨i, hi.symm, ?_⟩
    intro j hj
    apply hL_inj
    rw [hi, ← hj]
  · intro i j hij I hI
    by_cases hi0 : I = L i
    · exact Or.inl hi0
    by_cases hi1 : I = L (i + 1)
    · exact Or.inr (Or.inl hi1)
    by_cases hj0 : I = L j
    · exact Or.inr (Or.inr (Or.inl hj0))
    by_cases hj1 : I = L (j + 1)
    · exact Or.inr (Or.inr (Or.inr hj1))
    exfalso
    have heij : eOf i ≠ eOf j := by
      intro heq
      apply hij
      apply ZMod.val_injective S.card
      exact congrArg Fin.val heq
    have hiSeg :
        I ∈ segment ℝ (fanVertex a v (eOf i)) (fanVertex a v (fanSucc (eOf i))) := by
      simpa [L, hLsucc i] using hI.1
    have hjSeg :
        I ∈ segment ℝ (fanVertex a v (eOf j)) (fanVertex a v (fanSucc (eOf j))) := by
      simpa [L, hLsucc j] using hI.2
    have hcelli : fanEdgeCell (by omega : 0 < m) r (eOf i) (fanSlope c a I) :=
      fanEdge_cell_of_mem_segment_not_endpoints hm2 hvY hv_slope hr hiSeg
        (by simpa [L] using hi0)
        (by simpa [hLsucc i] using hi1)
    have hcellj : fanEdgeCell (by omega : 0 < m) r (eOf j) (fanSlope c a I) :=
      fanEdge_cell_of_mem_segment_not_endpoints hm2 hvY hv_slope hr hjSeg
        (by simpa [L] using hj0)
        (by simpa [hLsucc j] using hj1)
    exact fanEdgeCell_disjoint hm2 hr heij hcelli hcellj
