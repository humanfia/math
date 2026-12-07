import Mathlib

open Set Function

private lemma putnam_1964_a3_cube_split (u v w : ℝ) :
    (w - u) ^ 3 - (v - u) ^ 3 - (w - v) ^ 3 =
      3 * ((v - u) * (w - v) * ((v - u) + (w - v))) := by
  ring

private def putnam_1964_a3_gapEnergy : List ℝ → ℝ
  | u :: v :: t => (v - u) ^ 3 + putnam_1964_a3_gapEnergy (v :: t)
  | _ => 0

private def putnam_1964_a3_gapLengthSum : List ℝ → ℝ
  | u :: v :: t => (v - u) + putnam_1964_a3_gapLengthSum (v :: t)
  | _ => 0

private def putnam_1964_a3_gapControlled (δ : ℝ) : List ℝ → Prop
  | u :: v :: t =>
      0 ≤ v - u ∧ v - u ≤ δ ∧ putnam_1964_a3_gapControlled δ (v :: t)
  | _ => True

private lemma putnam_1964_a3_gapEnergy_le_of_gapControlled
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ l : List ℝ,
      putnam_1964_a3_gapControlled δ l →
        putnam_1964_a3_gapEnergy l ≤ δ ^ 2 * putnam_1964_a3_gapLengthSum l
  | [], _ => by simp [putnam_1964_a3_gapEnergy, putnam_1964_a3_gapLengthSum]
  | [_], _ => by simp [putnam_1964_a3_gapEnergy, putnam_1964_a3_gapLengthSum]
  | u :: v :: t, hctrl => by
      rcases hctrl with ⟨hgap_nonneg, hgap_le, htail⟩
      have htail_le :=
        putnam_1964_a3_gapEnergy_le_of_gapControlled hδ (v :: t) htail
      have hterm : (v - u) ^ 3 ≤ δ ^ 2 * (v - u) := by
        have hs : (v - u) ^ 2 ≤ δ ^ 2 := by
          nlinarith [hgap_nonneg, hgap_le, hδ]
        calc
          (v - u) ^ 3 = (v - u) ^ 2 * (v - u) := by ring
          _ ≤ δ ^ 2 * (v - u) := mul_le_mul_of_nonneg_right hs hgap_nonneg
      simp [putnam_1964_a3_gapEnergy, putnam_1964_a3_gapLengthSum]
      nlinarith

private lemma putnam_1964_a3_gapEnergy_nonneg_of_gapControlled {δ : ℝ} :
    ∀ l : List ℝ,
      putnam_1964_a3_gapControlled δ l →
        0 ≤ putnam_1964_a3_gapEnergy l
  | [], _ => by simp [putnam_1964_a3_gapEnergy]
  | [_], _ => by simp [putnam_1964_a3_gapEnergy]
  | u :: v :: t, hctrl => by
      rcases hctrl with ⟨hgap_nonneg, _hgap_le, htail⟩
      have htail_nonneg :=
        putnam_1964_a3_gapEnergy_nonneg_of_gapControlled (v :: t) htail
      have hcube : 0 ≤ (v - u) ^ 3 := pow_nonneg hgap_nonneg 3
      simp [putnam_1964_a3_gapEnergy]
      linarith

private noncomputable def putnam_1964_a3_points (x : ℕ → ℝ) : ℕ → List ℝ
  | 0 => [0, 1]
  | n + 1 => (putnam_1964_a3_points x n).orderedInsert (· ≤ ·) (x n)

private lemma putnam_1964_a3_mem_points (x : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    y ∈ putnam_1964_a3_points x n ↔
      y = 0 ∨ y = 1 ∨ ∃ i < n, y = x i := by
  induction n with
  | zero =>
      simp [putnam_1964_a3_points]
  | succ n ih =>
      simp only [putnam_1964_a3_points, List.mem_orderedInsert, ih]
      constructor
      · intro h
        rcases h with h | h | h | h
        · exact Or.inr (Or.inr ⟨n, Nat.lt_succ_self n, h⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases h with ⟨i, hi, rfl⟩
          exact Or.inr (Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩)
      · intro h
        rcases h with h | h | ⟨i, hi, hyi⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨i, hi, hyi⟩))
          · exact Or.inl hyi

private lemma putnam_1964_a3_points_pairwise_le (x : ℕ → ℝ) (n : ℕ) :
    (putnam_1964_a3_points x n).Pairwise (· ≤ ·) := by
  induction n with
  | zero =>
      simp [putnam_1964_a3_points]
  | succ n ih =>
      simpa [putnam_1964_a3_points] using
        (List.Pairwise.orderedInsert (r := (· ≤ ·)) (x n)
          (putnam_1964_a3_points x n) ih)

private lemma putnam_1964_a3_mem_points_mono
    (x : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) {z : ℝ} :
    z ∈ putnam_1964_a3_points x m → z ∈ putnam_1964_a3_points x n := by
  intro hz
  rcases (putnam_1964_a3_mem_points x m z).mp hz with h0 | h1 | ⟨i, hi, hzi⟩
  · exact (putnam_1964_a3_mem_points x n z).mpr (Or.inl h0)
  · exact (putnam_1964_a3_mem_points x n z).mpr (Or.inr (Or.inl h1))
  · exact (putnam_1964_a3_mem_points x n z).mpr
      (Or.inr (Or.inr ⟨i, lt_of_lt_of_le hi hmn, hzi⟩))

private lemma putnam_1964_a3_points_cons_zero
    (x : ℕ → ℝ) (hxin : range x ⊆ Ioo 0 1) (n : ℕ) :
    ∃ t, putnam_1964_a3_points x n = 0 :: t := by
  induction n with
  | zero =>
      exact ⟨[1], rfl⟩
  | succ n ih =>
      rcases ih with ⟨t, ht⟩
      have hx0 : ¬ x n ≤ 0 := not_le.mpr ((hxin ⟨n, rfl⟩).1)
      simp [putnam_1964_a3_points, ht, List.orderedInsert_cons, hx0]

private lemma putnam_1964_a3_points_split
    (x : ℕ → ℝ)
    (hxin : range x ⊆ Ioo 0 1)
    (hxinj : Injective x) (n : ℕ) :
    ∃ l u v r,
      putnam_1964_a3_points x n = l ++ u :: v :: r ∧
      putnam_1964_a3_points x (n + 1) = l ++ u :: x n :: v :: r ∧
      u < x n ∧ x n < v := by
  classical
  let pts := putnam_1964_a3_points x n
  let z := x n
  let p : ℝ → Bool := fun y => y < z
  have hzmem : z ∈ Ioo (0 : ℝ) 1 := hxin ⟨n, rfl⟩
  have hnot : z ∉ pts := by
    intro h
    rcases (putnam_1964_a3_mem_points x n z).mp h with h0 | h1 | ⟨i, hi, hxi⟩
    · linarith [hzmem.1]
    · linarith [hzmem.2]
    · have hin : i = n := hxinj hxi.symm
      omega
  have htake_ne : pts.takeWhile p ≠ [] := by
    rcases putnam_1964_a3_points_cons_zero x hxin n with ⟨t, ht⟩
    dsimp [pts]
    rw [ht]
    simp [p, z, hzmem.1]
  have hdrop_ne : pts.dropWhile p ≠ [] := by
    intro hdrop
    have h1mem : (1 : ℝ) ∈ pts := by
      dsimp [pts]
      exact (putnam_1964_a3_mem_points x n 1).mpr (Or.inr (Or.inl rfl))
    have hall := (List.dropWhile_eq_nil_iff.mp hdrop) 1 h1mem
    have hzle1 : z ≤ 1 := le_of_lt hzmem.2
    have hbad : 1 < z := by simpa [p, z] using hall
    linarith
  let take := pts.takeWhile p
  let drop := pts.dropWhile p
  let u := take.getLast htake_ne
  let v := drop.head hdrop_ne
  rcases List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast htake_ne) with ⟨l, htake⟩
  rcases List.head?_eq_some_iff.mp (List.head?_eq_some_head hdrop_ne) with ⟨r, hdrop⟩
  change take = l ++ [u] at htake
  change drop = v :: r at hdrop
  have htake_drop : take ++ drop = pts := by
    simp [take, drop, List.takeWhile_append_dropWhile (p := p) (l := pts)]
  have hpts : pts = l ++ u :: v :: r := by
    rw [← htake_drop, htake, hdrop]
    simp
  have hinsert : putnam_1964_a3_points x (n + 1) = l ++ u :: z :: v :: r := by
    have hsucc : putnam_1964_a3_points x (n + 1) =
        pts.orderedInsert (· ≤ ·) z := rfl
    have hordered : pts.orderedInsert (· ≤ ·) z = take ++ z :: drop := by
      simpa [take, drop] using List.orderedInsert_eq_take_drop (r := (· ≤ ·)) (a := z) (l := pts)
    rw [hsucc, hordered, htake, hdrop]
    simp [z]
  have hu_mem_take : u ∈ take := by
    rw [htake]
    simp
  have hu_lt : u < z := by
    have hp := List.mem_takeWhile_imp hu_mem_take
    simpa [take, p, z] using hp
  have hv_ge : z ≤ v := by
    have hp := List.head_dropWhile_not p hdrop_ne
    exact not_lt.mp (by simpa [drop, p, v, z] using hp)
  have hv_mem_pts : v ∈ pts := by
    have hv_mem_drop : v ∈ drop := by
      rw [hdrop]
      simp
    exact (List.dropWhile_suffix (l := pts) p).subset hv_mem_drop
  have hz_lt_v : z < v := lt_of_le_of_ne hv_ge (by
    intro hzv
    exact hnot (hzv ▸ hv_mem_pts))
  exact ⟨l, u, v, r, hpts, by simpa [z] using hinsert, hu_lt, hz_lt_v⟩

private lemma putnam_1964_a3_split_sSup_sInf
    (x : ℕ → ℝ)
    (hxin : range x ⊆ Ioo 0 1) (n : ℕ)
    {l : List ℝ} {u v : ℝ} {r : List ℝ}
    (hsplit : putnam_1964_a3_points x n = l ++ u :: v :: r)
    (hu : u < x n) (hv : x n < v) :
    sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}) = u ∧
      sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) = v := by
  classical
  let leftSet : Set ℝ := {0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}
  let rightSet : Set ℝ := {1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}
  have hzmem : x n ∈ Ioo (0 : ℝ) 1 := hxin ⟨n, rfl⟩
  have hpair : (l ++ u :: v :: r).Pairwise (· ≤ ·) := by
    simpa [hsplit] using putnam_1964_a3_points_pairwise_le x n
  have h_l_tail : ∀ a ∈ l, ∀ b ∈ u :: v :: r, a ≤ b :=
    (List.pairwise_append.mp hpair).2.2
  have h_uvr : (u :: v :: r).Pairwise (· ≤ ·) :=
    (List.pairwise_append.mp hpair).2.1
  have h_vr : (v :: r).Pairwise (· ≤ ·) :=
    (List.pairwise_cons.mp h_uvr).2
  have hu_mem_points : u ∈ putnam_1964_a3_points x n := by
    rw [hsplit]
    simp
  have hv_mem_points : v ∈ putnam_1964_a3_points x n := by
    rw [hsplit]
    simp
  have hu_mem_left : u ∈ leftSet := by
    rcases (putnam_1964_a3_mem_points x n u).mp hu_mem_points with h0 | h1 | hex
    · exact Or.inl h0
    · linarith [h1, hu, hzmem.2]
    · exact Or.inr ⟨hu, hex⟩
  have hv_mem_right : v ∈ rightSet := by
    rcases (putnam_1964_a3_mem_points x n v).mp hv_mem_points with h0 | h1 | hex
    · linarith [h0, hv, hzmem.1]
    · exact Or.inl h1
    · exact Or.inr ⟨hv, hex⟩
  have hleft_upper : ∀ p ∈ leftSet, p ≤ u := by
    intro p hp
    have hp_lt : p < x n := by
      rcases hp with hp0 | hpold
      · rw [hp0]
        exact hzmem.1
      · exact hpold.1
    have hp_points : p ∈ putnam_1964_a3_points x n := by
      rcases hp with hp0 | hpold
      · exact (putnam_1964_a3_mem_points x n p).mpr (Or.inl hp0)
      · rcases hpold.2 with ⟨i, hi, hpi⟩
        exact (putnam_1964_a3_mem_points x n p).mpr
          (Or.inr (Or.inr ⟨i, hi, hpi⟩))
    rw [hsplit] at hp_points
    simp at hp_points
    rcases hp_points with hp_l | rfl | rfl | hp_r
    · exact h_l_tail p hp_l u (by simp)
    · exact le_rfl
    · linarith
    · have hvp : v ≤ p := List.rel_of_pairwise_cons h_vr hp_r
      linarith
  have hright_lower : ∀ p ∈ rightSet, v ≤ p := by
    intro p hp
    have hp_gt : x n < p := by
      rcases hp with hp1 | hpold
      · rw [hp1]
        exact hzmem.2
      · exact hpold.1
    have hp_points : p ∈ putnam_1964_a3_points x n := by
      rcases hp with hp1 | hpold
      · exact (putnam_1964_a3_mem_points x n p).mpr (Or.inr (Or.inl hp1))
      · rcases hpold.2 with ⟨i, hi, hpi⟩
        exact (putnam_1964_a3_mem_points x n p).mpr
          (Or.inr (Or.inr ⟨i, hi, hpi⟩))
    rw [hsplit] at hp_points
    simp at hp_points
    rcases hp_points with hp_l | rfl | rfl | hp_r
    · have hpu : p ≤ u := h_l_tail p hp_l u (by simp)
      linarith
    · linarith
    · exact le_rfl
    · exact List.rel_of_pairwise_cons h_vr hp_r
  have hleft_greatest : IsGreatest leftSet u := ⟨hu_mem_left, hleft_upper⟩
  have hright_least : IsLeast rightSet v := ⟨hv_mem_right, hright_lower⟩
  constructor
  · simpa [leftSet] using hleft_greatest.csSup_eq
  · simpa [rightSet] using hright_least.csInf_eq

private lemma putnam_1964_a3_gapEnergy_append_insert
    (l : List ℝ) (u z v : ℝ) (r : List ℝ) :
    putnam_1964_a3_gapEnergy (l ++ u :: z :: v :: r) =
      putnam_1964_a3_gapEnergy (l ++ u :: v :: r) -
        ((v - u) ^ 3 - (z - u) ^ 3 - (v - z) ^ 3) := by
  induction l with
  | nil =>
      simp [putnam_1964_a3_gapEnergy]
      ring
  | cons y ys ih =>
      cases ys with
      | nil =>
          simp [putnam_1964_a3_gapEnergy]
          ring
      | cons w ws =>
          change
            (w - y) ^ 3 + putnam_1964_a3_gapEnergy (w :: ws ++ u :: z :: v :: r) =
              (w - y) ^ 3 + putnam_1964_a3_gapEnergy (w :: ws ++ u :: v :: r) -
                ((v - u) ^ 3 - (z - u) ^ 3 - (v - z) ^ 3)
          rw [ih]
          ring

private lemma putnam_1964_a3_gapLengthSum_append_insert
    (l : List ℝ) (u z v : ℝ) (r : List ℝ) :
    putnam_1964_a3_gapLengthSum (l ++ u :: z :: v :: r) =
      putnam_1964_a3_gapLengthSum (l ++ u :: v :: r) := by
  induction l with
  | nil =>
      simp [putnam_1964_a3_gapLengthSum]
      ring
  | cons y ys ih =>
      cases ys with
      | nil =>
          simp [putnam_1964_a3_gapLengthSum]
          ring
      | cons w ws =>
          change
            (w - y) + putnam_1964_a3_gapLengthSum (w :: ws ++ u :: z :: v :: r) =
              (w - y) + putnam_1964_a3_gapLengthSum (w :: ws ++ u :: v :: r)
          rw [ih]

private lemma putnam_1964_a3_gapLengthSum_points
    (x : ℕ → ℝ)
    (hxin : range x ⊆ Ioo 0 1)
    (hxinj : Injective x) (n : ℕ) :
    putnam_1964_a3_gapLengthSum (putnam_1964_a3_points x n) = 1 := by
  induction n with
  | zero =>
      simp [putnam_1964_a3_points, putnam_1964_a3_gapLengthSum]
  | succ n ih =>
      rcases putnam_1964_a3_points_split x hxin hxinj n with
        ⟨l, u, v, r, hsplit, hsucc, _hu, _hv⟩
      rw [hsucc]
      rw [putnam_1964_a3_gapLengthSum_append_insert]
      rw [← hsplit]
      exact ih

private lemma putnam_1964_a3_exists_endpoint_net
    (x : ℕ → ℝ)
    (hxdense : range x ⊆ Ioo 0 1 ∧ closure (range x) ⊇ Ioo 0 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ y ∈ Icc (0 : ℝ) 1,
      ∃ z ∈ putnam_1964_a3_points x N, dist y z < ε := by
  classical
  let U : Option ℕ → Set ℝ
    | none => Metric.ball (0 : ℝ) ε ∪ Metric.ball (1 : ℝ) ε
    | some i => Metric.ball (x i) ε
  have hUopen : ∀ o, IsOpen (U o) := by
    intro o
    cases o with
    | none =>
        exact Metric.isOpen_ball.union Metric.isOpen_ball
    | some i =>
        exact Metric.isOpen_ball
  have hcover : Icc (0 : ℝ) 1 ⊆ ⋃ o, U o := by
    intro y hy
    by_cases hy0 : y = 0
    · refine mem_iUnion.mpr ⟨none, ?_⟩
      simp [U, hy0, hε]
    by_cases hy1 : y = 1
    · refine mem_iUnion.mpr ⟨none, ?_⟩
      simp [U, hy1, hε]
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 := by
      constructor
      · exact lt_of_le_of_ne hy.1 (Ne.symm hy0)
      · exact lt_of_le_of_ne hy.2 hy1
    have hycl : y ∈ closure (range x) := hxdense.2 hyIoo
    rcases (Metric.mem_closure_iff.mp hycl) ε hε with ⟨z, hzrange, hdist⟩
    rcases hzrange with ⟨i, rfl⟩
    refine mem_iUnion.mpr ⟨some i, ?_⟩
    simpa [U, dist_comm] using hdist
  rcases (isCompact_Icc.elim_finite_subcover U hUopen hcover) with ⟨t, htcover⟩
  let idx : Option ℕ → ℕ
    | none => 0
    | some i => i + 1
  let N := t.sup idx
  refine ⟨N, ?_⟩
  intro y hy
  have hycover : ∃ o ∈ t, y ∈ U o := by
    simpa using htcover hy
  rcases hycover with ⟨o, ho, hyU⟩
  cases o with
  | none =>
      have hyU' : y ∈ Metric.ball (0 : ℝ) ε ∪ Metric.ball (1 : ℝ) ε := by
        simpa [U] using hyU
      rcases hyU' with hy0 | hy1
      · refine ⟨0, ?_, ?_⟩
        · exact (putnam_1964_a3_mem_points x N 0).mpr (Or.inl rfl)
        · simpa [Metric.mem_ball] using hy0
      · refine ⟨1, ?_, ?_⟩
        · exact (putnam_1964_a3_mem_points x N 1).mpr (Or.inr (Or.inl rfl))
        · simpa [Metric.mem_ball] using hy1
  | some i =>
      have hiN_succ : i + 1 ≤ N := by
        exact Finset.le_sup (s := t) (f := idx) ho
      have hiN : i < N := by omega
      refine ⟨x i, ?_, ?_⟩
      · exact (putnam_1964_a3_mem_points x N (x i)).mpr
          (Or.inr (Or.inr ⟨i, hiN, rfl⟩))
      · simpa [U, Metric.mem_ball, dist_comm] using hyU

private lemma putnam_1964_a3_midpoint_dist_left
    {u v q : ℝ} (hqu : q ≤ u) (huv : u ≤ v) :
    (v - u) / 2 ≤ dist ((u + v) / 2) q := by
  rw [Real.dist_eq]
  have hqm : q ≤ (u + v) / 2 := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hqm)]
  linarith

private lemma putnam_1964_a3_midpoint_dist_right
    {u v q : ℝ} (hvq : v ≤ q) (huv : u ≤ v) :
    (v - u) / 2 ≤ dist ((u + v) / 2) q := by
  rw [Real.dist_eq]
  have hmq : (u + v) / 2 ≤ q := by linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hmq)]
  linarith

private lemma putnam_1964_a3_gapControlled_suffix_of_net
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ pre suffix : List ℝ,
      (pre ++ suffix).Pairwise (· ≤ ·) →
      (∀ z ∈ pre ++ suffix, z ∈ Icc (0 : ℝ) 1) →
      (∀ y ∈ Icc (0 : ℝ) 1, ∃ z ∈ pre ++ suffix, dist y z < δ / 2) →
      putnam_1964_a3_gapControlled δ suffix
  | pre, [], _hpair, _hin, _hnet => by
      simp [putnam_1964_a3_gapControlled]
  | pre, [_u], _hpair, _hin, _hnet => by
      simp [putnam_1964_a3_gapControlled]
  | pre, u :: v :: t, hpair, hin, hnet => by
      have hsuffix_pair : (u :: v :: t).Pairwise (· ≤ ·) :=
        (List.pairwise_append.mp hpair).2.1
      have huv : u ≤ v := List.rel_of_pairwise_cons hsuffix_pair (by simp)
      have htail_pair : (v :: t).Pairwise (· ≤ ·) :=
        (List.pairwise_cons.mp hsuffix_pair).2
      have hgap_nonneg : 0 ≤ v - u := sub_nonneg.mpr huv
      have hgap_le : v - u ≤ δ := by
        by_contra hle
        have hδlt : δ < v - u := lt_of_not_ge hle
        let m : ℝ := (u + v) / 2
        have huIcc : u ∈ Icc (0 : ℝ) 1 := hin u (by simp)
        have hvIcc : v ∈ Icc (0 : ℝ) 1 := hin v (by simp)
        have hmIcc : m ∈ Icc (0 : ℝ) 1 := by
          constructor <;> dsimp [m] <;>
            linarith [huIcc.1, huIcc.2, hvIcc.1, hvIcc.2]
        rcases hnet m hmIcc with ⟨q, hqmem, hqdist⟩
        have hhalf : δ / 2 < (v - u) / 2 := by linarith
        have hdist_lower : (v - u) / 2 ≤ dist m q := by
          simp at hqmem
          rcases hqmem with hqpre | rfl | rfl | hqt
          · have hpre_le : q ≤ u := (List.pairwise_append.mp hpair).2.2 q hqpre u (by simp)
            exact putnam_1964_a3_midpoint_dist_left hpre_le huv
          · exact putnam_1964_a3_midpoint_dist_left le_rfl huv
          · exact putnam_1964_a3_midpoint_dist_right le_rfl huv
          · have hvq : v ≤ q := List.rel_of_pairwise_cons htail_pair hqt
            exact putnam_1964_a3_midpoint_dist_right hvq huv
        linarith
      have htail_ctrl :
          putnam_1964_a3_gapControlled δ (v :: t) := by
        apply putnam_1964_a3_gapControlled_suffix_of_net hδ (pre ++ [u]) (v :: t)
        · simpa [List.append_assoc] using hpair
        · intro z hz
          apply hin z
          simpa [List.append_assoc] using hz
        · intro y hy
          rcases hnet y hy with ⟨z, hz, hdist⟩
          exact ⟨z, by simpa [List.append_assoc] using hz, hdist⟩
      exact ⟨hgap_nonneg, hgap_le, htail_ctrl⟩

private lemma putnam_1964_a3_gapControlled_of_net
    (x : ℕ → ℝ) (hxin : range x ⊆ Ioo 0 1) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ)
    (hnet : ∀ y ∈ Icc (0 : ℝ) 1,
      ∃ z ∈ putnam_1964_a3_points x n, dist y z < δ / 2) :
    putnam_1964_a3_gapControlled δ (putnam_1964_a3_points x n) := by
  apply putnam_1964_a3_gapControlled_suffix_of_net hδ [] (putnam_1964_a3_points x n)
  · simpa using putnam_1964_a3_points_pairwise_le x n
  · intro z hz
    rcases (putnam_1964_a3_mem_points x n z).mp hz with h0 | h1 | ⟨i, _hi, hzi⟩
    · rw [h0]
      exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]
      exact ⟨zero_le_one, le_rfl⟩
    · rw [hzi]
      exact ⟨(hxin ⟨i, rfl⟩).1.le, (hxin ⟨i, rfl⟩).2.le⟩
  · intro y hy
    simpa using hnet y hy

private lemma putnam_1964_a3_gapEnergy_tendsto_zero
    (x : ℕ → ℝ)
    (hxdense : range x ⊆ Ioo 0 1 ∧ closure (range x) ⊇ Ioo 0 1)
    (hxinj : Injective x) :
    Filter.Tendsto (fun n ↦ putnam_1964_a3_gapEnergy (putnam_1964_a3_points x n))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := Real.sqrt ε / 2
  have hδ : 0 < δ := by
    exact half_pos (Real.sqrt_pos.mpr hε)
  have hδsq : δ ^ 2 < ε := by
    have hsqrt_sq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
    dsimp [δ]
    nlinarith [hsqrt_sq, hε]
  have hδhalf : 0 < δ / 2 := half_pos hδ
  rcases putnam_1964_a3_exists_endpoint_net x hxdense hδhalf with ⟨N, hnetN⟩
  refine ⟨N, ?_⟩
  intro n hnN
  have hnetn : ∀ y ∈ Icc (0 : ℝ) 1,
      ∃ z ∈ putnam_1964_a3_points x n, dist y z < δ / 2 := by
    intro y hy
    rcases hnetN y hy with ⟨z, hzN, hdist⟩
    exact ⟨z, putnam_1964_a3_mem_points_mono x hnN hzN, hdist⟩
  have hctrl := putnam_1964_a3_gapControlled_of_net x hxdense.1 hδ n hnetn
  have hE_nonneg :=
    putnam_1964_a3_gapEnergy_nonneg_of_gapControlled
      (putnam_1964_a3_points x n) hctrl
  have hE_le :=
    putnam_1964_a3_gapEnergy_le_of_gapControlled hδ.le
      (putnam_1964_a3_points x n) hctrl
  have hlen := putnam_1964_a3_gapLengthSum_points x hxdense.1 hxinj n
  have hE_le_sq : putnam_1964_a3_gapEnergy (putnam_1964_a3_points x n) ≤ δ ^ 2 := by
    nlinarith
  rw [Real.dist_eq]
  rw [sub_zero, abs_of_nonneg hE_nonneg]
  exact lt_of_le_of_lt hE_le_sq hδsq

private lemma putnam_1964_a3_gapEnergy_succ
    (x a b : ℕ → ℝ)
    (hxin : range x ⊆ Ioo 0 1)
    (hxinj : Injective x)
    (ha : a = fun n ↦ x n - sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}))
    (hb : b = fun n ↦ sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) - x n)
    (n : ℕ) :
    putnam_1964_a3_gapEnergy (putnam_1964_a3_points x (n + 1)) =
      putnam_1964_a3_gapEnergy (putnam_1964_a3_points x n) -
        3 * (a n * b n * (a n + b n)) := by
  rcases putnam_1964_a3_points_split x hxin hxinj n with
    ⟨l, u, v, r, hsplit, hsucc, hu, hv⟩
  have hsSupInf := putnam_1964_a3_split_sSup_sInf x hxin n hsplit hu hv
  have hsleft : sSup (insert 0 {p : ℝ | p < x n ∧ ∃ i < n, p = x i}) = u := by
    simpa using hsSupInf.1
  have hsright : sInf (insert 1 {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) = v := by
    simpa using hsSupInf.2
  have ha_n : a n = x n - u := by
    simp [ha, hsleft]
  have hb_n : b n = v - x n := by
    simp [hb, hsright]
  rw [hsucc, hsplit]
  rw [putnam_1964_a3_gapEnergy_append_insert]
  rw [putnam_1964_a3_cube_split]
  rw [ha_n, hb_n]

private lemma putnam_1964_a3_term_nonneg
    (x a b : ℕ → ℝ)
    (hxin : range x ⊆ Ioo 0 1)
    (hxinj : Injective x)
    (ha : a = fun n ↦ x n - sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}))
    (hb : b = fun n ↦ sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) - x n)
    (n : ℕ) :
    0 ≤ a n * b n * (a n + b n) := by
  rcases putnam_1964_a3_points_split x hxin hxinj n with
    ⟨l, u, v, r, hsplit, _hsucc, hu, hv⟩
  have hsSupInf := putnam_1964_a3_split_sSup_sInf x hxin n hsplit hu hv
  have hsleft : sSup (insert 0 {p : ℝ | p < x n ∧ ∃ i < n, p = x i}) = u := by
    simpa using hsSupInf.1
  have hsright : sInf (insert 1 {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) = v := by
    simpa using hsSupInf.2
  have ha_n : a n = x n - u := by
    simp [ha, hsleft]
  have hb_n : b n = v - x n := by
    simp [hb, hsright]
  have ha_pos : 0 < a n := by
    rw [ha_n]
    linarith
  have hb_pos : 0 < b n := by
    rw [hb_n]
    linarith
  exact mul_nonneg (mul_nonneg ha_pos.le hb_pos.le) (add_nonneg ha_pos.le hb_pos.le)

private lemma putnam_1964_a3_finite_sum_identity
    (x a b : ℕ → ℝ)
    (hxin : range x ⊆ Ioo 0 1)
    (hxinj : Injective x)
    (ha : a = fun n ↦ x n - sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}))
    (hb : b = fun n ↦ sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) - x n)
    (n : ℕ) :
    putnam_1964_a3_gapEnergy (putnam_1964_a3_points x n) +
        3 * (∑ i ∈ Finset.range n, a i * b i * (a i + b i)) = 1 := by
  induction n with
  | zero =>
      simp [putnam_1964_a3_points, putnam_1964_a3_gapEnergy]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      rw [putnam_1964_a3_gapEnergy_succ x a b hxin hxinj ha hb n]
      linarith

/--
The distinct points $x_n$ are dense in the interval $(0, 1)$. For all $n \geq 1$, $x_1, x_2, \dots , x_{n-1}$ divide $(0, 1)$ into $n$ sub-intervals, one of which must contain $x_n$. This part is divided by $x_n$ into two sub-intervals, lengths $a_n$ and $b_n$. Prove that $\sum_{n=1}^{\infty} a_nb_n(a_n + b_n) = \frac{1}{3}$.
-/
theorem putnam_1964_a3
(x a b : ℕ → ℝ)
(hxdense : range x ⊆ Ioo 0 1 ∧ closure (range x) ⊇ Ioo 0 1)
(hxinj : Injective x)
(ha : a = fun n ↦ x n - sSup ({0} ∪ {p : ℝ | p < x n ∧ ∃ i < n, p = x i}))
(hb : b = fun n ↦ sInf ({1} ∪ {p : ℝ | p > x n ∧ ∃ i < n, p = x i}) - x n)
: (∑' n : ℕ, a n * b n * (a n + b n) = 1 / 3) :=
by
  let f : ℕ → ℝ := fun n ↦ a n * b n * (a n + b n)
  have hf_nonneg : ∀ n, 0 ≤ f n := by
    intro n
    exact putnam_1964_a3_term_nonneg x a b hxdense.1 hxinj ha hb n
  have hE := putnam_1964_a3_gapEnergy_tendsto_zero x hxdense hxinj
  have hpartial_eq :
      ∀ n, (∑ i ∈ Finset.range n, f i) =
        (1 - putnam_1964_a3_gapEnergy (putnam_1964_a3_points x n)) / 3 := by
    intro n
    have hid := putnam_1964_a3_finite_sum_identity x a b hxdense.1 hxinj ha hb n
    dsimp [f]
    linarith
  have hpartial_tendsto :
      Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i)
        Filter.atTop (nhds (1 / 3 : ℝ)) := by
    have hconv :
        Filter.Tendsto
          (fun n ↦ (1 - putnam_1964_a3_gapEnergy (putnam_1964_a3_points x n)) / 3)
          Filter.atTop (nhds ((1 - 0) / 3 : ℝ)) :=
      (hE.const_sub 1).div_const 3
    have hconv' :
        Filter.Tendsto
          (fun n ↦ (1 - putnam_1964_a3_gapEnergy (putnam_1964_a3_points x n)) / 3)
          Filter.atTop (nhds (1 / 3 : ℝ)) := by
      simpa using hconv
    exact Filter.Tendsto.congr (fun n ↦ (hpartial_eq n).symm) hconv'
  have hsum : HasSum f (1 / 3 : ℝ) :=
    (hasSum_iff_tendsto_nat_of_nonneg hf_nonneg (1 / 3 : ℝ)).2 hpartial_tendsto
  simpa [f] using hsum.tsum_eq
