import ChallengeDeps
import Submission.Helpers
set_option backward.isDefEq.respectTransparency false

namespace Submission

/-! ## Auxiliary notions and lemmas for the root obligation -/

/-- A board all of whose entries are positive.  Initial boards have this property and
moves preserve it. -/
private def PosBoard (B : Board) : Prop := ∀ a ∈ B, 0 < a

private lemma posBoard_of_initial {B : Board} (h : IsInitial B) : PosBoard B := by
  intro a ha
  have := h.2 a ha
  omega

private lemma posBoard_move {B B' : Board} (h : Move B B') (hB : PosBoard B) :
    PosBoard B' := by
  obtain ⟨m, n, s, hm, hn, hB_eq, hB'_eq⟩ := h
  rw [hB'_eq]
  intro a ha
  rw [Multiset.mem_cons, Multiset.mem_cons] at ha
  rcases ha with hg | hl | hs
  · subst hg
    have hm0 : 0 < m := by
      have := hB m (by rw [hB_eq]; simp)
      omega
    exact Nat.gcd_pos_of_pos_left n hm0
  · subst hl
    have hm0 : 0 < m := by
      have := hB m (by rw [hB_eq]; simp)
      omega
    have hn0 : 0 < n := by
      have := hB n (by rw [hB_eq]; simp)
      omega
    have hdvd : Nat.gcd m n ∣ Nat.lcm m n :=
      (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)
    exact Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hm0 hn0) hdvd)
      (Nat.gcd_pos_of_pos_left n hm0)
  · exact hB a (by rw [hB_eq]; simp [hs])

private lemma posBoard_reachable {B B' : Board} (h : Reachable B B') (hB : PosBoard B) :
    PosBoard B' := by
  induction h with
  | refl => exact hB
  | tail _ hmove ih => exact posBoard_move hmove ih

private lemma gcd_dvd_lcm (m n : ℕ) : Nat.gcd m n ∣ Nat.lcm m n :=
  (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)

private lemma gcd_mul_lcm_div (m n : ℕ) :
    Nat.gcd m n * (Nat.lcm m n / Nat.gcd m n) = Nat.lcm m n :=
  Nat.mul_div_cancel' (gcd_dvd_lcm m n)

private lemma lcm_div_gcd_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    0 < Nat.lcm m n / Nat.gcd m n :=
  Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hm hn) (gcd_dvd_lcm m n))
    (Nat.gcd_pos_of_pos_left n hm)

/-- The `p`-adic valuation of a `gcd` is the minimum of the valuations. -/
private lemma padicValNat_gcd {p m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat p (Nat.gcd m n) = min (padicValNat p m) (padicValNat p n) := (by
  calc padicValNat p (Nat.gcd m n)
      = (Nat.gcd m n).factorization p := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    _ = (m.factorization ⊓ n.factorization) p := by rw [Nat.factorization_gcd hm hn]
    _ = min (m.factorization p) (n.factorization p) := rfl
    _ = min (padicValNat p m) (padicValNat p n) := by
        simp only [Nat.factorization_def m hp, Nat.factorization_def n hp,
          Nat.padicValNat_def]
  )
private lemma padicValNat_lcm {p m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat p (Nat.lcm m n) = max (padicValNat p m) (padicValNat p n) := (by
  calc padicValNat p (Nat.lcm m n)
      = (Nat.lcm m n).factorization p := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    _ = (m.factorization ⊔ n.factorization) p := by rw [Nat.factorization_lcm hm hn]
    _ = max (m.factorization p) (n.factorization p) := rfl
    _ = max (padicValNat p m) (padicValNat p n) := by
        simp only [Nat.factorization_def m hp, Nat.factorization_def n hp,
          Nat.padicValNat_def]
  )
private lemma padicValNat_lcm_div_gcd {p m n : ℕ} (hp : p.Prime) (hm : m ≠ 0) (hn : n ≠ 0) :
    padicValNat p (Nat.lcm m n / Nat.gcd m n) =
      max (padicValNat p m) (padicValNat p n) -
        min (padicValNat p m) (padicValNat p n) := (by
  have hm0 : 0 < m := Nat.pos_of_ne_zero hm
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have hG0 : Nat.gcd m n ≠ 0 :=
    ne_of_gt (Nat.gcd_pos_of_pos_left n hm0)
  have hQ0 : Nat.lcm m n / Nat.gcd m n ≠ 0 :=
    ne_of_gt (lcm_div_gcd_pos hm0 hn0)
  have hmul : Nat.gcd m n * (Nat.lcm m n / Nat.gcd m n) = Nat.lcm m n :=
    gcd_mul_lcm_div m n
  have hfac : (Nat.lcm m n).factorization p =
      (Nat.gcd m n).factorization p +
        (Nat.lcm m n / Nat.gcd m n).factorization p := by
    conv_lhs => rw [← hmul]
    rw [Nat.factorization_mul hG0 hQ0]
    simp
  have hLf : (Nat.lcm m n).factorization p =
      padicValNat p (Nat.lcm m n) := by
    rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def]
  have hGf : (Nat.gcd m n).factorization p =
      padicValNat p (Nat.gcd m n) := by
    rw [Nat.factorization_def _ hp, ← Nat.padicValNat_def]
  calc padicValNat p (Nat.lcm m n / Nat.gcd m n)
      = (Nat.lcm m n / Nat.gcd m n).factorization p := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    _ = (Nat.lcm m n).factorization p - (Nat.gcd m n).factorization p := by
          omega
    _ = max (padicValNat p m) (padicValNat p n) -
          min (padicValNat p m) (padicValNat p n) := by
          rw [hLf, hGf, padicValNat_lcm hp hm hn, padicValNat_gcd hp hm hn]
  )
private lemma gcd_min_max_sub (a b : ℕ) :
    Nat.gcd (min a b) (max a b - min a b) = Nat.gcd a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact Nat.gcd_sub_self_right h
  · rw [min_eq_right h, max_eq_left h]
    rw [Nat.gcd_sub_self_right h, Nat.gcd_comm]

private lemma gExp_cons (p : ℕ) (a : ℕ) (s : Board) :
    gExp p (a ::ₘ s) = Nat.gcd (padicValNat p a) (gExp p s) := by
  unfold gExp
  rw [Multiset.map_cons, Multiset.gcd_cons]
  rfl

/-- A move does not change the exponent `gExp p`. -/
private lemma gExp_move {B B' : Board} (p : ℕ) (hp : p.Prime) (h : Move B B') :
    gExp p B' = gExp p B := by
  obtain ⟨m, n, s, hm, hn, hB_eq, hB'_eq⟩ := h
  rw [hB_eq, hB'_eq]
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  simp only [gExp_cons]
  rw [← Nat.gcd_assoc, ← Nat.gcd_assoc]
  rw [padicValNat_gcd hp hm0 hn0, padicValNat_lcm_div_gcd hp hm0 hn0, gcd_min_max_sub]

/-- The product of the board after a move, as a multiple of the old product. -/
private lemma prod_eq_gcd_mul {m n : ℕ} (s : Board) :
    (m ::ₘ n ::ₘ s).prod =
      Nat.gcd m n * (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod := by
  have hgl : Nat.gcd m n * (Nat.lcm m n / Nat.gcd m n) = Nat.lcm m n :=
    gcd_mul_lcm_div m n
  have hglcm : Nat.gcd m n * Nat.lcm m n = m * n := Nat.gcd_mul_lcm m n
  have hmn : m * n = Nat.gcd m n * (Nat.gcd m n * (Nat.lcm m n / Nat.gcd m n)) := by
    rw [hgl, hglcm]
  simp only [Multiset.prod_cons]
  rw [show m * (n * s.prod) = (m * n) * s.prod by ring, hmn]
  ring

/-! ### The measure for termination -/

private def isLarge (a : ℕ) : Prop := 1 < a

private instance isLargeDecidable : DecidablePred isLarge := fun a =>
  inferInstanceAs (Decidable (1 < a))

private def largeCount (B : Board) : ℕ := (B.filter isLarge).card

private def weight (B : Board) : ℕ := largeCount B * (B.prod + 1) + B.prod

private lemma largeCount_cons_cons {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (s : Board) :
    largeCount (m ::ₘ n ::ₘ s) = 2 + largeCount s := by
  unfold largeCount
  rw [Multiset.filter_cons_of_pos (p := isLarge) _ (by simpa [isLarge] using hm),
    Multiset.filter_cons_of_pos (p := isLarge) _ (by simpa [isLarge] using hn)]
  rw [Multiset.card_cons, Multiset.card_cons]
  omega

private lemma largeCount_cons_cons_le {g l : ℕ} (s : Board) :
    largeCount (g ::ₘ l ::ₘ s) ≤ 2 + largeCount s := by
  unfold largeCount
  by_cases hg : 1 < g
  · rw [Multiset.filter_cons_of_pos (p := isLarge) _ (by simpa [isLarge] using hg)]
    by_cases hl : 1 < l
    · rw [Multiset.filter_cons_of_pos (p := isLarge) _ (by simpa [isLarge] using hl),
        Multiset.card_cons, Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg (p := isLarge) _ (by simpa [isLarge] using hl),
        Multiset.card_cons]
      omega
  · rw [Multiset.filter_cons_of_neg (p := isLarge) _ (by simpa [isLarge] using hg)]
    by_cases hl : 1 < l
    · rw [Multiset.filter_cons_of_pos (p := isLarge) _ (by simpa [isLarge] using hl),
        Multiset.card_cons]
      omega
    · rw [Multiset.filter_cons_of_neg (p := isLarge) _ (by simpa [isLarge] using hl)]
      omega

private lemma weight_lt_of_count_lt {B B' : Board} (hc : largeCount B' < largeCount B)
    (hp : B'.prod ≤ B.prod) : weight B' < weight B := by
  unfold weight
  have step1 : largeCount B' * (B'.prod + 1) + B'.prod ≤
      largeCount B' * (B.prod + 1) + B.prod := by
    have h := Nat.mul_le_mul_left (largeCount B') (show B'.prod + 1 ≤ B.prod + 1 by omega)
    omega
  have step2 : largeCount B' * (B.prod + 1) + B.prod <
      largeCount B * (B.prod + 1) + B.prod := by
    have h := Nat.mul_lt_mul_of_pos_right hc (show 0 < B.prod + 1 by omega)
    omega
  omega

private lemma weight_lt_of_prod_lt {B B' : Board} (hc : largeCount B' = largeCount B)
    (hp : B'.prod < B.prod) : weight B' < weight B := by
  unfold weight
  rw [hc]
  have h := Nat.mul_le_mul_left (largeCount B) (show B'.prod + 1 ≤ B.prod + 1 by omega)
  omega

/-- Each move strictly decreases the weight `largeCount * (prod + 1) + prod` on
positive boards. -/
private lemma move_weight_lt {B B' : Board} (h : Move B B') (hB : PosBoard B) :
    weight B' < weight B := by
  obtain ⟨m, n, s, hm, hn, hB_eq, hB'_eq⟩ := h
  rw [hB_eq] at hB
  rw [hB_eq, hB'_eq]
  have hm0 : 0 < m := by have := hB m (by simp); omega
  have hn0 : 0 < n := by have := hB n (by simp); omega
  have hgpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm0
  have hlpos : 0 < Nat.lcm m n / Nat.gcd m n := lcm_div_gcd_pos hm0 hn0
  have hpos' : 0 < (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod := by
    apply Multiset.prod_pos
    intro a ha
    rw [Multiset.mem_cons, Multiset.mem_cons] at ha
    rcases ha with hg | hl | hs
    · subst hg; exact hgpos
    · subst hl; exact hlpos
    · exact hB a (by simp [hs])
  have hcountB : largeCount (m ::ₘ n ::ₘ s) = 2 + largeCount s :=
    largeCount_cons_cons hm hn s
  have hcountB' : largeCount (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s) ≤
      2 + largeCount s := largeCount_cons_cons_le s
  have hprod_eq : (m ::ₘ n ::ₘ s).prod =
      Nat.gcd m n * (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod :=
    prod_eq_gcd_mul s
  have hprod_le : (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod ≤
      (m ::ₘ n ::ₘ s).prod := by
    rw [hprod_eq]
    exact Nat.le_mul_of_pos_left _ hgpos
  have hcount_le : largeCount (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s) ≤
      largeCount (m ::ₘ n ::ₘ s) := by omega
  rcases lt_or_eq_of_le hcount_le with hlt | heq
  · exact weight_lt_of_count_lt hlt hprod_le
  · have hprod_lt : (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod <
        (m ::ₘ n ::ₘ s).prod := by
      rcases lt_or_eq_of_le hprod_le with hplt | hpeq
      · exact hplt
      · exfalso
        have hg1 : Nat.gcd m n = 1 := by
          have h1 : Nat.gcd m n * (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod =
              1 * (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod := by
            rw [← hprod_eq, ← hpeq]
            simp
          exact Nat.mul_right_cancel hpos' h1
        have hl_gt : 1 < Nat.lcm m n / Nat.gcd m n := by
          have hlcm : m ≤ Nat.lcm m n :=
            Nat.le_of_dvd (Nat.lcm_pos hm0 hn0) (Nat.dvd_lcm_left m n)
          rw [hg1, Nat.div_one]
          omega
        rw [hg1] at hl_gt
        have hcountg1 : largeCount (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s) =
            1 + largeCount s := by
          unfold largeCount
          rw [hg1,
            Multiset.filter_cons_of_neg (p := isLarge) _ (by simp [isLarge]),
            Multiset.filter_cons_of_pos (p := isLarge) _ (by simpa [isLarge] using hl_gt),
            Multiset.card_cons]
          omega
        omega
    exact weight_lt_of_prod_lt heq hprod_lt

/-! ### Invariance of `Mval` -/

private lemma primeFactors_prod_eq_of_move {B B' : Board} (h : Move B B') (hB : PosBoard B) :
    B'.prod.primeFactors = B.prod.primeFactors := by
  obtain ⟨m, n, s, hm, hn, hB_eq, hB'_eq⟩ := h
  rw [hB_eq] at hB
  rw [hB_eq, hB'_eq]
  have hm0 : 0 < m := by have := hB m (by simp); omega
  have hn0 : 0 < n := by have := hB n (by simp); omega
  have hgpos : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm0
  have hlpos : 0 < Nat.lcm m n / Nat.gcd m n := lcm_div_gcd_pos hm0 hn0
  have hprodpos : 0 < (m ::ₘ n ::ₘ s).prod :=
    Multiset.prod_pos (fun a ha => hB a ha)
  have hprod'pos : 0 < (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod := by
    apply Multiset.prod_pos
    intro a ha
    rw [Multiset.mem_cons, Multiset.mem_cons] at ha
    rcases ha with hg | hl | hs
    · subst hg; exact hgpos
    · subst hl; exact hlpos
    · exact hB a (by simp [hs])
  have hprod_eq : (m ::ₘ n ::ₘ s).prod =
      Nat.gcd m n * (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod :=
    prod_eq_gcd_mul s
  have hdvd : Nat.gcd m n ∣ (Nat.gcd m n ::ₘ (Nat.lcm m n / Nat.gcd m n) ::ₘ s).prod := by
    rw [Multiset.prod_cons]
    exact dvd_mul_right _ _
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (ne_of_gt hprod'pos),
    Nat.mem_primeFactors_of_ne_zero (ne_of_gt hprodpos)]
  constructor
  · rintro ⟨hpp, hpd⟩
    exact ⟨hpp, by rw [hprod_eq]; exact dvd_mul_of_dvd_right hpd _⟩
  · rintro ⟨hpp, hpd⟩
    rw [hprod_eq] at hpd
    rcases hpp.dvd_mul.mp hpd with hgd | hpd'
    · exact ⟨hpp, hgd.trans hdvd⟩
    · exact ⟨hpp, hpd'⟩

private lemma Mval_move {B B' : Board} (h : Move B B') (hB : PosBoard B) :
    Mval B' = Mval B := by
  have hpf := primeFactors_prod_eq_of_move h hB
  rw [Mval, Mval, hpf]
  apply Finset.prod_congr rfl
  intro p hp
  rw [gExp_move p (Nat.prime_of_mem_primeFactors hp) h]

private lemma Mval_reachable {B B' : Board} (h : Reachable B B') (hB : PosBoard B) :
    Mval B' = Mval B := by
  induction h with
  | refl => rfl
  | tail hprev hmove ih =>
      rw [Mval_move hmove (posBoard_reachable hprev hB), ih]

private lemma primeFactors_prod_eq_reachable {B B' : Board} (h : Reachable B B')
    (hB : PosBoard B) : B'.prod.primeFactors = B.prod.primeFactors := by
  induction h with
  | refl => rfl
  | tail hprev hmove ih =>
      rw [primeFactors_prod_eq_of_move hmove (posBoard_reachable hprev hB), ih]

/-! ### The unique large entry of a terminal board -/

private lemma prod_eq_of_filter_singleton {B : Board} {x : ℕ}
    (hpos : PosBoard B) (hx : B.filter (fun a => 1 < a) = {x}) : B.prod = x := by
  set t : Board := B.filter (fun a => ¬ 1 < a) with ht
  have hsplit : B.filter (fun a => 1 < a) + t = B := by
    rw [ht]; exact Multiset.filter_add_not (fun a => 1 < a) B
  have ht_one : ∀ a ∈ t, a = 1 := by
    intro a ha
    rw [ht] at ha
    have ha' := Multiset.mem_filter.mp ha
    have hp := hpos a ha'.1
    have hn : ¬ 1 < a := ha'.2
    omega
  calc B.prod = (B.filter (fun a => 1 < a) + t).prod := by rw [hsplit]
    _ = (B.filter (fun a => 1 < a)).prod * t.prod := Multiset.prod_add _ _
    _ = x * 1 := by rw [hx, Multiset.prod_singleton, Multiset.prod_eq_one ht_one]
    _ = x := mul_one x

private lemma gExp_eq_padicValNat_of_filter_singleton {p : ℕ} {B : Board} {x : ℕ}
    (hpos : PosBoard B) (hx : B.filter (fun a => 1 < a) = {x}) :
    gExp p B = padicValNat p x := (by
  set t : Board := B.filter (fun a => ¬ 1 < a) with ht
  have hsplit : B.filter (fun a => 1 < a) + t = B := by
    rw [ht]; exact Multiset.filter_add_not (fun a => 1 < a) B
  have ht_one : ∀ a ∈ t, a = 1 := by
    intro a ha
    rw [ht] at ha
    have ha' := Multiset.mem_filter.mp ha
    have hp := hpos a ha'.1
    have hn : ¬ 1 < a := ha'.2
    omega
  rw [gExp]
  have hmap : B.map (fun a => padicValNat p a) =
      (B.filter (fun a => 1 < a)).map (fun a => padicValNat p a) +
        t.map (fun a => padicValNat p a) := by
    conv_lhs => rw [← hsplit]
    rw [Multiset.map_add]
  rw [hmap, Multiset.gcd_add, hx]
  have htzero : (t.map (fun a => padicValNat p a)).gcd = 0 := by
    rw [Multiset.gcd_eq_zero_iff]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
    rw [ht_one a ha, Nat.padicValNat_def, multiplicity_one_right]
  rw [htzero]
  simp
  )

private lemma Mval_eq_of_filter_singleton {B : Board} {x : ℕ}
    (hpos : PosBoard B) (hx : B.filter (fun a => 1 < a) = {x}) : x = Mval B := (by
  have hxmem : x ∈ B.filter (fun a => 1 < a) := by rw [hx]; simp
  have hxP : 1 < x := (Multiset.mem_filter.mp hxmem).2
  have hx0 : x ≠ 0 := by omega
  have hprod : B.prod = x := prod_eq_of_filter_singleton hpos hx
  rw [Mval, hprod]
  have h1 : (∏ p ∈ x.primeFactors, p ^ gExp p B) =
      ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [gExp_eq_padicValNat_of_filter_singleton hpos hx,
      Nat.factorization_def x (Nat.prime_of_mem_primeFactors hp),
      Nat.padicValNat_def]
  rw [h1, ← Nat.prod_primeFactors_pow_factorization hx0]
  )
private lemma terminal_entry_eq_Mval {B : Board} (hpos : PosBoard B) (hterm : IsTerminal B)
    {M : ℕ} (hM : 1 < M) (hMem : M ∈ B) : M = Mval B := by
  have huniq : (B.filter (fun a => 1 < a)).card = 1 := by
    have hle : (B.filter (fun a => 1 < a)).card ≤ 1 := hterm
    have hgt : 0 < (B.filter (fun a => 1 < a)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨M, Multiset.mem_filter.mpr ⟨hMem, hM⟩⟩
    omega
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp huniq
  have hMx : M = x := by
    have hMf : M ∈ B.filter (fun a => 1 < a) := Multiset.mem_filter.mpr ⟨hMem, hM⟩
    rw [hx] at hMf
    simpa using hMf
  rw [hMx]
  exact Mval_eq_of_filter_singleton hpos hx

/-- For a positive terminal board with a unique large entry, the large entries are
exactly `Mval B`. -/
private lemma terminal_large_iff {B : Board} (hpos : PosBoard B) (hterm : IsTerminal B)
    (huniq : HasUniqueLarge B) (M : ℕ) :
    (1 < M ∧ M ∈ B) ↔ M = Mval B := by
  constructor
  · rintro ⟨hM, hMem⟩
    exact terminal_entry_eq_Mval hpos hterm hM hMem
  · intro h
    have huniq' : (B.filter (fun a => 1 < a)).card = 1 := huniq
    obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp huniq'
    have hxmem : x ∈ B.filter (fun a => 1 < a) := by rw [hx]; simp
    have hxP : 1 < x := (Multiset.mem_filter.mp hxmem).2
    have hxB : x ∈ B := (Multiset.mem_filter.mp hxmem).1
    have hxM : x = Mval B := Mval_eq_of_filter_singleton hpos hx
    rw [h, ← hxM]
    exact ⟨hxP, hxB⟩

private lemma exists_mem_of_prime_dvd_prod {p : ℕ} (hp : Nat.Prime p) {B : Board}
    (h : p ∣ B.prod) : ∃ a ∈ B, p ∣ a := by
  induction B using Multiset.induction_on with
  | empty =>
      rw [Multiset.prod_zero] at h
      exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | cons a s ih =>
      rw [Multiset.prod_cons] at h
      rcases hp.dvd_mul.mp h with h' | h'
      · exact ⟨a, by simp, h'⟩
      · obtain ⟨b, hb, hpb⟩ := ih h'
        exact ⟨b, by simp [hb], hpb⟩

private lemma one_lt_prod_of_initial {B : Board} (h : IsInitial B) : 1 < B.prod := by
  have hcard : 0 < B.card := by rw [h.1]; norm_num
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp hcard
  have hcons : a ::ₘ B.erase a = B := Multiset.cons_erase ha
  have hrest : 0 < (B.erase a).prod := by
    apply Multiset.prod_pos
    intro b hb
    have hb' : 1 < b := h.2 b (Multiset.mem_of_mem_erase hb)
    omega
  have hrest1 : 1 ≤ (B.erase a).prod := Nat.one_le_iff_ne_zero.mpr (ne_of_gt hrest)
  have ha2 : 2 ≤ a := by have := h.2 a ha; omega
  rw [← hcons, Multiset.prod_cons]
  have hmul : a ≤ a * (B.erase a).prod := by
    simpa using Nat.mul_le_mul_left a hrest1
  omega

/-! ### The five theorems -/

/-- **Statement (a), part 1 — termination.**  There is no infinite play starting
from an initial board `B₀`: no infinite sequence of boards can start at `B₀` and
have every consecutive pair related by a `Move`. -/
theorem statement_a_termination (B₀ : Board) (hB₀ : IsInitial B₀) :
    ¬ ∃ f : ℕ → Board, f 0 = B₀ ∧ ∀ k, Move (f k) (f (k + 1)) := by
  rintro ⟨f, hf0, hf⟩
  have hpos0 : PosBoard B₀ := posBoard_of_initial hB₀
  have hpos : ∀ k, PosBoard (f k) := by
    intro k
    induction k with
    | zero => simpa [hf0] using hpos0
    | succ k ih => exact posBoard_move (hf k) ih
  have hdec : ∀ k, weight (f (k + 1)) < weight (f k) := fun k =>
    move_weight_lt (hf k) (hpos k)
  have hle : ∀ k, weight (f k) + k ≤ weight (f 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h := hdec k
        omega
  have := hle (weight (f 0) + 1)
  omega

/-- **Statement (a), part 2 — unique large entry.**  Any terminal board reachable
from an initial board `B₀` has exactly one entry `> 1`. -/
theorem statement_a_unique_large (B₀ : Board) (hB₀ : IsInitial B₀)
    (B' : Board) (hreach : Reachable B₀ B') (hterm : IsTerminal B') :
    HasUniqueLarge B' := by
  have hpos0 : PosBoard B₀ := posBoard_of_initial hB₀
  have hpos : PosBoard B' := posBoard_reachable hreach hpos0
  have hprod0 : 1 < B₀.prod := one_lt_prod_of_initial hB₀
  have hpf := primeFactors_prod_eq_reachable hreach hpos0
  obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : B₀.prod ≠ 1)
  have h0ne : B₀.prod ≠ 0 := by omega
  have hpB : p ∈ B₀.prod.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero h0ne).mpr ⟨hpp, hpdvd⟩
  have hpB' : p ∈ B'.prod.primeFactors := by rw [hpf]; exact hpB
  have hprod'pos : 0 < B'.prod := Multiset.prod_pos hpos
  have hpdvd' : p ∣ B'.prod :=
    ((Nat.mem_primeFactors_of_ne_zero (ne_of_gt hprod'pos)).mp hpB').2
  have hprod'ne1 : B'.prod ≠ 1 := by
    intro h1
    have hpd1 : p ∣ 1 := h1 ▸ hpdvd'
    have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hpd1
    have h2 := hpp.two_le
    omega
  have hprod'gt : 1 < B'.prod := by omega
  have hex : ∃ M ∈ B', 1 < M := by
    by_contra h
    push_neg at h
    have hall : ∀ a ∈ B', a = 1 := by
      intro a ha
      have hp := hpos a ha
      have hle := h a ha
      omega
    have hprod1 : B'.prod = 1 := Multiset.prod_eq_one hall
    omega
  obtain ⟨M, hM, hMgt⟩ := hex
  unfold HasUniqueLarge
  have hle : (B'.filter (fun a => 1 < a)).card ≤ 1 := hterm
  have hge : 0 < (B'.filter (fun a => 1 < a)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨M, Multiset.mem_filter.mpr ⟨hM, hMgt⟩⟩
  omega

/-- **Statement (b) — invariance of `M`.**  Any two terminal boards reachable from
the same initial board `B₀` have the same set of entries `> 1`; since (by (a)) each
has exactly one such entry, this says the terminal value `M` is the same for both. -/
theorem statement_b_invariance (B₀ : Board) (hB₀ : IsInitial B₀)
    (B₁ B₂ : Board) (h₁ : Reachable B₀ B₁) (h₂ : Reachable B₀ B₂)
    (t₁ : IsTerminal B₁) (t₂ : IsTerminal B₂) :
    ∀ M, (1 < M ∧ M ∈ B₁) ↔ (1 < M ∧ M ∈ B₂) := by
  have hpos0 : PosBoard B₀ := posBoard_of_initial hB₀
  have hp₁ : PosBoard B₁ := posBoard_reachable h₁ hpos0
  have hp₂ : PosBoard B₂ := posBoard_reachable h₂ hpos0
  have hu₁ := statement_a_unique_large B₀ hB₀ B₁ h₁ t₁
  have hu₂ := statement_a_unique_large B₀ hB₀ B₂ h₂ t₂
  have hm₁ : Mval B₁ = Mval B₀ := Mval_reachable h₁ hpos0
  have hm₂ : Mval B₂ = Mval B₀ := Mval_reachable h₂ hpos0
  intro M
  rw [terminal_large_iff hp₁ t₁ hu₁ M, terminal_large_iff hp₂ t₂ hu₂ M, hm₁, hm₂]

/-- **Value of `M` (correctness of the explicit formula).**  For any terminal board
`B'` reachable from an initial board `B₀`, the unique entry `M > 1` of `B'` equals
the invariant `Mval B₀`. -/
theorem terminal_value_eq_Mval (B₀ : Board) (hB₀ : IsInitial B₀)
    (B' : Board) (hreach : Reachable B₀ B') (hterm : IsTerminal B')
    (M : ℕ) (hM : 1 < M) (hMem : M ∈ B') :
    M = Mval B₀ := by
  have hpos0 : PosBoard B₀ := posBoard_of_initial hB₀
  have hpos : PosBoard B' := posBoard_reachable hreach hpos0
  have h1 : M = Mval B' := terminal_entry_eq_Mval hpos hterm hM hMem
  have h2 : Mval B' = Mval B₀ := Mval_reachable hreach hpos0
  rw [h1, h2]

/-- The invariant terminal value is itself `> 1`, since all initial entries exceed
`1`. -/
theorem Mval_gt_one (B₀ : Board) (hB₀ : IsInitial B₀) : 1 < Mval B₀ := (by
  have hprod : 1 < B₀.prod := one_lt_prod_of_initial hB₀
  have hprod0 : B₀.prod ≠ 0 := by omega
  obtain ⟨p, hpp, hpdvd⟩ := Nat.exists_prime_and_dvd (by omega : B₀.prod ≠ 1)
  have hpmem : p ∈ B₀.prod.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hprod0).mpr ⟨hpp, hpdvd⟩
  have hpge : 1 ≤ gExp p B₀ := by
    obtain ⟨a, ha, hpa⟩ := exists_mem_of_prime_dvd_prod hpp hpdvd
    have ha0 : a ≠ 0 := by have := hB₀.2 a ha; omega
    haveI : Fact p.Prime := ⟨hpp⟩
    have hv : 1 ≤ padicValNat p a := by
      rw [Nat.padicValNat_def]
      exact one_le_padicValNat_of_dvd ha0 hpa
    have hmemval : padicValNat p a ∈ B₀.map (fun a => padicValNat p a) :=
      Multiset.mem_map.mpr ⟨a, ha, rfl⟩
    have hne : gExp p B₀ ≠ 0 := by
      rw [gExp]
      exact (Multiset.gcd_ne_zero_iff _).mpr ⟨_, hmemval, by omega⟩
    omega
  have hall : ∀ q ∈ B₀.prod.primeFactors, 1 ≤ q ^ gExp q B₀ := by
    intro q hq
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)
  have hone : 2 ≤ p ^ gExp p B₀ := by
    have hp2 : 2 ≤ p := hpp.two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ gExp p B₀ := Nat.pow_le_pow_right hpp.pos hpge
  have hsingle := Finset.single_le_prod' hall hpmem
  rw [Mval]
  omega
  )

end Submission
