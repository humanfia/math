import Mathlib

/-!
# Counting reference pairs on a finite interval

A change of colour marks both of its sites. If a change cannot have reference
pairs of both colours, sparse marked sites force one colour to be sparse.
-/

namespace Submission.Obl.E197__two_common_ranks_null_on_wide_bands

open Finset
noncomputable section

/-- Number of integers in a set in the half-open interval `[a,b)`. -/
def intervalCount (S : Set ℤ) (a b : ℤ) : ℤ := by
  classical exact ↑((Ico a b).filter (· ∈ S)).card

private theorem count_nonneg (S : Set ℤ) (a b : ℤ) : 0 ≤ intervalCount S a b := by
  unfold intervalCount
  positivity

private theorem count_le_length (S : Set ℤ) {a b : ℤ} (hab : a ≤ b) :
    intervalCount S a b ≤ b-a := by
  classical
  have h := card_filter_le (s := Ico a b) (fun n ↦ n ∈ S)
  unfold intervalCount
  rw [Int.card_Ico] at h
  omega

private theorem count_add (S : Set ℤ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    intervalCount S a b + intervalCount S b c = intervalCount S a c := by
  classical
  unfold intervalCount
  rw [← Nat.cast_add, ← card_union_of_disjoint, ← filter_union, Ico_union_Ico_eq_Ico hab hbc]
  exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (Ico_disjoint_Ico_consecutive a b c)

private theorem count_zero {S : Set ℤ} {a b : ℤ} (h : ∀ n, a ≤ n → n < b → n ∉ S) :
    intervalCount S a b = 0 := by
  classical
  simp only [intervalCount, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_Ico]
  exact fun n hn ↦ h n hn.1 hn.2

private theorem count_le_count {A B : Set ℤ} {a b c d : ℤ}
    (hac : c ≤ a) (hbd : b ≤ d) (hAB : ∀ n, a ≤ n → n < b → n ∈ A → n ∈ B) :
    intervalCount A a b ≤ intervalCount B c d := by
  classical
  apply Int.ofNat_le.mpr <| card_le_card ?_
  intro n hn
  simp only [mem_filter, mem_Ico] at hn ⊢
  exact ⟨⟨by omega, by omega⟩, hAB n hn.1.1 hn.1.2 hn.2⟩

/-- The two clean sites of a reference pair are its midpoint and reflected endpoint. -/
def HasRefPair (colour : ℤ → Bool) (E : Set ℤ) (lo hi m : ℤ) (c : Bool) : Prop :=
  ∃ l : ℤ, l ∈ Set.Ico lo hi ∧ 2*l-m ∈ Set.Ico lo hi ∧ l ∉ E ∧ 2*l-m ∉ E ∧
    colour l = c ∧ colour (2*l-m) = c

/-- Each omission blocks at most one midpoint and one reflected endpoint. -/
private theorem blocked_count {A : Set ℤ} {a b u v m : ℤ} (huv : u ≤ v)
    (hmem : ∀ l, u ≤ l → l < v → l ∈ Set.Ico a b ∧ 2*l-m ∈ Set.Ico a b)
    (hbad : ∀ l, u ≤ l → l < v → l ∈ A ∨ 2*l-m ∈ A) :
    v-u ≤ 2 * intervalCount A a b := by
  classical
  let sites := (Ico a b).filter (· ∈ A)
  let first := (Ico u v).filter (· ∈ A)
  let second := (Ico u v).filter (fun l ↦ 2*l-m ∈ A)
  have hsub : Ico u v ⊆ first ∪ second := by
    intro l hl
    obtain ⟨hal, hbl⟩ := mem_Ico.mp hl
    rcases hbad l hal hbl with h | h <;> simp [first, second, hl, h]
  have h₁ : first.card ≤ sites.card := by
    apply card_le_card
    intro l hl
    obtain ⟨hl, h⟩ := mem_filter.mp hl
    have hh := hmem l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
    exact mem_filter.mpr ⟨mem_Ico.mpr hh.1, h⟩
  have h₂ : second.card ≤ sites.card := by
    apply card_le_card_of_injOn (fun l ↦ 2*l-m)
    · intro l hl
      obtain ⟨hl, h⟩ := mem_filter.mp hl
      have hh := hmem l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
      exact mem_filter.mpr ⟨mem_Ico.mpr hh.2, h⟩
    · intro x _ y _ hxy
      dsimp at hxy
      omega
  have hlen := (card_le_card hsub).trans (card_union_le first second)
  rw [Int.card_Ico] at hlen
  change v-u ≤ 2*(sites.card : ℤ)
  omega

private theorem count_pos_of_mem {S : Set ℤ} {a b x : ℤ} (hx : x ∈ Set.Ico a b)
    (hs : x ∈ S) : 0 < intervalCount S a b := by
  classical
  unfold intervalCount
  exact_mod_cast card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_Ico.mpr hx, hs⟩⟩

/-- Every run opposite to `c` can be charged to the marks in that run. -/
private theorem run_count {colour : ℤ → Bool} {E : Set ℤ} {lo hi p q : ℤ} {c : Bool}
    (hlo : lo ≤ p) (hhi : q ≤ hi)
    (hswitch : ∀ m, p ≤ m → m+1 < q → colour m ≠ colour (m+1) →
      m ∈ E ∧ m+1 ∈ E ∧ ¬ HasRefPair colour E lo hi m (!c))
    (a b : ℤ) (ha : p ≤ a) (hb : b ≤ q) (hab : a ≤ b)
    (hw : ∃ t ∈ Set.Ico p q, a-1 ≤ t ∧ t ≤ b ∧ colour t = c) :
    intervalCount {n | colour n ≠ c} a b ≤ 5 * intervalCount E a b := by
  classical
  by_cases hinside : ∃ t ∈ Set.Ico a b, colour t = c
  · obtain ⟨t, ⟨hat, htb⟩, ht⟩ := hinside
    have htmem : t ∈ Set.Ico p q := ⟨by omega, by omega⟩
    have left := run_count hlo hhi hswitch a t ha (by omega) hat
      ⟨t, htmem, by omega, by omega, ht⟩
    have right := run_count hlo hhi hswitch (t+1) b (by omega) hb (by omega)
      ⟨t, htmem, by omega, by omega, ht⟩
    let opposite := {n | colour n ≠ c}
    have hc₁ := count_add opposite hat (show t ≤ b by omega)
    have hc₂ := count_add opposite (show t ≤ t+1 by omega) (show t+1 ≤ b by omega)
    have he₁ := count_add E hat (show t ≤ b by omega)
    have he₂ := count_add E (show t ≤ t+1 by omega) (show t+1 ≤ b by omega)
    have hc₀ : intervalCount opposite t (t+1) = 0 := count_zero (by
      intro x hx hx'
      have : x = t := by omega
      simpa [opposite, this] using ht)
    have he₀ := count_nonneg E t (t+1)
    change intervalCount opposite a t ≤ _ at left
    change intervalCount opposite (t+1) b ≤ _ at right
    change intervalCount opposite a b ≤ _
    omega
  · have hcolour (n : ℤ) (hn : n ∈ Set.Ico a b) : colour n = !c := by
      have hn' : colour n ≠ c := fun heq ↦ hinside ⟨n, hn, heq⟩
      cases h : colour n <;> cases c <;> simp_all
    have hlen := count_le_length {n | colour n ≠ c} hab
    obtain ⟨t, ⟨htp, htq⟩, hta, htb, ht⟩ := hw
    by_cases hlt : a < b
    · suffices h : b-a ≤ 5*intervalCount E a b by omega
      have aux (m u v : ℤ) (huv : u ≤ v) (hnopair : ¬ HasRefPair colour E lo hi m (!c))
          (hcand : ∀ l, u ≤ l → l < v → l ∈ Set.Ico a b ∧ 2*l-m ∈ Set.Ico a b) :
          v-u ≤ 2 * intervalCount E a b := by
        refine blocked_count huv hcand ?_
        intro l h₁ h₂
        obtain ⟨hl, hr⟩ := hcand l h₁ h₂
        by_contra! h
        exact hnopair ⟨l, ⟨by have := hl.1; omega, by have := hl.2; omega⟩,
          ⟨by have := hr.1; omega, by have := hr.2; omega⟩,
          h.1, h.2, hcolour l hl, hcolour _ hr⟩
      have htout : ¬ (a ≤ t ∧ t < b) := fun hx ↦ hinside ⟨t, hx, ht⟩
      rcases show t+1 = a ∨ t = b by omega with h | rfl
      · have hne : colour t ≠ colour (t+1) := by
          rw [ht, h, hcolour a ⟨le_rfl,hlt⟩]
          cases c <;> decide
        obtain ⟨_, herr, hnot⟩ := hswitch t htp (by omega) hne
        have he := count_pos_of_mem (S := E) (a := a) (b := b) (x := t+1) ⟨by omega,by omega⟩ herr
        have bound := aux t a (a+(b-a)/2) (by omega) hnot (by
          intro l h₁ h₂
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
        omega
      · have hne : colour (t-1) ≠ colour (t-1+1) := by
          rw [hcolour (t-1) ⟨by omega, by omega⟩, show t-1+1=t by omega, ht]
          cases c <;> decide
        obtain ⟨herr, _, hnot⟩ := hswitch (t-1) (by omega) (by omega) hne
        have he := count_pos_of_mem (S := E) (a := a) (b := t) (x := t-1) ⟨by omega,by omega⟩ herr
        have bound := aux (t-1) (t-(t-a)/2) t (by omega) hnot (by
          intro l h₁ h₂
          exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩)
        omega
    · have he := count_nonneg E a b
      omega
termination_by (b-a).toNat
decreasing_by all_goals omega

private theorem count_union_le (A B : Set ℤ) (a b : ℤ) :
    intervalCount (A ∪ B) a b ≤ intervalCount A a b + intervalCount B a b := by
  classical
  unfold intervalCount
  rw [← Nat.cast_add]
  apply Int.ofNat_le.mpr
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  simp only [subset_iff, mem_filter, mem_union, Set.mem_union]
  tauto

private theorem hasPair_of_few_omissions {colour : ℤ → Bool} {E : Set ℤ} {lo hi m a b : ℤ}
    {c : Bool} (ha : lo ≤ a) (hb : b ≤ hi) (hlen : 16 ≤ b-a)
    (hm : a-(b-a)/4 ≤ m ∧ m < b+(b-a)/4)
    (hsmall : 8*(intervalCount E a b + intervalCount {n | colour n ≠ c} a b) < b-a) :
    HasRefPair colour E lo hi m c := by
  let u := max a ((a+m+1)/2)
  let v := min b ((b+m+1)/2)
  have huv : b-a ≤ 4*(v-u) := by dsimp [u,v]; omega
  let omitted := E ∪ {n | colour n ≠ c}
  by_contra hnone
  have bound := blocked_count (A := omitted) (m := m) (a := a) (b := b)
    (u := u) (v := v) (by omega) (by
      intro l hl h'l
      dsimp [u,v] at hl h'l
      exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩) (by
      intro l hl h'l
      dsimp [u,v] at hl h'l
      by_contra! h
      have hh : ¬ (l ∈ E ∨ colour l ≠ c) ∧ ¬ (2*l-m ∈ E ∨ colour (2*l-m) ≠ c) := h
      push Not at hh
      exact hnone ⟨l, ⟨by omega,by omega⟩, ⟨by omega,by omega⟩, hh.1.1, hh.2.1, hh.1.2, hh.2.2⟩)
  have hbound := count_union_le E {n | colour n ≠ c} a b
  change intervalCount omitted a b ≤ _ at hbound
  omega

/-- Both sites of each transition were marked, and at least one colour lacks a pair there. -/
def MarkedChanges (colour : ℤ → Bool) (E : Set ℤ) (lo hi : ℤ) : Prop :=
  ∀ m, lo ≤ m → m+1 < hi → colour m ≠ colour (m+1) →
    m ∈ E ∧ m+1 ∈ E ∧ ¬ (HasRefPair colour E lo hi m false ∧ HasRefPair colour E lo hi m true)

private theorem grow_interval {colour : ℤ → Bool} {E : Set ℤ} {lo hi L R : ℤ}
    (hchange : MarkedChanges colour E lo hi) (hL : lo ≤ L) (hR : R ≤ hi)
    (htotal : 1024*intervalCount E L R ≤ R-L) {c : Bool}
    (a b : ℤ) (ha : L ≤ a) (hb : b ≤ R) (hlen : 16 ≤ b-a) (hratio : R-L ≤ 3*(b-a))
    (ht : ∃ t ∈ Set.Ico a b, colour t = c)
    (hgood : intervalCount {n | colour n ≠ c} a b ≤ 5*intervalCount E a b) :
    intervalCount {n | colour n ≠ c} L R ≤ 5*intervalCount E L R := by
  by_cases hall : L = a ∧ b = R
  · simpa only [hall.1, ← hall.2] using hgood
  let p := max L (a-(b-a)/4)
  let q := min R (b+(b-a)/4)
  have hinc : L ≤ p ∧ p ≤ a ∧ b ≤ q ∧ q ≤ R := by dsimp [p,q]; omega
  have hlonger : b-a < q-p := by dsimp [p,q]; omega
  have hem := count_le_count (A := E) (B := E) ha hb (fun _ _ _ hx ↦ hx)
  have hsmall : 8*(intervalCount E a b + intervalCount {n | colour n ≠ c} a b) < b-a := by omega
  have hsw (m : ℤ) (hx : p ≤ m) (hy : m+1 < q) (hn : colour m ≠ colour (m+1)) :
      m ∈ E ∧ m+1 ∈ E ∧ ¬ HasRefPair colour E lo hi m (!c) := by
    obtain ⟨he,he',hnp⟩ := hchange m (by omega) (by omega) hn
    have hpair := hasPair_of_few_omissions (m := m) (by omega : lo ≤ a) (by omega : b ≤ hi)
      hlen (by dsimp [p,q] at hx hy; omega) hsmall
    exact ⟨he,he',fun h ↦ hnp (by cases c <;> simp_all)⟩
  obtain ⟨t, ⟨hta, htb⟩, htc⟩ := ht
  have ht' : t ∈ Set.Ico p q := ⟨by omega, by omega⟩
  have hnew := run_count (by omega : lo ≤ p) (by omega : q ≤ hi) hsw p q
    le_rfl le_rfl (by omega) ⟨t,ht',by omega,by omega,htc⟩
  exact grow_interval hchange hL hR htotal p q hinc.1 hinc.2.2.2 (by omega) (by omega)
    ⟨t, ht', htc⟩ hnew
termination_by (R-L-(b-a)).toNat
decreasing_by omega

private theorem few_marks_aux {colour : ℤ → Bool} {E : Set ℤ} {lo hi : ℤ}
    (hchange : MarkedChanges colour E lo hi) (L R : ℤ) (hL : lo ≤ L) (hR : R ≤ hi)
    (hlen : L < R) (htotal : 1024*intervalCount E L R ≤ R-L) :
    ∃ c, (∃ t ∈ Set.Ico L R, colour t = c) ∧
      intervalCount {n | colour n ≠ c} L R ≤ 5*intervalCount E L R := by
  by_cases hshort : R-L < 64
  · have he := count_nonneg E L R
    have hzero : intervalCount E L R = 0 := by omega
    have hconst (k : ℕ) (hk : L+k < R) : colour (L+k) = colour L := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hprev := ih (by omega)
        rw [Nat.cast_succ, ← add_assoc]
        by_contra hne
        have hchange' : colour (L+k) ≠ colour (L+k+1) := by rwa [hprev, ne_comm]
        have hmarked := (hchange (L+k) (by omega) (by omega) hchange').1
        have := count_pos_of_mem (S := E) (a := L) (b := R) (x := L+k) ⟨by omega,by omega⟩ hmarked
        omega
    refine ⟨colour L, ⟨L,⟨le_rfl, hlen⟩, rfl⟩, ?_⟩
    rw [count_zero, hzero]
    · decide
    · intro n hn hnr
      have h := hconst (n-L).toNat (by omega)
      rw [show L+((n-L).toNat : ℤ) = n by omega] at h
      exact fun hn ↦ hn h
  · let mid := (L+R)/2
    have hmid : L < mid ∧ mid < R ∧ 16 ≤ mid-L ∧ 16 ≤ R-mid ∧
        R-L ≤ 3*(mid-L) ∧ R-L ≤ 3*(R-mid) := by dsimp [mid]; omega
    have hsum := count_add E (show L ≤ mid by omega) (show mid ≤ R by omega)
    rcases show 1024*intervalCount E L mid ≤ mid-L ∨ 1024*intervalCount E mid R ≤ R-mid
      by omega with h | h
    · obtain ⟨c,ht,hg⟩ := few_marks_aux hchange L mid hL (by omega) (by omega) h
      obtain ⟨t,⟨hta,htb⟩,htc⟩ := ht
      exact ⟨c, ⟨t,⟨hta,by omega⟩,htc⟩, grow_interval hchange hL hR htotal L mid le_rfl
        (by omega) (by omega) (by omega) ⟨t,⟨hta,htb⟩,htc⟩ hg⟩
    · obtain ⟨c,ht,hg⟩ := few_marks_aux hchange mid R (by omega) hR (by omega) h
      obtain ⟨t,⟨hta,htb⟩,htc⟩ := ht
      exact ⟨c, ⟨t,⟨by omega,htb⟩,htc⟩, grow_interval hchange hL hR htotal mid R
        (by omega) le_rfl (by omega) (by omega) ⟨t,⟨hta,htb⟩,htc⟩ hg⟩
termination_by (R-L).toNat
decreasing_by all_goals omega

/-- If at most one site in 1024 is marked, one colour occupies at most five
times as many sites as there are marks. -/
theorem minority_le_of_marked_changes {colour : ℤ → Bool} {E : Set ℤ} {lo hi : ℤ}
    (hchange : MarkedChanges colour E lo hi) (hlen : lo < hi)
    (hsparse : 1024 * intervalCount E lo hi ≤ hi-lo) :
    ∃ c, intervalCount {n | colour n = c} lo hi ≤ 5*intervalCount E lo hi := by
  obtain ⟨c, _, h⟩ := few_marks_aux hchange lo hi le_rfl le_rfl hlen hsparse
  cases c
  · exact ⟨true, by simpa using h⟩
  · exact ⟨false, by simpa using h⟩

end
end Submission.Obl.E197__two_common_ranks_null_on_wide_bands
