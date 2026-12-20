import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.rank_periodic`

Abstract rank dynamics: a walker on `{1,...,C}` whose symbol `x` carries a counter
`cnt x` (an initial count `c x` plus the number of visits so far) moves from the current
symbol `p` to the number of symbols whose counter is at least the counter of `p`.

We prove that the walk is eventually periodic.  The main structural ingredient is that
between two consecutive visits of any symbol, every other symbol is visited at most once.
-/

namespace Submission.Obl.rank_periodic

open Finset

/-- The counter of symbol `x` at time `m`: the initial count `c x` plus the number of
occurrences of `x` among `w 0, ..., w m`. -/
def cnt (c w : ℕ → ℕ) (m x : ℕ) : ℕ :=
  (Finset.filter (fun i => w i = x) (Finset.range (m + 1))).card + c x

/-- The rank of `x` at time `m`: the number of symbols `y ∈ {1,...,C}` whose counter is at
least the counter of `x`. -/
def rk (C : ℕ) (c w : ℕ → ℕ) (m x : ℕ) : ℕ :=
  ((Finset.Icc 1 C).filter (fun y => cnt c w m x ≤ cnt c w m y)).card

variable {C : ℕ} {c w : ℕ → ℕ}

lemma w_mem_Icc (hw : ∀ m : ℕ, 0 < w m ∧ w m ≤ C) (m : ℕ) :
    w m ∈ Finset.Icc 1 C := by
  rw [Finset.mem_Icc]
  exact ⟨(hw m).1, (hw m).2⟩

lemma cnt_succ (m x : ℕ) :
    cnt c w (m + 1) x = cnt c w m x + (if w (m + 1) = x then 1 else 0) := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    · omega
    · simp [Finset.mem_range]
  · omega

lemma rk_le (m x : ℕ) : rk C c w m x ≤ C := by
  unfold rk
  calc ((Finset.Icc 1 C).filter (fun y => cnt c w m x ≤ cnt c w m y)).card
      ≤ (Finset.Icc 1 C).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = C := by rw [Nat.card_Icc]; omega

lemma one_le_rk {m x : ℕ} (hx : x ∈ Finset.Icc 1 C) : 1 ≤ rk C c w m x := by
  unfold rk
  have hpos : 0 < ((Finset.Icc 1 C).filter
      (fun y => cnt c w m x ≤ cnt c w m y)).card :=
    Finset.card_pos.mpr ⟨x, by simp [hx]⟩
  omega

/-- The counter at time `t + i` equals the counter at time `t` plus the number of visits
in the window `t+1, ..., t+i`. -/
lemma cnt_add (t : ℕ) (i x : ℕ) :
    cnt c w (t + i) x = cnt c w t x +
      (Finset.filter (fun s => w (t + s) = x) (Finset.Icc 1 i)).card := by
  revert x
  induction i with
  | zero => intro x; simp [cnt]
  | succ i ih =>
      intro x
      have hidx : t + (i + 1) = t + i + 1 := rfl
      have hI : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hidx, hI, Finset.filter_insert, cnt_succ (m := t + i), ih x, hidx]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem]
        · omega
        · simp [Finset.mem_Icc]
      · omega

/-- Splitting a "at least" counting filter at a threshold. -/
lemma card_filter_le_split (S : Finset ℕ) (f : ℕ → ℕ) (μ : ℕ) :
    (S.filter (fun y => μ ≤ f y)).card
      = (S.filter (fun y => μ < f y)).card + (S.filter (fun y => f y = μ)).card := by
  have h : S.filter (fun y => μ ≤ f y)
      = S.filter (fun y => μ < f y) ∪ S.filter (fun y => f y = μ) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, hle⟩
      rcases lt_or_eq_of_le hle with h' | h'
      · exact Or.inl ⟨hy, h'⟩
      · exact Or.inr ⟨hy, h'.symm⟩
    · rintro (⟨hy, h'⟩ | ⟨hy, h'⟩)
      · exact ⟨hy, by omega⟩
      · exact ⟨hy, by omega⟩
  have hd : Disjoint (S.filter (fun y => μ < f y)) (S.filter (fun y => f y = μ)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    omega
  rw [h, Finset.card_union_of_disjoint hd]

/-- `bH S b μ` is the number of symbols in `S` whose base count is strictly above `μ`. -/
def bH (S : Finset ℕ) (b : ℕ → ℕ) (μ : ℕ) : ℕ :=
  (S.filter (fun y => μ < b y)).card

/-- `bG S b μ` is the number of symbols in `S` whose base count equals `μ`. -/
def bG (S : Finset ℕ) (b : ℕ → ℕ) (μ : ℕ) : ℕ :=
  (S.filter (fun y => b y = μ)).card

/-- The "block" of the value `μ`: the interval of labels a successor of a symbol of base
count `μ` must belong to. -/
def blk (S : Finset ℕ) (b : ℕ → ℕ) (μ : ℕ) : Finset ℕ :=
  Finset.Ioc (bH S b μ) (bH S b μ + bG S b μ)

lemma card_le_bH_add_bG (S : Finset ℕ) (b : ℕ → ℕ) (μ : ℕ) :
    (S.filter (fun y => μ ≤ b y)).card = bH S b μ + bG S b μ := by
  rw [bH, bG, card_filter_le_split S b μ]

lemma bG_pos {S : Finset ℕ} {b : ℕ → ℕ} {x : ℕ} (hx : x ∈ S) : 0 < bG S b (b x) := by
  rw [bG]
  exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩

/-- The blocks of two distinct base-count values are disjoint. -/
lemma blk_disjoint (S : Finset ℕ) (b : ℕ → ℕ) {μ ν : ℕ} (hne : μ ≠ ν) :
    Disjoint (blk S b μ) (blk S b ν) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : bH S b ν + bG S b ν ≤ bH S b μ := by
      have hsplit : bH S b ν + bG S b ν = (S.filter (fun y => ν ≤ b y)).card :=
        (card_le_bH_add_bG S b ν).symm
      have hsub : S.filter (fun y => ν ≤ b y) ⊆ S.filter (fun y => μ < b y) := by
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, by omega⟩
      calc bH S b ν + bG S b ν = (S.filter (fun y => ν ≤ b y)).card := hsplit
        _ ≤ (S.filter (fun y => μ < b y)).card := Finset.card_le_card hsub
        _ = bH S b μ := by rw [bH]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [blk, Finset.mem_Ioc] at hx1 hx2
    exact (not_le_of_gt (lt_of_le_of_lt hle hx1.1)) hx2.2
  · have hle : bH S b μ + bG S b μ ≤ bH S b ν := by
      have hsplit : bH S b μ + bG S b μ = (S.filter (fun y => μ ≤ b y)).card :=
        (card_le_bH_add_bG S b μ).symm
      have hsub : S.filter (fun y => μ ≤ b y) ⊆ S.filter (fun y => ν < b y) := by
        intro y hy
        simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, by omega⟩
      calc bH S b μ + bG S b μ = (S.filter (fun y => μ ≤ b y)).card := hsplit
        _ ≤ (S.filter (fun y => ν < b y)).card := Finset.card_le_card hsub
        _ = bH S b ν := by rw [bH]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [blk, Finset.mem_Ioc] at hx1 hx2
    exact (not_le_of_gt (lt_of_le_of_lt hle hx2.1)) hx1.2

/-- No label belongs to two different blocks. -/
lemma blk_inj (S : Finset ℕ) (b : ℕ → ℕ) {μ ν x : ℕ}
    (h1 : x ∈ blk S b μ) (h2 : x ∈ blk S b ν) : μ = ν := by
  by_contra hne
  exact (Finset.disjoint_left.mp (blk_disjoint S b hne)) h1 h2

/-- The walk starting at time `t` returns to `w t` within `C` steps, visiting distinct
symbols on the way. -/
lemma return_lemma (hw : ∀ m : ℕ, 0 < w m ∧ w m ≤ C)
    (hrec : ∀ m : ℕ, w (m + 1) = rk C c w m (w m)) (t : ℕ) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ C ∧
      (∀ i, i < L → ∀ j, j < L → i ≠ j → w (t + i) ≠ w (t + j)) ∧
      w (t + L) = w t := by
  classical
  have hcard : (Finset.Icc 1 C).card < (Finset.range (C + 1)).card := by
    rw [Finset.card_range, Nat.card_Icc]; omega
  have hmaps : Set.MapsTo (fun i => w (t + i))
      ↑(Finset.range (C + 1)) ↑(Finset.Icc 1 C) := by
    intro i _
    exact w_mem_Icc hw (t + i)
  obtain ⟨a, ha, b, hb, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at ha hb
  have hex : ∃ p q : ℕ, p < q ∧ q ≤ C ∧ w (t + p) = w (t + q) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, by omega, heq⟩
    · exact ⟨b, a, h, by omega, heq.symm⟩
  obtain ⟨p0, q0, hpq, hq0C, heqp⟩ := hex
  let P : ℕ → Prop := fun L => 1 ≤ L ∧ ∃ s, s < L ∧ w (t + s) = w (t + L)
  have hP : ∃ L, P L := ⟨q0, by omega, p0, hpq, heqp⟩
  let L := Nat.find hP
  have hLspec : P L := Nat.find_spec hP
  have hL1 : 1 ≤ L := hLspec.1
  obtain ⟨s0, hs0L, hs0eq⟩ := hLspec.2
  have hLmin : ∀ L' < L, ¬ P L' := fun L' h => Nat.find_min hP h
  have hLC : L ≤ C := by
    have h := Nat.find_le (n := q0) (h := hP) ⟨by omega, p0, hpq, heqp⟩
    omega
  have hdist : ∀ i, i < L → ∀ j, j < L → i ≠ j → w (t + i) ≠ w (t + j) := by
    intro i hi j hj hij hwij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hLmin j hj ⟨by omega, i, hlt, hwij⟩
    · exact hLmin i hi ⟨by omega, j, hgt, hwij.symm⟩
  refine ⟨L, hL1, hLC, hdist, ?_⟩
  -- base counts at time `t`
  set b : ℕ → ℕ := fun x => cnt c w t x with hbdef
  have hstep0 : w (t + 1) =
      bH (Finset.Icc 1 C) b (b (w t)) + bG (Finset.Icc 1 C) b (b (w t)) := by
    rw [hrec t]
    unfold rk
    simpa [hbdef] using
      card_le_bH_add_bG (Finset.Icc 1 C) (fun x => cnt c w t x) (cnt c w t (w t))
  -- one-step formula for a simple prefix
  have hstep : ∀ i : ℕ, 1 ≤ i → i < L →
      w (t + i + 1) = bH (Finset.Icc 1 C) b (b (w (t + i))) +
        ((Finset.Icc 1 i).filter (fun s' => b (w (t + s')) = b (w (t + i)))).card := by
    intro i hi1 hiL
    rw [hrec (t + i)]
    unfold rk
    have hpi : cnt c w (t + i) (w (t + i)) = b (w (t + i)) + 1 := by
      simp only [hbdef]
      rw [cnt_add t i (w (t + i))]
      congr 1
      have hsingle : (Finset.Icc 1 i).filter (fun s' => w (t + s') = w (t + i)) = {i} := by
        ext s'
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hs1, hs2⟩, hws⟩
          by_contra hne'
          exact hdist s' (by omega) i hiL hne' hws
        · rintro rfl
          exact ⟨⟨hi1, le_rfl⟩, rfl⟩
      rw [hsingle]; simp
    have he1 : ∀ y : ℕ,
        (Finset.filter (fun s' => w (t + s') = y) (Finset.Icc 1 i)).card ≤ 1 := by
      intro y
      rw [Finset.card_le_one]
      intro s1 hs1 s2 hs2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs1 hs2
      by_contra hne'
      exact hdist s1 (by omega) s2 (by omega) hne' (by rw [hs1.2, hs2.2])
    have hset : (Finset.Icc 1 C).filter
          (fun y => cnt c w (t + i) (w (t + i)) ≤ cnt c w (t + i) y)
        = (Finset.Icc 1 C).filter (fun y => b (w (t + i)) < b y)
          ∪ ((Finset.Icc 1 i).filter
              (fun s' => b (w (t + s')) = b (w (t + i)))).image (fun s' => w (t + s')) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hyS, hle⟩
        rw [hpi] at hle
        have hcy : cnt c w (t + i) y = b y +
            (Finset.filter (fun s' => w (t + s') = y) (Finset.Icc 1 i)).card := by
          simp only [hbdef]
          rw [cnt_add t i y]
        rw [hcy] at hle
        have h1y := he1 y
        by_cases hlt : b (w (t + i)) < b y
        · exact Or.inl ⟨hyS, hlt⟩
        · push_neg at hlt
          have hepos : 0 < (Finset.filter (fun s' => w (t + s') = y)
              (Finset.Icc 1 i)).card := by omega
          obtain ⟨s', hs'⟩ := Finset.card_pos.mp hepos
          simp only [Finset.mem_filter, Finset.mem_Icc] at hs'
          refine Or.inr ⟨s', ?_, hs'.2⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨hs'.1, by rw [hs'.2]; omega⟩
      · rintro (⟨hyS, hlt⟩ | ⟨s', hs', hws⟩)
        · refine ⟨hyS, ?_⟩
          rw [hpi]
          have hcy : cnt c w (t + i) y = b y +
              (Finset.filter (fun s' => w (t + s') = y) (Finset.Icc 1 i)).card := by
            simp only [hbdef]
            rw [cnt_add t i y]
          rw [hcy]; omega
        · simp only [Finset.mem_filter, Finset.mem_Icc] at hs'
          refine ⟨?_, ?_⟩
          · rw [← hws]; exact w_mem_Icc hw (t + s')
          · rw [hpi]
            have hcy : cnt c w (t + i) y = b y +
                (Finset.filter (fun s' => w (t + s') = y) (Finset.Icc 1 i)).card := by
              simp only [hbdef]
              rw [cnt_add t i y]
            rw [hcy]
            have hby : b y = b (w (t + i)) := by rw [← hws, hs'.2]
            have hpos : 0 < (Finset.filter (fun s'' => w (t + s'') = y)
                (Finset.Icc 1 i)).card :=
              Finset.card_pos.mpr ⟨s', by simp [hs'.1, hws]⟩
            omega
    have hinj : Set.InjOn (fun s' => w (t + s'))
        ↑((Finset.Icc 1 i).filter (fun s' => b (w (t + s')) = b (w (t + i)))) := by
      intro s1 hs1 s2 hs2 heq12
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs1 hs2
      by_contra hne'
      exact hdist s1 (by omega) s2 (by omega) hne' heq12
    have hdisj : Disjoint ((Finset.Icc 1 C).filter (fun y => b (w (t + i)) < b y))
        (((Finset.Icc 1 i).filter
          (fun s' => b (w (t + s')) = b (w (t + i)))).image (fun s' => w (t + s'))) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_filter] at hy1
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hy2
      obtain ⟨s', hs', hws⟩ := hy2
      rw [← hws] at hy1
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]
    simp only [bH]
  -- the successor lies in the block of the current base count
  have hmem : ∀ i : ℕ, i < L →
      w (t + i + 1) ∈ blk (Finset.Icc 1 C) b (b (w (t + i))) := by
    intro i hiL
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0
      simp only [Nat.add_zero] at hstep0 ⊢
      rw [hstep0, blk, Finset.mem_Ioc]
      have hG : 0 < bG (Finset.Icc 1 C) b (b (w t)) := bG_pos (w_mem_Icc hw t)
      omega
    · rw [hstep i hi1 hiL, blk, Finset.mem_Ioc]
      have hdpos : 0 < ((Finset.Icc 1 i).filter
          (fun s' => b (w (t + s')) = b (w (t + i)))).card := by
        rw [Finset.card_pos]
        refine ⟨i, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hi1, le_rfl⟩, trivial⟩
      have hdle : ((Finset.Icc 1 i).filter
            (fun s' => b (w (t + s')) = b (w (t + i)))).card
          ≤ bG (Finset.Icc 1 C) b (b (w (t + i))) := by
        rw [bG]
        have hinj2 : Set.InjOn (fun s' => w (t + s'))
            ↑((Finset.Icc 1 i).filter (fun s' => b (w (t + s')) = b (w (t + i)))) := by
          intro s1 hs1 s2 hs2 heq12
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs1 hs2
          by_contra hne'
          exact hdist s1 (by omega) s2 (by omega) hne' heq12
        have himg : ((Finset.Icc 1 i).filter
              (fun s' => b (w (t + s')) = b (w (t + i)))).image (fun s' => w (t + s'))
            ⊆ (Finset.Icc 1 C).filter (fun y => b y = b (w (t + i))) := by
          intro y hy
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hy
          obtain ⟨s', hs', hws⟩ := hy
          rw [← hws]
          exact Finset.mem_filter.mpr ⟨w_mem_Icc hw (t + s'), hs'.2⟩
        calc ((Finset.Icc 1 i).filter (fun s' => b (w (t + s')) = b (w (t + i)))).card
            = (((Finset.Icc 1 i).filter
                (fun s' => b (w (t + s')) = b (w (t + i)))).image
                (fun s' => w (t + s'))).card := (Finset.card_image_of_injOn hinj2).symm
          _ ≤ ((Finset.Icc 1 C).filter (fun y => b y = b (w (t + i)))).card :=
              Finset.card_le_card himg
      omega
  -- the repeat must be at index `0`
  have hs0 : s0 = 0 := by
    rcases Nat.eq_zero_or_pos s0 with h | h
    · exact h
    · exfalso
      rcases eq_or_lt_of_le (show 1 ≤ s0 from h) with hs1 | hs2
      · -- `s0 = 1`
        rw [← hs1] at hs0eq
        have hL2 : 2 ≤ L := by omega
        have h1 := hmem 0 (by omega)
        have h2 := hmem (L - 1) (by omega)
        simp only [Nat.add_zero] at h1
        rw [show t + (L - 1) + 1 = t + L from by omega] at h2
        have hx2 : w (t + 1) ∈ blk (Finset.Icc 1 C) b (b (w (t + (L - 1)))) := hs0eq ▸ h2
        have hmu : b (w t) = b (w (t + (L - 1))) :=
          blk_inj (Finset.Icc 1 C) b h1 hx2
        have e1 : w (t + 1) =
            bH (Finset.Icc 1 C) b (b (w t)) + bG (Finset.Icc 1 C) b (b (w t)) := hstep0
        have e2 : w (t + L) = bH (Finset.Icc 1 C) b (b (w (t + (L - 1)))) +
            ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card := by
          have hh := hstep (L - 1) (by omega) (by omega)
          rwa [show t + (L - 1) + 1 = t + L from by omega] at hh
        have hgeq : bG (Finset.Icc 1 C) b (b (w t)) =
            ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card := by
          have hsum : bH (Finset.Icc 1 C) b (b (w t)) +
                bG (Finset.Icc 1 C) b (b (w t))
              = bH (Finset.Icc 1 C) b (b (w (t + (L - 1)))) +
                ((Finset.Icc 1 (L - 1)).filter
                  (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card := by
            rw [← e1, ← e2]
            exact hs0eq
          rw [hmu] at hsum ⊢
          exact Nat.add_left_cancel hsum
        have hinj3 : Set.InjOn (fun s' => w (t + s'))
            ↑((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))) := by
          intro s1 hs1 s2 hs2 heq12
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs1 hs2
          by_contra hne'
          exact hdist s1 (by omega) s2 (by omega) hne' heq12
        have himg2 : ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).image
              (fun s' => w (t + s'))
            ⊆ (Finset.Icc 1 C).filter (fun y => b y = b (w t)) := by
          intro y hy
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hy
          obtain ⟨s', hs', hws⟩ := hy
          rw [← hws]
          exact Finset.mem_filter.mpr
            ⟨w_mem_Icc hw (t + s'), by rw [hs'.2, hmu]⟩
        have hwt_mem : w t ∈ (Finset.Icc 1 C).filter (fun y => b y = b (w t)) := by
          simp [w_mem_Icc hw t]
        have hwt_not : w t ∉ ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).image
              (fun s' => w (t + s')) := by
          intro hy
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hy
          obtain ⟨s', hs', hws⟩ := hy
          have hne' : s' ≠ 0 := by omega
          exact hdist s' (by omega) 0 (by omega) hne' hws
        have hproper : ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).image
              (fun s' => w (t + s'))
            ⊂ (Finset.Icc 1 C).filter (fun y => b y = b (w t)) := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨himg2, fun heq' => hwt_not (by rw [heq']; exact hwt_mem)⟩
        have hdlt : ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card
            < bG (Finset.Icc 1 C) b (b (w t)) := by
          calc ((Finset.Icc 1 (L - 1)).filter
                (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card
              = (((Finset.Icc 1 (L - 1)).filter
                  (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).image
                  (fun s' => w (t + s'))).card :=
                (Finset.card_image_of_injOn hinj3).symm
            _ < ((Finset.Icc 1 C).filter (fun y => b y = b (w t))).card :=
                Finset.card_lt_card hproper
            _ = bG (Finset.Icc 1 C) b (b (w t)) := by rw [bG]
        omega
      · -- `s0 ≥ 2`
        have hL3 : 3 ≤ L := by omega
        have hxs := hmem (s0 - 1) (by omega)
        have hxt := hmem (L - 1) (by omega)
        rw [show t + (s0 - 1) + 1 = t + s0 from by omega] at hxs
        rw [show t + (L - 1) + 1 = t + L from by omega] at hxt
        rw [hs0eq] at hxs
        have hmu : b (w (t + (s0 - 1))) = b (w (t + (L - 1))) :=
          blk_inj (Finset.Icc 1 C) b hxs hxt
        have e1 : w (t + s0) = bH (Finset.Icc 1 C) b (b (w (t + (s0 - 1)))) +
            ((Finset.Icc 1 (s0 - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (s0 - 1))))).card := by
          have hh := hstep (s0 - 1) (by omega) (by omega)
          rwa [show t + (s0 - 1) + 1 = t + s0 from by omega] at hh
        have e2 : w (t + L) = bH (Finset.Icc 1 C) b (b (w (t + (L - 1)))) +
            ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card := by
          have hh := hstep (L - 1) (by omega) (by omega)
          rwa [show t + (L - 1) + 1 = t + L from by omega] at hh
        have hd_eq : ((Finset.Icc 1 (s0 - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (s0 - 1))))).card
            = ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card := by
          have hsum : bH (Finset.Icc 1 C) b (b (w (t + (s0 - 1)))) +
                ((Finset.Icc 1 (s0 - 1)).filter
                  (fun s' => b (w (t + s')) = b (w (t + (s0 - 1))))).card
              = bH (Finset.Icc 1 C) b (b (w (t + (L - 1)))) +
                ((Finset.Icc 1 (L - 1)).filter
                  (fun s' => b (w (t + s')) = b (w (t + (L - 1))))).card := by
            rw [← e1, ← e2]
            exact hs0eq
          rw [hmu] at hsum ⊢
          exact Nat.add_left_cancel hsum
        have hsub : ((Finset.Icc 1 (s0 - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (s0 - 1)))))
            ⊆ ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))) := by
          intro s' hs'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hs' ⊢
          exact ⟨⟨hs'.1.1, by omega⟩, by rw [hs'.2, hmu]⟩
        have hLmem : L - 1 ∈ (Finset.Icc 1 (L - 1)).filter
            (fun s' => b (w (t + s')) = b (w (t + (L - 1)))) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, le_rfl⟩, trivial⟩
        have hnotmem : L - 1 ∉ (Finset.Icc 1 (s0 - 1)).filter
            (fun s' => b (w (t + s')) = b (w (t + (s0 - 1)))) := by
          intro hmem'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hmem'
          omega
        have hproper : ((Finset.Icc 1 (s0 - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (s0 - 1)))))
            ⊂ ((Finset.Icc 1 (L - 1)).filter
              (fun s' => b (w (t + s')) = b (w (t + (L - 1))))) := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨hsub, fun heq' => hnotmem (by rw [heq']; exact hLmem)⟩
        have hlt := Finset.card_lt_card hproper
        omega
  rw [← hs0eq, hs0]
  simp


/-- Between two consecutive visits of the same symbol, every other symbol is visited at
most once; consequently the rank of the visited symbol does not increase. -/
lemma rank_le_of_consecutive (hw : ∀ m : ℕ, 0 < w m ∧ w m ≤ C)
    (hrec : ∀ m : ℕ, w (m + 1) = rk C c w m (w m))
    {t t' : ℕ} (htt : t < t') (heq : w t' = w t)
    (hno : ∀ s, t < s → s < t' → w s ≠ w t) :
    rk C c w t' (w t) ≤ rk C c w t (w t) := by
  classical
  obtain ⟨L, hL1, hLC, hdist, hret⟩ := return_lemma hw hrec t
  have ht' : t' = t + L := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hiL : t' - t < L := by omega
      have hwit : w (t + (t' - t)) = w t := by
        rw [show t + (t' - t) = t' by omega]; exact heq
      exact hdist (t' - t) hiL 0 (by omega) (by omega) hwit
    · exact hno (t + L) (by omega) (by omega) hret
  -- window positions are distinct
  let red : ℕ → ℕ := fun s => if s = L then 0 else s
  have hred : ∀ s, 1 ≤ s → s ≤ L → red s < L ∧ w (t + s) = w (t + red s) := by
    intro s hs1 hsL
    by_cases hs : s = L
    · refine ⟨by simp [red, hs]; omega, ?_⟩
      simp only [red, hs, if_true]
      simpa using hret
    · have hreds : red s = s := by simp [red, hs]
      rw [hreds]
      exact ⟨by omega, rfl⟩
  have hred_inj : ∀ s1 s2, 1 ≤ s1 → s1 ≤ L → 1 ≤ s2 → s2 ≤ L →
      red s1 = red s2 → s1 = s2 := by
    intro s1 s2 hs1a hs1b hs2a hs2b heq'
    by_cases h1 : s1 = L <;> by_cases h2 : s2 = L
    · rw [h1, h2]
    · simp only [red, h1, h2, if_true, if_false] at heq'
      omega
    · simp only [red, h1, h2, if_true, if_false] at heq'
      omega
    · simpa [red, h1, h2] using heq'
  have hwindow : ∀ s1 s2 : ℕ, 1 ≤ s1 → s1 ≤ L → 1 ≤ s2 → s2 ≤ L →
      w (t + s1) = w (t + s2) → s1 = s2 := by
    intro s1 s2 hs1a hs1b hs2a hs2b heq12
    by_contra hne
    obtain ⟨h1L, h1w⟩ := hred s1 hs1a hs1b
    obtain ⟨h2L, h2w⟩ := hred s2 hs2a hs2b
    have heq_red : w (t + red s1) = w (t + red s2) := by
      rw [← h1w, ← h2w]; exact heq12
    by_cases hrr : red s1 = red s2
    · exact hne (hred_inj s1 s2 hs1a hs1b hs2a hs2b hrr)
    · exact hdist (red s1) h1L (red s2) h2L hrr heq_red
  -- count bounds
  have hcnt_le : ∀ x, cnt c w t' x ≤ cnt c w t x + 1 := by
    intro x
    rw [ht', cnt_add t L x]
    have hcard : (Finset.filter (fun s => w (t + s) = x) (Finset.Icc 1 L)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s1 hs1 s2 hs2
      simp only [Finset.mem_filter, Finset.mem_Icc] at hs1 hs2
      exact hwindow s1 s2 hs1.1.1 hs1.1.2 hs2.1.1 hs2.1.2 (by rw [hs1.2, hs2.2])
    omega
  have hcnt_j : cnt c w t' (w t) = cnt c w t (w t) + 1 := by
    rw [ht', cnt_add t L (w t)]
    have hsingle : (Finset.filter (fun s => w (t + s) = w t) (Finset.Icc 1 L)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨L, ?_⟩
      ext s
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hs1, hs2⟩, hws⟩
        by_contra hne
        exact hdist s (by omega) 0 (by omega) (by omega) (by simpa using hws)
      · rintro rfl
        exact ⟨⟨by omega, le_rfl⟩, hret⟩
    omega
  unfold rk
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_filter] at hy ⊢
  have h2 := hcnt_le y
  exact ⟨hy.1, by omega⟩

/-- For every symbol `j`, the rank of `j` at its visits is eventually constant. -/
lemma visit_rank_eventually_const (hw : ∀ m : ℕ, 0 < w m ∧ w m ≤ C)
    (hrec : ∀ m : ℕ, w (m + 1) = rk C c w m (w m)) (j : ℕ) :
    ∃ M r : ℕ, ∀ m : ℕ, M ≤ m → w m = j → rk C c w m j = r := by
  classical
  by_cases hj : ∃ m, w m = j
  · obtain ⟨m1, hm1⟩ := hj
    let P : ℕ → Prop := fun r => ∃ m, w m = j ∧ rk C c w m j = r
    have hP : ∃ r, P r := ⟨rk C c w m1 j, m1, hm1, rfl⟩
    let r := Nat.find hP
    have hr : P r := Nat.find_spec hP
    obtain ⟨m0, hm0j, hm0r⟩ := hr
    refine ⟨m0, r, ?_⟩
    have key : ∀ m, m0 ≤ m → w m = j → rk C c w m j = r := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm hwm
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact hm0r
        · have hne : ((Finset.range m).filter (fun m' => w m' = j)).Nonempty := by
            refine ⟨m0, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨hlt, hm0j⟩
          let mprev := ((Finset.range m).filter (fun m' => w m' = j)).max' hne
          have hmem_prev : mprev ∈ (Finset.range m).filter (fun m' => w m' = j) :=
            Finset.max'_mem _ _
          simp only [Finset.mem_filter, Finset.mem_range] at hmem_prev
          obtain ⟨hprev_lt, hprev_j⟩ := hmem_prev
          have hprev_ge : m0 ≤ mprev := by
            have : m0 ∈ (Finset.range m).filter (fun m' => w m' = j) := by
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hlt, hm0j⟩
            exact Finset.le_max' _ _ this
          have hno' : ∀ s, mprev < s → s < m → w s ≠ j := by
            intro s hs1 hs2 hws
            have : s ∈ (Finset.range m).filter (fun m' => w m' = j) := by
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hs2, hws⟩
            have := Finset.le_max' _ _ this
            omega
          have hno : ∀ s, mprev < s → s < m → w s ≠ w mprev := by
            intro s hs1 hs2 hws
            exact hno' s hs1 hs2 (hws.trans hprev_j)
          have hle_rank : rk C c w m j ≤ rk C c w mprev j := by
            have h := rank_le_of_consecutive hw hrec hprev_lt
              (by rw [hwm, hprev_j]) hno
            rwa [hprev_j] at h
          have ih' : rk C c w mprev j = r := ih mprev hprev_lt hprev_ge hprev_j
          have hmin : r ≤ rk C c w m j := by
            by_contra hlt2
            push_neg at hlt2
            exact Nat.find_min hP hlt2 ⟨m, hwm, rfl⟩
          omega
    intro m hm hwm
    exact key m hm hwm
  · exact ⟨0, 0, fun m _ hwm => absurd ⟨m, hwm⟩ hj⟩

end Submission.Obl.rank_periodic

/-- **o004** — the abstract rank dynamics is eventually periodic. -/
theorem Submission.rank_periodic : ∀ (C : ℕ) (c w : ℕ → ℕ), 0 < C → (∀ m : ℕ, 0 < w m ∧ w m ≤ C) → (∀ m : ℕ, w (m + 1) = ((Finset.Icc 1 C).filter (fun j : ℕ => (Finset.filter (fun i : ℕ => w i = w m) (Finset.range (m + 1))).card + c (w m) ≤ (Finset.filter (fun i : ℕ => w i = j) (Finset.range (m + 1))).card + c j)).card) → Imo2024P3.EventuallyPeriodic w := by
  intro C c w hC hw hrec
  have hrec' : ∀ m : ℕ, w (m + 1) = Submission.Obl.rank_periodic.rk C c w m (w m) := by
    intro m
    rw [hrec m]
    rfl
  choose Mfun rfun hMr using fun j =>
    Submission.Obl.rank_periodic.visit_rank_eventually_const
      (C := C) (c := c) (w := w) hw hrec' j
  let M : ℕ := (Finset.Icc 1 C).sup Mfun
  have hstep : ∀ m : ℕ, M ≤ m → w (m + 1) = rfun (w m) := by
    intro m hm
    rw [hrec']
    have hwm : w m ∈ Finset.Icc 1 C :=
      Submission.Obl.rank_periodic.w_mem_Icc hw m
    have hle : Mfun (w m) ≤ M := Finset.le_sup (f := Mfun) hwm
    exact hMr (w m) m (le_trans hle hm) rfl
  have hcard : (Finset.Icc 1 C).card < (Finset.range (C + 1)).card := by
    rw [Finset.card_range, Nat.card_Icc]; omega
  have hmaps : Set.MapsTo (fun k => w (M + k))
      ↑(Finset.range (C + 1)) ↑(Finset.Icc 1 C) := by
    intro k _
    exact Submission.Obl.rank_periodic.w_mem_Icc hw (M + k)
  obtain ⟨a, ha, b, hb, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_range] at ha hb
  obtain ⟨a', b', hab', heq'⟩ : ∃ a' b' : ℕ, a' < b' ∧ w (M + a') = w (M + b') := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨a, b, h, heq⟩
    · exact ⟨b, a, h, heq.symm⟩
  let p : ℕ := b' - a'
  have hp : 0 < p := by omega
  let u : ℕ → ℕ := fun k => w (M + a' + k)
  have hu : ∀ k : ℕ, u (k + 1) = rfun (u k) := by
    intro k
    have h := hstep (M + a' + k) (by omega)
    show w (M + a' + (k + 1)) = rfun (w (M + a' + k))
    rw [show M + a' + (k + 1) = M + a' + k + 1 by omega]
    exact h
  have hbase : u p = u 0 := by
    have hidx : M + a' + p = M + b' := by omega
    simp only [u, hidx, Nat.add_zero]
    exact heq'.symm
  have hper : ∀ k : ℕ, u (k + p) = u k := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
        have h1 : k + 1 + p = (k + p) + 1 := by omega
        rw [h1, hu (k + p), ih, hu k]
  refine ⟨p, M + a', hp, ?_⟩
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = M + a' + k := ⟨m - (M + a'), by omega⟩
  have hidx : M + a' + k + p = M + a' + (k + p) := by omega
  rw [hidx]
  exact hper k
