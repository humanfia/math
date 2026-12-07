import Mathlib

open Topology MvPolynomial Filter Set

abbrev putnam_2009_b3_solution : Set ℤ :=
  {n : ℤ | ∃ k : ℕ, 1 ≤ k ∧ n = (2 : ℤ) ^ k - 1}
-- {n : ℤ | ∃ k ≥ 1, n = 2 ^ k - 1}

namespace Putnam2009B3

private def ap (a d : ℤ) (r : ℕ) : Finset ℤ :=
  (Finset.range (r + 1)).image fun i : ℕ => a + (i : ℤ) * d

private def midClosedFinset (s : Finset ℤ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, 2 ∣ a + b → (a + b) / 2 ∈ s

private def oddAP (s : Finset ℤ) : Prop :=
  ∃ a d : ℤ, ∃ r : ℕ, 0 < d ∧ Odd d ∧ s = ap a d r

private lemma ap_singleton (a d : ℤ) : ap a d 0 = {a} := by
  ext x
  simp [ap]

private lemma ap_max_mem (a d : ℤ) (r : ℕ) : a + (r : ℤ) * d ∈ ap a d r := by
  exact Finset.mem_image.mpr ⟨r, by simp, rfl⟩

private lemma ap_min_mem (a d : ℤ) (r : ℕ) : a ∈ ap a d r := by
  exact Finset.mem_image.mpr ⟨0, by simp, by ring⟩

private lemma ap_min_le {a d x : ℤ} {r : ℕ} (hd : 0 < d) (hx : x ∈ ap a d r) :
    a ≤ x := by
  rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
  rw [← hix]
  have hnonneg : (0 : ℤ) ≤ (i : ℤ) * d := by positivity
  omega

private lemma ap_le_max {a d x : ℤ} {r : ℕ} (hd : 0 < d) (hx : x ∈ ap a d r) :
    x ≤ a + (r : ℤ) * d := by
  rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
  rw [← hix]
  have hir : i ≤ r := by simpa using hi
  have hcast : (i : ℤ) ≤ r := by exact_mod_cast hir
  nlinarith [mul_le_mul_of_nonneg_right hcast (le_of_lt hd)]

private lemma ap_eq_max_of_gt_prev {a d x : ℤ} {r : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hx : x ∈ ap a d r) (hgt : a + ((r - 1 : ℕ) : ℤ) * d < x) :
    x = a + (r : ℤ) * d := by
  rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
  rw [← hix] at hgt ⊢
  have hirange : i ≤ r := by simpa using hi
  have hri : r - 1 < i := by
    by_contra hnot
    have hi_le : i ≤ r - 1 := by omega
    have hcast : (i : ℤ) ≤ (r - 1 : ℕ) := by exact_mod_cast hi_le
    have hmul : (i : ℤ) * d ≤ ((r - 1 : ℕ) : ℤ) * d :=
      mul_le_mul_of_nonneg_right hcast (le_of_lt hd)
    nlinarith [hmul, hgt]
  have hir : i = r := by omega
  rw [hir]

private lemma insert_pair_ap (a b : ℤ) : insert b ({a} : Finset ℤ) = ap a (b - a) 1 := by
  ext x
  constructor
  · intro hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_image.mpr ⟨1, by simp, by ring⟩
    · exact Finset.mem_image.mpr ⟨0, by simp, by ring⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
    have hi_lt : i < 2 := by simpa using hi
    have hi' : i = 0 ∨ i = 1 := by omega
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hi' with rfl | rfl
    · right
      omega
    · left
      omega

private lemma ap_succ_insert (a d : ℤ) (r : ℕ) :
    insert (a + ((r + 1 : ℕ) : ℤ) * d) (ap a d r) = ap a d (r + 1) := by
  ext x
  simp [ap]
  constructor
  · intro h
    rcases h with h | ⟨i, hi, hix⟩
    · refine ⟨r + 1, by omega, ?_⟩
      exact h.symm
    · exact ⟨i, by omega, hix⟩
  · rintro ⟨i, hi, hix⟩
    by_cases hir : i = r + 1
    · left
      rw [hir] at hix
      exact hix.symm
    · right
      refine ⟨i, by omega, hix⟩

private lemma idx_even_of_mid_div (a d : ℤ) (i j : ℕ) (hdodd : Odd d)
    (hdiv : 2 ∣ (a + (i : ℤ) * d) + (a + (j : ℤ) * d)) : 2 ∣ i + j := by
  apply Int.ofNat_dvd.mp
  have hInt : (2 : ℤ) ∣ ((i : ℤ) + (j : ℤ)) := by
    rcases hdodd with ⟨t, ht⟩
    rcases hdiv with ⟨u, hu⟩
    use (u - a - ((i : ℤ) + (j : ℤ)) * t)
    rw [ht] at hu
    ring_nf at hu ⊢
    omega
  simpa using hInt

private lemma midpoint_ap_eq (a d : ℤ) (i j : ℕ) (hij : 2 ∣ i + j) :
    ((a + (i : ℤ) * d) + (a + (j : ℤ) * d)) / 2 =
      a + (((i + j) / 2 : ℕ) : ℤ) * d := by
  obtain ⟨k, hk⟩ := hij
  have hkdiv : (i + j) / 2 = k := by omega
  rw [hkdiv]
  apply Int.ediv_eq_of_eq_mul_right (by norm_num : (2 : ℤ) ≠ 0)
  have hcast : (i : ℤ) + (j : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
  calc
    (a + (i : ℤ) * d) + (a + (j : ℤ) * d)
        = 2 * a + ((i : ℤ) + (j : ℤ)) * d := by ring
    _ = 2 * a + (2 * (k : ℤ)) * d := by rw [hcast]
    _ = 2 * (a + (k : ℤ) * d) := by ring

private lemma midClosedFinset_ap (a d : ℤ) (r : ℕ) (hdodd : Odd d) :
    midClosedFinset (ap a d r) := by
  intro x hx y hy hdiv
  rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
  rcases Finset.mem_image.mp hy with ⟨j, hj, hjy⟩
  rw [← hix, ← hjy] at hdiv ⊢
  have hir : i ≤ r := by simpa using hi
  have hjr : j ≤ r := by simpa using hj
  have hij : 2 ∣ i + j := idx_even_of_mid_div a d i j hdodd hdiv
  have hle : (i + j) / 2 ≤ r := by omega
  rw [midpoint_ap_eq a d i j hij]
  exact Finset.mem_image.mpr ⟨(i + j) / 2, by simpa [ap] using hle, rfl⟩

private lemma midClosed_insert_base {new : ℤ} {s : Finset ℤ} (hlt : ∀ x ∈ s, x < new)
    (hmid : midClosedFinset (insert new s)) : midClosedFinset s := by
  intro x hx y hy hdiv
  have hxy : (x + y) / 2 ∈ insert new s := hmid x (by simp [hx]) y (by simp [hy]) hdiv
  rw [Finset.mem_insert] at hxy
  rcases hxy with hxa | hxs
  · have hxlt := hlt x hx
    have hylt := hlt y hy
    have : (x + y) / 2 ≠ new := by omega
    contradiction
  · exact hxs

private lemma new_gap_odd (new a d : ℤ) (r : ℕ) (hd : 0 < d)
    (hmax : a + (r : ℤ) * d < new)
    (hmid : midClosedFinset (insert new (ap a d r))) : Odd (new - (a + (r : ℤ) * d)) := by
  let m := a + (r : ℤ) * d
  have hm_mem : m ∈ ap a d r := by simpa [m] using ap_max_mem a d r
  apply Int.not_even_iff_odd.mp
  intro heven
  have hdivgap : (2 : ℤ) ∣ new - m := even_iff_two_dvd.mp heven
  have hdiv : (2 : ℤ) ∣ m + new := by
    rcases hdivgap with ⟨k, hk⟩
    use m + k
    omega
  have havg : (m + new) / 2 ∈ insert new (ap a d r) :=
    hmid m (by simp [hm_mem]) new (by simp) hdiv
  rw [Finset.mem_insert] at havg
  rcases havg with hnew | hs
  · omega
  · have hle := ap_le_max hd hs
    omega

private lemma new_top_eq_next (new a d : ℤ) (r : ℕ) (hd : 0 < d) (hdodd : Odd d)
    (hr : 0 < r) (hmax : a + (r : ℤ) * d < new)
    (hgapodd : Odd (new - (a + (r : ℤ) * d)))
    (hmid : midClosedFinset (insert new (ap a d r))) :
    new = a + ((r + 1 : ℕ) : ℤ) * d := by
  let m := a + (r : ℤ) * d
  let p := a + ((r - 1 : ℕ) : ℤ) * d
  have hp_mem : p ∈ ap a d r := by
    exact Finset.mem_image.mpr ⟨r - 1, by simp, rfl⟩
  have hpm : p < m := by
    dsimp [p, m]
    have hnat : r - 1 < r := by omega
    have hcast : (((r - 1 : ℕ) : ℤ) : ℤ) < (r : ℤ) := by exact_mod_cast hnat
    nlinarith [mul_lt_mul_of_pos_right hcast hd]
  have heven_gap : Even (new - p) := by
    have hdecomp : new - p = (new - m) + d := by
      dsimp [m, p]
      have hrcast : (r : ℤ) - ((r - 1 : ℕ) : ℤ) = 1 := by omega
      nlinarith
    rw [hdecomp]
    exact Odd.add_odd hgapodd hdodd
  have hdivgap : (2 : ℤ) ∣ new - p := even_iff_two_dvd.mp heven_gap
  have hdiv : (2 : ℤ) ∣ p + new := by
    rcases hdivgap with ⟨k, hk⟩
    use p + k
    omega
  have havg : (p + new) / 2 ∈ insert new (ap a d r) :=
    hmid p (by simp [hp_mem]) new (by simp) hdiv
  have hp_lt_avg : p < (p + new) / 2 := by
    have hp_lt_new : p < new := hpm.trans (by simpa [m] using hmax)
    omega
  rw [Finset.mem_insert] at havg
  rcases havg with hnewmem | hap
  · omega
  · have havg_eq_m := ap_eq_max_of_gt_prev hd hr hap (by simpa [p] using hp_lt_avg)
    have havg_m : (p + new) / 2 = m := by simpa [m] using havg_eq_m
    have hsum : p + new = 2 * m := by omega
    have hmp : m - p = d := by
      dsimp [m, p]
      have hrcast : (r : ℤ) - ((r - 1 : ℕ) : ℤ) = 1 := by omega
      nlinarith
    have hnew : new = m + d := by linarith
    dsimp [m] at hnew ⊢
    rw [hnew]
    ring_nf

private theorem midClosed_oddAP_or_empty (s : Finset ℤ) (hmid : midClosedFinset s) :
    s = ∅ ∨ oddAP s := by
  classical
  revert hmid
  refine Finset.induction_on_max s ?base ?step
  · intro _
    left
    rfl
  · intro new s hlt ih hmid_insert
    have hmid_s : midClosedFinset s := midClosed_insert_base hlt hmid_insert
    rcases ih hmid_s with hs_empty | ⟨a, d, r, hd, hdodd, hrep⟩
    · right
      subst hs_empty
      refine ⟨new, 1, 0, by norm_num, by norm_num, ?_⟩
      simp [ap]
    · have hmax : a + (r : ℤ) * d < new := by
        apply hlt
        rw [hrep]
        exact ap_max_mem a d r
      have hmid_ap : midClosedFinset (insert new (ap a d r)) := by simpa [hrep] using hmid_insert
      by_cases hr : r = 0
      · subst hr
        have hgapodd : Odd (new - a) := by
          simpa using new_gap_odd new a d 0 hd (by simpa using hmax) (by simpa using hmid_ap)
        right
        refine ⟨a, new - a, 1, by omega, hgapodd, ?_⟩
        rw [hrep, ap_singleton a d]
        exact insert_pair_ap a new
      · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
        have hgapodd := new_gap_odd new a d r hd hmax hmid_ap
        have hnext := new_top_eq_next new a d r hd hdodd hrpos hmax hgapodd hmid_ap
        right
        refine ⟨a, d, r + 1, hd, hdodd, ?_⟩
        rw [hrep]
        simpa [hnext] using ap_succ_insert a d r

private noncomputable def good (N : ℤ) : Finset (Finset ℤ) := by
  classical
  exact ((Finset.Icc (1 : ℤ) N).powerset).filter midClosedFinset

private noncomputable def goodNat (n : ℕ) : Finset (Finset ℤ) :=
  good (n : ℤ)

private noncomputable def endNat (n : ℕ) : Finset (Finset ℤ) :=
  (goodNat n).filter fun s => (n : ℤ) ∈ s

private noncomputable def bothNat (n : ℕ) : Finset (Finset ℤ) :=
  (goodNat (n + 1)).filter fun s => (1 : ℤ) ∈ s ∧ ((n + 1 : ℕ) : ℤ) ∈ s

private def finsetSetEmbedding : Finset ℤ ↪ Set ℤ where
  toFun s := (s : Set ℤ)
  inj' := by
    intro s t h
    ext x
    exact Set.ext_iff.mp h x

private noncomputable def goodSetNat (n : ℕ) : Finset (Set ℤ) :=
  (goodNat n).map finsetSetEmbedding

private lemma mediocre_sets_eq_goodSet
    (mediocre : ℤ → Set ℤ → Prop)
    (hmediocre : ∀ n S, mediocre n S ↔
      (S ⊆ Icc 1 n) ∧ ∀ a ∈ S, ∀ b ∈ S, 2 ∣ a + b → (a + b) / 2 ∈ S)
    (n : ℕ) :
    {S : Set ℤ | mediocre (n : ℤ) S} = (goodSetNat n : Set (Set ℤ)) := by
  ext S
  constructor
  · intro hS
    change mediocre (n : ℤ) S at hS
    rw [hmediocre] at hS
    let hfin : S.Finite := (Set.finite_Icc (1 : ℤ) (n : ℤ)).subset hS.1
    let t : Finset ℤ := hfin.toFinset
    have hcoe : (t : Set ℤ) = S := by exact hfin.coe_toFinset
    change S ∈ (goodSetNat n : Set (Set ℤ))
    rw [← hcoe]
    change finsetSetEmbedding t ∈ goodSetNat n
    have ht : t ∈ goodNat n := by
      simp [goodNat, good, t]
      constructor
      · intro x hx
        have hxS : x ∈ S := by simpa [t] using hx
        exact hS.1 hxS
      · intro a ha b hb hdiv
        have haS : a ∈ S := by simpa [t] using ha
        have hbS : b ∈ S := by simpa [t] using hb
        have hmid := hS.2 a haS b hbS hdiv
        simpa [t] using hmid
    exact Finset.mem_map.mpr ⟨t, ht, rfl⟩
  · intro hS
    change S ∈ (goodSetNat n : Set (Set ℤ)) at hS
    have hS' : ∃ t ∈ goodNat n, finsetSetEmbedding t = S := by
      simpa [goodSetNat] using hS
    rcases hS' with ⟨t, ht, hts⟩
    change mediocre (n : ℤ) S
    rw [← hts]
    rw [hmediocre]
    simp [goodNat, good] at ht
    constructor
    · intro x hx
      simpa using ht.1 hx
    · intro a ha b hb hdiv
      exact ht.2 a ha b hb hdiv

private lemma A_eq_goodNat
    (mediocre : ℤ → Set ℤ → Prop)
    (hmediocre : ∀ n S, mediocre n S ↔
      (S ⊆ Icc 1 n) ∧ ∀ a ∈ S, ∀ b ∈ S, 2 ∣ a + b → (a + b) / 2 ∈ S)
    (A : ℤ → ℤ)
    (hA : A = fun n ↦ ({S : Set ℤ | mediocre n S}.ncard : ℤ))
    (n : ℕ) :
    A (n : ℤ) = ((goodNat n).card : ℤ) := by
  rw [hA]
  change (({S : Set ℤ | mediocre (n : ℤ) S}.ncard : ℕ) : ℤ) =
    ((goodNat n).card : ℤ)
  rw [mediocre_sets_eq_goodSet mediocre hmediocre n]
  simp [goodSetNat]

private lemma good_filter_not_top (N : ℤ) :
    (good N).filter (fun s => N ∉ s) = good (N - 1) := by
  classical
  ext s
  simp [good]
  constructor
  · rintro ⟨⟨hsub, hmid⟩, hnnot⟩
    refine ⟨?_, hmid⟩
    intro x hx
    have hxI := hsub hx
    simp at hxI ⊢
    constructor
    · exact hxI.1
    · by_contra hle
      have hxN : x = N := by omega
      exact hnnot (by simpa [hxN] using hx)
  · rintro ⟨hsub, hmid⟩
    refine ⟨⟨?_, hmid⟩, ?_⟩
    · intro x hx
      have hxI := hsub hx
      simp at hxI ⊢
      omega
    · intro hN
      have hNI := hsub hN
      simp at hNI

private lemma goodNat_card_succ (n : ℕ) :
    (goodNat (n + 1)).card = (goodNat n).card + (endNat (n + 1)).card := by
  classical
  have hpart := Finset.card_filter_add_card_filter_not
    (s := goodNat (n + 1)) (p := fun s => ((n + 1 : ℕ) : ℤ) ∈ s)
  have hnot : (goodNat (n + 1)).filter (fun s => ((n + 1 : ℕ) : ℤ) ∉ s) =
      goodNat n := by
    change (good ((n + 1 : ℕ) : ℤ)).filter (fun s => ((n + 1 : ℕ) : ℤ) ∉ s) =
      good (n : ℤ)
    rw [good_filter_not_top]
    congr 1
    norm_num
  have hend : (goodNat (n + 1)).filter (fun s => ((n + 1 : ℕ) : ℤ) ∈ s) =
      endNat (n + 1) := rfl
  rw [hnot, hend] at hpart
  omega

private def shiftUp (s : Finset ℤ) : Finset ℤ :=
  s.image fun x => x + 1

private def shiftDown (s : Finset ℤ) : Finset ℤ :=
  s.image fun x => x - 1

private lemma shiftUp_injective : Function.Injective shiftUp := by
  intro s t h
  exact (Finset.image_inj (by intro a b h; linarith)).mp h

private lemma mem_shiftUp {s : Finset ℤ} {x : ℤ} : x ∈ shiftUp s ↔ x - 1 ∈ s := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x - 1, hx, by omega⟩

private lemma mem_shiftDown {s : Finset ℤ} {x : ℤ} : x ∈ shiftDown s ↔ x + 1 ∈ s := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x + 1, hx, by omega⟩

private lemma midClosed_shiftUp {s : Finset ℤ} (hmid : midClosedFinset s) :
    midClosedFinset (shiftUp s) := by
  intro x hx y hy hdiv
  rw [mem_shiftUp] at hx hy ⊢
  have hdiv' : 2 ∣ (x - 1) + (y - 1) := by
    rcases hdiv with ⟨k, hk⟩
    use k - 1
    omega
  have hmid' := hmid (x - 1) hx (y - 1) hy hdiv'
  have heq : (x + y) / 2 - 1 = ((x - 1) + (y - 1)) / 2 := by omega
  simpa [heq]

private lemma midClosed_shiftDown {s : Finset ℤ} (hmid : midClosedFinset s) :
    midClosedFinset (shiftDown s) := by
  intro x hx y hy hdiv
  rw [mem_shiftDown] at hx hy ⊢
  have hdiv' : 2 ∣ (x + 1) + (y + 1) := by
    rcases hdiv with ⟨k, hk⟩
    use k + 1
    omega
  have hmid' := hmid (x + 1) hx (y + 1) hy hdiv'
  have heq : (x + y) / 2 + 1 = ((x + 1) + (y + 1)) / 2 := by omega
  simpa [mem_shiftDown, heq] using hmid'

private lemma endNat_card_succ (n : ℕ) :
    (endNat (n + 1)).card = (endNat n).card + (bothNat n).card := by
  classical
  let noOne : Finset (Finset ℤ) := (endNat (n + 1)).filter fun s => (1 : ℤ) ∉ s
  have hbij : (endNat n).card = noOne.card := by
    refine Finset.card_bij (fun s _ => shiftUp s) ?hi ?hinj ?hsurj
    · intro s hs
      simp [noOne, endNat, goodNat, good] at hs ⊢
      rcases hs with ⟨⟨hsub, hmid⟩, htop⟩
      refine ⟨⟨⟨?_, midClosed_shiftUp hmid⟩, ?_⟩, ?_⟩
      · intro x hx
        rw [mem_shiftUp] at hx
        have hxI := hsub hx
        simp at hxI ⊢
        omega
      · rw [mem_shiftUp]
        simpa
      · intro h1
        rw [mem_shiftUp] at h1
        have h0I := hsub h1
        simp at h0I
    · intro s hs t ht hst
      exact shiftUp_injective hst
    · intro u hu
      refine ⟨shiftDown u, ?_, ?_⟩
      · simp [noOne, endNat, goodNat, good] at hu ⊢
        rcases hu with ⟨⟨⟨hsub, hmid⟩, htop⟩, hno1⟩
        refine ⟨⟨?_, midClosed_shiftDown hmid⟩, ?_⟩
        · intro x hx
          rw [mem_shiftDown] at hx
          have hxI := hsub hx
          simp at hxI ⊢
          constructor
          · by_contra hxlt
            have hx0 : x = 0 := by omega
            have : (1 : ℤ) ∈ u := by simpa [hx0] using hx
            exact hno1 this
          · omega
        · rw [mem_shiftDown]
          simpa
      · ext x
        rw [mem_shiftUp, mem_shiftDown]
        ring_nf
  have hpart := Finset.card_filter_add_card_filter_not
    (s := endNat (n + 1)) (p := fun s => (1 : ℤ) ∈ s)
  have hb : (endNat (n + 1)).filter (fun s => (1 : ℤ) ∈ s) = bothNat n := by
    ext s
    simp [endNat, bothNat, goodNat, good]
    tauto
  have hn : (endNat (n + 1)).filter (fun s => (1 : ℤ) ∉ s) = noOne := rfl
  rw [hb, hn] at hpart
  omega

private lemma goodNat_second_difference (n : ℕ) :
    ((goodNat (n + 2)).card : ℤ) - 2 * ((goodNat (n + 1)).card : ℤ) +
      ((goodNat n).card : ℤ) = ((bothNat (n + 1)).card : ℤ) := by
  have hg1 := goodNat_card_succ n
  have hg2 : (goodNat (n + 2)).card =
      (goodNat (n + 1)).card + (endNat (n + 2)).card := by
    simpa [Nat.add_assoc] using goodNat_card_succ (n + 1)
  have he : (endNat (n + 2)).card =
      (endNat (n + 1)).card + (bothNat (n + 1)).card := by
    simpa [Nat.add_assoc] using endNat_card_succ (n + 1)
  omega

private noncomputable def oddDivs (m : ℕ) : Finset ℕ :=
  m.divisors.filter Odd

private def apOfDiv (m d : ℕ) : Finset ℤ :=
  ap 1 (d : ℤ) (m / d)

private lemma odd_int_toNat {d : ℤ} (hdpos : 0 < d) (hdodd : Odd d) :
    Odd d.toNat := by
  rcases hdodd with ⟨k, hk⟩
  have hk_nonneg : 0 ≤ k := by omega
  refine ⟨k.toNat, ?_⟩
  apply Nat.cast_injective (R := ℤ)
  rw [Int.toNat_of_nonneg (le_of_lt hdpos), Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Int.toNat_of_nonneg hk_nonneg]
  omega

private lemma apOfDiv_mem_bothNat {m d : ℕ} (hm : 0 < m) (hdmem : d ∈ oddDivs m) :
    apOfDiv m d ∈ bothNat m := by
  rw [oddDivs, Finset.mem_filter] at hdmem
  rcases hdmem with ⟨hdivs, hdoddNat⟩
  rw [Nat.mem_divisors] at hdivs
  rcases hdivs with ⟨hdvd, hmne⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
    subst h0
    simp at hdvd
    omega)
  simp [bothNat, goodNat, good, apOfDiv]
  constructor
  · constructor
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, hix⟩
      have hir : i ≤ m / d := by simpa using hi
      have himul : i * d ≤ m := by
        calc
          i * d ≤ (m / d) * d := Nat.mul_le_mul_right d hir
          _ = m := Nat.div_mul_cancel hdvd
      rw [← hix]
      simp
      constructor
      · have : (0 : ℤ) ≤ (i : ℤ) * (d : ℤ) := by positivity
        omega
      · have hcast : ((i * d : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast himul
        ring_nf at hcast ⊢
        omega
    · exact midClosedFinset_ap 1 (d : ℤ) (m / d) (Odd.natCast hdoddNat)
  · constructor
    · exact Finset.mem_image.mpr ⟨0, by simp, by ring⟩
    · exact Finset.mem_image.mpr ⟨m / d, by simp, by
        have hmul : (m / d) * d = m := Nat.div_mul_cancel hdvd
        have hmulz : (((m / d) * d : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hmul
        ring_nf at hmulz ⊢
        omega⟩

private lemma bothNat_card_eq_oddDivs_card {m : ℕ} (hm : 0 < m) :
    (bothNat m).card = (oddDivs m).card := by
  classical
  have hbij : (oddDivs m).card = (bothNat m).card := by
    refine Finset.card_bij (fun d _ => apOfDiv m d) ?hi ?hinj ?hsurj
    · intro d hd
      exact apOfDiv_mem_bothNat hm hd
    · intro d hd e he hde
      rw [oddDivs, Finset.mem_filter] at hd he
      rcases hd with ⟨hddivs, hdodd⟩
      rcases he with ⟨hedivs, heodd⟩
      rw [Nat.mem_divisors] at hddivs hedivs
      rcases hddivs with ⟨hddvd, hdmne⟩
      rcases hedivs with ⟨hedvd, hemne⟩
      have hdpos : 0 < d := Nat.pos_of_ne_zero (fun h0 => by
        subst h0
        simp at hddvd
        omega)
      have hepos : 0 < e := Nat.pos_of_ne_zero (fun h0 => by
        subst h0
        simp at hedvd
        omega)
      have hdle : d ≤ m := Nat.le_of_dvd hm hddvd
      have hele : e ≤ m := Nat.le_of_dvd hm hedvd
      have hqd : 1 ≤ m / d := Nat.div_pos hdle hdpos
      have hqe : 1 ≤ m / e := Nat.div_pos hele hepos
      have hd_point : (1 : ℤ) + (d : ℤ) ∈ apOfDiv m d := by
        exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by ring⟩
      have he_point : (1 : ℤ) + (e : ℤ) ∈ apOfDiv m e := by
        exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by ring⟩
      have hd_in_e : (1 : ℤ) + (d : ℤ) ∈ apOfDiv m e := by
        simpa [hde] using hd_point
      have he_in_d : (1 : ℤ) + (e : ℤ) ∈ apOfDiv m d := by
        simpa [hde] using he_point
      rcases Finset.mem_image.mp hd_in_e with ⟨i, hi, hix⟩
      rcases Finset.mem_image.mp he_in_d with ⟨j, hj, hjx⟩
      have hde_dvd : e ∣ d := by
        have hz : (d : ℤ) = (i * e : ℕ) := by
          change (1 : ℤ) + (i : ℤ) * (e : ℤ) = 1 + (d : ℤ) at hix
          norm_num at hix ⊢
          linarith
        have hn : d = i * e := by exact_mod_cast hz
        exact ⟨i, by rw [hn, Nat.mul_comm]⟩
      have hed_dvd : d ∣ e := by
        have hz : (e : ℤ) = (j * d : ℕ) := by
          change (1 : ℤ) + (j : ℤ) * (d : ℤ) = 1 + (e : ℤ) at hjx
          norm_num at hjx ⊢
          linarith
        have hn : e = j * d := by exact_mod_cast hz
        exact ⟨j, by rw [hn, Nat.mul_comm]⟩
      exact Nat.dvd_antisymm hed_dvd hde_dvd
    · intro s hs
      simp [bothNat, goodNat, good] at hs
      rcases hs with ⟨⟨hsub, hmid⟩, h1, htop⟩
      rcases midClosed_oddAP_or_empty s hmid with hs_empty | ⟨a, d, r, hdpos, hdodd, hrep⟩
      · subst hs_empty
        simp at h1
      · have h1ap : (1 : ℤ) ∈ ap a d r := by simpa [hrep] using h1
        have htopap : (((m + 1 : ℕ) : ℤ)) ∈ ap a d r := by simpa [hrep] using htop
        have hamin : a ∈ s := by rw [hrep]; exact ap_min_mem a d r
        have hmaxmem : a + (r : ℤ) * d ∈ s := by rw [hrep]; exact ap_max_mem a d r
        have ha_ge : (1 : ℤ) ≤ a := by
          have haI := hsub hamin
          simp at haI
          exact haI.1
        have ha_le : a ≤ 1 := ap_min_le hdpos h1ap
        have ha : a = 1 := by omega
        have hmax_le : a + (r : ℤ) * d ≤ ((m + 1 : ℕ) : ℤ) := by
          have hI := hsub hmaxmem
          simp at hI
          exact hI.2
        have htop_le : ((m + 1 : ℕ) : ℤ) ≤ a + (r : ℤ) * d :=
          ap_le_max hdpos htopap
        have hmax : a + (r : ℤ) * d = ((m + 1 : ℕ) : ℤ) := by omega
        have hmrd : (m : ℤ) = (r : ℤ) * d := by omega
        let dn : ℕ := d.toNat
        have hdnz : 0 < dn := by
          dsimp [dn]
          exact Nat.pos_of_ne_zero (fun hzero => by
            have hdle : d ≤ 0 := Int.toNat_eq_zero.mp hzero
            omega)
        have hdcast : (dn : ℤ) = d := by
          dsimp [dn]
          rw [Int.toNat_of_nonneg (le_of_lt hdpos)]
        have hmd_nat : m = r * dn := by
          apply Nat.cast_injective (R := ℤ)
          rw [Nat.cast_mul, hdcast]
          exact hmrd
        have hdn_dvd : dn ∣ m := ⟨r, by rw [hmd_nat, Nat.mul_comm]⟩
        have hdn_odd : Odd dn := odd_int_toNat hdpos hdodd
        have hdn_mem : dn ∈ oddDivs m := by
          rw [oddDivs, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hdn_dvd, Nat.ne_of_gt hm⟩, hdn_odd⟩
        have hquot : m / dn = r := by
          rw [hmd_nat, Nat.mul_div_left _ hdnz]
        refine ⟨dn, hdn_mem, ?_⟩
        dsimp [apOfDiv]
        rw [hrep, ha, ← hdcast, hquot]
  exact hbij.symm

private lemma oddDivs_card_eq_one_iff_pow_two {m : ℕ} (hm : m ≠ 0) :
    (oddDivs m).card = 1 ↔ ∃ k : ℕ, m = 2 ^ k := by
  constructor
  · intro hcard
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd m with hp2 | ⟨p, hp, hpdvd, hpodd⟩
    · exact hp2
    · have h1 : 1 ∈ oddDivs m := by
        simp [oddDivs, hm]
      have hp_mem : p ∈ oddDivs m := by
        simp [oddDivs, hpdvd, hpodd, hm]
      rcases Finset.card_eq_one.mp hcard with ⟨a, ha⟩
      have h1a : 1 = a := by simpa [ha] using h1
      have hpa : p = a := by simpa [ha] using hp_mem
      have hp1 : p = 1 := by omega
      exact False.elim (hp.ne_one hp1)
  · rintro ⟨k, rfl⟩
    have hset : oddDivs (2 ^ k) = {1} := by
      ext d
      constructor
      · intro hd
        rw [oddDivs, Finset.mem_filter] at hd
        rcases hd with ⟨hdivs, hdodd⟩
        rw [Nat.mem_divisors] at hdivs
        rcases hdivs with ⟨hdvd, hdnz⟩
        rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd with ⟨j, hjle, rfl⟩
        have hj0 : j = 0 := by
          by_contra hj
          have heven : Even (2 ^ j) := Nat.even_pow.mpr ⟨even_two, hj⟩
          exact (Nat.not_odd_iff_even.mpr heven) hdodd
        simp [hj0]
      · intro hd
        simp at hd
        subst hd
        simp [oddDivs]
    rw [hset]
    simp

private lemma second_difference_eq_one_iff_oddDivs
    (mediocre : ℤ → Set ℤ → Prop)
    (hmediocre : ∀ n S, mediocre n S ↔
      (S ⊆ Icc 1 n) ∧ ∀ a ∈ S, ∀ b ∈ S, 2 ∣ a + b → (a + b) / 2 ∈ S)
    (A : ℤ → ℤ)
    (hA : A = fun n ↦ ({S : Set ℤ | mediocre n S}.ncard : ℤ))
    {n : ℤ} (hnpos : 0 < n) :
    A (n + 2) - 2 * A (n + 1) + A n = 1 ↔ (oddDivs (n.toNat + 1)).card = 1 := by
  let p : ℕ := n.toNat
  have hpcast : (p : ℤ) = n := by
    dsimp [p]
    exact Int.toNat_of_nonneg (le_of_lt hnpos)
  have hA0 : A n = ((goodNat p).card : ℤ) := by
    simpa [hpcast] using A_eq_goodNat mediocre hmediocre A hA p
  have hA1 : A (n + 1) = ((goodNat (p + 1)).card : ℤ) := by
    have hcast : ((p + 1 : ℕ) : ℤ) = n + 1 := by omega
    simpa [hcast] using A_eq_goodNat mediocre hmediocre A hA (p + 1)
  have hA2 : A (n + 2) = ((goodNat (p + 2)).card : ℤ) := by
    have hcast : ((p + 2 : ℕ) : ℤ) = n + 2 := by omega
    simpa [hcast] using A_eq_goodNat mediocre hmediocre A hA (p + 2)
  have hsd := goodNat_second_difference p
  have hbcard := bothNat_card_eq_oddDivs_card (m := p + 1) (by omega)
  constructor
  · intro h
    have hgood : ((goodNat (p + 2)).card : ℤ) -
        2 * ((goodNat (p + 1)).card : ℤ) + ((goodNat p).card : ℤ) = 1 := by
      rw [← hA2, ← hA1, ← hA0]
      exact h
    have hb : ((bothNat (p + 1)).card : ℤ) = 1 := by
      rw [← hsd]
      exact hgood
    have hb_nat : (bothNat (p + 1)).card = 1 := by omega
    rwa [hbcard] at hb_nat
  · intro hodd
    have hb_nat : (bothNat (p + 1)).card = 1 := by
      rwa [hbcard]
    have hb : ((bothNat (p + 1)).card : ℤ) = 1 := by exact_mod_cast hb_nat
    have hgood : ((goodNat (p + 2)).card : ℤ) -
        2 * ((goodNat (p + 1)).card : ℤ) + ((goodNat p).card : ℤ) = 1 := by
      rw [hsd]
      exact hb
    rw [hA2, hA1, hA0]
    exact hgood

end Putnam2009B3
/--
Call a subset $S$ of $\{1, 2, \dots, n\}$ \emph{mediocre} if it has the following property: Whenever $a$ and $b$ are elements of $S$ whose average is an integer, that average is also an element of $S$. Let $A(n)$ be the number of mediocre subsets of $\{1,2,\dots,n\}$. [For instance, every subset of $\{1,2,3\}$ except $\{1,3\}$ is mediocre, so $A(3) = 7$.] Find all positive integers $n$ such that $A(n+2) - 2A(n+1) + A(n) = 1$.
-/
theorem putnam_2009_b3
(mediocre : ℤ → Set ℤ → Prop)
(hmediocre : ∀ n S, mediocre n S ↔ (S ⊆ Icc 1 n) ∧ ∀ a ∈ S, ∀ b ∈ S, 2 ∣ a + b → (a + b) / 2 ∈ S)
(A : ℤ → ℤ)
(hA : A = fun n ↦ ({S : Set ℤ | mediocre n S}.ncard : ℤ))
: ({n : ℤ | n > 0 ∧ A (n + 2) - 2 * A (n + 1) + A n = 1} = putnam_2009_b3_solution) :=
by
  classical
  ext n
  constructor
  · rintro ⟨hnpos, hdiff⟩
    have hodd := (Putnam2009B3.second_difference_eq_one_iff_oddDivs
      mediocre hmediocre A hA hnpos).mp hdiff
    have hmne : n.toNat + 1 ≠ 0 := by omega
    rcases (Putnam2009B3.oddDivs_card_eq_one_iff_pow_two hmne).mp hodd with ⟨k, hk⟩
    have hkpos : 1 ≤ k := by
      by_contra hknot
      have hk0 : k = 0 := by omega
      have hm1 : n.toNat + 1 = 1 := by simpa [hk0] using hk
      have hn0 : n.toNat = 0 := by omega
      have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hnpos)
      omega
    refine ⟨k, hkpos, ?_⟩
    have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hnpos)
    have hkz : ((n.toNat + 1 : ℕ) : ℤ) = (2 : ℤ) ^ k := by
      rw [hk]
      norm_num
    omega
  · rintro ⟨k, hkpos, hn⟩
    have hpow_ge_two : (2 : ℤ) ≤ (2 : ℤ) ^ k := by
      cases k with
      | zero => omega
      | succ j =>
          rw [pow_succ]
          have hge : (1 : ℤ) ≤ (2 : ℤ) ^ j := by
            have hpos : (0 : ℤ) < (2 : ℤ) ^ j := pow_pos (by norm_num) j
            omega
          nlinarith
    have hnpos : 0 < n := by
      rw [hn]
      omega
    refine ⟨hnpos, ?_⟩
    have hncast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (le_of_lt hnpos)
    have hp_eq : n.toNat + 1 = 2 ^ k := by
      apply Nat.cast_injective (R := ℤ)
      rw [Nat.cast_add, Nat.cast_one, hncast, hn]
      norm_num
    have hmne : n.toNat + 1 ≠ 0 := by omega
    have hodd : (Putnam2009B3.oddDivs (n.toNat + 1)).card = 1 :=
      (Putnam2009B3.oddDivs_card_eq_one_iff_pow_two hmne).mpr ⟨k, hp_eq⟩
    exact (Putnam2009B3.second_difference_eq_one_iff_oddDivs
      mediocre hmediocre A hA hnpos).mpr hodd
