import Mathlib

open Nat

private lemma putnam_2002_a3_reflect_involutive (n : ℤ) :
    Function.Involutive (fun x : ℤ => n + 1 - x) := by
  intro x
  ring

private lemma putnam_2002_a3_mem_reflect_image_iff (n y : ℤ) (S : Set ℤ) :
    y ∈ (fun x : ℤ => n + 1 - x) '' S ↔ n + 1 - y ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    refine ⟨n + 1 - y, hy, ?_⟩
    ring

private lemma putnam_2002_a3_reflect_image_image (n : ℤ) (S : Set ℤ) :
    (fun x : ℤ => n + 1 - x) '' ((fun x : ℤ => n + 1 - x) '' S) = S := by
  ext y
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hy
    refine ⟨n + 1 - y, ⟨y, hy, rfl⟩, ?_⟩
    ring

private lemma putnam_2002_a3_reflect_mem_Icc {n x : ℤ}
    (hx : x ∈ Set.Icc (1 : ℤ) n) :
    n + 1 - x ∈ Set.Icc (1 : ℤ) n := by
  rcases hx with ⟨hx1, hxn⟩
  constructor <;> omega

private lemma putnam_2002_a3_tsum_image_reflect (n : ℤ) (S : Set ℤ) :
    (∑' y : ((fun x : ℤ => n + 1 - x) '' S), (y : ℝ)) =
      ∑' x : S, ((n + 1 - (x : ℤ) : ℤ) : ℝ) := by
  let r : ℤ → ℤ := fun x => n + 1 - x
  have hinj : Function.Injective r := (putnam_2002_a3_reflect_involutive n).injective
  let e : S ≃ r '' S := Equiv.Set.image r S hinj
  have h := (e.tsum_eq (fun y : r '' S => ((y : ℤ) : ℝ))).symm
  simpa [e, r] using h

private lemma putnam_2002_a3_reflect_sum_formula (n : ℤ) (S : Set ℤ)
    (hSfin : S.Finite) :
    (∑' x : S, ((n + 1 - (x : ℤ) : ℤ) : ℝ)) =
      (S.ncard : ℝ) * (n + 1 : ℝ) - ∑' x : S, ((x : ℤ) : ℝ) := by
  classical
  haveI : Fintype S := hSfin.fintype
  have hcard : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [tsum_fintype, tsum_fintype]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_one]
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_const, nsmul_eq_mul, hcard]
  ring

private lemma putnam_2002_a3_tsum_int_cast_eq (S : Set ℤ) (hSfin : S.Finite) :
    (((∑' s : S, (s.1 : ℤ)) : ℤ) : ℝ) = ∑' s : S, (s : ℝ) := by
  classical
  haveI : Fintype S := hSfin.fintype
  simp [tsum_fintype]

private lemma putnam_2002_a3_avg_original_iff_real (S : Set ℤ) (hSfin : S.Finite) :
    (∃ k : ℤ, k = ((1 : ℝ) / S.ncard) *
      (((∑' s : S, (s.1 : ℤ)) : ℤ) : ℝ)) ↔
      ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ)) := by
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [← putnam_2002_a3_tsum_int_cast_eq S hSfin]
    exact hk
  · rw [putnam_2002_a3_tsum_int_cast_eq S hSfin]
    exact hk

private lemma putnam_2002_a3_reflect_avg_integral (n : ℤ) (S : Set ℤ)
    (hSfin : S.Finite) (hnon : Nonempty S)
    (havg : ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ))) :
    ∃ k : ℤ, k = ((1 : ℝ) / (((fun x : ℤ => n + 1 - x) '' S).ncard)) *
      (∑' s : ((fun x : ℤ => n + 1 - x) '' S), (s : ℝ)) := by
  classical
  let r : ℤ → ℤ := fun x => n + 1 - x
  have hinj : Function.Injective r := (putnam_2002_a3_reflect_involutive n).injective
  have hcard : (r '' S).ncard = S.ncard := Set.ncard_image_of_injective S hinj
  have hpos : 0 < S.ncard := (Set.ncard_pos hSfin).2 (by simpa [Set.Nonempty] using hnon)
  have hc : (S.ncard : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  rcases havg with ⟨k, hk⟩
  refine ⟨n + 1 - k, ?_⟩
  rw [hcard, putnam_2002_a3_tsum_image_reflect,
    putnam_2002_a3_reflect_sum_formula n S hSfin]
  calc
    ((n + 1 - k : ℤ) : ℝ) = (n + 1 : ℝ) - (k : ℝ) := by norm_num
    _ = (n + 1 : ℝ) - ((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ)) := by
      rw [hk]
    _ = ((1 : ℝ) / S.ncard) *
        ((S.ncard : ℝ) * (n + 1 : ℝ) - ∑' x : S, (x : ℝ)) := by
      field_simp [hc]

private lemma putnam_2002_a3_fixed_sum_twice (n : ℤ) (S : Set ℤ)
    (hSfin : S.Finite) (hfix : (fun x : ℤ => n + 1 - x) '' S = S) :
    2 * (∑' x : S, (x : ℝ)) = (S.ncard : ℝ) * (n + 1 : ℝ) := by
  let r : ℤ → ℤ := fun x => n + 1 - x
  have hsum_eq :
      (∑' x : S, (x : ℝ)) =
        (S.ncard : ℝ) * (n + 1 : ℝ) - ∑' x : S, (x : ℝ) := by
    calc
      (∑' x : S, (x : ℝ)) = ∑' y : (r '' S), (y : ℝ) := by rw [hfix]
      _ = ∑' x : S, ((n + 1 - (x : ℤ) : ℤ) : ℝ) := by
        simpa [r] using putnam_2002_a3_tsum_image_reflect n S
      _ = (S.ncard : ℝ) * (n + 1 : ℝ) - ∑' x : S, (x : ℝ) :=
        putnam_2002_a3_reflect_sum_formula n S hSfin
  linarith

private lemma putnam_2002_a3_symmetric_avg_integral (n c : ℤ) (S : Set ℤ)
    (hSfin : S.Finite) (hnon : Nonempty S)
    (hfix : (fun x : ℤ => n + 1 - x) '' S = S) (hc : 2 * c = n + 1) :
    ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ)) := by
  classical
  have hpos : 0 < S.ncard := (Set.ncard_pos hSfin).2 (by simpa [Set.Nonempty] using hnon)
  have hcard_ne : (S.ncard : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  refine ⟨c, ?_⟩
  have htwo := putnam_2002_a3_fixed_sum_twice n S hSfin hfix
  have hcR : (n + 1 : ℝ) = 2 * (c : ℝ) := by exact_mod_cast hc.symm
  calc
    (c : ℝ) = ((1 : ℝ) / S.ncard) *
        ((S.ncard : ℝ) * (n + 1 : ℝ) / 2) := by
      rw [hcR]
      field_simp [hcard_ne]
    _ = ((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ)) := by
      rw [← htwo]
      ring

private lemma putnam_2002_a3_odd_of_fixed_avg (n : ℤ) (S : Set ℤ)
    (hSfin : S.Finite) (hnon : Nonempty S)
    (hfix : (fun x : ℤ => n + 1 - x) '' S = S)
    (havg : ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ))) :
    Odd n := by
  classical
  have hpos : 0 < S.ncard := (Set.ncard_pos hSfin).2 (by simpa [Set.Nonempty] using hnon)
  have hcard_ne : (S.ncard : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  have htwo := putnam_2002_a3_fixed_sum_twice n S hSfin hfix
  rcases havg with ⟨k, hk⟩
  have h2R : (2 * (k : ℝ)) = (n + 1 : ℝ) := by
    rw [hk]
    calc
      2 * (((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ))) =
          ((1 : ℝ) / S.ncard) * (2 * (∑' s : S, (s : ℝ))) := by ring
      _ = ((1 : ℝ) / S.ncard) * ((S.ncard : ℝ) * (n + 1 : ℝ)) := by
        rw [htwo]
      _ = (n + 1 : ℝ) := by
        field_simp [hcard_ne]
  have h2 : 2 * k = n + 1 := by exact_mod_cast h2R
  refine ⟨k - 1, ?_⟩
  omega

private def putnam_2002_a3_toggleCenter (c : ℤ) (S : Set ℤ) : Set ℤ :=
  (S \ {c}) ∪ ({c} \ S)

private lemma putnam_2002_a3_mem_toggleCenter (c x : ℤ) (S : Set ℤ) :
    x ∈ putnam_2002_a3_toggleCenter c S ↔
      (x ∈ S ∧ x ≠ c) ∨ (x = c ∧ x ∉ S) := by
  unfold putnam_2002_a3_toggleCenter
  simp [eq_comm]

private lemma putnam_2002_a3_toggleCenter_involutive (c : ℤ) :
    Function.Involutive (putnam_2002_a3_toggleCenter c) := by
  intro S
  ext x
  rw [putnam_2002_a3_mem_toggleCenter, putnam_2002_a3_mem_toggleCenter]
  by_cases hxc : x = c <;> by_cases hxS : x ∈ S <;> simp [hxc, hxS]

private lemma putnam_2002_a3_toggleCenter_ne_self (c : ℤ) (S : Set ℤ) :
    putnam_2002_a3_toggleCenter c S ≠ S := by
  intro h
  have hc : c ∈ putnam_2002_a3_toggleCenter c S ↔ c ∉ S := by
    rw [putnam_2002_a3_mem_toggleCenter]
    simp
  by_cases hcS : c ∈ S
  · have hnot : c ∉ S := by
      have ht : c ∉ putnam_2002_a3_toggleCenter c S := by simpa [hc] using hcS
      simpa [h] using ht
    exact hnot hcS
  · have hmem : c ∈ S := by
      have ht : c ∈ putnam_2002_a3_toggleCenter c S := by simpa [hc] using hcS
      simpa [h] using ht
    exact hcS hmem

private lemma putnam_2002_a3_toggleCenter_subset {c : ℤ} {S U : Set ℤ}
    (hS : S ⊆ U) (hc : c ∈ U) :
    putnam_2002_a3_toggleCenter c S ⊆ U := by
  intro x hx
  rw [putnam_2002_a3_mem_toggleCenter] at hx
  rcases hx with ⟨hxS, _⟩ | ⟨rfl, _⟩
  · exact hS hxS
  · exact hc

private lemma putnam_2002_a3_exists_mem_ne_of_not_singleton (c : ℤ) (S : Set ℤ)
    (hnon : Nonempty S) (hnotsing : ¬ ∃ x : ℤ, S = {x}) :
    ∃ a ∈ S, a ≠ c := by
  by_contra h
  push_neg at h
  rcases hnon with ⟨a⟩
  have hcS : c ∈ S := by simpa [h a a.2] using a.2
  exact hnotsing ⟨c, by
    ext x
    constructor
    · intro hx
      simp [h x hx]
    · intro hx
      have hxc : x = c := by simpa using hx
      simpa [hxc] using hcS⟩

private lemma putnam_2002_a3_toggleCenter_reflect_fixed (n c : ℤ) (S : Set ℤ)
    (hfix : (fun x : ℤ => n + 1 - x) '' S = S) (hc : n + 1 - c = c) :
    (fun x : ℤ => n + 1 - x) '' putnam_2002_a3_toggleCenter c S =
      putnam_2002_a3_toggleCenter c S := by
  ext y
  rw [putnam_2002_a3_mem_reflect_image_iff, putnam_2002_a3_mem_toggleCenter,
    putnam_2002_a3_mem_toggleCenter]
  have hmem : ∀ z : ℤ, n + 1 - z ∈ S ↔ z ∈ S := by
    intro z
    calc
      n + 1 - z ∈ S ↔
          n + 1 - z ∈ (fun x : ℤ => n + 1 - x) '' S := by rw [hfix]
      _ ↔ n + 1 - (n + 1 - z) ∈ S :=
        putnam_2002_a3_mem_reflect_image_iff n (n + 1 - z) S
      _ ↔ z ∈ S := by ring_nf
  have heqc : ∀ z : ℤ, n + 1 - z = c ↔ z = c := by
    intro z
    omega
  simp [hmem y, heqc y]

private lemma putnam_2002_a3_toggleCenter_nonempty_not_singleton (n c : ℤ) (S : Set ℤ)
    (hfix : (fun x : ℤ => n + 1 - x) '' S = S) (hc : n + 1 - c = c)
    (hnon : Nonempty S) (hnotsing : ¬ ∃ x : ℤ, S = {x}) :
    Nonempty (putnam_2002_a3_toggleCenter c S) ∧
      ¬ ∃ x : ℤ, putnam_2002_a3_toggleCenter c S = {x} := by
  rcases putnam_2002_a3_exists_mem_ne_of_not_singleton c S hnon hnotsing with
    ⟨a, haS, hac⟩
  let b : ℤ := n + 1 - a
  have hbS : b ∈ S := by
    rw [← hfix, putnam_2002_a3_mem_reflect_image_iff]
    simp [b]
    exact haS
  have hbc : b ≠ c := by
    intro h
    have : a = c := by omega
    exact hac this
  have hba : b ≠ a := by
    intro h
    have : a = c := by omega
    exact hac this
  have haT : a ∈ putnam_2002_a3_toggleCenter c S := by
    rw [putnam_2002_a3_mem_toggleCenter]
    exact Or.inl ⟨haS, hac⟩
  have hbT : b ∈ putnam_2002_a3_toggleCenter c S := by
    rw [putnam_2002_a3_mem_toggleCenter]
    exact Or.inl ⟨hbS, hbc⟩
  constructor
  · exact ⟨⟨a, haT⟩⟩
  · rintro ⟨x, hx⟩
    have hax : a = x := by simpa [hx] using haT
    have hbx : b = x := by simpa [hx] using hbT
    exact hba (hbx.trans hax.symm)

private lemma putnam_2002_a3_reflect_image_singleton (n x : ℤ) :
    (fun y : ℤ => n + 1 - y) '' ({x} : Set ℤ) = {n + 1 - x} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
  · intro hy
    refine ⟨x, by simp, ?_⟩
    simpa using hy.symm

private lemma putnam_2002_a3_not_singleton_reflect (n : ℤ) (S : Set ℤ)
    (hnotsing : ¬ ∃ x : ℤ, S = {x}) :
    ¬ ∃ x : ℤ, (fun x : ℤ => n + 1 - x) '' S = {x} := by
  rintro ⟨x, hx⟩
  apply hnotsing
  refine ⟨n + 1 - x, ?_⟩
  rw [← putnam_2002_a3_reflect_image_image n S, hx,
    putnam_2002_a3_reflect_image_singleton]

/--
Let $n \geq 2$ be an integer and $T_n$ be the number of non-empty subsets $S$ of $\{1, 2, 3, \dots, n\}$ with the property that the average of the elements of $S$ is an integer. Prove that $T_n - n$ is always even.
-/
theorem putnam_2002_a3
(n Tn : ℤ)
(hn : n ≥ 2)
(hTn : Tn = Set.ncard {S : Set ℤ | S ⊆ Set.Icc 1 n ∧ Nonempty S ∧ ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) * (∑' s : S, s.1)})
: Even (Tn - n) :=
by
  classical
  let U : Set ℤ := Set.Icc (1 : ℤ) n
  let A : Set (Set ℤ) :=
    {S : Set ℤ | S ⊆ U ∧ Nonempty S ∧
      ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) *
        (((∑' s : S, (s.1 : ℤ)) : ℤ) : ℝ)}
  let Sing : Set (Set ℤ) := (fun x : ℤ => ({x} : Set ℤ)) '' U
  let B : Set (Set ℤ) := {S : Set ℤ | S ∈ A ∧ ¬ ∃ x : ℤ, S = {x}}
  have hUfin : U.Finite := by
    simpa [U] using Set.finite_Icc (1 : ℤ) n
  have hAfin : A.Finite := by
    exact hUfin.finite_subsets.subset (by
      intro S hS
      exact hS.1)
  have hBfin : B.Finite := hAfin.subset (by
    intro S hS
    exact hS.1)
  have hSingfin : Sing.Finite := hUfin.image _
  have hSing_sub_A : Sing ⊆ A := by
    intro S hS
    rcases hS with ⟨x, hxU, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      have hyx : y = x := by simpa using hy
      simpa [hyx] using hxU
    · exact ⟨⟨x, by simp⟩⟩
    · refine ⟨x, ?_⟩
      simp
  have hA_eq : A = Sing ∪ B := by
    ext S
    constructor
    · intro hS
      by_cases hsingle : ∃ x : ℤ, S = {x}
      · rcases hsingle with ⟨x, hx⟩
        left
        refine ⟨x, ?_, hx.symm⟩
        exact hS.1 (by simp [hx])
      · right
        exact ⟨hS, hsingle⟩
    · rintro (hS | hS)
      · exact hSing_sub_A hS
      · exact hS.1
  have hdisj : Disjoint Sing B := by
    rw [Set.disjoint_left]
    intro S hS hB
    rcases hS with ⟨x, _hxU, hx⟩
    exact hB.2 ⟨x, hx.symm⟩
  have hAcard : A.ncard = Sing.ncard + B.ncard := by
    rw [hA_eq, Set.ncard_union_eq hdisj hSingfin hBfin]
  have hsingle_inj : Function.Injective (fun x : ℤ => ({x} : Set ℤ)) := by
    intro x y hxy
    change ({x} : Set ℤ) = ({y} : Set ℤ) at hxy
    have : x ∈ ({y} : Set ℤ) := by
      rw [← hxy]
      simp
    simpa using this
  have hSing_ncard : Sing.ncard = U.ncard := by
    simpa [Sing] using Set.ncard_image_of_injective U hsingle_inj
  have hUcard_int : (U.ncard : ℤ) = n := by
    haveI : Fintype U := hUfin.fintype
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    simpa [U] using Int.card_fintype_Icc_of_le (1 : ℤ) n (by omega)
  have hSing_card_int : (Sing.ncard : ℤ) = n := by
    rw [hSing_ncard, hUcard_int]
  have hBmap : ∀ S : Set ℤ, S ∈ B →
      (fun x : ℤ => n + 1 - x) '' S ∈ B := by
    intro S hS
    rcases hS with ⟨hSA, hnotsing⟩
    rcases hSA with ⟨hsub, hnon, havg⟩
    have hSfin : S.Finite := hUfin.subset hsub
    have havgReal :
        ∃ k : ℤ, k = ((1 : ℝ) / S.ncard) * (∑' s : S, (s : ℝ)) :=
      (putnam_2002_a3_avg_original_iff_real S hSfin).1 havg
    refine ⟨?_, putnam_2002_a3_not_singleton_reflect n S hnotsing⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro y ⟨x, hxS, rfl⟩
      exact putnam_2002_a3_reflect_mem_Icc (n := n) (x := x) (by simpa [U] using hsub hxS)
    · rcases hnon with ⟨x⟩
      exact ⟨⟨n + 1 - x, ⟨x, x.2, rfl⟩⟩⟩
    · have hRfin : ((fun x : ℤ => n + 1 - x) '' S).Finite := hSfin.image _
      exact (putnam_2002_a3_avg_original_iff_real
        ((fun x : ℤ => n + 1 - x) '' S) hRfin).2
        (putnam_2002_a3_reflect_avg_integral n S hSfin hnon havgReal)
  haveI : Fintype B := hBfin.fintype
  let reflB : Function.End B := fun X => ⟨(fun x : ℤ => n + 1 - x) '' X.1, hBmap X.1 X.2⟩
  have hreflB_inv : ∀ X : B, reflB (reflB X) = X := by
    intro X
    apply Subtype.ext
    exact putnam_2002_a3_reflect_image_image n X.1
  have hBmod : Fintype.card B ≡ Fintype.card reflB.fixedPoints [MOD 2] :=
    Equiv.Perm.card_fixedPoints_modEq (f := reflB) (p := 2) (n := 1) (by
      funext X
      change reflB (reflB X) = X
      exact hreflB_inv X)
  have hFixedEven : Even (Fintype.card reflB.fixedPoints) := by
    by_cases hnodd : Odd n
    · let c : ℤ := (n + 1) / 2
      have hc2 : 2 * c = n + 1 := by
        rcases hnodd with ⟨m, hm⟩
        omega
      have hcrefl : n + 1 - c = c := by omega
      have hcU : c ∈ U := by
        rcases hnodd with ⟨m, hm⟩
        simp [U, c]
        constructor <;> omega
      let toggleFixed : Function.End reflB.fixedPoints := fun P => by
        let S : Set ℤ := P.1.1
        have hfix : (fun x : ℤ => n + 1 - x) '' S = S := by
          exact congr_arg Subtype.val P.2.eq
        rcases P.1.2.1 with ⟨hsub, hnon, havg⟩
        have htoggle_non :
            Nonempty (putnam_2002_a3_toggleCenter c S) ∧
              ¬ ∃ x : ℤ, putnam_2002_a3_toggleCenter c S = {x} :=
          putnam_2002_a3_toggleCenter_nonempty_not_singleton n c S hfix hcrefl hnon P.1.2.2
        have hTsub : putnam_2002_a3_toggleCenter c S ⊆ U :=
          putnam_2002_a3_toggleCenter_subset hsub hcU
        have hTfin : (putnam_2002_a3_toggleCenter c S).Finite := hUfin.subset hTsub
        have hTfix :
            (fun x : ℤ => n + 1 - x) '' putnam_2002_a3_toggleCenter c S =
              putnam_2002_a3_toggleCenter c S :=
          putnam_2002_a3_toggleCenter_reflect_fixed n c S hfix hcrefl
        have hTavg :
            ∃ k : ℤ, k = ((1 : ℝ) / (putnam_2002_a3_toggleCenter c S).ncard) *
              (((∑' s : putnam_2002_a3_toggleCenter c S, (s.1 : ℤ)) : ℤ) : ℝ) :=
          (putnam_2002_a3_avg_original_iff_real
            (putnam_2002_a3_toggleCenter c S) hTfin).2
            (putnam_2002_a3_symmetric_avg_integral n c
              (putnam_2002_a3_toggleCenter c S) hTfin htoggle_non.1 hTfix hc2)
        refine ⟨⟨putnam_2002_a3_toggleCenter c S,
          ⟨⟨hTsub, htoggle_non.1, hTavg⟩, htoggle_non.2⟩⟩, ?_⟩
        apply Subtype.ext
        exact hTfix
      have htoggle_val : ∀ P : reflB.fixedPoints,
          (toggleFixed P).1.1 = putnam_2002_a3_toggleCenter c P.1.1 := by
        intro P
        dsimp [toggleFixed]
        rcases P.1.2.1 with ⟨hsub, hnon, havg⟩
        rfl
      have htoggle_inv : ∀ P : reflB.fixedPoints, toggleFixed (toggleFixed P) = P := by
        intro P
        apply Subtype.ext
        apply Subtype.ext
        calc
          (toggleFixed (toggleFixed P)).1.1 =
              putnam_2002_a3_toggleCenter c (toggleFixed P).1.1 := htoggle_val (toggleFixed P)
          _ = putnam_2002_a3_toggleCenter c (putnam_2002_a3_toggleCenter c P.1.1) := by
            rw [htoggle_val P]
          _ = P.1.1 := putnam_2002_a3_toggleCenter_involutive c P.1.1
      have htoggle_no : ∀ P : reflB.fixedPoints, toggleFixed P ≠ P := by
        intro P hP
        have hset : putnam_2002_a3_toggleCenter c P.1.1 = P.1.1 := by
          have hset' : (toggleFixed P).1.1 = P.1.1 :=
            congr_arg (fun Q : reflB.fixedPoints => Q.1.1) hP
          rw [htoggle_val P] at hset'
          exact hset'
        exact putnam_2002_a3_toggleCenter_ne_self c P.1.1 hset
      have htoggle_even : Even (Fintype.card reflB.fixedPoints) := by
        have hmod : Fintype.card reflB.fixedPoints ≡
            Fintype.card toggleFixed.fixedPoints [MOD 2] :=
          Equiv.Perm.card_fixedPoints_modEq (f := toggleFixed) (p := 2) (n := 1) (by
            funext P
            change toggleFixed (toggleFixed P) = P
            exact htoggle_inv P)
        have hfix0 : Fintype.card toggleFixed.fixedPoints = 0 := by
          have hempty : toggleFixed.fixedPoints = ∅ := by
            ext P
            rw [Function.mem_fixedPoints_iff, Set.mem_empty_iff_false]
            exact iff_false_intro (htoggle_no P)
          simp [hempty]
        rw [Nat.even_iff]
        rw [Nat.ModEq] at hmod
        rw [hmod, hfix0]
      exact htoggle_even
    · have hfix0 : Fintype.card reflB.fixedPoints = 0 := by
        have hempty : reflB.fixedPoints = ∅ := by
          ext X
          rw [Function.mem_fixedPoints_iff, Set.mem_empty_iff_false]
          apply iff_false_intro
          intro hX
          have hfix : (fun x : ℤ => n + 1 - x) '' X.1 = X.1 :=
            congr_arg Subtype.val hX
          rcases X.2.1 with ⟨hsub, hnon, havg⟩
          have hXfin : (X.1 : Set ℤ).Finite := hUfin.subset hsub
          have havgReal :
              ∃ k : ℤ, k = ((1 : ℝ) / (X.1 : Set ℤ).ncard) *
                (∑' s : (X.1 : Set ℤ), (s : ℝ)) :=
            (putnam_2002_a3_avg_original_iff_real X.1 hXfin).1 havg
          exact hnodd (putnam_2002_a3_odd_of_fixed_avg n X.1 hXfin hnon hfix havgReal)
        simp [hempty]
      simp [hfix0]
  have hBcardEven : Even (Fintype.card B) := by
    rw [Nat.even_iff]
    rw [Nat.ModEq] at hBmod
    rw [hBmod]
    exact Nat.even_iff.mp hFixedEven
  have hB_ncard_even : Even B.ncard := by
    have hcard : Fintype.card B = B.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    simpa [hcard] using hBcardEven
  have htarget : Tn - n = (B.ncard : ℤ) := by
    have hTnA : Tn = (A.ncard : ℤ) := by
      simpa [A, U] using hTn
    rw [hTnA, hAcard]
    norm_num
    rw [hSing_card_int]
    ring
  rw [htarget]
  exact_mod_cast hB_ncard_even
