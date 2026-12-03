import Submission.Obl.br3_eps_global_normalization.Sampling.Population
import Submission.Obl.br3_weighted_graph_separation.Scales

/-! Adapted from: here:o005, session x0114, branch x0114-sampling_lib, commit 537c091, Submission/Lib/BR3Sampling/Sparse.lean -/

namespace Submission.Obl.br3_eps_global_normalization.Sampling

open Submission.Lib.BR3Incidence

/-- Simultaneously normalize a planar point population and a family of planar
fibers. One common fiber size is retained, and the union/fiber ratio loses only
an arbitrarily small power. No incidence assumption is needed. -/
theorem sparse_normalization_real (s d κ β : ℝ)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2)
    (hκ : 0 < κ) (hβ : 0 < β) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ P : Finset Plane, P.Nonempty →
        (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
        Nonconcentrated ρ d (ρ ^ (-η)) P →
      ∀ (M : ℝ) (T : Plane → Finset Plane), 0 < M →
        (∀ x ∈ P, M ≤ ((T x).card : ℝ) ∧ ((T x).card : ℝ) ≤ 2 * M ∧
          (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
          (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
          Nonconcentrated ρ s (ρ ^ (-η)) (T x)) →
        ∃ (Q : Finset Plane) (U : Plane → Finset Plane) (m' : ℕ),
          Q ⊆ P ∧ Q.Nonempty ∧ 0 < m' ∧
          (∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = m') ∧
          (Q.card : ℝ) ≤ ρ ^ (-d - κ) ∧ (m' : ℝ) ≤ ρ ^ (-s - κ) ∧
          Nonconcentrated ρ d (ρ ^ (-κ)) Q ∧
          (∀ x ∈ Q, Nonconcentrated ρ s (ρ ^ (-κ)) (U x)) ∧
          ((Q.biUnion U).card : ℝ) * M ≤ ρ ^ (-β) * ((P.biUnion T).card : ℝ) * m' := by
  classical
  let η := min (s / 4) (min (κ / 16) (β / 4))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηs : η ≤ s / 4 := min_le_left _ _
  have hηκ : η ≤ κ / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hηβ : η ≤ β / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D₁, hD₁, hsample⟩ := sample_planar_families hs hs2 (show 0 < κ / 4 by positivity)
  obtain ⟨D₂, hD₂, hpoints⟩ := sample_planar_population hd hd2 (show 0 < κ / 4 by positivity)
  obtain ⟨Dκ, hDκ, hpowerκ⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (t := κ / 2) (C := 32) (by positivity) (by norm_num)
  obtain ⟨Dβ, hDβ, hpowerβ⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (t := β / 2) (C := 64) (by positivity) (by norm_num)
  obtain ⟨Ds, hDs, hpowers⟩ :=
    Submission.Obl.br3_weighted_graph_separation.exists_small_power
      (t := s / 2) (C := 16) (by positivity) (by norm_num)
  refine ⟨η, min 1 (min D₁ (min D₂ (min Dκ (min Dβ Ds)))), hη,
    by positivity, ?_⟩
  intro ρ hρ hρD P hP hPb hPs hPn M T hM hT
  rcases lt_min_iff.mp hρD with ⟨hρ1, hρD⟩
  rcases lt_min_iff.mp hρD with ⟨hρD₁, hρD⟩
  rcases lt_min_iff.mp hρD with ⟨hρD₂, hρD⟩
  rcases lt_min_iff.mp hρD with ⟨hρDκ, hρD⟩
  rcases lt_min_iff.mp hρD with ⟨hρDβ, hρDs⟩
  have hκreserve (A : ℝ) (hA : 0 ≤ A) (hA32 : A ≤ 32) :
      A * ρ ^ (κ - η - κ / 4) ≤ 1 := by
    exact (mul_le_mul hA32
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith : κ / 2 ≤ κ - η - κ / 4))
      (by positivity) (by norm_num)).trans (hpowerκ ρ hρ hρDκ)
  have hβreserve : 64 * ρ ^ (β - η) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith : β / 2 ≤ β - η))
      (by norm_num : (0 : ℝ) ≤ 64)).trans (hpowerβ ρ hρ hρDβ)
  have hcap : 4 * ρ ^ κ ≤ 1 := by
    exact (mul_le_mul (by norm_num : (4 : ℝ) ≤ 32)
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith : κ / 2 ≤ κ))
      (by positivity) (by norm_num)).trans (hpowerκ ρ hρ hρDκ)
  let G := P.biUnion T
  have hmpos : 0 < M := hM
  have hPbound : (P.card : ℝ) ≤ 64 * ρ ^ (-2 : ℝ) := by
    simpa [Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
      plane_card_le hρ hρ1.le P hPb hPs
  have hGbound : (G.card : ℝ) ≤ 4096 * ρ ^ (-4 : ℝ) := by
    simpa [G, Real.rpow_neg hρ.le, Real.rpow_ofNat, div_eq_mul_inv] using
      line_union_card_le hρ hρ1.le hPb hPs (fun x hx => (hT x hx).2.2.1)
        (fun x hx => (hT x hx).2.2.2.1)
  have hfamilies : ∀ x ∈ P, T x ⊆ G ∧ M ≤ (T x).card ∧
      ((T x).card : ℝ) ≤ 2 * M ∧ Nonconcentrated ρ s (ρ ^ (-η)) (T x) := by
    intro x hx
    exact ⟨Finset.subset_biUnion_of_mem T hx, (hT x hx).1,
      (hT x hx).2.1, (hT x hx).2.2.2.2⟩
  obtain ⟨W, hWG, hWsize, hWmass, hWnc⟩ := hsample ρ η M hρ hρD₁ hη.le
    (by linarith) hmpos P G T hP hPbound hGbound hfamilies
  obtain ⟨Q, hQP, hQ, hQsize, hQmass, hQnc⟩ :=
    hpoints ρ η hρ hρD₂ hη.le (by linarith) P hP hPb hPs hPn
  have hlarge : 16 ≤ ρ ^ (η - s) := by
    have hp := hpowers ρ hρ hρDs
    have hid : ρ ^ (s / 2) * ρ ^ (-s / 2) = 1 := by
      rw [← Real.rpow_add hρ]
      convert Real.rpow_zero ρ using 1 <;> congr 1 <;> ring
    have hi := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hρ.le (-s / 2))
    have h16 : 16 ≤ ρ ^ (-s / 2) := by nlinarith
    exact h16.trans (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith))
  let m' := ⌈ρ ^ (η - s) / 16⌉₊
  have hmlow : ρ ^ (η - s) / 16 ≤ (m' : ℝ) := Nat.le_ceil _
  have hm' : 0 < m' := by exact_mod_cast (show 0 < (m' : ℝ) from (show 0 < ρ ^ (η - s) / 16 by positivity).trans_le hmlow)
  have hmhi : (m' : ℝ) ≤ ρ ^ (η - s) / 8 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ ρ ^ (η - s) / 16)
    change (m' : ℝ) < _ at hh
    linarith
  have hex (x : P) : ∃ A ⊆ W ∩ T x, A.card = m' :=
    Finset.exists_subset_card_eq (by exact_mod_cast hmhi.trans (hWmass x x.property))
  choose U₀ hU₀sub hU₀card using hex
  let U (x : Plane) := if hx : x ∈ P then U₀ ⟨x, hx⟩ else ∅
  have hU (x : Plane) (hx : x ∈ P) : U x ⊆ W ∩ T x ∧ (U x).card = m' := by
    simp only [U, dite_eq_left hx]
    exact ⟨hU₀sub ⟨x, hx⟩, hU₀card ⟨x, hx⟩⟩
  have hQbound : (Q.card : ℝ) ≤ ρ ^ (-d - κ) := by
    calc
      _ ≤ 4 * ρ ^ (-d) := hQsize
      _ = (4 * ρ ^ κ) * ρ ^ (-d - κ) := by
        rw [mul_assoc, ← Real.rpow_add hρ]
        congr 1
        congr 1
        ring
      _ ≤ 1 * ρ ^ (-d - κ) := mul_le_mul_of_nonneg_right hcap (by positivity)
      _ = _ := one_mul _
  have hmbound : (m' : ℝ) ≤ ρ ^ (-s - κ) := by
    have hpow : ρ ^ (η - s) ≤ ρ ^ (-s - κ) :=
      Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
    nlinarith [Real.rpow_pos_of_pos hρ (η - s)]
  have hQF : Nonconcentrated ρ d (ρ ^ (-κ)) Q :=
    nonconcentrated_of_absolute (η := η) (h := κ / 4) (A := 2) hρ (by norm_num : (0 : ℝ) < 8)
      (by convert hκreserve 16 (by norm_num) (by norm_num) using 1 <;> norm_num) hQmass hQnc
  have hUF : ∀ x ∈ Q, Nonconcentrated ρ s (ρ ^ (-κ)) (U x) := by
    intro x hx
    have hxP := hQP hx
    have hsub := (hU x hxP).1
    apply nonconcentrated_of_absolute (η := η) (h := κ / 4) (A := 2) hρ (by norm_num : (0 : ℝ) < 16)
      (by convert hκreserve 32 (by norm_num) (by norm_num) using 1 <;> norm_num)
      (by simpa only [(hU x hxP).2] using hmlow)
    intro z r hr
    exact (show (((U x).filter (fun l => dist l z ≤ r)).card : ℝ) ≤
        (((W ∩ T x).filter (fun l => dist l z ≤ r)).card : ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (hWnc x hxP z r hr)
  have hUnion : Q.biUnion U ⊆ W := by
    intro l hl
    obtain ⟨x, hx, hl⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_inter.mp ((hU x (hQP hx)).1 hl) |>.1
  have hratio : 4 * ρ ^ (-s) ≤ ρ ^ (-β) * (m' : ℝ) := by
    have hc := power_coeff_le (d := s) (η := η) (h := 0) (κ := β) (A := 4) (B := 16)
      hρ (by norm_num) (by convert hβreserve using 1 <;> norm_num) hmlow
    simpa only [sub_zero] using hc
  refine ⟨Q, U, m', hQP, hQ, hm', ?_, hQbound, hmbound, hQF, hUF, ?_⟩
  · intro x hx
    exact ⟨(hU x (hQP hx)).1.trans Finset.inter_subset_right, (hU x (hQP hx)).2⟩
  · calc
      _ ≤ (W.card : ℝ) * M := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card hUnion) hmpos.le
      _ ≤ ((4 * ρ ^ (-s) / M) * (G.card : ℝ)) * M :=
        mul_le_mul_of_nonneg_right hWsize hmpos.le
      _ = (4 * ρ ^ (-s)) * G.card := by field_simp
      _ ≤ (ρ ^ (-β) * m') * G.card := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)
      _ = _ := by dsimp [G]; ring

/-- The equal integer-fiber specialization of simultaneous normalization. -/
theorem sparse_normalization (s d κ β : ℝ)
    (hs : 0 < s) (hs2 : s ≤ 2) (hd : 0 < d) (hd2 : d ≤ 2)
    (hκ : 0 < κ) (hβ : 0 < β) :
    ∃ η D : ℝ, 0 < η ∧ 0 < D ∧ ∀ ρ : ℝ, 0 < ρ → ρ < D →
      ∀ P : Finset Plane, P.Nonempty →
        (∀ x ∈ P, |x 0| ≤ 1 ∧ |x 1| ≤ 1) →
        (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y) →
        Nonconcentrated ρ d (ρ ^ (-η)) P →
      ∀ (m : ℕ) (T : Plane → Finset Plane), 0 < m →
        (∀ x ∈ P, (T x).card = m ∧
          (∀ l ∈ T x, |l 0| ≤ 1 ∧ |l 1| ≤ 1) ∧
          (∀ l ∈ T x, ∀ l' ∈ T x, l ≠ l' → ρ ≤ dist l l') ∧
          Nonconcentrated ρ s (ρ ^ (-η)) (T x)) →
        ∃ (Q : Finset Plane) (U : Plane → Finset Plane) (m' : ℕ),
          Q ⊆ P ∧ Q.Nonempty ∧ 0 < m' ∧
          (∀ x ∈ Q, U x ⊆ T x ∧ (U x).card = m') ∧
          (Q.card : ℝ) ≤ ρ ^ (-d - κ) ∧ (m' : ℝ) ≤ ρ ^ (-s - κ) ∧
          Nonconcentrated ρ d (ρ ^ (-κ)) Q ∧
          (∀ x ∈ Q, Nonconcentrated ρ s (ρ ^ (-κ)) (U x)) ∧
          ((Q.biUnion U).card : ℝ) * m ≤ ρ ^ (-β) * ((P.biUnion T).card : ℝ) * m' := by
  obtain ⟨η, D, hη, hD, h⟩ := sparse_normalization_real s d κ β hs hs2 hd hd2 hκ hβ
  refine ⟨η, D, hη, hD, ?_⟩
  intro ρ hρ hρD P hP hPb hPs hPn m T hm hT
  apply h ρ hρ hρD P hP hPb hPs hPn m T (Nat.cast_pos.mpr hm)
  intro x hx
  obtain ⟨hc, hb, hsep, hnc⟩ := hT x hx
  exact ⟨by rw [hc], by rw [hc]; linarith [show 0 ≤ (m : ℝ) from Nat.cast_nonneg m],
    hb, hsep, hnc⟩

end Submission.Obl.br3_eps_global_normalization.Sampling
