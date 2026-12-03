import Submission.Lib.BR3TwoSided.LocalCover
import Submission.Lib.BR3TwoSided.CoverRepair

/-!
# Cover counts after a local change of coordinates

Adapted from: here:o161

The witness-ball double count of o161/x0586 LocalCover.lean also controls
floor cells measured after a map, when source witness balls map into target
balls. This keeps every population denominator in the original source.
-/

namespace Submission.Lib.BR3TwoSided

/-- Source lower populations and local upper bounds control the number of
occupied target cells. Only source balls carry lower-population hypotheses. -/
theorem local_occupied_mapped_cells {ρ η d h H R : ℝ} {P Q : Finset Plane} {z : Plane}
    (F : Plane → Plane) (hh : 0 < h)
    (hρ : 0 < ρ) (hρh : ρ ≤ H) (hhR : H ≤ R) (hRh1 : R + H ≤ 1)
    (hP : P.Nonempty) (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQball : ∀ x ∈ Q, dist x z ≤ R)
    (hF : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ H → dist (F x) (F y) ≤ h) :
    ((Q.image (fun x => cells h (F x))).card : ℝ) * (ρ ^ (2 * η) * H ^ d) ≤
      9 * (R + H) ^ d := by
  classical
  let tag : Plane → ℤ × ℤ := fun x => cells h (F x)
  let B := Q.image tag
  let rep : ℤ × ℤ → Plane := fun c =>
    if hc : ∃ x ∈ Q, tag x = c then hc.choose else 0
  let A := B.image rep
  let S := P.filter (fun y => dist y z ≤ R + H)
  have hrep (c : ℤ × ℤ) (hc : c ∈ B) : rep c ∈ Q ∧ tag (rep c) = c := by
    have he : ∃ x ∈ Q, tag x = c := Finset.mem_image.mp hc
    have hr : rep c = he.choose := by simp only [rep, dite_eq_left he]
    rw [hr]
    exact he.choose_spec
  have hAQ : A ⊆ Q := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact (hrep c hc).1
  have hrepinj : Set.InjOn rep B := by
    intro c hc c' hc' heq
    rw [← (hrep c hc).2, ← (hrep c' hc').2, heq]
  have hAcard : A.card = B.card := Finset.card_image_of_injOn hrepinj
  have hinj : Set.InjOn tag A := by
    intro x hx y hy heq
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hy
    rw [(hrep c hc).2, (hrep c' hc').2] at heq
    exact congrArg rep heq
  have hlocal (x : Plane) (hx : x ∈ A) :
      S.filter (fun y => dist y x ≤ H) = P.filter (fun y => dist y x ≤ H) := by
    ext y
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hyP, _⟩, hyh⟩
      exact ⟨hyP, hyh⟩
    · rintro ⟨hyP, hyh⟩
      refine ⟨⟨hyP, ?_⟩, hyh⟩
      have ht := dist_triangle y x z
      have hxz := hQball x (hAQ hx)
      linarith
  have hcount := Finset.card_nsmul_le_card_nsmul
    (r := fun x y : Plane => dist y x ≤ H) (s := A) (t := S)
    (m := ρ ^ η * H ^ d * P.card) (n := (9 : ℝ)) (by
      intro x hx
      change ρ ^ η * H ^ d * P.card ≤
        ((S.filter (fun y => dist y x ≤ H)).card : ℝ)
      rw [hlocal x hx]
      exact hL x (hQP (hAQ hx)) H hρh (by linarith [hρ.trans_le hρh])) (by
      intro y hy
      have hc := Submission.Lib.BR3TwoSided.Cells.cells_of_ball_card
        hh ((A.filter (fun x => dist y x ≤ H)).image F) (F y) (by
          intro w hw
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
          exact hF x (hQP (hAQ (Finset.mem_filter.mp hx).1)) y
            (Finset.mem_filter.mp hy).1 (by
              simpa only [dist_comm] using (Finset.mem_filter.mp hx).2))
      rw [Finset.image_image] at hc
      change ((A.filter (fun x => dist y x ≤ H)).image tag).card ≤ 9 at hc
      have hf : Set.InjOn tag (A.filter (fun x => dist y x ≤ H)) :=
        hinj.mono (Finset.filter_subset _ _)
      rw [Finset.card_image_of_injOn hf] at hc
      exact_mod_cast hc)
  have hc : (B.card : ℝ) * (ρ ^ η * H ^ d * P.card) ≤ (S.card : ℝ) * 9 := by
    simpa only [nsmul_eq_mul, hAcard] using hcount
  have hScard : (S.card : ℝ) ≤ ρ ^ (-η) * (R + H) ^ d * P.card :=
    hU z (R + H) (by linarith [hρ.trans_le hρh]) hRh1
  have hPpos : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
  have hbound : (B.card : ℝ) * (ρ ^ η * H ^ d) ≤ 9 * ρ ^ (-η) * (R + H) ^ d := by
    apply (mul_le_mul_iff_right₀ hPpos).mp
    calc
      _ = (B.card : ℝ) * (ρ ^ η * H ^ d * P.card) := by ring
      _ ≤ (S.card : ℝ) * 9 := hc
      _ ≤ (ρ ^ (-η) * (R + H) ^ d * P.card) * 9 := by linarith
      _ = _ := by ring
  calc
    _ = ρ ^ η * ((B.card : ℝ) * (ρ ^ η * H ^ d)) := by
      have he : ρ ^ (2 * η) = ρ ^ η * ρ ^ η := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ ρ ^ η * (9 * ρ ^ (-η) * (R + H) ^ d) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hρ.le _)
    _ = 9 * (R + H) ^ d := by
      calc
        _ = 9 * (ρ ^ η * ρ ^ (-η)) * (R + H) ^ d := by ring
        _ = _ := by rw [← Real.rpow_add hρ, add_neg_cancel, Real.rpow_zero, mul_one]

/-- An isotropic local zoom has the original-dimensional cover count, with
only the source tolerance loss and an absolute constant. -/
theorem local_zoom_cover_bound {ρ η d a h : ℝ} {P Q : Finset Plane} {z : Plane}
    (F : Plane → Plane) (hρ : 0 < ρ) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hρh : ρ / a ≤ h) (hh1 : h ≤ 1)
    (hP : P.Nonempty) (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQball : ∀ x ∈ Q, dist x z ≤ a)
    (hF : ∀ x ∈ P, ∀ y ∈ P, dist (F x) (F y) ≤ dist x y / a) :
    ((Q.image (fun x => cells h (F x))).card : ℝ) * (ρ ^ (2 * η) * h ^ d) ≤ 36 := by
  have hh : 0 < h := (div_pos hρ ha).trans_le hρh
  have hρah : ρ ≤ a * h := by
    have hh' := (div_le_iff₀ ha).mp hρh
    nlinarith
  have hHa : a * h ≤ a := by nlinarith
  have hbound := local_occupied_mapped_cells F hh hρ hρah hHa
    (by linarith : a + a * h ≤ 1) hP hU hL hQP hQball (by
      intro x hx y hy hxy
      exact (hF x hx y hy).trans ((div_le_iff₀ ha).mpr (by nlinarith)))
  have hapow : 0 < a ^ d := Real.rpow_pos_of_pos ha d
  have htwo : (2 : ℝ) ^ d ≤ (4 : ℝ) := by
    calc
      (2 : ℝ) ^ d ≤ 2 ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hd2
      _ = 4 := by norm_num
  apply (mul_le_mul_iff_right₀ hapow).mp
  calc
    a ^ d *
        (((Q.image (fun x => cells h (F x))).card : ℝ) * (ρ ^ (2 * η) * h ^ d)) =
        ((Q.image (fun x => cells h (F x))).card : ℝ) *
          (ρ ^ (2 * η) * (a * h) ^ d) := by
      rw [Real.mul_rpow ha.le hh.le]
      ring
    _ ≤ 9 * (a + a * h) ^ d := hbound
    _ ≤ 9 * (2 * a) ^ d := by
      gcongr
      linarith
    _ = 9 * (2 : ℝ) ^ d * a ^ d := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ha.le]
      ring
    _ ≤ 36 * a ^ d := by nlinarith only [htwo, hapow]
    _ = a ^ d * 36 := by ring

/-- The absolute population cap after a local zoom, in relative precision. -/
theorem local_zoom_population_upper {ρ η d a : ℝ} {P Q : Finset Plane} {z : Plane}
    (F : Plane → Plane) (hρ : 0 < ρ) (ha : 0 < a) (ha1 : a ≤ 1) (hρa : ρ ≤ a)
    (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQball : ∀ x ∈ Q, dist x z ≤ a) :
    ((Q.image F).card : ℝ) ≤ 100 * ρ ^ (-2 * η) * (ρ / a) ^ (-d) := by
  classical
  calc
    ((Q.image F).card : ℝ) ≤ (Q.card : ℝ) := Nat.cast_le.mpr Finset.card_image_le
    _ ≤ 100 * ρ ^ (-d - 2 * η) * a ^ d :=
      local_population_upper hρ (hρa.trans ha1) hρa ha1 hP hsep hU hL hQP hQball
    _ = _ := by
      rw [Real.div_rpow hρ.le ha.le, Real.rpow_neg ha.le, div_inv_eq_mul]
      rw [show -d - 2 * η = (-2 * η) + (-d) by ring, Real.rpow_add hρ]
      ring

/-- Normalized cover counts after an isotropic zoom. Arbitrary source
subsets are allowed, and the tolerance loss is measured at the source scale. -/
theorem local_zoom_cover_counts {ρ η d a h : ℝ} {P Q : Finset Plane} {z : Plane}
    (F : Plane → Plane) (hρ : 0 < ρ) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hd : 0 ≤ d) (hd2 : d ≤ 2) (hρh : ρ / a ≤ h) (hh1 : h ≤ 1)
    (hP : P.Nonempty) (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQball : ∀ x ∈ Q, dist x z ≤ a)
    (hF : ∀ x ∈ P, ∀ y ∈ P, dist (F x) (F y) ≤ dist x y / a) :
    (((Q.image F).image (cells h)).card : ℝ) * h ^ d ≤ 36 * ρ ^ (-2 * η) := by
  have hb := local_zoom_cover_bound F hρ ha ha2 hd hd2 hρh hh1
    hP hU hL hQP hQball hF
  have hb' : (((Q.image F).image (cells h)).card : ℝ) * (ρ ^ (2 * η) * h ^ d) ≤ 36 := by
    simpa only [Finset.image_image, Function.comp_def] using hb
  have hp : 0 < ρ ^ (2 * η) := Real.rpow_pos_of_pos hρ _
  apply (mul_le_mul_iff_right₀ hp).mp
  calc
    ρ ^ (2 * η) * ((((Q.image F).image (cells h)).card : ℝ) * h ^ d) =
        (((Q.image F).image (cells h)).card : ℝ) * (ρ ^ (2 * η) * h ^ d) := by ring
    _ ≤ 36 := hb'
    _ = ρ ^ (2 * η) * (36 * ρ ^ (-2 * η)) := by
      rw [show -2 * η = -(2 * η) by ring, Real.rpow_neg hρ.le]
      field_simp

/-- Uniformizing any retained subset of a local zoom restores the original
lower exponent. All geometric populations are proved from the original source. -/
theorem lower_after_local_zoom {ρ η η' d a : ℝ} {N n : ℕ}
    {P Q W : Finset Plane} {z : Plane}
    (F : Plane → Plane) (hN : 0 < N) (hρ : 0 < ρ) (ha : 0 < a)
    (ha2 : a ≤ 1 / 2) (hρa : ρ ≤ a) (hd : 0 ≤ d) (hd2 : d ≤ 2)
    (hP : P.Nonempty)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ρ ≤ dist x y)
    (hU : Upper ρ η d P) (hL : Lower ρ η d P)
    (hQP : Q ⊆ P) (hQball : ∀ x ∈ Q, dist x z ≤ a)
    (hF : ∀ x ∈ P, ∀ y ∈ P, dist (F x) (F y) ≤ dist x y / a)
    (hW : W ⊆ Q.image F) (hscale : mesh N n ≤ (ρ / a) / 4)
    (hreg : ∀ k, k ≤ n → ∀ x ∈ W, ∀ y ∈ W,
      (W.filter (fun z => grid N k z = grid N k x)).card =
        (W.filter (fun z => grid N k z = grid N k y)).card)
    (hsmall : (100 * ρ ^ (-2 * η)) * (4 * (2 : ℝ) ^ N) ^ 2 * (ρ / a) ^ η' ≤ 1) :
    Lower (ρ / a) η' d W := by
  classical
  have ha1 : a ≤ 1 := by linarith
  have hδ : 0 < ρ / a := div_pos hρ ha
  apply lower_of_uniform_cover_counts hN hδ hd hd2
    (show 0 ≤ 100 * ρ ^ (-2 * η) by positivity) ?_ hscale hreg ?_ hsmall
  · exact (Nat.cast_le.mpr (Finset.card_le_card hW)).trans
      (local_zoom_population_upper F hρ ha ha1 hρa hP hsep hU hL hQP hQball)
  · intro k hk hδmesh
    have hcells := local_zoom_cover_counts F hρ ha ha2 hd hd2 hδmesh
      (Submission.Lib.BR3TwoSided.Finite.scale_le_one N k) hP hU hL hQP hQball hF
    calc
      ((W.image (cells (mesh N k))).card : ℝ) * (mesh N k) ^ d ≤
          (((Q.image F).image (cells (mesh N k))).card : ℝ) * (mesh N k) ^ d :=
        mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (Finset.image_subset_image hW)))
          (Real.rpow_nonneg (Submission.Lib.BR3TwoSided.Finite.scale_pos N k).le d)
      _ ≤ 36 * ρ ^ (-2 * η) := hcells
      _ ≤ 100 * ρ ^ (-2 * η) := by
        nlinarith [Real.rpow_nonneg hρ.le (-2 * η)]

/-- Upper ball bounds survive a local similarity once the retained population
is charged against the original population in a region of radius `a`. -/
theorem Upper.local_zoom {ρ η ε η' d a : ℝ} {P Q : Finset Plane}
    (e : Plane ≃ Plane) (hρ : 0 < ρ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hdist : ∀ x y, dist (e x) (e y) = dist x y / a)
    (hU : Upper ρ η d P) (hQP : Q ⊆ P)
    (hret : ρ ^ ε * a ^ d * P.card ≤ (Q.card : ℝ))
    (hbudget : ρ ^ (-(η + ε)) ≤ (ρ / a) ^ (-η')) :
    Upper (ρ / a) η' d (Q.image e) := by
  classical
  intro z r hδr hr1
  have hr : 0 < r := (div_pos hρ ha).trans_le hδr
  have hρar : ρ ≤ a * r := by
    have ht := (div_le_iff₀ ha).mp hδr
    nlinarith
  have har1 : a * r ≤ 1 := by nlinarith
  have hdist' (x : Plane) : dist (e x) z = dist x (e.symm z) / a := by
    simpa only [Equiv.apply_symm_apply] using hdist x (e.symm z)
  have hset : (Q.image e).filter (fun y => dist y z ≤ r) =
      (Q.filter (fun x => dist x (e.symm z) ≤ a * r)).image e := by
    rw [Finset.filter_image]
    congr 1
    ext x
    simp only [Finset.mem_filter, hdist', div_le_iff₀ ha, mul_comm r a]
  calc
    (((Q.image e).filter (fun y => dist y z ≤ r)).card : ℝ) =
        ((Q.filter (fun x => dist x (e.symm z) ≤ a * r)).card : ℝ) := by
      rw [hset, Finset.card_image_of_injective _ e.injective]
    _ ≤ ((P.filter (fun x => dist x (e.symm z) ≤ a * r)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hQP))
    _ ≤ ρ ^ (-η) * (a * r) ^ d * P.card := hU (e.symm z) (a * r) hρar har1
    _ = (ρ ^ (-(η + ε)) * r ^ d) * (ρ ^ ε * a ^ d * P.card) := by
      rw [Real.mul_rpow ha.le hr.le]
      have hp : ρ ^ (-η) = ρ ^ (-(η + ε)) * ρ ^ ε := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [hp]
      ring
    _ ≤ (ρ ^ (-(η + ε)) * r ^ d) * Q.card :=
      mul_le_mul_of_nonneg_left hret (by positivity)
    _ ≤ (ρ / a) ^ (-η') * r ^ d * (Q.image e).card := by
      rw [Finset.card_image_of_injective _ e.injective]
      gcongr

end Submission.Lib.BR3TwoSided
