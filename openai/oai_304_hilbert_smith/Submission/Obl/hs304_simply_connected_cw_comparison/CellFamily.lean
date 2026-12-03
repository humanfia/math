import Mathlib
import Submission.Obl.hs304_simply_connected_cw_comparison.Section

/-!
# Face-compatible cellular approximation of all singular simplices

For a cellular model `f : W → Y`, every singular `n`-simplex `τ` of `W` carries a homotopy
`C τ : Δⁿ × I → W` from `τ` to a simplex with image in `skel (n + 1)`, compatibly with
faces. In dimension `n + 1` the face homotopies are glued on the boundary, extended over
the simplex (homotopy extension), and the end is made cellular relative to the boundary
(cellular approximation). The homotopies in dimension `n` are stationary after time
`T n = 1 - 2⁻⁽ⁿ⁺¹⁾`, so that the cellular approximation of the next dimension can run in
`[T n, T (n + 1)]` without changing the faces.
-/

namespace Submission.Obl.hs304_simply_connected_cw_comparison

open CategoryTheory Convexity Opposite
open scoped Simplicial unitInterval

/-- The time after which the homotopies of dimension `n` are stationary. -/
noncomputable def stopTime (n : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ (n + 1)

theorem stopTime_pos (n : ℕ) : 0 < stopTime n := by
  unfold stopTime
  have : (1 / 2 : ℝ) ^ (n + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

theorem stopTime_lt_one (n : ℕ) : stopTime n < 1 := by
  unfold stopTime
  have : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  linarith

theorem stopTime_lt_succ (n : ℕ) : stopTime n < stopTime (n + 1) := by
  unfold stopTime
  have : (1 / 2 : ℝ) ^ (n + 1 + 1) < (1 / 2) ^ (n + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-- The time `T n` as a point of `I`. -/
noncomputable def stopI (n : ℕ) : I := ⟨stopTime n, (stopTime_pos n).le, (stopTime_lt_one n).le⟩

/-- Clamping to `I`. -/
noncomputable abbrev clampI (x : ℝ) : I := Set.projIcc 0 1 zero_le_one x

theorem clampI_of_one_le {x : ℝ} (h : 1 ≤ x) : clampI x = 1 := Set.projIcc_of_right_le _ h

variable {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {f : C(W, Y)}
  {skel : ℕ → Set W}

namespace CellularModel

variable (hM : CellularModel f skel)
include hM

/-- The properties of the approximating homotopies in dimension `n`. -/
def CellGood (n : ℕ) (C : Sing (TopCat.of W) n → C(Simplex n × I, W)) : Prop :=
  (∀ τ t, C τ (t, 0) = smap τ t) ∧ (∀ τ t, C τ (t, 1) ∈ skel (n + 1)) ∧
    (∀ τ t (s : I), stopTime n ≤ s → C τ (t, s) = C τ (t, 1)) ∧
    ∀ τ' : Sing (TopCat.of W) (n + 1),
      FacesCompat (fun i => C ((TopCat.toSSet.obj _).δ i τ'))

omit hM in
theorem exists_cellFamily (hM : CellularModel f skel) :
    ∃ C : ∀ n, Sing (TopCat.of W) n → C(Simplex n × I, W), ∀ n,
      CellGood (skel := skel) n (C n) ∧
      ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n) (s : I),
        C n ((TopCat.toSSet.obj _).δ i τ') (t, s) = C (n + 1) τ' (face i t, s) := by
  apply exists_seq (A := fun n => Sing (TopCat.of W) n → C(Simplex n × I, W))
    (fun n C => CellGood (skel := skel) n C)
    (fun n C C' => ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n)
      (s : I), C ((TopCat.toSSet.obj _).δ i τ') (t, s) = C' τ' (face i t, s))
  · -- points: a path to a `0`-cell, stationary after `T 0`
    have key : ∀ τ : Sing (TopCat.of W) 0, ∃ R : C(I × Simplex 0, W),
        (∀ t, R (0, t) = smap τ t) ∧ ∀ t, R (1, t) ∈ skel 1 := by
      intro τ
      obtain ⟨g', hg', ⟨R⟩⟩ := hM.approx_of_homeo (simplexDisk 0) (simplexDisk_bdry_iff 0)
        (smap τ) (fun x hx => (sBdry_zero_empty x hx).elim)
      exact ⟨R.toContinuousMap, fun t => R.apply_zero t, fun t => by
        rw [show R.toContinuousMap (1, t) = R (1, t) from rfl, R.apply_one]; exact hg' t⟩
    choose R hR0 hR1 using key
    let C : Sing (TopCat.of W) 0 → C(Simplex 0 × I, W) := fun τ =>
      ⟨fun p => R τ (clampI ((p.2 : ℝ) / stopTime 0), p.1), by
        apply (R τ).continuous.comp
        exact (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).div_const
          _)).prodMk continuous_fst⟩
    have hC1 : ∀ τ t (s : I), stopTime 0 ≤ s → C τ (t, s) = R τ (1, t) := by
      intro τ t s hs
      simp only [C, ContinuousMap.coe_mk]
      rw [clampI_of_one_le ((one_le_div (stopTime_pos 0)).mpr hs)]
    refine ⟨C, fun τ t => ?_, fun τ t => ?_, fun τ t s hs => ?_, fun τ' => facesCompat_zero _⟩
    · have : C τ (t, 0) = R τ (clampI 0, t) := by
        simp only [C, ContinuousMap.coe_mk, Set.Icc.coe_zero, zero_div]
      rw [this, show clampI 0 = 0 from Set.projIcc_left _]
      exact hR0 τ t
    · rw [hC1 τ t 1 (stopTime_lt_one 0).le]; exact hR1 τ t
    · rw [hC1 τ t s hs, hC1 τ t 1 (stopTime_lt_one 0).le]
  · intro n C hC
    obtain ⟨hC0, hC1, hCst, hCf⟩ := hC
    -- the glued side homotopy of an `(n+1)`-simplex
    let h : Sing (TopCat.of W) (n + 1) → C(SBdry (n + 1) × I, W) := fun τ' =>
      glueFaces (fun i => C ((TopCat.toSSet.obj _).δ i τ')) (hCf τ')
    have hface : ∀ τ' (i : Fin (n + 2)) (t : Simplex n) (s : I),
        h τ' (⟨face i t, face_mem_sBdry i t⟩, s) = C ((TopCat.toSSet.obj _).δ i τ') (t, s) :=
      fun τ' i t s => glueFaces_face _ _ i t s
    have happly : ∀ τ' (x : SBdry (n + 1)) (s : I) (i : Fin (n + 2)), x.1.weights i = 0 →
        h τ' (x, s) = C ((TopCat.toSSet.obj _).δ i τ') (faceRetract i x.1, s) :=
      fun τ' x s i hi => glueFaces_apply _ _ (x, s) i hi
    have h0 : ∀ τ' (x : SBdry (n + 1)), h τ' (x, 0) = smap τ' x := by
      intro τ' x
      obtain ⟨i, hi⟩ := x.2
      rw [happly τ' x 0 i hi, hC0, smap_δ_apply, face_faceRetract i x.1 hi]
    -- homotopy extension
    have hext : ∀ τ' : Sing (TopCat.of W) (n + 1), ∃ F : C(Simplex (n + 1) × I, W),
        (∀ x, F (x, 0) = smap τ' x) ∧ ∀ (x : SBdry (n + 1)) s, F (x, s) = h τ' (x, s) :=
      fun τ' => hep_of_homeo (simplexDisk (n + 1)) (simplexDisk_bdry_iff (n + 1)) (smap τ')
        (h τ') (h0 τ')
    choose F hF0 hFb using hext
    let g : Sing (TopCat.of W) (n + 1) → C(Simplex (n + 1), W) := fun τ' =>
      (F τ').comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (stopI n)))
    have hg : ∀ τ' (x : Simplex (n + 1)), g τ' x = F τ' (x, stopI n) := fun _ _ => rfl
    have hgb : ∀ τ' (x : SBdry (n + 1)), g τ' x.1 ∈ skel (n + 1) := by
      intro τ' x
      obtain ⟨i, hi⟩ := x.2
      rw [hg, hFb τ' x, happly τ' x _ i hi, hCst _ _ _ le_rfl]
      exact hC1 _ _
    -- cellular approximation of the end, relative to the boundary
    have happrox : ∀ τ' : Sing (TopCat.of W) (n + 1), ∃ g' : C(Simplex (n + 1), W),
        (∀ x, g' x ∈ skel (n + 2)) ∧
          Nonempty ((g τ').HomotopyRel g' {x | g τ' x ∈ skel (n + 2)}) :=
      fun τ' => hM.approx_of_homeo (simplexDisk (n + 1)) (simplexDisk_bdry_iff (n + 1)) (g τ')
        (fun x hx => hgb τ' ⟨x, hx⟩)
    choose g' hg' hR using happrox
    let R : ∀ τ', (g τ').HomotopyRel (g' τ') {x | g τ' x ∈ skel (n + 2)} :=
      fun τ' => (hR τ').some
    let D : ℝ := stopTime (n + 1) - stopTime n
    have hD : 0 < D := sub_pos.mpr (stopTime_lt_succ n)
    let C' : Sing (TopCat.of W) (n + 1) → C(Simplex (n + 1) × I, W) := fun τ' =>
      ⟨fun p => if (p.2 : ℝ) ≤ stopTime n then F τ' p
        else R τ' (clampI (((p.2 : ℝ) - stopTime n) / D), p.1), by
        apply continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
          (F τ').continuous.continuousOn
        · apply Continuous.continuousOn
          apply (R τ').continuous.comp
          exact (continuous_projIcc.comp
            (((continuous_subtype_val.comp continuous_snd).sub continuous_const).div_const _)).prodMk
            continuous_fst
        · intro p hp
          have hp2 : (p.2 : ℝ) = stopTime n := hp
          have hp' : p.2 = stopI n := Subtype.ext hp2
          have hc : clampI (((p.2 : ℝ) - stopTime n) / D) = 0 := by
            rw [hp2, sub_self, zero_div]; exact Set.projIcc_left _
          rw [hc, ContinuousMap.HomotopyWith.apply_zero, hg, ← hp']⟩
    have hC'lo : ∀ τ' p, (p.2 : ℝ) ≤ stopTime n → C' τ' p = F τ' p := by
      intro τ' p hp; simp only [C', ContinuousMap.coe_mk, if_pos hp]
    have hC'hi : ∀ τ' p, stopTime n < (p.2 : ℝ) →
        C' τ' p = R τ' (clampI (((p.2 : ℝ) - stopTime n) / D), p.1) := by
      intro τ' p hp; simp only [C', ContinuousMap.coe_mk, if_neg (not_le.mpr hp)]
    have hC'top : ∀ τ' x (s : I), stopTime (n + 1) ≤ s → C' τ' (x, s) = g' τ' x := by
      intro τ' x s hs
      rw [hC'hi τ' (x, s) ((stopTime_lt_succ n).trans_le hs)]
      rw [clampI_of_one_le ((one_le_div hD).mpr (by simp only [D]; linarith))]
      exact (R τ').apply_one x
    have hRrel : ∀ τ' (i : Fin (n + 2)) (t : Simplex n) (c : I),
        R τ' (c, face i t) = C ((TopCat.toSSet.obj _).δ i τ') (t, stopI n) := by
      intro τ' i t c
      have hmem : face i t ∈ {x | g τ' x ∈ skel (n + 2)} := by
        show g τ' (face i t) ∈ skel (n + 2)
        exact hM.skel_mono _ (hgb τ' ⟨face i t, face_mem_sBdry i t⟩)
      rw [(R τ').eq_fst c hmem, hg, hFb τ' ⟨face i t, face_mem_sBdry i t⟩, hface]
    have hRel : ∀ (τ' : Sing (TopCat.of W) (n + 1)) (i : Fin (n + 2)) (t : Simplex n) (s : I),
        C ((TopCat.toSSet.obj _).δ i τ') (t, s) = C' τ' (face i t, s) := by
      intro τ' i t s
      by_cases hs : (s : ℝ) ≤ stopTime n
      · rw [hC'lo τ' _ hs, hFb τ' ⟨face i t, face_mem_sBdry i t⟩, hface]
      · rw [hC'hi τ' _ (not_le.mp hs), hRrel, hCst _ t s (not_le.mp hs).le,
          hCst _ t (stopI n) (le_refl (stopTime n))]
    refine ⟨C', ⟨fun τ' t => ?_, fun τ' t => ?_, fun τ' t s hs => ?_, fun τ'' => ?_⟩, hRel⟩
    · rw [hC'lo τ' _ (by simp [(stopTime_pos n).le])]; exact hF0 τ' t
    · rw [hC'top τ' t 1 (stopTime_lt_one (n + 1)).le]; exact hg' τ' t
    · rw [hC'top τ' t s hs, hC'top τ' t 1 (stopTime_lt_one (n + 1)).le]
    · apply facesCompat_of
      intro i j hij u p
      obtain ⟨u1, u2⟩ := (u, p)
      rw [← hRel, ← hRel, sset_δ_δ i j hij]

end CellularModel

end Submission.Obl.hs304_simply_connected_cw_comparison
