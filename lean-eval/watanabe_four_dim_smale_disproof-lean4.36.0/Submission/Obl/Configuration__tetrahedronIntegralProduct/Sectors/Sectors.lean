-- Adapted from o003/x0008, 52cb8da, Submission/Obl/Disk__nontrivialFundamentalGroup/Sectors.lean.
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Projection

/-!
# Bounded coordinates for all four-point collisions

Order the four vertices along a separating scalar projection. Write each
adjacent displacement as its positive projected gap times a vector of
projected length one. Order the gaps and use their successive ratios.
Every longer chord then has a distinguished factor, its largest gap, and
the remaining vector stays nonzero even when several ratios vanish.
-/

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors

open Submission.Lib.TetrahedronIntegral
open NormedSpace Function Set
open scoped ContDiff

noncomputable section

/-- Ordered vertices reconstructed from their three adjacent displacements. -/
def sectorPosition (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E) (r : Fin 3 → ℝ)
    (q : Fin 3 → Fin 3 → ℝ) (i : Fin 4) : E :=
  b + ∑ l : Fin 3, if l.val < i.val then sectorScale ρ r l • chordDirection t (q l) else 0

@[simp] theorem sectorPosition_zero (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E)
    (r : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) : sectorPosition t ρ b r q 0 = b := by
  simp [sectorPosition]

theorem sectorPosition_succ (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E)
    (r : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    sectorPosition t ρ b r q j.succ = sectorPosition t ρ b r q j.castSucc +
      sectorScale ρ r j • chordDirection t (q j) := by
  fin_cases j <;> simp [sectorPosition, Fin.sum_univ_succ] <;> abel

/-- Every bounded, distinct configuration has a reconstruction with center,
largest gap, gap ratios, and all direction coordinates uniformly bounded.
The finite set of projections is independent of the bound on the vertices. -/
theorem bounded_sector_cover : ∃ charts : Finset (ℝ × ℝ),
    ∀ (B : ℝ) (x : Fin 4 → E), Injective x → (∀ i, ‖x i‖ ≤ B) →
    ∃ s ∈ charts, ∃ (π : Equiv.Perm (Fin 4)) (ρ : Equiv.Perm (Fin 3)) (b : E)
      (r : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ),
      0 < s.2 ∧ ‖b‖ ≤ B ∧ (∀ j, 0 < r j) ∧ r 1 ≤ 1 ∧ r 2 ≤ 1 ∧
      r 0 ≤ ‖chordProjection s.1‖ * (2 * B) ∧ (∀ l j, |q l j| < s.2) ∧
      ∀ i, sectorPosition s.1 ρ b r q i = x (π i) := by
  obtain ⟨charts,hcharts⟩ := exists_vertex_order_charts
  refine ⟨charts,?_⟩
  intro B x hx hB
  obtain ⟨s,hs,π,hC,hord,hgap⟩ := hcharts x hx
  let y (i : Fin 4) := x (π i)
  let d (l : Fin 3) := y l.succ - y l.castSucc
  let g (l : Fin 3) := chordProjection s.1 (d l)
  have hpos (l) : 0 < g l := by
    simpa [g,d,y] using sub_pos.mpr (hord (Fin.castSucc_lt_succ (i := l)))
  obtain ⟨ρ,r,hr,hr₁,hr₂,hr₀,hscale⟩ := sorted_gap_ratios hpos
  let u (l : Fin 3) := (g l)⁻¹ • d l
  let q (l j : Fin 3) := u l j.succ
  have hu (l) : chordDirection s.1 (q l) = u l := by
    apply chordDirection_eq
    rw [show u l = (g l)⁻¹ • d l from rfl, map_smul]
    exact inv_mul_cancel₀ (hpos l).ne'
  have hud (l) : g l • u l = d l := smul_inv_smul₀ (hpos l).ne' (d l)
  have hbound (l) : ‖u l‖ < s.2 := by
    have hk : ‖d l‖ < s.2 * g l := by simpa [g,d,y] using hgap l
    simpa [u,norm_smul,Real.norm_eq_abs,abs_of_pos (hpos l),div_eq_inv_mul]
      using (div_lt_iff₀ (hpos l)).mpr hk
  refine ⟨s,hs,π,ρ,y 0,r,q,hC,hB _,hr,hr₁,hr₂,?_,?_,?_⟩
  · rw [hr₀, ← abs_of_pos (hpos (ρ 0))]
    apply (chordProjection s.1).le_opNorm _ |>.trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (norm_sub_le _ _).trans (by dsimp [y]; linarith [hB (π (ρ 0).succ), hB (π (ρ 0).castSucc)])
  · intro l j
    exact (PiLp.norm_apply_le (u l) j.succ).trans_lt (hbound l)
  · intro i
    induction i using Fin.induction with
    | zero => simp [y]
    | succ j hj =>
      rw [sectorPosition_succ, hj, hscale, hu, hud]
      change x (π j.castSucc) + (x (π j.succ) - x (π j.castSucc)) = _
      abel

/-- Product of the ratios in the rank interval (a,b]. It is the factor
relating the gap of rank b to that of rank a when a ≤ b. -/
def gapFactor (r : Fin 3 → ℝ) (a b : Fin 3) : ℝ :=
  ∏ c : Fin 3, if a < c ∧ c ≤ b then r c else 1

theorem gapFactor_self (r : Fin 3 → ℝ) (a : Fin 3) : gapFactor r a a = 1 := by
  have h (c : Fin 3) : ¬ (a < c ∧ c ≤ a) := fun h ↦ h.1.not_ge h.2
  simp [gapFactor,h]

theorem gapFactor_nonneg {r : Fin 3 → ℝ} (hr : ∀ i, 0 ≤ r i) (a b : Fin 3) :
    0 ≤ gapFactor r a b :=
  Finset.prod_nonneg fun c _ ↦ by split_ifs <;> first | exact hr _ | exact zero_le_one

theorem sectorScale_factor (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ)
    {a b : Fin 3} (hab : a ≤ b) :
    sectorScale ρ r (ρ b) = sectorScale ρ r (ρ a) * gapFactor r a b := by
  simp only [sectorScale, Equiv.symm_apply_apply, gapFactor]
  fin_cases a <;> fin_cases b <;> simp_all [Fin.prod_univ_succ]
  ring

/-- Indices of consecutive gaps between the two ordered vertices. -/
def chordInterval (i j : Fin 4) : Finset (Fin 3) :=
  Finset.univ.filter (fun l ↦ i.val ≤ l.val ∧ l.val < j.val)

private theorem chordInterval_nonempty {i j : Fin 4} (hij : i < j) :
    (chordInterval i j).Nonempty := by
  have hi : i.val < 3 := by omega
  exact ⟨⟨i.val, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij⟩⟩

/-- Label of the earliest gap in the size order between vertices i and j. -/
def dominantGap (ρ : Equiv.Perm (Fin 3)) {i j : Fin 4} (hij : i < j) : Fin 3 :=
  Classical.choose (Finset.exists_min_image (chordInterval i j) ρ.symm (chordInterval_nonempty hij))

theorem dominantGap_spec (ρ : Equiv.Perm (Fin 3)) {i j : Fin 4} (hij : i < j) :
    dominantGap ρ hij ∈ chordInterval i j ∧
    ∀ l ∈ chordInterval i j, ρ.symm (dominantGap ρ hij) ≤ ρ.symm l :=
  Classical.choose_spec (Finset.exists_min_image _ ρ.symm (chordInterval_nonempty hij))

theorem sectorPosition_sub (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E)
    (r : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i < j) :
    sectorPosition t ρ b r q j - sectorPosition t ρ b r q i =
      ∑ l ∈ chordInterval i j, sectorScale ρ r l • chordDirection t (q l) := by
  simp only [sectorPosition, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    chordInterval, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> first | omega | abel

/-- The chord after removing the scale of its largest projected gap. -/
def sectorChord (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ)
    (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i < j) : E :=
  ∑ l ∈ chordInterval i j, gapFactor r (ρ.symm (dominantGap ρ hij)) (ρ.symm l) •
    chordDirection t (q l)

theorem sectorChord_factorization (t : ℝ) (ρ : Equiv.Perm (Fin 3)) (b : E)
    (r : Fin 3 → ℝ) (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i < j) :
    sectorPosition t ρ b r q j - sectorPosition t ρ b r q i =
      sectorScale ρ r (dominantGap ρ hij) • sectorChord t ρ r q hij := by
  rw [sectorPosition_sub t ρ b r q hij, sectorChord, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have h := sectorScale_factor ρ r ((dominantGap_spec ρ hij).2 l hl)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  rw [h, smul_smul]

/-- Its scalar projection is at least one, even at arbitrary corners where
several successive gap ratios vanish. -/
theorem sectorChord_projection (t : ℝ) (ρ : Equiv.Perm (Fin 3)) {r : Fin 3 → ℝ}
    (hr : ∀ k, 0 ≤ r k) (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i < j) :
    1 ≤ chordProjection t (sectorChord t ρ r q hij) := by
  let m := dominantGap ρ hij
  simp only [sectorChord, map_sum, map_smul, chordProjection_direction, smul_eq_mul, mul_one]
  have h := Finset.single_le_sum (f := fun l ↦ gapFactor r (ρ.symm m) (ρ.symm l))
    (fun l _ ↦ gapFactor_nonneg hr _ _) (dominantGap_spec ρ hij).1
  simpa [m, gapFactor_self] using h

theorem sectorChord_ne_zero (t : ℝ) (ρ : Equiv.Perm (Fin 3)) {r : Fin 3 → ℝ}
    (hr : ∀ k, 0 ≤ r k) (q : Fin 3 → Fin 3 → ℝ) {i j : Fin 4} (hij : i < j) :
    sectorChord t ρ r q hij ≠ 0 := by
  intro h
  have H := sectorChord_projection t ρ hr q hij
  rw [h, map_zero] at H
  norm_num at H

theorem sectorScale_pos (ρ : Equiv.Perm (Fin 3)) {r : Fin 3 → ℝ}
    (hr : ∀ i, 0 < r i) (l : Fin 3) : 0 < sectorScale ρ r l := by
  unfold sectorScale
  generalize ρ.symm l = k
  have h₀ := hr 0
  have h₁ := hr 1
  have h₂ := hr 2
  fin_cases k <;> simp <;> positivity

theorem sectorScale_nonneg (ρ : Equiv.Perm (Fin 3)) {r : Fin 3 → ℝ}
    (hr : ∀ i, 0 ≤ r i) (l : Fin 3) : 0 ≤ sectorScale ρ r l := by
  unfold sectorScale
  generalize ρ.symm l = k
  have h₀ := hr 0
  have h₁ := hr 1
  have h₂ := hr 2
  fin_cases k <;> simp <;> positivity

/-- With the vertex order and gap order fixed, the reconstruction is
one-to-one wherever the three gaps are positive. -/
theorem sectorPosition_inj (t : ℝ) (ρ : Equiv.Perm (Fin 3)) {b b' : E}
    {r r' : Fin 3 → ℝ} {q q' : Fin 3 → Fin 3 → ℝ} (hr : ∀ i, 0 < r i)
    (h : ∀ i, sectorPosition t ρ b r q i = sectorPosition t ρ b' r' q' i) :
    b = b' ∧ r = r' ∧ q = q' := by
  have hd (l : Fin 3) : sectorScale ρ r l • chordDirection t (q l) =
      sectorScale ρ r' l • chordDirection t (q' l) := by
    have he := h l.succ
    rwa [sectorPosition_succ, sectorPosition_succ, h l.castSucc, add_right_inj] at he
  have hs (l) : sectorScale ρ r l = sectorScale ρ r' l := by
    simpa only [map_smul, chordProjection_direction, smul_eq_mul, mul_one] using
      congrArg (chordProjection t) (hd l)
  have h₀ : r 0 = r' 0 := by simpa [sectorScale] using hs (ρ 0)
  have h₁ : r 1 = r' 1 := mul_left_cancel₀ (hr 0).ne' (by
    simpa [sectorScale, ← h₀] using hs (ρ 1))
  have h₂ : r 2 = r' 2 := mul_left_cancel₀ (mul_pos (hr 0) (hr 1)).ne' (by
    simpa [sectorScale, ← h₀, ← h₁] using hs (ρ 2))
  refine ⟨by simpa using h 0, funext (fun i ↦ ?_), ?_⟩
  · fin_cases i <;> assumption
  · funext l j
    have he := hd l
    rw [← hs l] at he
    have hu := congrArg (fun v : E ↦ (sectorScale ρ r l)⁻¹ • v) he
    simp only [inv_smul_smul₀ (sectorScale_pos ρ hr l).ne'] at hu
    have hj := congrArg (fun v : E ↦ v j.succ) hu
    fin_cases j <;> exact hj

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem contDiff_sectorScale (ρ : Equiv.Perm (Fin 3)) {r : X → Fin 3 → ℝ}
    (hr : ∀ i, ContDiff ℝ ∞ (fun x ↦ r x i)) (l : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ sectorScale ρ (r x) l) := by
  unfold sectorScale
  generalize ρ.symm l = k
  fin_cases k <;> simp <;> fun_prop

theorem contDiff_chordDirection (t : ℝ) {v : X → Fin 3 → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (fun x ↦ v x i)) :
    ContDiff ℝ ∞ (fun x ↦ chordDirection t (v x)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  fin_cases i <;> simp [chordDirection] <;> fun_prop

theorem contDiff_sectorPosition (t : ℝ) (ρ : Equiv.Perm (Fin 3)) {b : X → E}
    {r : X → Fin 3 → ℝ} {q : X → Fin 3 → Fin 3 → ℝ}
    (hb : ContDiff ℝ ∞ b) (hr : ∀ i, ContDiff ℝ ∞ (fun x ↦ r x i))
    (hq : ∀ l j, ContDiff ℝ ∞ (fun x ↦ q x l j)) (i : Fin 4) :
    ContDiff ℝ ∞ (fun x ↦ sectorPosition t ρ (b x) (r x) (q x) i) := by
  apply hb.add
  apply ContDiff.sum
  intro l _
  by_cases h : l.val < i.val
  · simp only [ite_eq_left h]
    exact (contDiff_sectorScale ρ hr l).smul (contDiff_chordDirection t (hq l))
  · simp [h, contDiff_const]

theorem contDiff_gapFactor {r : X → Fin 3 → ℝ}
    (hr : ∀ i, ContDiff ℝ ∞ (fun x ↦ r x i)) (a b : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ gapFactor (r x) a b) := by
  unfold gapFactor
  apply contDiff_prod
  intro i _
  split_ifs <;> first | exact hr i | exact contDiff_const

theorem contDiff_sectorChord (t : ℝ) (ρ : Equiv.Perm (Fin 3))
    {r : X → Fin 3 → ℝ} {q : X → Fin 3 → Fin 3 → ℝ}
    (hr : ∀ i, ContDiff ℝ ∞ (fun x ↦ r x i))
    (hq : ∀ l j, ContDiff ℝ ∞ (fun x ↦ q x l j)) {i j : Fin 4} (hij : i < j) :
    ContDiff ℝ ∞ (fun x ↦ sectorChord t ρ (r x) (q x) hij) := by
  apply ContDiff.sum
  intro l _
  exact (contDiff_gapFactor hr _ _).smul (contDiff_chordDirection t (hq l))

/-- An oriented edge in any labelling has a smooth vector factor nonzero
on the entire closed sector, including total collision. -/
theorem exists_smooth_sector_chord (t : ℝ) (ρ : Equiv.Perm (Fin 3))
    (b : X → E) {r : X → Fin 3 → ℝ} {q : X → Fin 3 → Fin 3 → ℝ}
    (hr : ∀ i, ContDiff ℝ ∞ (fun x ↦ r x i))
    (hq : ∀ l j, ContDiff ℝ ∞ (fun x ↦ q x l j)) {i j : Fin 4} (hne : i ≠ j) :
    ∃ (m : Fin 3) (v : X → E), ContDiff ℝ ∞ v ∧
      (∀ x, (∀ l, 0 ≤ r x l) → v x ≠ 0) ∧ ∀ x,
      sectorPosition t ρ (b x) (r x) (q x) j - sectorPosition t ρ (b x) (r x) (q x) i =
        sectorScale ρ (r x) m • v x := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, _, contDiff_sectorChord t ρ hr hq h,
      fun x hx ↦ sectorChord_ne_zero t ρ hx (q x) h,
      fun x ↦ sectorChord_factorization t ρ (b x) (r x) (q x) h⟩
  · refine ⟨dominantGap ρ h, _, (contDiff_sectorChord t ρ hr hq h).neg,
      fun x hx ↦ neg_ne_zero.mpr (sectorChord_ne_zero t ρ hx (q x) h), ?_⟩
    intro x
    rw [smul_neg, ← sectorChord_factorization t ρ (b x) (r x) (q x) h, neg_sub]

end

end Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors
