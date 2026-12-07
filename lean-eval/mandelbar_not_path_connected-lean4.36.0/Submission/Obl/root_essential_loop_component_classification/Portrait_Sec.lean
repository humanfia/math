import Submission.Port.RealIrreducible
import Submission.Obl.root_essential_loop_component_classification.Sectors

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Sectors of a finite star (helper for `Portrait.lean`)

Let `L ⊆ ZMod 1023` be a finite set of angles whose rays all land at `p`
(`portrait_lands b L p`). The arc of `L` starting at `s ∈ L` is the interval of angles
`(s.val / 1023, (s.val + gap L s) / 1023)`; its sector indicator is
`portrait_sec c b L p s = secInd c b p (s.val / 1023) ((s.val + gap L s) / 1023)`.

We collect, for points off the star (`portrait_offStar b L p w`):
* values `0/1` and exactly one sector containing a point;
* local constancy, hence constancy on preconnected sets avoiding the star;
* values at points of rays (`Bpt`);
* invariance of `secInd` under integer shifts of both angles;
* the action of `f = Tantibar c` on sectors when one arc is long (`portrait_sec_image`):
  the arc starting at `s` is mapped to the arc starting at `-2 * next L s`, and
  `sec' (-2 * next L s) (f w) = sec s w + sec s (-w) - [s is the long arc]`.
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

variable {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}

/-- The rays of all angles of `L` land at `p`. -/
def portrait_lands (b : OpenPartialHomeomorph ℂ ℂ) (L : Finset (ZMod 1023)) (p : ℂ) : Prop :=
  ∀ s ∈ L, RayLands b ((s.val : ℝ) / 1023) p

/-- `w` lies off the star of the closed rays of `L` at `p`. -/
def portrait_offStar (b : OpenPartialHomeomorph ℂ ℂ) (L : Finset (ZMod 1023)) (p w : ℂ) :
    Prop :=
  ∀ s ∈ L, w ∉ rayCl b p ((s.val : ℝ) / 1023)

/-- The sector indicator of the arc of `L` starting at `s`, at the landing point `p`. -/
noncomputable def portrait_sec (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ)
    (L : Finset (ZMod 1023)) (p : ℂ) (s : ZMod 1023) (w : ℂ) : ℤ :=
  secInd c b p ((s.val : ℝ) / 1023) (((s.val : ℝ) + gap L s) / 1023) w

/-! ### Integer shifts -/

theorem portrait_secInd_add_int (p : ℂ) (α β : ℝ) (n : ℤ) (w : ℂ) :
    secInd c b p (α + n) (β + n) w = secInd c b p α β w := by
  have h : ∀ r, SectorsAux.secC b p (α + n) (β + n) r = SectorsAux.secC b p α β r := by
    intro r
    funext t
    unfold SectorsAux.secC SectorsAux.secCurve
    rw [SectorsAux.rayPt_add_int, SectorsAux.rayPt_add_int]
    split_ifs
    · rfl
    · rfl
    · rw [show β + n + (SectorsAux.clamp3 t - 2) * (α + n - (β + n)) =
          (β + (SectorsAux.clamp3 t - 2) * (α - β)) + n by ring, Bpt_add_int]
  unfold secInd
  rw [h]

/-- A congruence modulo `1023` between integers, as an equation in `ℝ`. -/
theorem portrait_exists_int_of_cast_eq {a e : ℤ} (h : (a : ZMod 1023) = (e : ZMod 1023)) :
    ∃ k : ℤ, (a : ℝ) = e + 1023 * k := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub e a 1023).mp h.symm
  refine ⟨k, ?_⟩
  have : ((a - e : ℤ) : ℝ) = ((1023 * k : ℤ) : ℝ) := by
    rw [hk]; push_cast; ring
  push_cast at this
  linarith

/-- The representative of `u` relative to `s`. -/
theorem portrait_val_eq (s u : ZMod 1023) :
    ∃ k : ℤ, (u.val : ℝ) = (s.val : ℝ) + (u - s).val + 1023 * k := by
  obtain ⟨k, hk⟩ := portrait_exists_int_of_cast_eq (a := (u.val : ℤ))
    (e := ((s.val + (u - s).val : ℕ) : ℤ)) (by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      ring)
  exact ⟨k, by push_cast at hk; linarith⟩

/-! ### The endpoints of an arc -/

theorem portrait_end_eq (L : Finset (ZMod 1023)) (s : ZMod 1023) :
    ((s.val : ℝ) + gap L s) / 1023 =
      ((next L s).val : ℝ) / 1023 + (((s.val + gap L s) / 1023 : ℕ) : ℤ) := by
  have h1 := Nat.mod_add_div (s.val + gap L s) 1023
  rw [← SectorsAux.val_next] at h1
  have h2 : ((s.val : ℝ) + gap L s) =
      ((next L s).val : ℝ) + 1023 * (((s.val + gap L s) / 1023 : ℕ) : ℝ) := by
    exact_mod_cast h1.symm
  rw [h2, Int.cast_natCast]; ring

theorem portrait_lands_end {L : Finset (ZMod 1023)} {p : ℂ} (hl : portrait_lands b L p)
    {s : ZMod 1023} (hs : s ∈ L) : RayLands b (((s.val : ℝ) + gap L s) / 1023) p := by
  rw [portrait_end_eq]
  exact rayLands_add_int (hl _ (next_mem hs)) _

theorem portrait_rayCl_end (L : Finset (ZMod 1023)) (p : ℂ) (s : ZMod 1023) :
    rayCl b p (((s.val : ℝ) + gap L s) / 1023) = rayCl b p (((next L s).val : ℝ) / 1023) := by
  rw [portrait_end_eq, rayCl_add_int]

theorem portrait_not_mem_union {L : Finset (ZMod 1023)} {p w : ℂ}
    (hw : portrait_offStar b L p w) {s : ZMod 1023} (hs : s ∈ L) :
    w ∉ rayCl b p ((s.val : ℝ) / 1023) ∪ rayCl b p (((s.val : ℝ) + gap L s) / 1023) := by
  rw [portrait_rayCl_end]
  rintro (h | h)
  · exact hw s hs h
  · exact hw _ (next_mem hs) h

theorem portrait_ang_lt {L : Finset (ZMod 1023)} {s : ZMod 1023} (hs : s ∈ L) :
    (s.val : ℝ) / 1023 < ((s.val : ℝ) + gap L s) / 1023 := by
  have h1 : (0 : ℝ) < gap L s := by exact_mod_cast gap_pos hs
  have h2 : (s.val : ℝ) < (s.val : ℝ) + gap L s := by linarith
  exact div_lt_div_of_pos_right h2 (by norm_num)

theorem portrait_ang_le {L : Finset (ZMod 1023)} {s : ZMod 1023} (hs : s ∈ L) :
    ((s.val : ℝ) + gap L s) / 1023 ≤ (s.val : ℝ) / 1023 + 1 := by
  have h1 : (gap L s : ℝ) ≤ 1023 := by exact_mod_cast gap_le hs
  have : ((s.val : ℝ) + gap L s) / 1023 = (s.val : ℝ) / 1023 + (gap L s : ℝ) / 1023 := by ring
  rw [this]
  have : (gap L s : ℝ) / 1023 ≤ 1 := by rw [div_le_one (by norm_num)]; exact h1
  linarith

/-! ### Points off the star -/

theorem portrait_mem_rayCl_self (p : ℂ) (θ : ℝ) : p ∈ rayCl b p θ := mem_insert p _

theorem portrait_Bpt_mem_rayCl (p : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    Bpt b ρ θ ∈ rayCl b p θ := mem_insert_of_mem _ ⟨ρ, hρ, rfl⟩

theorem portrait_not_mem_rayCl_of_mem_Kset (hB : BoettcherHyp c b) {p w : ℂ}
    (hwK : w ∈ Kset c) (hwp : w ≠ p) {θ : ℝ} : w ∉ rayCl b p θ := by
  rintro (h | ⟨ρ, hρ, h⟩)
  · exact hwp h
  · exact Bpt_not_mem_Kset hB hρ θ (h ▸ hwK)

theorem portrait_offStar_of_mem_Kset (hB : BoettcherHyp c b) {L : Finset (ZMod 1023)} {p w : ℂ}
    (hwK : w ∈ Kset c) (hwp : w ≠ p) : portrait_offStar b L p w :=
  fun _ _ => portrait_not_mem_rayCl_of_mem_Kset hB hwK hwp

theorem portrait_offStar_of_mem_interior (hB : BoettcherHyp c b) {L : Finset (ZMod 1023)}
    {p w : ℂ} (hw : w ∈ interior (Kset c)) (hp : p ∉ interior (Kset c)) :
    portrait_offStar b L p w :=
  portrait_offStar_of_mem_Kset hB (interior_subset hw) (fun h => hp (h ▸ hw))

theorem portrait_neg_mem_interior {w : ℂ} (hw : w ∈ interior (Kset c)) :
    -w ∈ interior (Kset c) := by
  have hopen : IsOpen {v : ℂ | -v ∈ interior (Kset c)} :=
    isOpen_interior.preimage continuous_neg
  have hsub : {v : ℂ | -v ∈ interior (Kset c)} ⊆ Kset c := fun v hv => by
    have := interior_subset hv
    rwa [neg_mem_Kset_iff] at this
  exact interior_maximal hsub hopen (by simpa using hw)

/-- A point of a ray of angle `u / 1023` on the closed ray of angle `s / 1023` at a point
of `K` forces `u = s`. -/
theorem portrait_eq_of_Bpt_mem_rayCl (hB : BoettcherHyp c b) {p : ℂ} (hp : p ∈ Kset c)
    {ρ : ℝ} (hρ : 0 < ρ) {u s : ZMod 1023}
    (h : Bpt b ρ ((u.val : ℝ) / 1023) ∈ rayCl b p ((s.val : ℝ) / 1023)) : u = s := by
  rcases h with h | ⟨ρ', hρ', h⟩
  · exact absurd (h ▸ hp) (Bpt_not_mem_Kset hB hρ _)
  · obtain ⟨-, n, hn⟩ := Bpt_inj hB hρ hρ' h
    have h0 : (s.val : ℝ) = u.val + 1023 * n := by
      have e : (s.val : ℝ) = (s.val : ℝ) / 1023 * 1023 := by ring
      rw [e, hn]; ring
    have h1 : (s.val : ℤ) = u.val + 1023 * n := by exact_mod_cast h0
    have h2 := ZMod.val_lt s
    have h3 := ZMod.val_lt u
    have hn0 : n = 0 := by omega
    subst hn0
    apply ZMod.val_injective
    omega

/-- Rays of angles `u / 1023 + 1 / 2` never meet the closed rays of angles `s / 1023` at a
point of `K` (`1023` is odd). -/
theorem portrait_Bpt_half_not_mem_rayCl (hB : BoettcherHyp c b) {p : ℂ} (hp : p ∈ Kset c)
    {ρ : ℝ} (hρ : 0 < ρ) (u s : ZMod 1023) :
    Bpt b ρ ((u.val : ℝ) / 1023 + 1 / 2) ∉ rayCl b p ((s.val : ℝ) / 1023) := by
  rintro (h | ⟨ρ', hρ', h⟩)
  · exact Bpt_not_mem_Kset hB hρ _ (h ▸ hp)
  · obtain ⟨-, n, hn⟩ := Bpt_inj hB hρ hρ' h
    have h0 : (2 * s.val : ℝ) = 2 * u.val + 1023 + 2046 * n := by
      have e : (2 * s.val : ℝ) = (s.val : ℝ) / 1023 * 2046 := by ring
      rw [e, hn]; ring
    have h1 : (2 * s.val : ℤ) = 2 * u.val + 1023 + 2046 * n := by exact_mod_cast h0
    omega

/-! ### The sector API -/

section

variable (hB : BoettcherHyp c b) {L : Finset (ZMod 1023)} {p : ℂ} (hl : portrait_lands b L p)
include hB hl

theorem portrait_sec_zero_or_one {s : ZMod 1023} (hs : s ∈ L) {w : ℂ}
    (hw : portrait_offStar b L p w) :
    portrait_sec c b L p s w = 0 ∨ portrait_sec c b L p s w = 1 :=
  secInd_zero_or_one hB (hl s hs) (portrait_lands_end hl hs) (portrait_ang_lt hs)
    (portrait_ang_le hs) (portrait_not_mem_union hw hs)

theorem portrait_sum_sec (hL : L.Nonempty) {w : ℂ} (hw : portrait_offStar b L p w) :
    ∑ s ∈ L, portrait_sec c b L p s w = 1 :=
  sum_secInd hB L hL hl hw

theorem portrait_exists_sec_eq_one (hL : L.Nonempty) {w : ℂ} (hw : portrait_offStar b L p w) :
    ∃ s ∈ L, portrait_sec c b L p s w = 1 := by
  by_contra h
  push Not at h
  have h0 : ∀ s ∈ L, portrait_sec c b L p s w = 0 := fun s hs =>
    (portrait_sec_zero_or_one hB hl hs hw).resolve_right (h s hs)
  have := portrait_sum_sec hB hl hL hw
  rw [Finset.sum_eq_zero h0] at this
  exact zero_ne_one this

theorem portrait_sec_eq_zero_of_ne {s t : ZMod 1023} (hs : s ∈ L) (ht : t ∈ L) (hst : s ≠ t)
    {w : ℂ} (hw : portrait_offStar b L p w) (h1 : portrait_sec c b L p s w = 1) :
    portrait_sec c b L p t w = 0 := by
  rcases portrait_sec_zero_or_one hB hl ht hw with h | h
  · exact h
  · exfalso
    have hsum := portrait_sum_sec hB hl ⟨s, hs⟩ hw
    have hsub : ({s, t} : Finset (ZMod 1023)) ⊆ L := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := fun u => portrait_sec c b L p u w)
      (fun u hu _ => by
        rcases portrait_sec_zero_or_one hB hl hu hw with h' | h' <;> simp [h'])
    rw [Finset.sum_pair hst, h1, h, hsum] at hle
    norm_num at hle

theorem portrait_sec_unique {s t : ZMod 1023} (hs : s ∈ L) (ht : t ∈ L) {w : ℂ}
    (hw : portrait_offStar b L p w) (h1 : portrait_sec c b L p s w = 1)
    (h2 : portrait_sec c b L p t w = 1) : s = t := by
  by_contra hst
  have := portrait_sec_eq_zero_of_ne hB hl hs ht hst hw h1
  rw [this] at h2
  exact zero_ne_one h2

theorem portrait_sec_eventuallyEq {s : ZMod 1023} (hs : s ∈ L) {w : ℂ}
    (hw : portrait_offStar b L p w) :
    ∀ᶠ w' in 𝓝 w, portrait_sec c b L p s w' = portrait_sec c b L p s w :=
  secInd_eventuallyEq hB (hl s hs) (portrait_lands_end hl hs) (portrait_ang_lt hs)
    (portrait_ang_le hs) (portrait_not_mem_union hw hs)

theorem portrait_sec_const {s : ZMod 1023} (hs : s ∈ L) {S : Set ℂ} (hS : IsPreconnected S)
    (hSw : ∀ w ∈ S, portrait_offStar b L p w) {w w' : ℂ} (hw : w ∈ S) (hw' : w' ∈ S) :
    portrait_sec c b L p s w = portrait_sec c b L p s w' := by
  have hc : ContinuousOn (portrait_sec c b L p s) S := by
    intro v hv
    have hev := portrait_sec_eventuallyEq hB hl hs (hSw v hv)
    exact (continuousAt_const.congr (hev.mono fun _ h => h.symm)).continuousWithinAt
  exact hS.constant hc hw hw'

theorem portrait_sec_Bpt_one {s u : ZMod 1023} (hs : s ∈ L) {ρ : ℝ} (hρ : 0 < ρ)
    (hu : inOpenArc s (gap L s) u) :
    portrait_sec c b L p s (Bpt b ρ ((u.val : ℝ) / 1023)) = 1 := by
  apply secInd_Bpt_eq_one hB (hl s hs) (portrait_lands_end hl hs) (portrait_ang_lt hs)
    (portrait_ang_le hs) hρ
  obtain ⟨k, hk⟩ := portrait_val_eq s u
  have h1 : (0 : ℝ) < (u - s).val := by exact_mod_cast hu.1
  have h2 : ((u - s).val : ℝ) < gap L s := by exact_mod_cast hu.2
  refine ⟨-k, ?_, ?_⟩
  · rw [hk]; push_cast
    have : ((s.val : ℝ) + (u - s).val + 1023 * k) / 1023 + -k =
        ((s.val : ℝ) + (u - s).val) / 1023 := by ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  · rw [hk]; push_cast
    have : ((s.val : ℝ) + (u - s).val + 1023 * k) / 1023 + -k =
        ((s.val : ℝ) + (u - s).val) / 1023 := by ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)

theorem portrait_sec_Bpt_zero {s u : ZMod 1023} (hs : s ∈ L) {ρ : ℝ} (hρ : 0 < ρ)
    (huL : u ∉ L) (hu : ¬ inOpenArc s (gap L s) u) :
    portrait_sec c b L p s (Bpt b ρ ((u.val : ℝ) / 1023)) = 0 := by
  apply secInd_Bpt_eq_zero hB (hl s hs) (portrait_lands_end hl hs) (portrait_ang_lt hs)
    (portrait_ang_le hs) hρ
  have hpos : 0 < (u - s).val := by
    rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
    rintro rfl; exact huL hs
  have hge : gap L s ≤ (u - s).val := by
    by_contra h
    exact hu ⟨hpos, not_le.mp h⟩
  have hne : (u - s).val ≠ gap L s := by
    intro h
    apply huL
    have : u = next L s := by
      unfold next
      rw [← h, ZMod.natCast_zmod_val]
      ring
    rw [this]; exact next_mem hs
  have hlt := ZMod.val_lt (u - s)
  obtain ⟨k, hk⟩ := portrait_val_eq s u
  have h1 : (gap L s : ℝ) < (u - s).val := by exact_mod_cast (lt_of_le_of_ne hge (Ne.symm hne))
  have h2 : ((u - s).val : ℝ) < 1023 := by exact_mod_cast hlt
  refine ⟨-k, ?_, ?_⟩
  · rw [hk]; push_cast
    have : ((s.val : ℝ) + (u - s).val + 1023 * k) / 1023 + -k =
        ((s.val : ℝ) + (u - s).val) / 1023 := by ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)
  · rw [hk]; push_cast
    have : ((s.val : ℝ) + (u - s).val + 1023 * k) / 1023 + -k =
        ((s.val : ℝ) + (u - s).val) / 1023 := by ring
    rw [this, div_add_one (by norm_num)]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)

theorem portrait_sec_Bpt_half {s : ZMod 1023} (hs : s ∈ L) (hlong : 512 ≤ gap L s) {ρ : ℝ}
    (hρ : 0 < ρ) : portrait_sec c b L p s (Bpt b ρ ((s.val : ℝ) / 1023 + 1 / 2)) = 1 := by
  apply secInd_Bpt_eq_one hB (hl s hs) (portrait_lands_end hl hs) (portrait_ang_lt hs)
    (portrait_ang_le hs) hρ
  have h1 : (512 : ℝ) ≤ gap L s := by exact_mod_cast hlong
  refine ⟨0, ?_, ?_⟩
  · push_cast; linarith
  · push_cast
    have : (s.val : ℝ) / 1023 + 1 / 2 + 0 = ((s.val : ℝ) + 1023 / 2) / 1023 := by ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith) (by norm_num)

/-- The rays of the image angles land at the image point. -/
theorem portrait_lands_image :
    portrait_lands b (L.image (fun u => -2 * u)) (Tantibar c p) := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
  have h1 := rayLands_tantibar hB (hl u hu)
  obtain ⟨k, hk⟩ := portrait_exists_int_of_cast_eq (a := ((-2 * u).val : ℤ))
    (e := -2 * (u.val : ℤ)) (by
      push_cast
      simp only [ZMod.natCast_zmod_val])
  have e : (((-2 * u).val : ℝ)) / 1023 = -2 * ((u.val : ℝ) / 1023) + (k : ℝ) := by
    push_cast at hk
    rw [hk]; ring
  rw [e]
  exact rayLands_add_int h1 k

/-- The action of `f` on the sectors of a star with a long arc starting at `x`. -/
theorem portrait_sec_image {x : ZMod 1023} (hx : x ∈ L) (hlong : 512 ≤ gap L x)
    {s : ZMod 1023} (hs : s ∈ L) {w : ℂ} (hw : portrait_offStar b L p w)
    (hw' : portrait_offStar b L p (-w)) :
    portrait_sec c b (L.image (fun u => -2 * u)) (Tantibar c p) (-2 * next L s)
        (Tantibar c w) =
      portrait_sec c b L p s w + portrait_sec c b L p s (-w) - (if s = x then 1 else 0) := by
  obtain ⟨-, -, hgap⟩ := arc_image hx hlong hs
  obtain ⟨k, hk⟩ := portrait_exists_int_of_cast_eq (a := ((-2 * next L s).val : ℤ))
    (e := -2 * ((s.val + gap L s : ℕ) : ℤ)) (by
      unfold next
      push_cast
      simp only [ZMod.natCast_zmod_val])
  push_cast at hk
  have hα := hl s hs
  have hβ := portrait_lands_end hl hs
  have hαβ := portrait_ang_lt hs
  have hβα := portrait_ang_le hs
  have hwu := portrait_not_mem_union hw hs
  have hwu' := portrait_not_mem_union hw' hs
  have hg1 := gap_pos hs
  have hg2 := gap_le hs
  unfold portrait_sec
  rw [hgap]
  by_cases hsx : s = x
  · rw [ite_eq_left hsx, ite_eq_left hsx]
    rw [← hsx] at hlong
    have hglong : (512 : ℝ) ≤ gap L s := by exact_mod_cast hlong
    have hlt : 1 / 2 < ((s.val : ℝ) + gap L s) / 1023 - (s.val : ℝ) / 1023 := by
      have : ((s.val : ℝ) + gap L s) / 1023 - (s.val : ℝ) / 1023 = (gap L s : ℝ) / 1023 := by
        ring
      rw [this, lt_div_iff₀ (by norm_num)]
      linarith
    have e1 : (((-2 * next L s).val : ℝ)) / 1023 =
        -2 * (((s.val : ℝ) + gap L s) / 1023) + (k : ℝ) := by
      rw [hk]; ring
    have e2 : ((((-2 * next L s).val : ℝ)) + ((2 * gap L s - 1023 : ℕ) : ℝ)) / 1023 =
        (-2 * ((s.val : ℝ) / 1023) - 1) + (k : ℝ) := by
      rw [Nat.cast_sub (by omega), hk]; push_cast; ring
    rw [e1, e2, portrait_secInd_add_int,
      secInd_tantibar_long hB hα hβ hαβ hβα hlt hwu hwu']
  · rw [ite_eq_right hsx, ite_eq_right hsx]
    have hshort : gap L s ≤ 511 := by
      by_contra h
      push Not at h
      exact hsx (eq_of_long hs hx (by omega) hlong)
    have hgshort : (gap L s : ℝ) ≤ 511 := by exact_mod_cast hshort
    have hlt : ((s.val : ℝ) + gap L s) / 1023 - (s.val : ℝ) / 1023 < 1 / 2 := by
      have : ((s.val : ℝ) + gap L s) / 1023 - (s.val : ℝ) / 1023 = (gap L s : ℝ) / 1023 := by
        ring
      rw [this, div_lt_iff₀ (by norm_num)]
      linarith
    have e1 : (((-2 * next L s).val : ℝ)) / 1023 =
        -2 * (((s.val : ℝ) + gap L s) / 1023) + (k : ℝ) := by
      rw [hk]; ring
    have e2 : ((((-2 * next L s).val : ℝ)) + ((2 * gap L s : ℕ) : ℝ)) / 1023 =
        -2 * ((s.val : ℝ) / 1023) + (k : ℝ) := by
      rw [hk]; push_cast; ring
    rw [e1, e2, portrait_secInd_add_int,
      secInd_tantibar_short hB hα hβ hαβ hβα hlt hwu hwu']
    ring

end

end Submission.Obl.root_essential_loop_component_classification
