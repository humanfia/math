import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCodedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.KeyLists

/-!
# Capacity of the numerical count tag, and the high-count selector

The count tag `b` of a nonempty prepared subclass satisfies `2^b ≤ #(fine values at its coarse
cell)` (`pow_countLevel_le`).  For the native local strip grid (coarse cells `atomCell` of
velocity width `w`, physical normal fine bins `fineBin` with any unit frame and any origin per
coarse cell) this number is at most `2 (⌈2 w / ρ0⌉ + 2) + 1` (`fineBin_image_card_le`), so for
`w = 64 Cn ρt` the count tag obeys `b log 2 ≤ (t/2) ℓ + log (256 Cn + 7)`
(`countLevel_log_le`), on the retained native classes in particular
(`prepared_count_capacity`).

The selector (`high_event_mass`): a quantity bounded by `cap` on the support whose mean is at
least `target + δ`, `target ≥ 0`, exceeds `target` on an event of mass at least `δ / cap`.
-/

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Chain

open Submission.Lib.BR3PacketPreparation

/-! ## The count tag against the fine values of a coarse cell -/

/-- The count tag of a nonempty subclass is at most the log of the number of fine values at its
coarse cell (in the whole original class). -/
theorem pow_countLevel_le {T P W : Type*} [DecidableEq P] [DecidableEq W]
    (F : Finset T) (coarse : T → P) (fine : T → W) {a b : ℕ} {t : T}
    (ht : t ∈ FiberSubdivision.subclass 2 F coarse fine a b) :
    2 ^ b ≤ ((F.filter fun s => coarse s = coarse t).image fine).card := by
  classical
  have h := (FiberSubdivision.subclass_regularity (by norm_num : 1 < 2) F coarse fine ht).2.1
  refine h.trans (Finset.card_le_card ?_)
  apply Finset.image_subset_image
  intro s hs
  obtain ⟨hsS, hsc⟩ := Finset.mem_filter.mp hs
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hsS).1, hsc⟩

/-! ## Fine values in a native coarse cell -/

theorem norm_le_abs_add_abs (v : E2) : ‖v‖ ≤ |v 0| + |v 1| := by
  have h := Complex.norm_le_abs_re_add_abs_im (planeComplex v)
  rwa [planeComplex_norm, planeComplex_re, planeComplex_im] at h

theorem abs_one_le_norm (v : E2) : |v 1| ≤ ‖v‖ := by
  have h := Complex.abs_im_le_norm (planeComplex v)
  rwa [planeComplex_norm, planeComplex_im] at h

/-- Two root velocities in the same coarse cell differ by at most `2 w`. -/
theorem norm_sub_le_of_atomCell_eq (S : PacketSystem) {w : ℝ} (hw : 0 < w) (j : Fin 16)
    (off : Fin 4 → ℝ) {i i' : Fin S.n}
    (h : LocalStrip.atomCell S w j off i = LocalStrip.atomCell S w j off i') :
    ‖S.V i - S.V i'‖ ≤ 2 * w := by
  have hc : ∀ k : Fin 2, |S.V i k - S.V i' k| ≤ w := by
    intro k
    have hk : (⌊(LocalStrip.coords4 (S.V i) (S.X i) (Fin.castLE (by norm_num) k) +
          off (Fin.castLE (by norm_num) k)) / w - (j : ℕ) / (16 : ℝ)⌋ : ℤ) =
        ⌊(LocalStrip.coords4 (S.V i') (S.X i') (Fin.castLE (by norm_num) k) +
          off (Fin.castLE (by norm_num) k)) / w - (j : ℕ) / (16 : ℝ)⌋ :=
      congrFun h (Fin.castLE (by norm_num) k)
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hk
    have hv : ∀ v x : E2, LocalStrip.coords4 v x (Fin.castLE (by norm_num) k) = v k := by
      intro v x
      fin_cases k <;> rfl
    rw [hv, hv] at h1
    have e : (S.V i k + off (Fin.castLE (by norm_num) k)) / w - (j : ℕ) / (16 : ℝ) -
        ((S.V i' k + off (Fin.castLE (by norm_num) k)) / w - (j : ℕ) / (16 : ℝ)) =
        (S.V i k - S.V i' k) / w := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hw, div_lt_one hw] at h1
    exact h1.le
  calc ‖S.V i - S.V i'‖ ≤ |(S.V i - S.V i') 0| + |(S.V i - S.V i') 1| := norm_le_abs_add_abs _
    _ = |S.V i 0 - S.V i' 0| + |S.V i 1 - S.V i' 1| := by simp only [PiLp.sub_apply]
    _ ≤ w + w := add_le_add (hc 0) (hc 1)
    _ = 2 * w := by ring

/-- **Fine values in a native coarse cell.**  Whatever the unit frame and origin of the cell,
its physical normal fine bins take at most `2 (⌈2 w / ρ0⌉ + 2) + 1` values. -/
theorem fineBin_image_card_le (S : PacketSystem) (hρ : 0 < S.ρ0) {w : ℝ} (hw : 0 < w)
    (j : Fin 16) (off : Fin 4 → ℝ) (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2)
    (origin : (Fin 4 → ℤ) → ℝ) (F : Finset (Fin S.n)) (P : Fin 4 → ℤ) :
    ((F.filter fun i => LocalStrip.atomCell S w j off i = P).image
      (LocalStrip.fineBin S (LocalStrip.atomCell S w j off) frames origin)).card ≤
      2 * (⌈2 * w / S.ρ0⌉₊ + 2) + 1 := by
  classical
  set fine := LocalStrip.fineBin S (LocalStrip.atomCell S w j off) frames origin with hfine
  set G := F.filter fun i => LocalStrip.atomCell S w j off i = P with hG
  rcases G.eq_empty_or_nonempty with hemp | ⟨i₀, hi₀⟩
  · rw [hemp]
    simp
  set K : ℕ := ⌈2 * w / S.ρ0⌉₊ + 2 with hK
  have hsub : G.image fine ⊆ Finset.Icc (fine i₀ - K) (fine i₀ + K) := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    have hcell : LocalStrip.atomCell S w j off i = LocalStrip.atomCell S w j off i₀ :=
      (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hi₀).2.symm
    have hnear := norm_sub_le_of_atomCell_eq S hw j off hcell
    -- the normal coordinates of the two velocities in the common frame
    have hy : |((frames (LocalStrip.atomCell S w j off i₀) (S.V i)) 1 +
          origin (LocalStrip.atomCell S w j off i₀)) -
        ((frames (LocalStrip.atomCell S w j off i₀) (S.V i₀)) 1 +
          origin (LocalStrip.atomCell S w j off i₀))| ≤ (⌈2 * w / S.ρ0⌉₊ : ℕ) * S.ρ0 := by
      have e : ((frames (LocalStrip.atomCell S w j off i₀) (S.V i)) 1 +
            origin (LocalStrip.atomCell S w j off i₀)) -
          ((frames (LocalStrip.atomCell S w j off i₀) (S.V i₀)) 1 +
            origin (LocalStrip.atomCell S w j off i₀)) =
          (frames (LocalStrip.atomCell S w j off i₀) (S.V i - S.V i₀)) 1 := by
        rw [map_sub, PiLp.sub_apply]
        ring
      rw [e]
      calc |(frames (LocalStrip.atomCell S w j off i₀) (S.V i - S.V i₀)) 1|
          ≤ ‖frames (LocalStrip.atomCell S w j off i₀) (S.V i - S.V i₀)‖ := abs_one_le_norm _
        _ = ‖S.V i - S.V i₀‖ := LinearIsometry.norm_map _ _
        _ ≤ 2 * w := hnear
        _ = 2 * w / S.ρ0 * S.ρ0 := by field_simp
        _ ≤ (⌈2 * w / S.ρ0⌉₊ : ℕ) * S.ρ0 :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil _) hρ.le
    have hfl := abs_floor_div_sub_le hρ le_rfl zero_lt_one le_rfl zero_lt_one hy
    have hfi : fine i = ⌊((frames (LocalStrip.atomCell S w j off i₀) (S.V i)) 1 +
        origin (LocalStrip.atomCell S w j off i₀)) / S.ρ0 - 0⌋ := by
      rw [sub_zero, hfine]
      unfold LocalStrip.fineBin
      rw [hcell]
    have hfi₀ : fine i₀ = ⌊((frames (LocalStrip.atomCell S w j off i₀) (S.V i₀)) 1 +
        origin (LocalStrip.atomCell S w j off i₀)) / S.ρ0 - 0⌋ := by
      rw [sub_zero, hfine]
      rfl
    rw [← hfi, ← hfi₀] at hfl
    rw [Finset.mem_Icc]
    have hK' : ((⌈2 * w / S.ρ0⌉₊ : ℕ) : ℤ) + 2 = (K : ℤ) := by
      rw [hK]
      push_cast
      ring
    constructor <;> linarith [abs_le.mp hfl]
  calc (G.image fine).card ≤ (Finset.Icc (fine i₀ - K) (fine i₀ + K)).card :=
        Finset.card_le_card hsub
    _ = 2 * K + 1 := by
        rw [Int.card_Icc]
        have : fine i₀ + K + 1 - (fine i₀ - K) = ((2 * K + 1 : ℕ) : ℤ) := by
          push_cast
          ring
        rw [this, Int.toNat_natCast]
    _ = 2 * (⌈2 * w / S.ρ0⌉₊ + 2) + 1 := by rw [hK]

/-- **Capacity of the count tag** on the native local strip grid of width `64 Cn ρt`:
`b log 2 ≤ (t/2) ℓ + log (256 Cn + 7)`. -/
theorem countLevel_log_le (S : PacketSystem) {B : ClassBounds} (hS : S.InClass B)
    (ht : 0 ≤ S.t) {Cn : ℝ} (hCn : 0 < Cn) (j : Fin 16) (off : Fin 4 → ℝ)
    (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2) (origin : (Fin 4 → ℤ) → ℝ)
    (F₀ : Finset (Fin S.n)) {a b : ℕ} {i : Fin S.n}
    (hi : i ∈ FiberSubdivision.subclass 2 F₀
      (LocalStrip.atomCell S (64 * (Cn * S.ρt)) j off)
      (LocalStrip.fineBin S (LocalStrip.atomCell S (64 * (Cn * S.ρt)) j off) frames origin)
      a b) :
    (b : ℝ) * Real.log 2 ≤ S.t / 2 * Real.log (1 / S.ε) + Real.log (256 * Cn + 7) := by
  have hε : 0 < S.ε := hS.1
  have hε1 : S.ε < 1 := hS.2.1
  have hlam : 0 < S.lam := by linarith [hS.2.2.1]
  have hρ0 : 0 < S.ρ0 := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hρt : 0 < S.ρt := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos hS
  have hw : 0 < 64 * (Cn * S.ρt) := by positivity
  have h1 := pow_countLevel_le F₀ _ _ hi
  have h2 := fineBin_image_card_le S hρ0 hw j off frames origin F₀
    (LocalStrip.atomCell S (64 * (Cn * S.ρt)) j off i)
  have hpow : 2 ^ b ≤ 2 * (⌈2 * (64 * (Cn * S.ρt)) / S.ρ0⌉₊ + 2) + 1 := h1.trans h2
  -- the ratio of the two scales
  set E := S.ε ^ (-(S.t / 2)) with hE
  have hE1 : 1 ≤ E := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε1.le (by linarith)
  have hratio : 2 * (64 * (Cn * S.ρt)) / S.ρ0 = 128 * Cn * E := by
    have hρt' : S.ρt = S.ρ0 * E := by
      rw [hE]
      rfl
    rw [hρt']
    field_simp
    ring
  have hceil : (⌈2 * (64 * (Cn * S.ρt)) / S.ρ0⌉₊ : ℝ) ≤ 128 * Cn * E + 1 := by
    rw [hratio]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hpowR : (2 : ℝ) ^ b ≤ (256 * Cn + 7) * E := by
    have := (Nat.cast_le (α := ℝ)).mpr hpow
    push_cast at this
    nlinarith
  have hlog := Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), hE, Real.log_rpow hε] at hlog
  rw [one_div, Real.log_inv]
  linarith

/-- **Capacity of the count tag on the retained native classes**: for every positive prepared
class `J` (with decoded count tag `b_J`), `b_J log 2 ≤ (t_loc/2) ℓ + log (256 Cn + 7)` where
`t_loc` is the time of its local system. -/
theorem prepared_count_capacity {S : PacketSystem} {B B' : ClassBounds}
    {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
    (F : Cut.GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
    {γ ξ Hbar Cn Cb u : ℝ} {nm ng : ℕ} {jout : Fin 16}
    {shift : Cut.GeometricIndex S r bstar → Fin 16}
    {off : Cut.GeometricIndex S r bstar → Fin 4 → ℝ}
    (M : ∀ j : Cut.GeometricIndex S r bstar,
      FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
        (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
    (G : ∀ j, (M j).AssignedGeometry)
    (hHbar : ∀ j, (F.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
    (coding : F.SourceCoding Cn Cb u jout shift off)
    (predict : ℝ × (Fin 4 → ℤ) → ℂ) (h : ℝ)
    (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)
    {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
    {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}
    (hS : S.InClass B) (hn : ∀ q, ‖predict q‖ = 1) (hCn : 0 < Cn)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound))
    (j : F.CodedPreparedIndex nm ng Hbar ξ) (ht : 0 ≤ (F.localSystem j.1).t)
    (i : Fin (F.localSystem j.1).n) (hi : i ∈ W.retained j) :
    ((F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).2.2.val : ℝ) *
        Real.log 2 ≤
      (F.localSystem j.1).t / 2 * Real.log (1 / (F.localSystem j.1).ε) +
        Real.log (256 * Cn + 7) := by
  have heq := F.prepared_coded_retained_eq_native M G hHbar hξ coding predict h bound hS hn W j
  rw [heq] at hi
  exact countLevel_log_le (F.localSystem j.1) (F.valid j.1) ht hCn _ _ _ _ _ hi

/-! ## The high-count selector -/

/-- **High-count selector.**  If `X ≤ cap` on the support and the mean of `X` is at least
`target + δ` with `target ≥ 0`, the event `target ≤ X` has mass at least `δ / cap`. -/
theorem high_event_mass {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hsum : ∑ ω, p ω = 1) (X : Ω → ℝ) {cap target δ : ℝ} (hcap : 0 < cap)
    (hX : ∀ ω, 0 < p ω → X ω ≤ cap) (htarget : 0 ≤ target)
    (hmean : target + δ ≤ ∑ ω, p ω * X ω) :
    δ / cap ≤ ∑ ω, if target ≤ X ω then p ω else 0 := by
  classical
  set m := ∑ ω, if target ≤ X ω then p ω else 0 with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [hp ω]
  have hbound : ∑ ω, p ω * X ω ≤ cap * m + target * (1 - m) := by
    have hrest : 1 - m = ∑ ω, if target ≤ X ω then 0 else p ω := by
      rw [← hsum, hm, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> ring
    rw [hrest, hm, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    rcases (hp ω).lt_or_eq with hpos | hzero
    · split_ifs with ht
      · nlinarith [hX ω hpos]
      · push Not at ht
        nlinarith
    · rw [← hzero]
      split_ifs <;> simp
  have hle : target + δ ≤ cap * m + target := by nlinarith
  rw [div_le_iff₀ hcap]
  linarith

/-- The selector on an extended law: the event `target ≤ X ω` has `eventMass ≥ δ / cap`. -/
theorem high_eventMass {S : PacketSystem} {k : ℕ} {D : Fin k → Aperture} {Ω : Type*}
    [Fintype Ω] (x : ExtendedLaw S D Ω) (X : Ω → ℝ) {cap target δ : ℝ} (hcap : 0 < cap)
    (hX : ∀ ω, 0 < x.probability ω → X ω ≤ cap) (htarget : 0 ≤ target)
    (hmean : target + δ ≤ ∑ ω, x.probability ω * X ω) :
    δ / cap ≤ x.eventMass (fun ω => target ≤ X ω) := by
  classical
  have h := high_event_mass x.probability x.nonneg x.total X hcap hX htarget hmean
  refine h.trans (le_of_eq ?_)
  unfold ExtendedLaw.eventMass
  apply Finset.sum_congr rfl
  intro ω _
  split_ifs <;> rfl

end Submission.Obl.br3_forced_root_gap_rate_improvement.Chain
