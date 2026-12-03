import Submission.Lib.WideBandCells
import Submission.Obl.E197__two_common_ranks_null_on_wide_bands.Empirical

open Filter MeasureTheory Set
open scoped Topology ENNReal
open Submission.Lib.RankedDilation Submission.Lib.WideBandCells

namespace Submission.Obl.E197__two_common_ranks_null_on_wide_bands
noncomputable section

private def rowIndex (e : Bool → ℕ → ℕ) (n : ℤ) : Bool × ℕ :=
  (colour e n, Function.invFun (e (colour e n)) n.toNat)

private theorem rowIndex_value {e : Bool → ℕ → ℕ} (he : AvoidingPartition e)
    {n : ℤ} (hn : 0 < n) : (e (rowIndex e n).1 (rowIndex e n).2 : ℤ) = n := by
  classical
  have hpos : n.toNat ∈ Ioi (0:ℕ) := by change 0 < n.toNat; omega
  rw [← he.1.2.2] at hpos
  have hc : n.toNat ∈ range (e (colour e n)) := by
    by_cases h : n.toNat ∈ range (e true)
    · simp [colour, h]
    · simpa [colour, h] using hpos.resolve_right h
  have h := Function.invFun_eq hc
  change (e (colour e n) (Function.invFun _ n.toNat) : ℤ) = n
  rw [h, Int.toNat_of_nonneg hn.le]

private theorem closed_fail {s t : ℝ} (f : ℕ) (v : AddCircle (1:ℝ))
    (W : Bool → Set ℝ) (hW : ∀ c, IsOpen (W c)) :
    IsClosed {u : Entry | u.1.1 ∈ Icc s t ∧ u.1.2 f = v ∧ u.2.2 ∉ W u.2.1} := by
  have hg : {u : Entry | u.2.2 ∈ W u.2.1} =
      ⋃ c : Bool, {u : Entry | u.2.1 = c} ∩ {u : Entry | u.2.2 ∈ W c} := by
    ext u
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h ↦ ⟨_,rfl,h⟩,fun ⟨_, h, hw⟩ ↦ h ▸ hw⟩
  have hopen : IsOpen {u : Entry | u.2.2 ∈ W u.2.1} := by
    rw [hg]
    exact isOpen_iUnion fun c ↦ ((isOpen_discrete ({c} : Set Bool)).preimage
      (continuous_fst.comp continuous_snd)).inter ((hW c).preimage
        (continuous_snd.comp continuous_snd))
  exact (isClosed_Icc.preimage (continuous_fst.comp continuous_fst)).inter
    ((isClosed_eq ((continuous_apply f).comp (continuous_snd.comp continuous_fst))
      continuous_const).inter hopen.isClosed_compl)

/-- The tolerance in the band law is independent of the modulus and of every
fixed offset used to sample the band. -/
theorem rankErrors_of_bandError (e : Bool → ℕ → ℕ) (m : Model)
    (he : AvoidingPartition e) (hm : m.Realizes e) (a b L U : ℝ)
    (hL : 0 < L) (ha : a < L) (hU : L < U) (hb : 4*U < b) (η : ℝ) (hη : 0 < η) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ D : Cells,
      D.BandError m a b θ → D.RankErrors e m.scale L U η := by
  classical
  let θ := η*(U-L)/(4*Real.exp b)
  have hθ : 0 < θ := div_pos (mul_pos hη (sub_pos.mpr hU)) (by positivity)
  let δ := min (min (L-a) (b-4*U)) L / 2
  have hδ : 0 < δ := div_pos (lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)) hL) (by norm_num)
  have hδL : a < L-δ ∧ 0 < L-δ ∧ 4*U+δ < b := by
    dsimp only [δ]
    have h₁ := min_le_left (min (L-a) (b-4*U)) L
    have h₂ := min_le_right (min (L-a) (b-4*U)) L
    constructor
    · linarith [min_le_left (L-a) (b-4*U)]
    constructor
    · linarith
    · linarith [min_le_right (L-a) (b-4*U)]
  refine ⟨θ, hθ, ?_⟩
  intro D herr s hs v
  have hs' : 1 ≤ s ∧ s ≤ 4 := by rcases hs with rfl | rfl | rfl <;> decide
  let M := D.modulus
  have hM : 0 < M := D.positive
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  let z : ZMod M := v
  let coord := m.ordinaryCoordinate (M-1)
  let angle := (((z.val : ℝ) / M : ℝ) : AddCircle (1:ℝ))
  let F : Set Entry := {u | u.1.1 ∈ Icc (L-δ) (4*U+δ) ∧ u.1.2 coord = angle ∧
    u.2.2 ∉ D.window z u.2.1}
  have hF : IsClosed F := closed_fail coord angle _ (D.window_open z)
  have hmass : (m.law : Measure Entry).real F < 2*θ/M := by
    have hle := (measure_mono (s := F) (t := {u : Entry |
        u.1.1 ∈ Ioo a b ∧ u.1.2 coord = angle ∧ u.2.2 ∉ D.window z u.2.1})
      (fun u h ↦ ⟨⟨hδL.1.trans_le h.1.1,h.1.2.trans_lt hδL.2.2⟩,h.2⟩)).trans (herr z)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (div_nonneg hθ.le hM'.le)] at hreal
    exact hreal.trans_lt ((div_lt_div_iff_of_pos_right hM').mpr (by linarith))
  filter_upwards [eventually_affine_window hm.2.1 hm.1 hM (v := v) hs' hL hU hδ,
    eventually_count_samples_lt he hm hF hmass b] with j hgeometry hcount
  let N := m.scale j
  let T := N/M
  let lo := cut L T
  let hi := cut U T
  let n (i : ℤ) := D.form s v i
  let index (i : ℤ) := rowIndex e (n i)
  let K := (Finset.Ico lo hi).filter fun i ↦
    rankAt (e (index i).1) N (index i).2 ∉ D.window z (index i).1
  have hN : 0 < N := hm.1 j
  have hT : 0 < T := div_pos hN hM'
  have hlen : (U-L)*T/2 ≤ ((hi-lo : ℤ) : ℝ) := hgeometry.1
  have hlen' : (0:ℝ) < ((hi-lo : ℤ) : ℝ) := lt_of_lt_of_le
    (by positivity : 0 < (U-L)*T/2) hlen
  have hpoint (i : ℤ) (hi' : i ∈ Finset.Ico lo hi) :
      (sample e m j (index i)).1.1 ∈ Icc (L-δ) (4*U+δ) ∧
      (e (index i).1 (index i).2 : ℤ) = n i := by
    have hx : (n i : ℝ)/N ∈ Icc (L-δ) (4*U+δ) := hgeometry.2 i (Finset.mem_Ico.mp hi')
    have hn : 0 < n i := by
      have hpos := hδL.2.1.trans_le hx.1
      exact_mod_cast (div_pos_iff_of_pos_right hN).mp hpos
    have heq := rowIndex_value he hn
    refine ⟨?_, heq⟩
    have heq' : (e (index i).1 (index i).2 : ℝ) = (n i : ℝ) := by exact_mod_cast heq
    change (e (index i).1 (index i).2 : ℝ)/N ∈ _
    rwa [heq']
  have hinj : Set.InjOn index K := by
    intro x hx y hy heq
    have hx' := (hpoint x (Finset.mem_filter.mp hx).1).2
    have hy' := (hpoint y (Finset.mem_filter.mp hy).1).2
    have hxy : n x = n y := hx'.symm.trans ((congrArg (fun u : Bool × ℕ ↦ (e u.1 u.2 : ℤ)) heq).trans hy')
    change (s * (M:ℤ)) * x + v = (s * (M:ℤ)) * y + v at hxy
    exact mul_left_cancel₀ (mul_ne_zero (by omega) (by exact_mod_cast hM.ne')) (add_right_cancel hxy)
  have hbound := hcount (K.image index) (by
    rintro u hu
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨him, hibin⟩ := Finset.mem_filter.mp hi'
    obtain ⟨hx, hval⟩ := hpoint i him
    have hz : (e (index i).1 (index i).2 : ZMod M) = z := by
      have hcast := congrArg (fun w : ℤ ↦ (w : ZMod M)) hval
      simpa [n, Cells.form, M, z] using hcast
    refine ⟨⟨hx, ?_, hibin⟩, hx.2.trans hδL.2.2.le⟩
    rw [show coord = m.ordinaryCoordinate (M-1) from rfl, sample_residue hm hM j (index i), hz])
  rw [Finset.card_image_of_injOn hinj] at hbound
  suffices hfrac : (K.card : ℝ) / ((hi-lo : ℤ) : ℝ) ≤ η by
    change fraction lo hi _ ≤ η
    unfold fraction Submission.Lib.WideBandCells.intervalCount
    rw [Int.cast_natCast]
    convert hfrac using 3
    congr 1
    ext i
    simp only [K, Finset.mem_filter, Set.mem_ofPred_eq]
    rfl
  apply (div_le_iff₀ hlen').mpr
  have hupper : (K.card : ℝ) < Real.exp b * (2*θ/M)*N :=
    (div_lt_iff₀ hN).mp hbound
  have halg : Real.exp b * (2*θ/M)*N = η*((U-L)*T/2) := by
    dsimp [θ,T]
    field_simp [hM'.ne',(Real.exp_pos b).ne']
    ring
  rw [halg] at hupper
  exact hupper.le.trans (mul_le_mul_of_nonneg_left hlen hη.le)

end
end Submission.Obl.E197__two_common_ranks_null_on_wide_bands
