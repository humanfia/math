/- Adapted from: here:o250
Session x0877; original source Submission/Obl/k4_horizontal_wide_interval_return/FieldFromMenus.lean. -/
import Submission.Lib.K4CommonFieldCore.GridCodes
import Submission.Lib.K4CommonFieldCore.WholeStateChoices
import Submission.Lib.K4CommonFieldCore.MeasuredGridField

namespace Submission.Lib.K4CommonFieldCore

open MeasureTheory Set Finset
open scoped ENNReal Classical

/-- Short affine/constant row and column menus produce a common field
on dense original mass. Every choice and success test retains whole old
states; no palette factor or grid-cell count is paid. -/
theorem field_of_local_grid_menus {Ω Q : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (state : SimpleFunc Ω Q)
    (keep : Q → Prop) (r s f g : Q → ℝ)
    (rows cols : ℤ → Finset (Fin 3 → ℝ)) {a B ω ζ M L K e : ℝ}
    (ha : 0 < a) (hB : 0 < B) (hω : 0 < ω) (hωB : ω ≤ B) (hζ : 0 < ζ)
    (hM : 0 < M) (hL : 1 ≤ L) (hK : 1 ≤ K) (he : 0 ≤ e) (hBK : B+ω ≤ K)
    (hmass : ENNReal.ofReal a ≤ μ {p | keep (state p)})
    (hbound : ∀ q, keep q → |r q| ≤ B ∧ |s q| ≤ B)
    (hcap : ∀ i j : ℤ,
      μ {p | keep (state p) ∧ (⌊r (state p)/ω⌋,⌊s (state p)/ω⌋)=(i,j)} ≤
        ENNReal.ofReal (M*ω^2))
    (hrnonempty : ∀ j, (rows j).Nonempty) (hcnonempty : ∀ i, (cols i).Nonempty)
    (hrcard : ∀ j, ((rows j).card : ℝ) ≤ L) (hccard : ∀ i, ((cols i).card : ℝ) ≤ L)
    (hrbound : ∀ j : ℤ, |ω*(j : ℝ)| ≤ B+ω → ∀ u ∈ rows j, ∀ i, |u i| ≤ K)
    (_hcbound : ∀ j : ℤ, |ω*(j : ℝ)| ≤ B+ω → ∀ u ∈ cols j, ∀ i, |u i| ≤ K)
    (hrfit : ∀ q, keep q → ∃ u ∈ rows ⌊s q/ω⌋,
      |f q-(u 0+u 1*(ω*(⌊r q/ω⌋ : ℝ)))| ≤ e ∧ |g q-u 2| ≤ e)
    (hcfit : ∀ q, keep q → ∃ u ∈ cols ⌊r q/ω⌋,
      |f q-(u 0+u 1*(ω*(⌊s q/ω⌋ : ℝ)))| ≤ e ∧ |g q-u 2| ≤ e)
    (hbudget : 2*M^2*(7*B)^3*4*(ζ+ω) ≤ (a/L^2)^3) :
    ∃ (β : Fin 4 → ℝ) (c : ℝ), (∀ i, |β i| ≤ 2*K^2/ζ) ∧ |c| ≤ K ∧
      ENNReal.ofReal ((a/L^2)^3/(2*M^2*(7*B)^4)) ≤ μ {p | keep (state p) ∧
        |f (state p)-bilinearValue β (ω*(⌊r (state p)/ω⌋ : ℝ))
          (ω*(⌊s (state p)/ω⌋ : ℝ))| ≤ 3*e+16*e*K/ζ ∧ |g (state p)-c| ≤ 7*e} := by
  classical
  obtain ⟨F,hF0,hFcard,hFbound,hFcover⟩ := exists_bounded_integer_grid hB hω hωB
  let ix (q : Q) : F := if h : keep q then ⟨⌊r q/ω⌋,hFcover _ (hbound q h).1⟩ else ⟨0,hF0⟩
  let iy (q : Q) : F := if h : keep q then ⟨⌊s q/ω⌋,hFcover _ (hbound q h).2⟩ else ⟨0,hF0⟩
  have hix (q : Q) (hq : keep q) : (ix q).val=⌊r q/ω⌋ := by simp only [ix,dite_eq_left hq]
  have hiy (q : Q) (hq : keep q) : (iy q).val=⌊s q/ω⌋ := by simp only [iy,dite_eq_left hq]
  let x (i : F) : ℝ := ω*(i.val : ℝ)
  let rowOK (q : Q) (u : Fin 3 → ℝ) := |f q-(u 0+u 1*x (ix q))| ≤ e ∧ |g q-u 2| ≤ e
  let colOK (q : Q) (u : Fin 3 → ℝ) := |f q-(u 0+u 1*x (iy q))| ≤ e ∧ |g q-u 2| ≤ e
  have hrCard (j : F) : ((rows j.val).card : ℝ≥0∞) ≤ ENNReal.ofReal L := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hrcard j.val)
  have hcCard (i : F) : ((cols i.val).card : ℝ≥0∞) ≤ ENNReal.ofReal L := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hccard i.val)
  have hrKnown (q : Q) (hq : keep q) : ∃ u ∈ rows (iy q).val, rowOK q u := by
    obtain ⟨u,hu,hfit⟩ := hrfit q hq
    refine ⟨u,?_,?_⟩
    · simpa only [hiy q hq] using hu
    · simpa only [rowOK,x,hix q hq] using hfit
  have hcKnown (q : Q) (hq : keep q) : ∃ u ∈ cols (ix q).val, colOK q u := by
    obtain ⟨u,hu,hfit⟩ := hcfit q hq
    refine ⟨u,?_,?_⟩
    · simpa only [hix q hq] using hu
    · simpa only [colOK,x,hiy q hq] using hfit
  obtain ⟨R,C,good,hR,hC,hloss,hfit⟩ := exists_whole_state_model_choices μ state keep iy ix
    (fun j : F => rows j.val) (fun i : F => cols i.val) rowOK colOK (ENNReal.ofReal L)
    (fun j => hrnonempty j.val) (fun i => hcnonempty i.val) hrCard hcCard hrKnown hcKnown
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hmass' : ENNReal.ofReal (a/L^2) ≤ μ {p | good (state p)} := by
    rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hL0),ENNReal.ofReal_pow hL0.le]
    apply (ENNReal.div_le_iff (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hL0).ne') (by finiteness)).2
    simpa only [mul_comm] using hmass.trans hloss
  let cellMap (q : Q) := (ix q,iy q)
  have hcap' (i j : F) : μ {p | good (state p) ∧ cellMap (state p)=(i,j)} ≤
      ENNReal.ofReal (M*ω^2) := by
    apply le_trans (measure_mono ?_) (hcap i.val j.val)
    intro p hp
    have hk := (hfit (state p) hp.1).1
    refine ⟨hk,?_⟩
    have hh := congrArg (fun z : F × F => (z.1.val,z.2.val)) hp.2
    simpa only [cellMap,hix _ hk,hiy _ hk] using hh
  let G : ℕ := ⌈4*ζ/ω+2⌉₊
  have hnear (j : F) : (univ.filter (fun j' : F => |x j-x j'| < ζ)).card ≤ G := by
    have h := integer_grid_near_card (fun i : F => i.val) Subtype.val_injective hω hζ.le (x j)
    have h' : ((univ.filter (fun j' : F => |x j-x j'| < ζ)).card : ℝ) ≤ 4*ζ/ω+2 := by
      simpa only [x,abs_sub_comm] using h
    exact_mod_cast h'.trans (Nat.le_ceil (4*ζ/ω+2))
  have hGc : (G : ℝ)*ω ≤ 4*(ζ+ω) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*ζ/ω+2)
    calc (G : ℝ)*ω ≤ (4*ζ/ω+2+1)*ω := mul_le_mul_of_nonneg_right hh.le hω.le
      _ = 4*ζ+3*ω := by field_simp; ring
      _ ≤ _ := by linarith
  have hx (i : F) : |x i| ≤ K := (hFbound i.val i.property).trans hBK
  obtain ⟨β,c,hβ,hc,hm⟩ := measured_grid_field μ state good cellMap f g x x
    (fun j => (R j 0,R j 1)) (fun i => (C i 0,C i 1)) (fun j => R j 2) (fun i => C i 2)
    (div_pos ha (sq_pos_of_pos hL0)) hM (by positivity : 0 < 7*B) (by norm_num : (0 : ℝ) ≤ 4)
    hω hζ hK he hmass' hcap' (by simpa only [Fintype.card_coe] using hFcard)
    (by simpa only [Fintype.card_coe] using hFcard) hnear hGc hbudget hx
    (fun j => ⟨hrbound j.val (hFbound j.val j.property) (R j) (hR j) 0,
      hrbound j.val (hFbound j.val j.property) (R j) (hR j) 1⟩)
    (fun j => hrbound j.val (hFbound j.val j.property) (R j) (hR j) 2)
    (fun q hq => (hfit q hq).2.1) (fun q hq => (hfit q hq).2.2)
  refine ⟨β,c,hβ,hc,hm.trans (measure_mono ?_)⟩
  intro p hp
  have hk := (hfit (state p) hp.1).1
  refine ⟨hk,?_⟩
  simpa only [cellMap,x,hix _ hk,hiy _ hk] using hp.2

end Submission.Lib.K4CommonFieldCore
