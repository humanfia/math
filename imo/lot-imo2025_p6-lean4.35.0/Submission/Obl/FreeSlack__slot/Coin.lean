import Submission.Obl.FreeSlack__slot.Count

/-!
# `FreeSlack.slot`: at most one coincident row

A row `r ≠ k` is **coincident** when its cross flag and its own flag are the same cell;
this is the `ε` of the cardinality formula.  Here we prove `ε ≤ 1`.

The engine is the monotonicity of `σ` along the two chains: for a row `r < k` whose black
cell is on `I` (resp. `J`), the black cell of the next row towards `k` is strictly to the
right (resp. left), unless that next row is the free row `r_x`.  Hence a coincident row
below `k` must be `r_x` or `r_x - 1`, and one above `k` must be `r_x` or `r_x + 1`; two of
these candidates cannot both be coincident.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.FreeSlack__slot

open Imo2025P6
open Submission.Lib.FoolingSlots

variable {n : ℕ} [NeZero n]

attribute [local instance] Classical.propDecidable

section Coin

variable {S : Setup n} {k cst : Fin n}

/-- Row `r` is coincident: its cross flag and its own flag are the same cell. -/
def coinRow (σ : Fin n → Fin n) (k cst r : Fin n) : Prop :=
  r ≠ k ∧ (σ r).val ≠ 0 ∧ (σ r).val ≠ n - 1 ∧ ownCell σ cst r = σ (crossRow k r)

/-- The free row is not the cross row. -/
lemma rx_ne {k cst : Fin n} (hkI : (k, cst) ∈ S.I) : S.rx ≠ k := by
  intro h
  have hxB : S.x ∈ S.B := S.hxB
  have hkI' : (k, cst) ∈ S.B := S.I_subset hkI
  have hx_eq : S.x = (k, cst) := by
    refine S.hinjrow S.x hxB (k, cst) hkI' ?_
    show S.x.1 = k
    exact h
  rw [← hx_eq] at hkI
  exact S.not_mem_I_x hkI

/-! ## Monotonicity of `σ` from a row to the next row towards `k` -/

/-- If `r < k` is an `I`-row, the black cell of row `r + 1` is to its right. -/
lemma sigma_lt_crossRow_of_I (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) {r : Fin n} (hr : r.val < k.val) (hrx : r ≠ S.rx)
    (hcrx : crossRow k r ≠ S.rx) (hI : (r, S.sigma r) ∈ S.I) :
    (S.sigma r).val < (S.sigma (crossRow k r)).val := by
  have hst : (S.sigma r).val < cst.val := S.mem_I_imp_of_lt hkI hr hrx hI
  have hcrv : (crossRow k r).val = r.val + 1 := crossRow_of_lt hr
  have hmemB : (crossRow k r, S.sigma (crossRow k r)) ∈ S.B := S.sigma_mem _
  have hnotx : (crossRow k r, S.sigma (crossRow k r)) ≠ S.x := by
    intro e
    exact hcrx (congrArg Prod.fst e)
  rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hmemB hnotx) with hI' | hJ'
  · exact S.chain_mono_I hI hI' (by rw [hcrv]; omega)
  · have hle : (crossRow k r).val ≤ k.val := by rw [hcrv]; omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hgt : cst.val < (S.sigma (crossRow k r)).val := S.mem_J_imp_of_lt hkJ hlt hJ'
      omega
    · have hk : crossRow k r = k := Fin.ext (by omega)
      rw [hk, hσk]
      exact hst

/-- If `r < k` is a `J`-row, the black cell of row `r + 1` is to its left. -/
lemma sigma_crossRow_lt_of_J (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) {r : Fin n} (hr : r.val < k.val) (hrx : r ≠ S.rx)
    (hcrx : crossRow k r ≠ S.rx) (hJ : (r, S.sigma r) ∈ S.J) :
    (S.sigma (crossRow k r)).val < (S.sigma r).val := by
  have hst : cst.val < (S.sigma r).val := S.mem_J_imp_of_lt hkJ hr hJ
  have hcrv : (crossRow k r).val = r.val + 1 := crossRow_of_lt hr
  have hmemB : (crossRow k r, S.sigma (crossRow k r)) ∈ S.B := S.sigma_mem _
  have hnotx : (crossRow k r, S.sigma (crossRow k r)) ≠ S.x := by
    intro e
    exact hcrx (congrArg Prod.fst e)
  rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hmemB hnotx) with hI' | hJ'
  · have hle : (crossRow k r).val ≤ k.val := by rw [hcrv]; omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hlt2 : (S.sigma (crossRow k r)).val < cst.val := S.mem_I_imp_of_lt hkI hlt hcrx hI'
      omega
    · have hk : crossRow k r = k := Fin.ext (by omega)
      rw [hk, hσk]
      exact hst
  · exact S.chain_mono_J hJ hJ' (by rw [hcrv]; omega)

/-- If `r > k` is an `I`-row, the black cell of row `r - 1` is to its left. -/
lemma crossRow_sigma_lt_of_I (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) {r : Fin n} (hr : k.val < r.val) (hrx : r ≠ S.rx)
    (hcrx : crossRow k r ≠ S.rx) (hI : (r, S.sigma r) ∈ S.I) :
    (S.sigma (crossRow k r)).val < (S.sigma r).val := by
  have hst : cst.val < (S.sigma r).val := S.mem_I_imp_of_gt hkI hr hI
  have hcrv : (crossRow k r).val = r.val - 1 := crossRow_of_gt hr
  have htk : k.val ≤ (crossRow k r).val := by rw [hcrv]; omega
  have hmemB : (crossRow k r, S.sigma (crossRow k r)) ∈ S.B := S.sigma_mem _
  have hnotx : (crossRow k r, S.sigma (crossRow k r)) ≠ S.x := by
    intro e
    exact hcrx (congrArg Prod.fst e)
  rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hmemB hnotx) with hI' | hJ'
  · rcases eq_or_lt_of_le htk with heq | hlt
    · have hk : crossRow k r = k := Fin.ext (by omega)
      rw [hk, hσk]
      exact hst
    · exact S.chain_mono_I hI' hI (by rw [hcrv]; omega)
  · rcases eq_or_lt_of_le htk with heq | hlt
    · have hk : crossRow k r = k := Fin.ext (by omega)
      rw [hk, hσk]
      exact hst
    · have hlt2 : (S.sigma (crossRow k r)).val < cst.val := S.mem_J_imp_of_gt hkJ hlt hJ'
      omega

/-- If `r > k` is a `J`-row, the black cell of row `r - 1` is to its right. -/
lemma sigma_lt_crossRow_of_J (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) {r : Fin n} (hr : k.val < r.val) (hrx : r ≠ S.rx)
    (hcrx : crossRow k r ≠ S.rx) (hJ : (r, S.sigma r) ∈ S.J) :
    (S.sigma r).val < (S.sigma (crossRow k r)).val := by
  have hst : (S.sigma r).val < cst.val := S.mem_J_imp_of_gt hkJ hr hJ
  have hcrv : (crossRow k r).val = r.val - 1 := crossRow_of_gt hr
  have htk : k.val ≤ (crossRow k r).val := by rw [hcrv]; omega
  have hmemB : (crossRow k r, S.sigma (crossRow k r)) ∈ S.B := S.sigma_mem _
  have hnotx : (crossRow k r, S.sigma (crossRow k r)) ≠ S.x := by
    intro e
    exact hcrx (congrArg Prod.fst e)
  rcases Finset.mem_union.mp (S.mem_union_of_mem_of_ne hmemB hnotx) with hI' | hJ'
  · rcases eq_or_lt_of_le htk with heq | hlt
    · have hk : crossRow k r = k := Fin.ext (by omega)
      rw [hk, hσk]
      exact hst
    · have hlt2 : cst.val < (S.sigma (crossRow k r)).val := S.mem_I_imp_of_gt hkI hlt hI'
      omega
  · rcases eq_or_lt_of_le htk with heq | hlt
    · have hk : crossRow k r = k := Fin.ext (by omega)
      rw [hk, hσk]
      exact hst
    · exact S.chain_mono_J hJ' hJ (by rw [hcrv]; omega)

/-! ## The candidates for a coincident row -/

/-- A coincident row below `k` is `r_x` or `r_x - 1`. -/
lemma coinRow_lt (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J) (hσk : S.sigma k = cst)
    {r : Fin n} (hc : coinRow S.sigma k cst r) (hr : r.val < k.val) :
    r.val = S.rx.val ∨ r.val + 1 = S.rx.val := by
  obtain ⟨hrk, hr0, hrn, hown⟩ := hc
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hrx : r ≠ S.rx := by intro e; exact h1 (congrArg Fin.val e)
  have hcrx : crossRow k r ≠ S.rx := by
    intro e
    apply h2
    rw [← congrArg Fin.val e, crossRow_of_lt hr]
  have hsne : (S.sigma r).val ≠ cst.val := by
    intro e
    have hse : S.sigma r = cst := Fin.ext e
    rw [← hσk] at hse
    exact hrk (S.sigma_injective hse)
  have hov : (S.sigma (crossRow k r)).val = (ownCell S.sigma cst r).val := by rw [hown]
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · have hv : (ownCell S.sigma cst r).val = (S.sigma r).val - 1 := ownCell_val_of_lt hlt
    have hcross : (S.sigma (crossRow k r)).val = (S.sigma r).val - 1 := by rw [hov, hv]
    have hI : (r, S.sigma r) ∈ S.I := (S.mem_I_iff_of_lt hkI hkJ hr hrx).mpr hlt
    have hmono := sigma_lt_crossRow_of_I hkI hkJ hσk hr hrx hcrx hI
    omega
  · have hv : (ownCell S.sigma cst r).val = (S.sigma r).val + 1 :=
      ownCell_val_of_gt hgt hrn
    have hcross : (S.sigma (crossRow k r)).val = (S.sigma r).val + 1 := by rw [hov, hv]
    have hJ : (r, S.sigma r) ∈ S.J := (S.mem_J_iff_of_lt hkI hkJ hr hrx).mpr hgt
    have hmono := sigma_crossRow_lt_of_J hkI hkJ hσk hr hrx hcrx hJ
    omega

/-- A coincident row above `k` is `r_x` or `r_x + 1`. -/
lemma coinRow_gt (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J) (hσk : S.sigma k = cst)
    {r : Fin n} (hc : coinRow S.sigma k cst r) (hr : k.val < r.val) :
    r.val = S.rx.val ∨ r.val = S.rx.val + 1 := by
  obtain ⟨hrk, hr0, hrn, hown⟩ := hc
  by_contra hcon
  push_neg at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hrx : r ≠ S.rx := by intro e; exact h1 (congrArg Fin.val e)
  have hcrx : crossRow k r ≠ S.rx := by
    intro e
    apply h2
    rw [← congrArg Fin.val e, crossRow_of_gt hr]
    omega
  have hsne : (S.sigma r).val ≠ cst.val := by
    intro e
    have hse : S.sigma r = cst := Fin.ext e
    rw [← hσk] at hse
    exact hrk (S.sigma_injective hse)
  have hov : (S.sigma (crossRow k r)).val = (ownCell S.sigma cst r).val := by rw [hown]
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · have hv : (ownCell S.sigma cst r).val = (S.sigma r).val - 1 := ownCell_val_of_lt hlt
    have hcross : (S.sigma (crossRow k r)).val = (S.sigma r).val - 1 := by rw [hov, hv]
    have hJ : (r, S.sigma r) ∈ S.J := (S.mem_J_iff_of_gt hkI hkJ hr hrx).mpr hlt
    have hmono := sigma_lt_crossRow_of_J hkI hkJ hσk hr hrx hcrx hJ
    omega
  · have hv : (ownCell S.sigma cst r).val = (S.sigma r).val + 1 :=
      ownCell_val_of_gt hgt hrn
    have hcross : (S.sigma (crossRow k r)).val = (S.sigma r).val + 1 := by rw [hov, hv]
    have hI : (r, S.sigma r) ∈ S.I := (S.mem_I_iff_of_gt hkI hkJ hr hrx).mpr hgt
    have hmono := crossRow_sigma_lt_of_I hkI hkJ hσk hr hrx hcrx hI
    omega

/-! ## Two coincident rows cannot be adjacent on the free side -/

/-- `r_x` and `r_x - 1` (with `r_x < k`) are not both coincident. -/
lemma coinRow_not_pair_lt (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) (hrxk : S.rx.val < k.val)
    {a : Fin n} (ha : a.val + 1 = S.rx.val)
    (hca : coinRow S.sigma k cst a) (hcb : coinRow S.sigma k cst S.rx) : False := by
  have hax : a ≠ S.rx := by intro e; rw [e] at ha; omega
  have hak : a.val < k.val := by omega
  have hcra : crossRow k a = S.rx := by
    apply Fin.ext
    rw [crossRow_of_lt hak]
    exact ha
  have hcrv : (crossRow k S.rx).val = S.rx.val + 1 := crossRow_of_lt hrxk
  have hcrx : crossRow k S.rx ≠ S.rx := by
    intro e
    rw [e] at hcrv
    omega
  have hka : (S.sigma a).val ≠ cst.val := by
    intro e
    have hse : S.sigma a = cst := Fin.ext e
    rw [← hσk] at hse
    exact hca.1 (S.sigma_injective hse)
  have hova : ownCell S.sigma cst a = S.sigma S.rx := by rw [hca.2.2.2, hcra]
  have hovb : ownCell S.sigma cst S.rx = S.sigma (crossRow k S.rx) := hcb.2.2.2
  have hvala : (ownCell S.sigma cst a).val = (S.sigma S.rx).val := by rw [hova]
  have hvalb : (ownCell S.sigma cst S.rx).val = (S.sigma (crossRow k S.rx)).val := by
    rw [hovb]
  have hcrk : (crossRow k S.rx).val ≤ k.val := by rw [hcrv]; omega
  have hcrx' : crossRow k S.rx ≠ S.rx := hcrx
  rcases lt_or_gt_of_ne hka with hlt | hgt
  · -- `σ a < cst`: both black cells `a` and `crossRow k r_x` are `I`-rows
    have hv : (ownCell S.sigma cst a).val = (S.sigma a).val - 1 := ownCell_val_of_lt hlt
    have hsx : (S.sigma S.rx).val = (S.sigma a).val - 1 := by rw [← hvala, hv]
    have hsxlt : (S.sigma S.rx).val < cst.val := by omega
    have hvb : (ownCell S.sigma cst S.rx).val = (S.sigma S.rx).val - 1 :=
      ownCell_val_of_lt hsxlt
    have hsc : (S.sigma (crossRow k S.rx)).val = (S.sigma S.rx).val - 1 := by
      rw [← hvalb, hvb]
    have hI : (a, S.sigma a) ∈ S.I := (S.mem_I_iff_of_lt hkI hkJ hak hax).mpr hlt
    have hcI : (crossRow k S.rx, S.sigma (crossRow k S.rx)) ∈ S.I := by
      rcases lt_or_eq_of_le hcrk with hclt | hceq
      · exact (S.mem_I_iff_of_lt hkI hkJ hclt hcrx).mpr (by omega)
      · have hk : crossRow k S.rx = k := Fin.ext (by omega)
        rw [hk, hσk] at hsc
        omega
    have hmono := S.chain_mono_I hI hcI (by rw [hcrv]; omega)
    omega
  · -- `cst < σ a`: both black cells are `J`-rows
    have hv : (ownCell S.sigma cst a).val = (S.sigma a).val + 1 :=
      ownCell_val_of_gt hgt hca.2.2.1
    have hsx : (S.sigma S.rx).val = (S.sigma a).val + 1 := by rw [← hvala, hv]
    have hsxgt : cst.val < (S.sigma S.rx).val := by omega
    have hvb : (ownCell S.sigma cst S.rx).val = (S.sigma S.rx).val + 1 :=
      ownCell_val_of_gt hsxgt hcb.2.2.1
    have hsc : (S.sigma (crossRow k S.rx)).val = (S.sigma S.rx).val + 1 := by
      rw [← hvalb, hvb]
    have hJ : (a, S.sigma a) ∈ S.J := (S.mem_J_iff_of_lt hkI hkJ hak hax).mpr hgt
    have hcJ : (crossRow k S.rx, S.sigma (crossRow k S.rx)) ∈ S.J := by
      rcases lt_or_eq_of_le hcrk with hclt | hceq
      · exact (S.mem_J_iff_of_lt hkI hkJ hclt hcrx).mpr (by omega)
      · have hk : crossRow k S.rx = k := Fin.ext (by omega)
        rw [hk, hσk] at hsc
        omega
    have hmono := S.chain_mono_J hJ hcJ (by rw [hcrv]; omega)
    omega

/-- `r_x` and `r_x + 1` (with `k < r_x`) are not both coincident. -/
lemma coinRow_not_pair_gt (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) (hrxk : k.val < S.rx.val)
    {c : Fin n} (hc : c.val = S.rx.val + 1)
    (hcb : coinRow S.sigma k cst S.rx) (hcc : coinRow S.sigma k cst c) : False := by
  have hcx : c ≠ S.rx := by intro e; rw [e] at hc; omega
  have hck : k.val < c.val := by omega
  have hcrc : crossRow k c = S.rx := by
    apply Fin.ext
    rw [crossRow_of_gt hck]
    omega
  have hcrv : (crossRow k S.rx).val = S.rx.val - 1 := crossRow_of_gt hrxk
  have hcrx : crossRow k S.rx ≠ S.rx := by
    intro e
    rw [e] at hcrv
    omega
  have hkc : (S.sigma c).val ≠ cst.val := by
    intro e
    have hse : S.sigma c = cst := Fin.ext e
    rw [← hσk] at hse
    exact hcc.1 (S.sigma_injective hse)
  have hsk : (S.sigma S.rx).val ≠ cst.val := by
    intro e
    have hse : S.sigma S.rx = cst := Fin.ext e
    rw [← hσk] at hse
    exact hcb.1 (S.sigma_injective hse)
  have hova : ownCell S.sigma cst S.rx = S.sigma (crossRow k S.rx) := hcb.2.2.2
  have hovc : ownCell S.sigma cst c = S.sigma S.rx := by rw [hcc.2.2.2, hcrc]
  have hvala : (ownCell S.sigma cst S.rx).val = (S.sigma (crossRow k S.rx)).val := by
    rw [hova]
  have hvalc : (ownCell S.sigma cst c).val = (S.sigma S.rx).val := by rw [hovc]
  have hcrk : k.val ≤ (crossRow k S.rx).val := by rw [hcrv]; omega
  rcases lt_or_gt_of_ne hsk with hlt | hgt
  · -- `σ r_x < cst`: both black cells are `J`-rows
    have hv : (ownCell S.sigma cst S.rx).val = (S.sigma S.rx).val - 1 :=
      ownCell_val_of_lt hlt
    have hsa : (S.sigma (crossRow k S.rx)).val = (S.sigma S.rx).val - 1 := by
      rw [← hvala, hv]
    have hsc : (S.sigma c).val < cst.val := by
      by_contra hcon
      have hle : cst.val ≤ (S.sigma c).val := by omega
      rcases lt_or_eq_of_le hle with hlt2 | heq
      · have hv2 : (ownCell S.sigma cst c).val = (S.sigma c).val + 1 :=
          ownCell_val_of_gt hlt2 hcc.2.2.1
        rw [hvalc] at hv2
        omega
      · have hce : S.sigma c = cst := Fin.ext (by omega)
        rw [← hσk] at hce
        exact hcc.1 (S.sigma_injective hce)
    have hv2 : (ownCell S.sigma cst c).val = (S.sigma c).val - 1 := ownCell_val_of_lt hsc
    have hscv : (S.sigma S.rx).val = (S.sigma c).val - 1 := by rw [← hvalc, hv2]
    have ha_gt : k.val < (crossRow k S.rx).val := by
      rcases lt_or_eq_of_le hcrk with h | h
      · exact h
      · exfalso
        have hak : crossRow k S.rx = k := Fin.ext (by omega)
        rw [hak, hσk] at hsa
        omega
    have haJ : (crossRow k S.rx, S.sigma (crossRow k S.rx)) ∈ S.J :=
      (S.mem_J_iff_of_gt hkI hkJ ha_gt hcrx).mpr (by omega)
    have hcJ : (c, S.sigma c) ∈ S.J :=
      (S.mem_J_iff_of_gt hkI hkJ hck hcx).mpr hsc
    have hmono := S.chain_mono_J haJ hcJ (by rw [hcrv]; omega)
    omega
  · -- `cst < σ r_x`: both black cells are `I`-rows
    have hv : (ownCell S.sigma cst S.rx).val = (S.sigma S.rx).val + 1 :=
      ownCell_val_of_gt hgt hcb.2.2.1
    have hsa : (S.sigma (crossRow k S.rx)).val = (S.sigma S.rx).val + 1 := by
      rw [← hvala, hv]
    have hsc : cst.val < (S.sigma c).val := by
      by_contra hcon
      have hle : (S.sigma c).val ≤ cst.val := by omega
      rcases lt_or_eq_of_le hle with hlt2 | heq
      · have hv2 : (ownCell S.sigma cst c).val = (S.sigma c).val - 1 :=
          ownCell_val_of_lt hlt2
        rw [hvalc] at hv2
        omega
      · have hce : S.sigma c = cst := Fin.ext (by omega)
        rw [← hσk] at hce
        exact hcc.1 (S.sigma_injective hce)
    have hv2 : (ownCell S.sigma cst c).val = (S.sigma c).val + 1 :=
      ownCell_val_of_gt hsc hcc.2.2.1
    have hscv : (S.sigma S.rx).val = (S.sigma c).val + 1 := by rw [← hvalc, hv2]
    have ha_gt : k.val < (crossRow k S.rx).val := by
      rcases lt_or_eq_of_le hcrk with h | h
      · exact h
      · exfalso
        have hak : crossRow k S.rx = k := Fin.ext (by omega)
        rw [hak, hσk] at hsa
        omega
    have haI : (crossRow k S.rx, S.sigma (crossRow k S.rx)) ∈ S.I :=
      (S.mem_I_iff_of_gt hkI hkJ ha_gt hcrx).mpr (by omega)
    have hcI : (c, S.sigma c) ∈ S.I :=
      (S.mem_I_iff_of_gt hkI hkJ hck hcx).mpr hsc
    have hmono := S.chain_mono_I haI hcI (by rw [hcrv]; omega)
    omega

/-! ## At most one coincident row -/

lemma coinRow_unique (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) (hrxk : S.rx ≠ k) :
    ∀ r r' : Fin n, coinRow S.sigma k cst r → coinRow S.sigma k cst r' → r = r' := by
  intro r r' hr hr'
  by_contra hne
  have hrv : r.val ≠ r'.val := fun h => hne (Fin.ext h)
  have hrk : r ≠ k := hr.1
  have hr'k : r' ≠ k := hr'.1
  have hrvk : r.val ≠ k.val := fun h => hrk (Fin.ext h)
  have hr'vk : r'.val ≠ k.val := fun h => hr'k (Fin.ext h)
  have hrxv : S.rx.val ≠ k.val := fun h => hrxk (Fin.ext h)
  rcases lt_or_gt_of_ne hrvk with hrlt | hrgt
  · rcases lt_or_gt_of_ne hr'vk with hr'lt | hr'gt
    · -- both below `k`
      have c1 := coinRow_lt hkI hkJ hσk hr hrlt
      have c2 := coinRow_lt hkI hkJ hσk hr' hr'lt
      rcases c1 with h1 | h1
      · rcases c2 with h2 | h2
        · omega
        · have hrx : r = S.rx := Fin.ext h1
          rw [hrx] at hr
          exact coinRow_not_pair_lt hkI hkJ hσk (by omega) h2 hr' hr
      · rcases c2 with h2 | h2
        · have hrx : r' = S.rx := Fin.ext h2
          rw [hrx] at hr'
          exact coinRow_not_pair_lt hkI hkJ hσk (by omega) h1 hr hr'
        · omega
    · -- `r` below `k`, `r'` above `k`
      have c1 := coinRow_lt hkI hkJ hσk hr hrlt
      have c2 := coinRow_gt hkI hkJ hσk hr' hr'gt
      rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> omega
  · rcases lt_or_gt_of_ne hr'vk with hr'lt | hr'gt
    · -- `r` above `k`, `r'` below `k`
      have c1 := coinRow_gt hkI hkJ hσk hr hrgt
      have c2 := coinRow_lt hkI hkJ hσk hr' hr'lt
      rcases c1 with h1 | h1 <;> rcases c2 with h2 | h2 <;> omega
    · -- both above `k`
      have c1 := coinRow_gt hkI hkJ hσk hr hrgt
      have c2 := coinRow_gt hkI hkJ hσk hr' hr'gt
      rcases c1 with h1 | h1
      · rcases c2 with h2 | h2
        · omega
        · have hrx : r = S.rx := Fin.ext h1
          rw [hrx] at hr
          exact coinRow_not_pair_gt hkI hkJ hσk (by omega) h2 hr hr'
      · rcases c2 with h2 | h2
        · have hrx : r' = S.rx := Fin.ext h2
          rw [hrx] at hr'
          exact coinRow_not_pair_gt hkI hkJ hσk (by omega) h1 hr' hr
        · omega

/-- **At most one row is coincident.** -/
lemma coinRow_filter_card_le_one (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J)
    (hσk : S.sigma k = cst) (hrxk : S.rx ≠ k) :
    (Finset.univ.filter (coinRow S.sigma k cst)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro r hr r' hr'
  exact coinRow_unique hkI hkJ hσk hrxk r r' (Finset.mem_filter.mp hr).2
    (Finset.mem_filter.mp hr').2

/-! ## The intersection of the cross and own flags -/

/-- The cells that are both a cross flag and an own flag are the coincident rows. -/
lemma inter_eq_image :
    crossSet S.sigma k ∩ ownSet S.sigma k cst
      = (Finset.univ.filter (coinRow S.sigma k cst)).image
          (fun r => crossFlag S.sigma k r) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz
    have hzA' : z ∈ crossFlags S.sigma k := hzA
    obtain ⟨r, hrerase, hrz⟩ := Finset.mem_image.mp hzA'
    obtain ⟨hrk, -⟩ := Finset.mem_erase.mp hrerase
    obtain ⟨r', hrf, hrz'⟩ := Finset.mem_image.mp hzB
    obtain ⟨hrerase', hvalid⟩ := Finset.mem_filter.mp hrf
    obtain ⟨hr'k, -⟩ := Finset.mem_erase.mp hrerase'
    have hz1 : z.1 = r := (congrArg Prod.fst hrz).symm
    have hz1' : z.1 = r' := (congrArg Prod.fst hrz').symm
    have hrr : r = r' := by rw [← hz1, hz1']
    subst hrr
    have hz2 : z.2 = S.sigma (crossRow k r) := (congrArg Prod.snd hrz).symm
    have hz2' : z.2 = ownCell S.sigma cst r := (congrArg Prod.snd hrz').symm
    have hcoin : coinRow S.sigma k cst r := by
      refine ⟨hrk, hvalid.1, hvalid.2, ?_⟩
      rw [← hz2', hz2]
    exact Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoin⟩, hrz⟩
  · intro hz
    obtain ⟨r, hrf, hrz⟩ := Finset.mem_image.mp hz
    have hcoin : coinRow S.sigma k cst r := (Finset.mem_filter.mp hrf).2
    obtain ⟨hrk, hr0, hrn, hown⟩ := hcoin
    have hzA : z ∈ crossSet S.sigma k := by
      show z ∈ crossFlags S.sigma k
      exact Finset.mem_image.mpr
        ⟨r, Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ _⟩, hrz⟩
    have hzB : z ∈ ownSet S.sigma k cst := by
      refine Finset.mem_image.mpr ⟨r, ?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ _⟩, ⟨hr0, hrn⟩⟩
      · rw [← hrz]
        exact Prod.ext rfl hown
    exact Finset.mem_inter.mpr ⟨hzA, hzB⟩

/-- The number of cells that are both a cross flag and an own flag is the number of
coincident rows. -/
lemma inter_card_eq :
    (crossSet S.sigma k ∩ ownSet S.sigma k cst).card
      = (Finset.univ.filter (coinRow S.sigma k cst)).card := by
  rw [inter_eq_image]
  rw [Finset.card_image_of_injOn]
  intro r _ r' _ h
  exact (Prod.ext_iff.mp h).1

end Coin

end Submission.Obl.FreeSlack__slot
