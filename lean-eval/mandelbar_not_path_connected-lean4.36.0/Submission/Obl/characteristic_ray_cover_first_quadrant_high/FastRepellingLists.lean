import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-! The list traversals of `FastRepelling` read as the `Fin`-indexed statements of
`IntegerCertificateData`.  The arithmetic soundness of a single cell is a hypothesis here
(`CellSound`, ...), so these lemmas are pure list bookkeeping. -/

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling

open IntegerCertificateData

/-! ### Rotation -/

theorem length_rot {α : Type} (l : List α) : (rot l).length = l.length := by
  cases l with
  | nil => rfl
  | cons a l => simp [rot]

theorem getD_rot {α : Type} (l : List α) (d : α) {j : ℕ} (hj : j < l.length) :
    (rot l).getD j d = l.getD ((j + 1) % l.length) d := by
  cases l with
  | nil => simp at hj
  | cons a l =>
    simp only [rot, List.length_cons] at hj ⊢
    rcases Nat.lt_or_ge j l.length with h | h
    · rw [Nat.mod_eq_of_lt (by omega), List.getD_cons_succ, List.getD_append _ _ _ _ h]
    · have hjl : j = l.length := by omega
      subst hjl
      rw [Nat.mod_self, List.getD_cons_zero, List.getD_append_right _ _ _ _ (le_refl _),
        Nat.sub_self, List.getD_cons_zero]

/-! ### One row -/

theorem rowB_spec {P : NDisk} : ∀ {B A T : List RowCell}, rowB P B A T = true →
    B.length = A.length ∧ T.length = A.length ∧
    ∀ j, j < A.length →
      cellB P (A.getD j dcell).q (B.getD j dcell).c (B.getD j dcell).f (T.getD j dcell).f
        (A.getD j dcell).c (A.getD j dcell).f = true
  | [], [], [], _ => by simp
  | b :: bs, a :: as, t :: ts, h => by
    simp only [rowB, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := rowB_spec h.2
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [List.getD_cons_zero] using h.1
    | succ j =>
      simp only [List.getD_cons_succ]
      exact h3 j (by simpa using hj)
  | [], [], _ :: _, h => by simp [rowB] at h
  | [], _ :: _, _, h => by simp [rowB] at h
  | _ :: _, [], _, h => by simp [rowB] at h
  | _ :: _, _ :: _, [], h => by simp [rowB] at h

/-! ### All rows of a step -/

theorem rowsB_spec {P : NDisk} {lastTop : List RowCell} :
    ∀ {PR R tops : List (List RowCell)}, rowsB P lastTop PR R tops = true →
    PR.length = R.length ∧
    ∀ i, i < R.length →
      rowB P (rot (PR.getD i [])) (R.getD i []) ((tops.drop i).headD lastTop) = true
  | [], [], _, _ => by simp
  | pr :: prs, r :: rs, tops, h => by
    simp only [rowsB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := rowsB_spec h.2
    refine ⟨by simp [h1], ?_⟩
    intro i hi
    cases i with
    | zero => simpa only [List.getD_cons_zero, List.drop_zero] using h.1
    | succ i =>
      simp only [List.getD_cons_succ]
      have hd : List.drop (i + 1) tops = List.drop i tops.tail := by cases tops <;> simp
      rw [hd]
      exact h2 i (by simpa using hi)
  | [], _ :: _, _, h => by simp [rowsB] at h
  | _ :: _, [], _, h => by simp [rowsB] at h

/-! ### Steps -/

/-- The arithmetic soundness of one cell (proved in `FastRepellingArith`). -/
def CellSound : Prop := ∀ (P : NDisk) (q : NSum) (p e t c f : NDisk), cellB P q p e t c f = true →
  IntegerSumCheck.Valid P.toInt q.toInt p.toInt e.toInt t.toInt c.toInt f.toInt

/-- `k + 1` rows of ten cells. -/
def Shape (k : ℕ) (rows : List (List RowCell)) : Prop :=
  rows.length = k + 1 ∧ ∀ i, i < k + 1 → (rows.getD i []).length = 10

theorem headD_drop {α : Type} : ∀ (l : List α) (n : ℕ) (d : α), (l.drop n).headD d = l.getD n d
  | [], _, _ => by simp
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, d => by simp

theorem getD_eq_of_lt {α : Type} : ∀ (l : List α) (n : ℕ) (d d' : α), n < l.length →
    l.getD n d = l.getD n d'
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, _ => rfl
  | _ :: l, n + 1, d, d', h => by
    simp only [List.getD_cons_succ]
    exact getD_eq_of_lt l n d d' (by simpa using h)

theorem stepB_spec (hcell : CellSound) {P : NDisk} {k : ℕ} {prev cur : List (List RowCell)}
    (hprev : Shape k prev) (h : stepB P prev cur = true) :
    Shape k cur ∧ IntegerCompactCheck P.toInt (rowsDisks k prev) (rowsEnds k prev)
      (rowsDisks k cur) (rowsEnds k cur) (rowsChecks k cur) := by
  unfold stepB at h
  obtain ⟨hlen, hrows⟩ := rowsB_spec h
  have hcurlen : cur.length = k + 1 := hlen ▸ hprev.1
  have hrow : ∀ i, i < k + 1 →
      (rot (prev.getD i [])).length = (cur.getD i []).length ∧
      ((cur.tail.drop i).headD (prev.headD [])).length = (cur.getD i []).length ∧
      ∀ j, j < (cur.getD i []).length →
        cellB P ((cur.getD i []).getD j dcell).q ((rot (prev.getD i [])).getD j dcell).c
          ((rot (prev.getD i [])).getD j dcell).f
          (((cur.tail.drop i).headD (prev.headD [])).getD j dcell).f
          ((cur.getD i []).getD j dcell).c ((cur.getD i []).getD j dcell).f = true :=
    fun i hi => rowB_spec (hrows i (by omega))
  have hcur10 : ∀ i, i < k + 1 → (cur.getD i []).length = 10 := by
    intro i hi
    rw [← (hrow i hi).1, length_rot, hprev.2 i hi]
  refine ⟨⟨hcurlen, hcur10⟩, ?_⟩
  intro i j
  obtain ⟨_, _, hc⟩ := hrow i.val i.isLt
  have hj : j.val < (cur.getD i.val []).length := by rw [hcur10 i.val i.isLt]; exact j.isLt
  have hv := hcell _ _ _ _ _ _ _ (hc j.val hj)
  have hprev10 := hprev.2 i.val i.isLt
  rw [getD_rot _ _ (by rw [hprev10]; exact j.isLt), hprev10] at hv
  have htop : ((cur.tail.drop i.val).headD (prev.headD [])).getD j.val dcell =
      if i.val + 1 < k + 1 then cellAt cur (i.val + 1) j.val else cellAt prev 0 j.val := by
    have hd : cur.tail.drop i.val = cur.drop (i.val + 1) := by
      rw [List.drop_tail]
    rw [hd, headD_drop]
    split_ifs with hik
    · unfold cellAt
      rw [getD_eq_of_lt _ _ _ [] (by omega)]
    · have : cur.length ≤ i.val + 1 := by omega
      rw [List.getD_eq_default _ _ this]
      unfold cellAt
      rw [List.headD_eq_getD]
  rw [htop] at hv
  unfold integerCompactTop
  by_cases hik : i.val + 1 < k + 1
  · rw [if_pos hik] at hv
    rw [dif_pos hik]
    exact hv
  · rw [if_neg hik] at hv
    rw [dif_neg hik]
    exact hv

/-- The trace of the compact steps, from the first rows `prev`. -/
theorem stepsB_spec (hcell : CellSound) {P : NDisk} {k : ℕ} :
    ∀ {prev : List (List RowCell)} {ss : List (List (List RowCell))}, Shape k prev →
    stepsB P prev ss = true →
    IntegerCompactTrace P.toInt (rowsDisks k prev) (rowsEnds k prev) (ss.map (toStep k)) ∧
      Shape k (lastRows prev ss)
  | _, [], hprev, _ => ⟨IntegerCompactTrace.nil, hprev⟩
  | prev, s :: ss, hprev, h => by
    simp only [stepsB, Bool.and_eq_true] at h
    obtain ⟨hs, hcheck⟩ := stepB_spec hcell hprev h.1
    obtain ⟨htrace, hlast⟩ := stepsB_spec hcell hs h.2
    exact ⟨IntegerCompactTrace.step (s := toStep k s) hcheck htrace, hlast⟩

theorem lastD_map {k : ℕ} (prev : List (List RowCell)) (ss : List (List (List RowCell))) :
    integerCompactLastD (rowsDisks k prev) (ss.map (toStep k)) = rowsDisks k (lastRows prev ss) := by
  induction ss generalizing prev with
  | nil => simp only [List.map_nil, integerCompactLastD, lastRows]
  | cons s ss ih =>
    simp only [List.map_cons, integerCompactLastD, lastRows]
    exact ih s

/-! ### The final checks -/

/-- The arithmetic soundness of one inside cell (proved in `FastRepellingArith`). -/
def InsideSound : Prop := ∀ (a c : NDisk),
  (Nat.blt a.r c.r && Nat.blt (dsq a c) (sq (Nat.sub c.r a.r))) = true →
  0 < c.toInt.radius - a.toInt.radius ∧ a.toInt.distSq c.toInt < (c.toInt.radius - a.toInt.radius) ^ 2

/-- The arithmetic soundness of one sphere cell (proved in `FastRepellingArith`). -/
def SphereSound : Prop := ∀ (P : NDisk) (q : NSphere) (D E : NDisk), sphereCellB P q D E = true →
  IntegerSphereCheck.Valid P.toInt D.toInt E.toInt q.toInt

theorem insideRowB_spec : ∀ {r : List RowCell} {cyc : List NDisk}, insideRowB r cyc = true →
    r.length = cyc.length ∧ ∀ j, j < r.length →
      (Nat.blt (r.getD j dcell).c.r (cyc.getD j ddisk).r &&
        Nat.blt (dsq (r.getD j dcell).c (cyc.getD j ddisk))
          (sq (Nat.sub (cyc.getD j ddisk).r (r.getD j dcell).c.r))) = true
  | [], [], _ => by simp
  | a :: as, c :: cs, h => by
    simp only [insideRowB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := insideRowB_spec h.2
    refine ⟨by simp [h1], ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [List.getD_cons_zero, Bool.and_eq_true] using h.1
    | succ j =>
      simp only [List.getD_cons_succ]
      exact h2 j (by simpa using hj)
  | [], _ :: _, h => by simp [insideRowB] at h
  | _ :: _, [], h => by simp [insideRowB] at h

theorem insideB_spec {cyc : List NDisk} : ∀ {rows : List (List RowCell)}, insideB cyc rows = true →
    ∀ i, i < rows.length → insideRowB (rows.getD i []) cyc = true
  | [], _ => by simp
  | r :: rs, h => by
    simp only [insideB, Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i =>
      simp only [List.getD_cons_succ]
      exact insideB_spec h.2 i (by simpa using hi)

theorem inside_of_insideB (hin : InsideSound) {k : ℕ} {rows : List (List RowCell)}
    {cyc : List NDisk} (hs : Shape k rows) (h : insideB cyc rows = true) :
    IntegerCompactInside (rowsDisks k rows) (cycDisks cyc) ∧ cyc.length = 10 := by
  have h0 := insideRowB_spec (insideB_spec h 0 (by rw [hs.1]; omega))
  have hcyc : cyc.length = 10 := by rw [← h0.1, hs.2 0 (by omega)]
  refine ⟨?_, hcyc⟩
  intro i j
  have hr := insideRowB_spec (insideB_spec h i.val (by rw [hs.1]; exact i.isLt))
  have hj : j.val < (rows.getD i.val []).length := by rw [hs.2 i.val i.isLt]; exact j.isLt
  exact hin _ _ (hr.2 j.val hj)

theorem sphereB_spec {P : NDisk} : ∀ {qs : List NSphere} {ds es : List NDisk},
    sphereB P qs ds es = true → qs.length = ds.length ∧ es.length = ds.length ∧
    ∀ j, j < ds.length → sphereCellB P (qs.getD j dsph) (ds.getD j ddisk) (es.getD j ddisk) = true
  | [], [], [], _ => by simp
  | q :: qs, d :: ds, e :: es, h => by
    simp only [sphereB, Bool.and_eq_true] at h
    obtain ⟨h1, h2, h3⟩ := sphereB_spec h.2
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    cases j with
    | zero => simpa only [List.getD_cons_zero] using h.1
    | succ j =>
      simp only [List.getD_cons_succ]
      exact h3 j (by simpa using hj)
  | [], [], _ :: _, h => by simp [sphereB] at h
  | [], _ :: _, _, h => by simp [sphereB] at h
  | _ :: _, [], _, h => by simp [sphereB] at h
  | _ :: _, _ :: _, [], h => by simp [sphereB] at h

theorem sphere_of_sphereB (hsp : SphereSound) {P : NDisk} {sph : List NSphere} {cyc : List NDisk}
    (hcyc : cyc.length = 10) (h : sphereB P sph cyc (rot cyc) = true) :
    IntegerCycleSphereCheck P.toInt (cycDisks cyc) (sphChecks sph) ∧ sph.length = 10 := by
  obtain ⟨h1, _, h3⟩ := sphereB_spec h
  refine ⟨?_, by rw [h1, hcyc]⟩
  intro j
  have hj : j.val < cyc.length := by rw [hcyc]; exact j.isLt
  have hv := hsp _ _ _ _ (h3 j.val hj)
  rw [getD_rot _ _ hj, hcyc] at hv
  exact hv

theorem repLeB_spec : ∀ {qs : List NSphere} {ds : List NDisk}, repLeB qs ds = true →
    qs.length = ds.length ∧ ∀ j, j < ds.length → (ds.getD j ddisk).r ≤ (qs.getD j dsph).lower
  | [], [], _ => by simp
  | q :: qs, d :: ds, h => by
    simp only [repLeB, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := repLeB_spec h.2
    refine ⟨by simp [h1], ?_⟩
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      simp only [List.getD_cons_succ]
      exact h2 j (by simpa using hj)
  | [], _ :: _, h => by simp [repLeB] at h
  | _ :: _, [], h => by simp [repLeB] at h

theorem repProd_cast : ∀ (n : ℕ) (qs : List NSphere) (ds : List NDisk), qs.length = n → ds.length = n →
    (∀ j, j < n → (ds.getD j ddisk).r ≤ (qs.getD j dsph).lower) →
    ((repProd qs ds : ℕ) : ℤ) =
      ∏ j : Fin n, (((qs.getD j dsph).lower : ℤ) - ((ds.getD j ddisk).r : ℤ))
  | 0, [], [], _, _, _ => by simp [repProd]
  | n + 1, q :: qs, d :: ds, hq, hd, hle => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hq hd
    rw [Fin.prod_univ_succ]
    simp only [repProd, Nat.mul_eq, Fin.val_zero, List.getD_cons_zero, Fin.val_succ,
      List.getD_cons_succ]
    have h0 := hle 0 (by omega)
    simp only [List.getD_cons_zero] at h0
    push_cast [Nat.sub_eq, h0]
    rw [repProd_cast n qs ds hq hd (fun j hj => by simpa using hle (j + 1) (by omega))]

theorem repelling_of_repB {sph : List NSphere} {cyc : List NDisk} (hcyc : cyc.length = 10)
    (h : repB sph cyc = true) : IntegerRepellingCheck (cycDisks cyc) (sphChecks sph) := by
  simp only [repB, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨hle, hlt⟩ := h
  obtain ⟨hlen, hle⟩ := repLeB_spec hle
  rw [hcyc] at hlen hle
  refine ⟨fun j => ?_, ?_⟩
  · have := hle j.val j.isLt
    simp only [cycDisks, sphChecks, NDisk.toInt, NSphere.toInt]
    omega
  · have hcast := repProd_cast 10 sph cyc hlen hcyc hle
    have hS : (S10 : ℤ) = integerRayScale ^ 10 := by
      simp only [S10, integerRayScale]; norm_num
    simp only [cycDisks, sphChecks, NDisk.toInt, NSphere.toInt]
    rw [← hcast, ← hS]
    exact_mod_cast hlt

/-! ### The initial rows have the right shape -/

theorem initRows_shape (k : ℕ) : Shape k (initRows k) := by
  refine ⟨by simp [initRows], fun i hi => ?_⟩
  simp only [initRows]
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [initRow, uxPos, uyPos, uxAbs, uyAbs]

/-! ### The whole certificate, from the cell soundness and the initial rows -/

theorem repelling_of_caseB_of (hcell : CellSound) (hin : InsideSound) (hsp : SphereSound)
    (hinitD : ∀ k, k ≤ 15 → rowsDisks k (initRows k) = integerCompactDisks_0 k)
    (hinitE : ∀ k, k ≤ 15 → rowsEnds k (initRows k) = integerCompactEndpoints_0 k)
    {P : IntegerRayDisk} (c : FastCase) (h : caseB P c = true) : RepellingCertificate P := by
  simp only [caseB, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hP, hk2⟩, hk15⟩, hsteps⟩, hin'⟩, hsph⟩, hrep⟩ := h
  subst hP
  obtain ⟨htrace, hlast⟩ := stepsB_spec hcell (initRows_shape c.k) hsteps
  rw [hinitD c.k hk15, hinitE c.k hk15] at htrace
  obtain ⟨hinside, hcyc⟩ := inside_of_insideB hin hlast hin'
  obtain ⟨hsphere, _⟩ := sphere_of_sphereB hsp hcyc hsph
  refine repellingCertificate_of_trace (k := c.k) hk2 (c.steps.map (toStep c.k)) htrace ?_ hsphere
    (repelling_of_repB hcyc hrep)
  rw [← hinitD c.k hk15, lastD_map]
  exact hinside

theorem repelling_of_checked_of (hcell : CellSound) (hin : InsideSound) (hsp : SphereSound)
    (hinitD : ∀ k, k ≤ 15 → rowsDisks k (initRows k) = integerCompactDisks_0 k)
    (hinitE : ∀ k, k ≤ 15 → rowsEnds k (initRows k) = integerCompactEndpoints_0 k)
    {P : IntegerRayDisk} (h : Checked P) : RepellingCertificate P := by
  obtain ⟨c, hc⟩ := h
  exact repelling_of_caseB_of hcell hin hsp hinitD hinitE c hc

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.FastRepelling
