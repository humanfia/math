import Submission.Obl.br3_packet_preliminary_rate.Cover
import Submission.Obl.br3_packet_preliminary_rate.Smallness
import Submission.Obl.br3_packet_preliminary_rate.CandidateComparison
import Submission.Obl.br3_packet_preliminary_rate.ScoreSplitBounds
import Submission.Obl.br3_packet_preliminary_rate.ScoreBounds
import Submission.Obl.br3_packet_preliminary_rate.RootSystem
import Submission.Obl.br3_packet_preliminary_rate.Frozen

/-!
# The preliminary packet growth rate `1`

For a class of bounds `B`, `ν > 0` and a system of the class at fine precision, split an
endpoint law by the output floor `m_O ≥ θ Σ |co|²`, `θ = ε^(4 H₁ + 2)` (cost `(3/2) log 2`):

* below the floor, the score is at most `K ℓ` (site count, norm option);
* above the floor, the coarse mass bound (Bessel per box, mixed-decay tails), the counts of
  time boxes and of contributor cells, and the cover tags give, through the weighted
  contributor comparison, a score at most `K ℓ + log 2^(n_t) + c ≤ K ℓ + t ℓ + log 2 + c`.

At fine precision the constants are below `ν t ℓ`.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open Score

section Tables

variable {O D T : Type*} [Fintype O] [Fintype D] [DecidableEq T]

theorem tagTable_nonneg' {p : O → D → ℝ} (hp : ∀ o d, 0 ≤ p o d) (tag : O → D → T) (t : T)
    (o : O) (d : D) : 0 ≤ tagTable p tag t o d := by
  unfold tagTable
  split_ifs
  · exact div_nonneg (hp o d) (tagMass_nonneg hp t)
  · exact le_rfl

theorem tagTable_pos' {p : O → D → ℝ} (hp : ∀ o d, 0 ≤ p o d) {tag : O → D → T} {t : T}
    {o : O} {d : D} (h : 0 < tagTable p tag t o d) : tag o d = t ∧ 0 < p o d := by
  unfold tagTable at h
  split_ifs at h with htag
  · refine ⟨htag, ?_⟩
    rcases (hp o d).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div] at h
      exact absurd h (lt_irrefl 0)
    · exact hpos
  · exact absurd h (lt_irrefl 0)

theorem sum_tagTable' {p : O → D → ℝ} {tag : O → D → T} {t : T}
    (ht : 0 < tagMass p tag t) : ∑ o, ∑ d, tagTable p tag t o d = 1 := by
  have : ∀ o d, tagTable p tag t o d = (if tag o d = t then p o d else 0) / tagMass p tag t := by
    intro o d
    unfold tagTable
    split_ifs <;> simp
  simp_rw [this, ← Finset.sum_div]
  rw [div_eq_one_iff_eq ht.ne']
  rfl

end Tables

namespace PacketSystem

variable {S : PacketSystem} {B : ClassBounds}

/-- A conditional table of an endpoint law is an endpoint law. -/
theorem endpointLaw_tagTable {k : ℕ} {π : Fin S.m → Fin k → ℝ} {D : Fin k → Aperture}
    (hπ : S.EndpointLaw π D) {T : Type*} [DecidableEq T] (tag : Fin S.m → Fin k → T) {t : T}
    (ht : 0 < tagMass π tag t) : S.EndpointLaw (tagTable π tag t) D :=
  ⟨tagTable_nonneg' hπ.1 tag t, sum_tagTable' ht,
    fun O j h => hπ.2.2 O j (tagTable_pos' hπ.1 h).2⟩

/-- A system with a positive mass has a nonzero coefficient. -/
theorem energy_pos_of_mass_pos {O : Fin S.m} (h : 0 < S.mass O) :
    0 < ∑ i, ‖S.co i‖ ^ 2 := by
  rcases (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖S.co i‖)).eq_or_lt
    with h0 | hpos
  · exfalso
    have hco : ∀ i, S.co i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i (_ : i ∈ Finset.univ) => sq_nonneg ‖S.co i‖)).mp h0.symm i (Finset.mem_univ i)
      simpa using this
    have hin : S.input = fun _ => 0 := by
      funext v
      simp [input, synth, hco]
    have : S.mass O = 0 := by
      simp [mass, pairing, hin]
    linarith
  · exact hpos

theorem apWeight_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {b a : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    apWeight γ b a ≤ 2 * a := by
  unfold apWeight
  nlinarith

end PacketSystem

open PacketSystem in
/-- **Preliminary packet growth** (paper, Proposition 9.6, for coefficient root scores):
every valid class has the growth rate `1`. -/
theorem prelimGrowth : ∀ γ : ℝ, 0 < γ → γ < 1 → PacketGrowth γ 1 := by
  classical
  intro γ hγ hγ1 B hB ν hν
  have htlo : 0 < B.tlo := hB.2.1
  have hHlo : 0 < B.Hlo := lt_of_lt_of_le hB.2.1 hB.2.2.1
  have hR1 : 1 ≤ B.R := hB.2.2.2.2.1
  -- constants of the class
  set r : ℝ := 2 * B.R + 1 with hr
  have hr0 : 0 ≤ r := by linarith
  set A₀ : ℝ := 4 * B.Hhi + 2 with hA₀
  set K : ℕ := ⌈(2 * B.Hhi + A₀ + 1) / B.tlo⌉₊ with hKdef
  have hK : 2 * B.Hhi + A₀ + 1 ≤ B.tlo * (K + 1) := by
    have h1 : (2 * B.Hhi + A₀ + 1) / B.tlo ≤ K := Nat.le_ceil _
    rw [div_le_iff₀ htlo] at h1
    nlinarith
  obtain ⟨Cm, C', hCm, hC', hmass⟩ := exists_coarse_mass_bound B hB K
  set Bm : ℝ := max Cm 1 with hBm
  have hBm1 : 1 ≤ Bm := le_max_right _ _
  set Lr : ℝ := (2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2 with hLr
  have hLr1 : 1 ≤ Lr := by
    have h1 : 1 ≤ (2 * r + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (2 * (r + 2) + 1) ^ 2 := by nlinarith
    nlinarith
  set L : ℕ := ⌊Lr⌋₊ with hL
  have hL1 : 1 ≤ L := Nat.le_floor (by exact_mod_cast hLr1)
  set M : ℕ := ⌈2 * r + 7⌉₊ with hM
  have hM' : 2 * r + 7 ≤ M := Nat.le_ceil _
  set L' : ℕ := Fintype.card (Tag4 M) with hL'
  have hL'1 : 1 ≤ L' := Fintype.card_pos
  set c : ℝ := Real.log 2 + (3 / 2) * Real.log L + (1 / 2) * Real.log L' +
    (3 / 2) * Real.log Bm with hc
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL1)
    have h3 : 0 ≤ Real.log (L' : ℝ) := Real.log_nonneg (by exact_mod_cast hL'1)
    have h4 : 0 ≤ Real.log Bm := Real.log_nonneg hBm1
    positivity
  set ℓ₀ : ℝ := max (max (Real.log 2 / B.Hlo) (Real.log (4 * (C' * (B.J * (10 * B.R) ^ 4)) + 1)))
    (max ((1 / 2) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4))
      ((c + (3 / 2) * Real.log 2) / (ν * B.tlo))) with hℓ₀
  refine ⟨Real.exp (-ℓ₀), Real.exp_pos _, ?_⟩
  intro S hS hε K' hK' k π D hπ
  -- precision facts
  have hℓ0 := ell_pos hS
  have hℓ : ℓ₀ < S.ℓ := by
    have h1 : Real.log S.ε < -ℓ₀ := by
      rw [← Real.log_exp (-ℓ₀)]
      exact Real.log_lt_log hS.1 hε
    rw [log_eps_eq hS] at h1
    linarith
  have hℓ1 : Real.log 2 / B.Hlo < S.ℓ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hℓ
  have hℓ2 : Real.log (4 * (C' * (B.J * (10 * B.R) ^ 4)) + 1) ≤ S.ℓ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ.le
  have hℓ3 : (1 / 2 : ℝ) * Real.log (2 * 180 ^ 2 * B.J * B.R ^ 4) ≤ S.ℓ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ.le
  have hℓ4 : (c + (3 / 2) * Real.log 2) / (ν * B.tlo) < S.ℓ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hℓ
  have ht0 := t_nonneg hB hS
  have hHP0 : 0 ≤ S.HP := ht0.trans hS.2.2.2.2.2.2.1
  have hlam : 2 ≤ S.lam := by
    have h2 : Real.log 2 < B.Hlo * S.ℓ := by
      rw [div_lt_iff₀ hHlo] at hℓ1; linarith
    have h3 : B.Hlo * S.ℓ ≤ S.HP * S.ℓ := mul_le_mul_of_nonneg_right hS.2.2.2.1 hℓ0.le
    have h4 : Real.log 2 ≤ Real.log S.lam := by rw [log_lam_eq hS]; linarith
    exact (Real.log_le_log_iff (by norm_num) (lam_pos hS)).mp h4
  -- a positive entry
  obtain ⟨O₀, j₀, hπ₀⟩ : ∃ O j, 0 < π O j := by
    by_contra h
    push Not at h
    have : ∑ O, ∑ j, π O j ≤ 0 :=
      Finset.sum_nonpos fun O _ => Finset.sum_nonpos fun j _ => h O j
    linarith [hπ.2.1]
  have hm0 : 0 < S.m := O₀.pos
  set E : ℝ := ∑ i, ‖S.co i‖ ^ 2 with hE
  have hE0 : 0 < E := energy_pos_of_mass_pos (hπ.2.2 O₀ j₀ hπ₀).2.2
  set θ : ℝ := S.ε ^ A₀ with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hS.1 _
  let fl : Fin S.m → Fin k → Bool := fun O _ => decide (θ * E ≤ S.mass O)
  set R : ℝ := K' * S.ℓ + S.t * S.ℓ + c with hR
  have htl0 : 0 ≤ S.t * S.ℓ := mul_nonneg ht0 hℓ0.le
  rw [scoreNat_eq_frozenScore]
  have hsplit := frozenScore_le_of_tag_bounds π hπ.1 hπ.2.1 S.mass
    (fun j => apWeight γ (D j).b (D j).a) S.ℓ R fl ?parts
  · -- the final arithmetic
    refine hsplit.trans ?_
    rw [Fintype.card_bool]
    have h1 : c + (3 / 2) * Real.log 2 < ν * B.tlo * S.ℓ := by
      rw [div_lt_iff₀ (by positivity)] at hℓ4
      linarith
    have h2 : ν * B.tlo * S.ℓ ≤ ν * S.t * S.ℓ := by
      apply mul_le_mul_of_nonneg_right _ hℓ0.le
      exact mul_le_mul_of_nonneg_left hS.2.2.2.2.2.1 hν.le
    push_cast
    nlinarith
  case parts =>
  intro b hb
  have hlaw := endpointLaw_tagTable hπ fl hb
  cases b with
  | false =>
    -- below the output floor
    have hbound := frozenScore_le_of_mass_bound (tagTable π fl false) hlaw.1 hlaw.2.1 S.mass
      (fun j => apWeight γ (D j).b (D j).a) S.ℓ hℓ0.le (B := θ * E) (W := S.HP - S.t)
      (by positivity) ?hm ?hw
    · rw [Fintype.card_fin] at hbound
      have hlow := low_condition hB hS hm0 hE0 hK'.2 hℓ3
      linarith
    case hm =>
      intro o d hod
      obtain ⟨hfl, hpos⟩ := tagTable_pos' hπ.1 hod
      refine ⟨(hπ.2.2 o d hpos).2.2, ?_⟩
      have : ¬ (θ * E ≤ S.mass o) := by simpa [fl] using hfl
      linarith
    case hw =>
      intro o d hod
      obtain ⟨-, hpos⟩ := tagTable_pos' hπ.1 hod
      obtain ⟨hb0, hba, haH⟩ := (hπ.2.2 o d hpos).1
      have := apWeight_le hγ.le hγ1.le hb0 hba
      linarith
  | true =>
    -- above the output floor
    set s : Finset (Fin S.m) := Finset.univ.filter (fun O => θ * E ≤ S.mass O) with hs_def
    have hs : ∀ o j, 0 < tagTable π fl true o j → o ∈ s := by
      intro o j h
      obtain ⟨hfl, -⟩ := tagTable_pos' hπ.1 h
      have : θ * E ≤ S.mass o := by simpa [fl] using hfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩
    have htail := tail_condition hB hS hC' hK hℓ2
    have hfloor : ∀ O ∈ s, θ * E ≤ S.mass O := fun O hO => (Finset.mem_filter.mp hO).2
    have hcm := hmass S hS hlam θ htail s hfloor
    let e := Fintype.equivFin (Tag4 M)
    let tag : Fin S.n → Fin k → Fin L' := fun i j => e (S.tag4 M (D j) i)
    let zr : Fin k × Fin L' → E2 := fun x => S.zr4 M (D x.1) (e.symm x.2)
    let wr : Fin k × Fin L' → E2 := fun x => S.wr4 M (D x.1) (e.symm x.2)
    have h := endpoint_score_le_of_candidates hK' hHP0 ht0 (tagTable π fl true) D hlaw s hs
      S.coarse (S.contrib r) Prod.fst (fun o _ => rfl) (B := Bm) (by linarith) ?hmass'
      (NB := 2 ^ S.nt) (L := L) (L' := L') (by positivity) hL1 ?hNB ?hL tag zr wr ?hcover
    · rw [← scoreNat_eq_frozenScore]
      refine h.trans ?_
      have hNBlog : Real.log ((2 ^ S.nt : ℕ) : ℝ) ≤ S.t * S.ℓ + Real.log 2 := by
        push_cast
        exact log_two_pow_nt_le hS ht0
      linarith
    case hmass' =>
      intro o j hoj
      have ho := hs o j hoj
      have hle := hcm o ho
      have hpos : 0 < S.mass o := (hπ.2.2 o j (tagTable_pos' hπ.1 hoj).2).2.2
      have hself : S.mass o ≤ ∑ o' ∈ s.filter (fun o' => S.coarse o' = S.coarse o), S.mass o' :=
        Finset.single_le_sum (f := S.mass) (fun o' _ => sq_nonneg _)
          (Finset.mem_filter.mpr ⟨ho, rfl⟩)
      have hsum0 : 0 ≤ ∑ i ∈ S.contrib r (S.coarse o), ‖S.co i‖ ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hpos' : 0 < ∑ i ∈ S.contrib r (S.coarse o), ‖S.co i‖ ^ 2 := by
        rcases hsum0.eq_or_lt with h0 | h0
        · rw [← h0, mul_zero] at hle; linarith
        · exact h0
      refine ⟨hpos', hle.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hsum0
    case hNB =>
      exact card_boxes_le hS s
    case hL =>
      intro i c'
      apply Nat.le_floor
      exact card_cells_le s hr0 i c'
    case hcover =>
      intro o j i hoj hi
      obtain ⟨hadm, hcomp, -⟩ := hπ.2.2 o j (tagTable_pos' hπ.1 hoj).2
      have h := contrib_mem_tag_rect hS ht0 hadm hcomp hr0 hM' hi
      simpa only [zr, wr, tag, Equiv.symm_apply_apply] using h

end Submission.Obl.br3_packet_preliminary_rate
