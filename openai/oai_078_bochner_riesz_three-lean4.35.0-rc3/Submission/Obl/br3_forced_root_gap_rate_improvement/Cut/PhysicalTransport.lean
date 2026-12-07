-- Adapted from this LOT tree, obligation o139, session x0595, commit 62cabbdd9b2df2f99bae2d7e1cbc25cb18166936
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/PhysicalTransport.lean
-- Earlier attributions retained; native o110 model unchanged.

import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalTransport
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ComplexCoordinates
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceAlignment.SourceCaps
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.ContributorTransportGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.RootCoarseMass
import Submission.Lib.BR3PacketAssembly.TimeBoxes
import Submission.Obl.br3_forced_root_gap_rate_improvement.Growth
import Submission.Obl.br3_packet_preliminary_rate.Counting
import Submission.Obl.br3_packet_preliminary_rate.RootSystem
import Submission.Obl.br3_packet_preliminary_rate.ScoreOperations

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketScore

namespace PacketSystem

/-- A high-floor physical law of one time parity obeys the classical
local rate whenever its actual contributors fit below the uncertainty
boundary. Coarse energy bounds, candidates, prediction lists, repairs of
unused labels and all faithful stochastic root tests are constructed.
Only the displayed tail and enlargement budgets remain numerical inputs. -/
theorem exists_physical_transport_bound (htransport : Submission.Lib.BR3PacketCredit.PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) {γ η : ℝ} (hγ : 0 < γ) (hγ1 : γ < 1)
    (hη : 0 < η) (Ntail : ℕ) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ S : PacketSystem, S.InClass B → S.ε < ε₀ →
      S.t ≤ (S.HP - S.t) / 2 →
      ∀ T θ m₀ g : ℝ, 1 ≤ T → 0 < θ → 0 < m₀ →
      C / T ^ (2 * (Ntail + 1)) ≤ θ / 2 →
      (∀ i, S.co i ≠ 0 → ‖S.co i‖ ^ 2 ≤ m₀) →
      (∀ b a : ℝ, 0 ≤ b → b ≤ a → a ≤ (S.HP - S.t) / 2 →
        ∀ (U : E2 →ₗᵢ[ℝ] E2) (z w : E2),
          ((activeRootCap S U z w b a).card : ℝ) ≤
            (1 / S.ε) ^ (g - apWeight γ b a)) →
      ∀ (k : ℕ) (p : Fin S.m → Fin k → ℝ) (D : Fin k → Aperture) (parity : ℤ),
        S.EndpointLaw p D →
        (∀ O j, 0 < p O j → θ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O) →
        (∀ O j, 0 < p O j → S.box (S.c O) % 2 = parity) →
        (∀ O j, 0 < p O j → (D j).a + S.t ≤ (S.HP - S.t) / 2) →
        (∀ O j, 0 < p O j →
          (3 * (T + 2 * B.R + 2) + 7) * S.ρt ≤ S.ε ^ ((D j).a + S.t)) →
        let r := T + 2 * B.R + 2
        S.scoreNat γ p D ≤
          Real.log ((Finset.univ.filter (fun i => S.co i ≠ 0)).card : ℕ) +
          (3 / 2 : ℝ) * Real.log m₀ + (S.ℓ / 2) * (g + γ * S.t + η) +
          (3 / 2 : ℝ) * Real.log (⌈(2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2⌉₊ : ℕ) +
          (3 / 2 : ℝ) * Real.log (2 * C) := by
  classical
  have hR : 0 ≤ B.R := zero_le_one.trans hB.2.2.2.2.1
  have hH : 0 < B.Hhi := hB.2.1.trans_le (hB.2.2.1.trans hB.2.2.2.1)
  obtain ⟨C, hC, hcoarse⟩ := exists_root_coarse_mass_bound B hR hB.1 hB.2.2.2.2.2.2 Ntail
  obtain ⟨ε₀, hε₀, hlocal⟩ := local_packet_transport_bound htransport γ η B.Hhi B.tlo (2 * B.R)
    hγ hγ1 hη hB.2.1 (hB.2.2.1.trans hB.2.2.2.1) (by linarith [hB.2.2.2.2.1])
  refine ⟨C, ε₀, hC, hε₀, ?_⟩
  intro S hS hε htL T θ m₀ g hT hθ hm₀ htail hmassSource hcount k p D parity
    hp hfloor hparity hdepth hscale
  dsimp only
  have ht : 0 ≤ S.t := (t_pos_of_inClass hB hS).le
  let r := T + 2 * B.R + 2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  let L := (S.HP - S.t) / 2
  have hLH : L ≤ B.Hhi := by
    have hHP := hS.2.2.2.2.1
    dsimp [L]
    linarith
  have hpositive : 0 < ∑ O, ∑ j, p O j := by rw [hp.2.1]; norm_num
  obtain ⟨O₀, -, hO₀⟩ := (Finset.sum_pos_iff_of_nonneg
    (fun O _ => Finset.sum_nonneg fun j _ => hp.1 O j)).mp hpositive
  obtain ⟨j₀, -, hj₀⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _ => hp.1 O₀ j)).mp hO₀
  let active (j : Fin k) := if ∃ O, 0 < p O j then j else j₀
  have hactive (j : Fin k) : ∃ O, 0 < p O (active j) := by
    dsimp [active]
    split_ifs with hj
    · exact hj
    · exact ⟨O₀, hj₀⟩
  choose rep hrep using hactive
  have hactiveEq (O : Fin S.m) (j : Fin k) (hOj : 0 < p O j) : active j = j := by
    simp only [active, ite_eq_left (show ∃ O, 0 < p O j from ⟨O, hOj⟩)]
  let D' := fun j => D (active j)
  have hDcomp (j : Fin k) : S.Compat (rep j) (D' j) := (hp.2.2 _ _ (hrep j)).2.1
  have hDadmissible (j : Fin k) : S.Admissible (D' j) := (hp.2.2 _ _ (hrep j)).1
  choose frame hframe hrect using fun j => exists_complex_rectangle_frame (D' j).U
  let Cell := ↥(Finset.univ.image S.coarse)
  let ζ : Fin S.m → Cell := fun O => ⟨S.coarse O, Finset.mem_image_of_mem _ (Finset.mem_univ O)⟩
  let Time := ↥(Finset.univ.image (fun O => (S.coarse O).1))
  let Ct : Cell → Time := fun z => ⟨z.val.1, by
    obtain ⟨O, hO, hz⟩ := Finset.mem_image.mp z.property
    exact Finset.mem_image.mpr ⟨O, hO, congrArg Prod.fst hz⟩⟩
  let Dt : Fin k → Time := fun j => ⟨(D' j).k, by
    refine Finset.mem_image.mpr ⟨rep j, Finset.mem_univ _, ?_⟩
    exact (hDcomp j).1⟩
  let time : Time → ℝ := fun c => S.boxCenter c.val
  letI : MeasurableSpace Cell := ⊤
  letI : MeasurableSingletonClass Cell := inferInstance
  letI : MeasurableSpace Time := ⊤
  letI : MeasurableSingletonClass Time := inferInstance
  let cand : Cell → Finset (Fin S.n) := fun z => S.contrib r z.val
  let cls := Finset.univ.filter (fun i => S.co i ≠ 0)
  let s := Finset.univ.filter fun O => θ * (∑ i, ‖S.co i‖ ^ 2) ≤ S.mass O
  let masked := fun O => if O ∈ s then S.mass O else 0
  have hs (O : Fin S.m) (j : Fin k) (hOj : 0 < p O j) : O ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfloor O j hOj⟩
  have hmasked : ∀ O, 0 ≤ masked O := by
    intro O
    dsimp [masked]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hmaskedpos (O : Fin S.m) (j : Fin k) (hOj : 0 < p O j) : 0 < masked O := by
    simpa only [masked, ite_eq_left (hs O j hOj)] using (hp.2.2 O j hOj).2.2
  have hcm := hcoarse S hS ht T θ hT hθ htail s
    (fun O hO => (Finset.mem_filter.mp hO).2)
  have hmaskedcoarse (O : Fin S.m) : coarsenMass ζ masked (ζ O) =
      ∑ O' ∈ s.filter (fun O' => S.coarse O' = S.coarse O), S.mass O' := by
    simp only [coarsenMass, Finset.sum_filter]
    calc
      _ = ∑ O' ∈ s, if ζ O' = ζ O then masked O' else 0 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ s)
        intro O' _ hnot
        simp [masked, hnot]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro O' hmem
        have heq : ζ O' = ζ O ↔ S.coarse O' = S.coarse O :=
          ⟨fun hh => congrArg Subtype.val hh, fun hh => Subtype.ext hh⟩
        by_cases hh : S.coarse O' = S.coarse O <;> simp [masked, hmem, hh, heq]
  have hmass (O : Fin S.m) (j : Fin k) (hOj : 0 < p O j) :
      (cand (ζ O)).Nonempty ∧ coarsenMass ζ masked (ζ O) ≤ (2 * C * m₀) * (cand (ζ O)).card := by
    have hm := hcm O (hs O j hOj)
    have hself : S.mass O ≤ ∑ O' ∈ s.filter (fun O' => S.coarse O' = S.coarse O), S.mass O' :=
      Finset.single_le_sum (s := s.filter (fun O' => S.coarse O' = S.coarse O))
        (f := S.mass) (fun _ _ => sq_nonneg _)
        (Finset.mem_filter.mpr ⟨hs O j hOj, rfl⟩)
    have hne : (cand (ζ O)).Nonempty := by
      by_contra hn
      have hempty : cand (ζ O) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      change S.contrib r (S.coarse O) = ∅ at hempty
      rw [hempty, Finset.sum_empty, mul_zero] at hm
      linarith [(hp.2.2 O j hOj).2.2]
    refine ⟨hne, ?_⟩
    rw [hmaskedcoarse O]
    have he : (∑ i ∈ S.contrib r (S.coarse O), ‖S.co i‖ ^ 2) ≤
        m₀ * (cand (ζ O)).card := by
      calc
        _ ≤ ∑ i ∈ S.contrib r (S.coarse O), m₀ := Finset.sum_le_sum fun i hi =>
          hmassSource i (S.mem_contrib.mp hi).1
        _ = _ := by simp [cand, ζ, nsmul_eq_mul, mul_comm]
    exact hm.trans (by nlinarith)
  have htime (O : Fin S.m) (j : Fin k) (hOj : 0 < p O j) : Ct (ζ O) = Dt j := by
    apply Subtype.ext
    change S.box (S.c O) = (D' j).k
    simpa only [D', hactiveEq O j hOj] using (hp.2.2 O j hOj).2.1.1
  have htimeinj : Function.Injective time := by
    intro c c' hh
    apply Subtype.ext
    exact Submission.Lib.BR3PacketAssembly.TimeBoxes.center_injective S.nt hh
  have hshape (j : Fin k) : 0 ≤ (D' j).b ∧ (D' j).b ≤ (D' j).a ∧ (D' j).a + S.t ≤ L ∧
      time (Dt j) ∈ Set.Icc (0 : ℝ) 1 ∧ ‖frame j‖ = 1 := by
    refine ⟨(hDadmissible j).1, (hDadmissible j).2.1, hdepth _ _ (hrep j), ?_, hframe j⟩
    change S.boxCenter (D' j).k ∈ Set.Icc (0 : ℝ) 1
    rw [← (hDcomp j).1]
    exact Submission.Obl.br3_packet_preliminary_rate.TimeBoxes.center_mem S.nt
      (inClass_siteWindow hS _).1
  have hsep (j j' : Fin k) (hh : time (Dt j) ≠ time (Dt j')) :
      S.ε ^ S.t ≤ |time (Dt j) - time (Dt j')| := by
    have hne : (D' j).k ≠ (D' j').k := fun heq => hh (congrArg S.boxCenter heq)
    have hpar (l : Fin k) : (D' l).k % 2 = parity := by
      rw [← (hDcomp l).1]
      exact hparity _ _ (hrep l)
    simpa only [time, Dt, Submission.Obl.br3_packet_preliminary_rate.PacketSystem.boxCenter,
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.nt,
      Submission.Lib.BR3PacketAssembly.TimeBoxes.center,
      Submission.Lib.BR3PacketAssembly.TimeBoxes.exponent] using
      Submission.Lib.BR3PacketAssembly.TimeBoxes.center_separated_same_parity hS.1 hS.2.1.le ht
        hne ((hpar j).trans (hpar j').symm)
  let q := contributorTable p ζ cand
  have hνnn : ∀ x : (Cell × Fin k) × Fin S.n, 0 ≤ contributorLaw p ζ cand x := by
    intro x
    dsimp [contributorLaw, Submission.Lib.BR3PacketCredit.uniformCandidateLaw, pairTable]
    split_ifs
    · exact div_nonneg (Finset.sum_nonneg fun O _ => hp.1 O _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hqnn (i : Fin S.n) (j : Fin k) : 0 ≤ q i j :=
    pushTable_nonneg hνnn (fun x => (x.2, x.1.2)) (i, j)
  have hqsupp {i : Fin S.n} {j : Fin k} (hq : 0 < q i j) :
      ∃ O, 0 < p O j ∧ i ∈ S.contrib r (S.coarse O) :=
    contributorTable_positive_support p hp.1 ζ cand hq
  have hcompat (i : Fin S.n) (j : Fin k) (hq : 0 < q i j) :
      Submission.Lib.BR3Transport.InRectangle (planeComplex (S.V i))
        (planeComplex (D' j).z) (frame j) (2 * S.ε ^ (D' j).b) (2 * S.ε ^ (D' j).a) ∧
      Submission.Lib.BR3Transport.InRectangle
        (planeComplex (S.X i) - (1 / 2 : ℝ) • planeComplex (S.V i) +
          time (Dt j) • planeComplex (S.V i))
        (planeComplex (D' j).w) (frame j)
        (2 * S.ε ^ ((D' j).b + S.t)) (2 * S.ε ^ ((D' j).a + S.t)) := by
    obtain ⟨O, hOj, hi⟩ := hqsupp hq
    have hD' : D' j = D j := by simp only [D', hactiveEq O j hOj]
    have hgeo := contrib_mem_doubled_transport_rect hS ht (hp.2.2 O j hOj).1
      (hp.2.2 O j hOj).2.1 hr hi (hscale O j hOj)
    rw [← hD'] at hgeo
    refine ⟨(hrect j _ _ _ _).mp hgeo.1, ?_⟩
    have hid : planeComplex (S.X i) - (1 / 2 : ℝ) • planeComplex (S.V i) +
        time (Dt j) • planeComplex (S.V i) =
        planeComplex (S.X i + (S.boxCenter (D' j).k - (1 / 2 : ℝ)) • S.V i) := by
      simp only [map_add, map_smul, time, Dt]
      module
    rw [hid]
    exact (hrect j _ _ _ _).mp hgeo.2
  have hrootcount (b a : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ L)
      (r₀ z₀ w₀ : ℂ) (hr₀ : ‖r₀‖ = 1) :
      (((Submission.Lib.BR3PacketCredit.rootCap S.ε (fun i => planeComplex (S.V i))
        (fun i => planeComplex (S.X i)) b a r₀ z₀ w₀).filter
        (fun i => 0 < ∑ d, q i d)).card : ℝ) ≤
          (1 / S.ε) ^ (g - Submission.Lib.BR3Transport.apertureWeight γ b a) := by
    have hsub :
        (Submission.Lib.BR3PacketCredit.rootCap S.ε (fun i => planeComplex (S.V i))
          (fun i => planeComplex (S.X i)) b a r₀ z₀ w₀).filter (fun i => 0 < ∑ d, q i d) ⊆
          activeRootCap S (complexRealFrame r₀ hr₀)
            (planeComplex.symm z₀) (planeComplex.symm w₀) b a := by
      intro i hi
      obtain ⟨hcap, hμi⟩ := Finset.mem_filter.mp hi
      obtain ⟨j, -, hqj⟩ := (Finset.sum_pos_iff_of_nonneg
        (fun j _ => hqnn i j)).mp hμi
      obtain ⟨O, -, hicand⟩ := hqsupp hqj
      have hco := (S.mem_contrib.mp hicand).1
      have hgeom := (Finset.mem_filter.mp hcap).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, hco, ?_, ?_⟩
      · apply (complexRealFrame_rectangle r₀ hr₀ _ _ _ _).mpr
        simpa using hgeom.1
      · apply (complexRealFrame_rectangle r₀ hr₀ _ _ _ _).mpr
        simpa using hgeom.2
    have hcard :
        (((Submission.Lib.BR3PacketCredit.rootCap S.ε (fun i => planeComplex (S.V i))
          (fun i => planeComplex (S.X i)) b a r₀ z₀ w₀).filter (fun i => 0 < ∑ d, q i d)).card : ℝ) ≤
          (activeRootCap S (complexRealFrame r₀ hr₀)
            (planeComplex.symm z₀) (planeComplex.symm w₀) b a).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans (hcount b a hb hba ha _ _ _)
  let Λ := ⌈(2 * r + 1) ^ 2 * (2 * (r + 2) + 1) ^ 2⌉₊
  let zlist (i : Fin S.n) (c : Time) := Finset.univ.filter (fun z : Cell => Ct z = c ∧ i ∈ cand z)
  have hΛ (i : Fin S.n) (c : Time) : (zlist i c).card ≤ Λ := by
    let F := zlist i c
    have hcard : F.card = (F.image Subtype.val).card :=
      (Finset.card_image_of_injective F Subtype.val_injective).symm
    rw [hcard]
    have hsub : F.image Subtype.val ⊆ (Finset.univ.image S.coarse).filter
        (fun z => z.1 = c.val ∧ i ∈ S.contrib r z) := by
      intro z hz
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨-, ht', hi⟩ := Finset.mem_filter.mp hz'
      exact Finset.mem_filter.mpr ⟨z'.property, congrArg Subtype.val ht', hi⟩
    have hc := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.card_cells_le
      (S := S) Finset.univ hr i c.val
    have hc' := hc.trans (Nat.le_ceil _)
    have hcNat : ((Finset.univ.image S.coarse).filter
        (fun z => z.1 = c.val ∧ i ∈ S.contrib r z)).card ≤ Λ := by exact_mod_cast hc'
    exact (Finset.card_le_card hsub).trans hcNat
  have hcls (z : Cell) : cand z ⊆ cls := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (S.mem_contrib.mp hi).1⟩
  have hdomain (i : Fin S.n) : ‖planeComplex (S.V i)‖ ≤ 2 * B.R ∧
      ‖planeComplex (S.X i) - (1 / 2 : ℝ) • planeComplex (S.V i)‖ ≤ 2 * B.R := by
    obtain ⟨hV, hX, -⟩ := inClass_atomWindow hS i
    constructor
    · simpa using hV.trans (by linarith : B.R ≤ 2 * B.R)
    · calc
        _ ≤ ‖planeComplex (S.X i)‖ + ‖(1 / 2 : ℝ) • planeComplex (S.V i)‖ := norm_sub_le _ _
        _ ≤ 2 * B.R := by
          simp only [planeComplex_norm, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith
  have hresult := hlocal S.ε hS.1 (lt_min hε hS.2.1) S.t L hS.2.2.2.2.2.1 htL hLH
    S.n S.m k Cell Time p masked ζ cand Ct Dt time
    (fun i => planeComplex (S.V i)) (fun i => planeComplex (S.X i))
    (fun j => (D' j).b) (fun j => (D' j).a) frame
    (fun j => planeComplex (D' j).z) (fun j => planeComplex (D' j).w)
    cls zlist cls.card Λ (2 * C * m₀) g (1 / 2)
    hp.1 hp.2.1 hmasked hmaskedpos (by positivity) hmass htime le_rfl hcls hΛ
    (fun O j i hOj hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hi⟩)
    htimeinj (by norm_num) hdomain hshape hsep hcompat hrootcount
  have hscoreeq : S.scoreNat γ p D =
      packetScoreNat p masked (fun j => apWeight γ (D' j).b (D' j).a) S.ℓ := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.scoreNat_eq_frozenScore,
      ← frozenScore_eq_packetScoreNat p hp.1]
    apply frozenScore_congr_on_support p hp.1
    · intro O j hOj
      simp only [masked, ite_eq_left (hs O j hOj)]
    · intro O j hOj
      simp only [D', hactiveEq O j hOj]
  rw [Real.log_mul (by positivity : 2 * C ≠ 0) hm₀.ne'] at hresult
  rw [hscoreeq]
  change packetScoreNat p masked _ S.ℓ ≤
    Real.log (cls.card : ℝ) + (3 / 2 : ℝ) * (Real.log (2 * C) + Real.log m₀) +
      S.ℓ * (g + γ * S.t + η) / 2 + (3 / 2 : ℝ) * Real.log (Λ : ℝ) at hresult
  dsimp only [cls, Λ, r] at hresult
  dsimp only [Submission.Lib.BR3Transport.apertureWeight] at hresult
  dsimp only [apWeight]
  nlinarith

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement
