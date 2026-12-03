-- Adapted from this LOT tree, obligation o150, session x0544, commit bae7eebb882e23c386e57fcf6615d29e5c91a9c4
-- Source: Submission/Obl/br3_critical_packet_forced_root_reduction/Cut/NominalSystem.lean
-- Earlier attributions retained. Existing owned modules are imported unchanged.

/-
Adapted from this LOT tree, obligation o084, session x0308, branch x0308,
commit 162ca00bc3fea4eadfd3db04bc2998dc5f33a53a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/NominalSystem.lean.
Earlier source attributions are preserved below; the packet model is imported
from accepted o110 through aliases, without copying its structures.
-/

/-
The finite root container, affine system fields and class-transfer layout
are adapted from this LOT tree, o111 session x0407, commit 13116a6,
Submission/Obl/br3_critical_packet_repayment_chains/LocalSystem.lean.
The nominal time scale and recolored reference geometry are new. The common
PacketSystem is reused; no second packet model is introduced.
-/
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.NominalObservations
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.LocalScales
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PairingRescale

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

structure NominalRootData where
  n : ℕ
  V : Fin n → E2
  X : Fin n → E2
  η : Fin n → E2 → ℂ
  co : Fin n → ℂ
  col : Fin n → ℕ

def NominalRootData.AtomsIn (R : NominalRootData) (B : ClassBounds) (ρ : ℝ) : Prop :=
  (∀ i, R.col i < B.J) ∧
  (∀ i j, i ≠ j → R.col i = R.col j → ρ ≤ ‖R.V i - R.V j‖ ∨ ρ ≤ ‖R.X i - R.X j‖) ∧
  (∀ i, ‖R.V i‖ ≤ B.R ∧ ‖R.X i‖ ≤ B.R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (R.η i) ∧
    (∀ v, R.η i v ≠ 0 → ‖v‖ ≤ B.R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (R.η i) v‖ ≤ B.M k)

namespace PacketSystem

noncomputable def nominalLocalize (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    {m : ℕ} (ι : Fin m → Fin S.m) (R : NominalRootData) (scol : Fin m → ℕ) : PacketSystem where
  ε := S.ε
  lam := S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)
  t := S.t - r
  σ := S.σ
  ζ := localZeta S.ζ (S.ε ^ bstar) (S.ε ^ r) Cr V X
  Φ := localPhase S.Φ (S.ε ^ bstar) (S.ε ^ r) Cr V X
  n := R.n
  V := R.V
  X := R.X
  η := R.η
  co := R.co
  col := R.col
  m := m
  c := fun O => nominalLocalTime (S.ε ^ r) Cr (S.c (ι O))
  W := fun O => nominalLocalVelocity (S.ε ^ bstar) V (S.W (ι O))
  Y := fun O => nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X (S.c (ι O)) (S.Y (ι O))
  ψ := fun O => S.ψ (ι O)
  scol := scol

theorem nominalLocalize_HP (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    {m : ℕ} (ι : Fin m → Fin S.m) (R : NominalRootData) (scol : Fin m → ℕ)
    (he : 0 < S.ε) (he1 : S.ε < 1) (hlam : 0 < S.lam) :
    (nominalLocalize S r bstar Cr V X ι R scol).HP = S.HP - r - 2 * bstar :=
  local_frequency_depth he he1 hlam r bstar

theorem nominalLocalize_rhot (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    {m : ℕ} (ι : Fin m → Fin S.m) (R : NominalRootData) (scol : Fin m → ℕ)
    (he : 0 < S.ε) (hlam : 0 < S.lam) :
    (nominalLocalize S r bstar Cr V X ι R scol).ρt = S.ρt / S.ε ^ bstar :=
  local_target_velocity_scale he hlam r bstar S.t

theorem nominalLocalize_sigmat (S : PacketSystem) (r bstar Cr : ℝ) (V X : E2)
    {m : ℕ} (ι : Fin m → Fin S.m) (R : NominalRootData) (scol : Fin m → ℕ)
    (he : 0 < S.ε) (hlam : 0 < S.lam) :
    (nominalLocalize S r bstar Cr V X ι R scol).σt = S.σt / (S.ε ^ r * S.ε ^ bstar) :=
  local_target_position_scale he hlam r bstar S.t

/-- The ACTUAL localized observation system is in a fixed enlarged class
at duration EXACTLY t-r. The finite root data may be the central cut's
retained family; its bounds and all local site bounds are explicit inputs.
All observation colors are constructed here from original InClass geometry. -/
theorem exists_nominalLocalize_inClass (S : PacketSystem) {B B' : ClassBounds}
    (hB : B.Valid) (hS : S.InClass B) {A₀ : ℝ}
    (hA₀ : 1 ≤ A₀) (henv : ∀ k, B.A k ≤ A₀ ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3)
    (hA' : ∀ k, (4 * A₀) ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3 ≤ B'.A k)
    (ha₀ : B'.a₀ ≤ B.a₀) (ha₁ : B.a₁ ≤ B'.a₁)
    (hJ : 4 * (B.J * 104976 + 1) ≤ B'.J) (hR : B.R ≤ B'.R)
    (hM : ∀ k, B.M k ≤ B'.M k)
    (r bstar Cr : ℝ) (V X : E2) (hr : 0 ≤ r) (hb : 0 ≤ bstar)
    (hCr : Cr ∈ Set.Icc (S.ε ^ r / 2) (1 - S.ε ^ r / 2))
    (hbHP : 2 * bstar ≤ S.HP - S.t)
    (hlam : 1 < S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2))
    (hHlo : B'.Hlo ≤ S.HP - r - 2 * bstar)
    (hHhi : S.HP - r - 2 * bstar ≤ B'.Hhi) (htlo : B'.tlo ≤ S.t - r)
    {m : ℕ} (ι : Fin m → Fin S.m) (hι : Function.Injective ι) (R : NominalRootData)
    (hroot : R.AtomsIn B' ((S.lam * (S.ε ^ r * (S.ε ^ bstar) ^ 2)) ^ (-(1 : ℝ) / 2)))
    (hc : ∀ O, nominalLocalTime (S.ε ^ r) Cr (S.c (ι O)) ∈ Set.Icc (0 : ℝ) 1)
    (hW : ∀ O, ‖nominalLocalVelocity (S.ε ^ bstar) V (S.W (ι O))‖ ≤ B'.R)
    (hY : ∀ O, ‖nominalLocalPosition (S.ε ^ bstar) (S.ε ^ r) Cr V X
      (S.c (ι O)) (S.Y (ι O))‖ ≤ B'.R) :
    ∃ g : Fin m → Fin (4 * (B.J * 104976 + 1)),
      (nominalLocalize S r bstar Cr V X ι R (fun O => (g O).val)).InClass B' := by
  obtain ⟨he, he1, hlam0, _, _, htlo0, _, hphase, _, _, _, hscol, hsep, hsite⟩ := hS
  have hlampos : 0 < S.lam := by linarith
  have hsv : 0 < S.ε ^ bstar := Real.rpow_pos_of_pos he _
  have hsc : 0 < S.ε ^ r := Real.rpow_pos_of_pos he _
  have hρ : 0 < S.ρt := by dsimp [ρt]; positivity
  have ht : 0 ≤ S.t := hB.2.1.le.trans htlo0
  have hscale : S.ε ^ S.t * S.ρt = S.σt := by
    dsimp [ρt, σt]
    rw [mul_left_comm, ← Real.rpow_add he]
    congr 2
    ring
  let col0 : Fin m → Fin B.J := fun O => ⟨S.scol (ι O), hscol (ι O)⟩
  have href (O : Fin m) : S.refPos (ι O) = S.Y (ι O) +
      (TimeBoxes.center (TimeBoxes.exponent S.ε S.t)
        (TimeBoxes.box (TimeBoxes.exponent S.ε S.t) (S.c (ι O))) - S.c (ι O)) • S.W (ι O) := rfl
  obtain ⟨g, hg⟩ := recolor_nominal_local_observations
    (fun O => S.c (ι O)) (fun O => S.W (ι O)) (fun O => S.Y (ι O)) col0
    he he1.le ht hρ hsv r Cr V X (fun O => (hsite (ι O)).1) hc
    (fun i j hij hcol hbox => by
      have hn : ι i ≠ ι j := fun h => hij (hι h)
      have hcold : S.scol (ι i) = S.scol (ι j) := congrArg Fin.val hcol
      change S.box (S.c (ι i)) = S.box (S.c (ι j)) at hbox
      simpa only [hscale, href] using hsep (ι i) (ι j) hn hcold hbox)
  refine ⟨g, ?_⟩
  let T := nominalLocalize S r bstar Cr V X ι R (fun O => (g O).val)
  have hHP : T.HP = S.HP - r - 2 * bstar :=
    nominalLocalize_HP S r bstar Cr V X ι R _ he he1 hlampos
  have hρT : T.ρt = S.ρt / S.ε ^ bstar :=
    nominalLocalize_rhot S r bstar Cr V X ι R _ he hlampos
  have hσT : T.σt = S.σt / (S.ε ^ r * S.ε ^ bstar) :=
    nominalLocalize_sigmat S r bstar Cr V X ι R _ he hlampos
  refine ⟨he, he1, hlam, ?_, ?_, ?_, ?_, ?_, hroot.1, hroot.2.1, hroot.2.2, ?_, ?_, ?_⟩
  · rw [hHP]; exact hHlo
  · rw [hHP]; exact hHhi
  · exact htlo
  · rw [hHP]
    change S.t - r ≤ _
    linarith only [hbHP]
  · have hscalar : PhaseHyp B.a₀ B.a₁ A₀ S.σ S.ζ S.Φ :=
      ⟨hphase.2.1, hphase.2.2.1, hphase.2.2.2.1, hphase.2.2.2.2.1,
        fun k q => (hphase.2.2.2.2.2.1 k q).trans (henv k), hphase.2.2.2.2.2.2⟩
    have hlocal := phaseHyp_localPhase hscalar hA₀ hsv
      (Real.rpow_le_one he.le he1.le hb) hsc (Real.rpow_le_one he.le he1.le hr) hCr V X
    refine ⟨hphase.1, hlocal.1, hlocal.2.1, hlocal.2.2.1, ?_,
      fun k q => (hlocal.2.2.2.2.1 k q).trans (hA' k), hlocal.2.2.2.2.2⟩
    intro v p u
    have hh := hlocal.2.2.2.1 v p u
    have hu := sq_nonneg ‖u‖
    dsimp only [nominalLocalize]
    exact ⟨(mul_le_mul_of_nonneg_right ha₀ hu).trans hh.1,
      hh.2.trans (mul_le_mul_of_nonneg_right ha₁ hu)⟩
  · intro O
    exact lt_of_lt_of_le (g O).isLt hJ
  · intro O O' hne hcol hbox
    have hcfin : g O = g O' := Fin.ext hcol
    rcases hg O O' hne hcfin hbox with hv | hx
    · left
      rw [hρT]
      exact hv
    · right
      rw [hσT, ← hscale]
      exact hx
  · intro O
    obtain ⟨_, _, _, hcont, hsupp, hjet⟩ := hsite (ι O)
    exact ⟨hc O, hW O, hY O, hcont, fun v hv => (hsupp v hv).trans hR,
      fun k v => (hjet k v).trans (hM k)⟩

end PacketSystem

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
