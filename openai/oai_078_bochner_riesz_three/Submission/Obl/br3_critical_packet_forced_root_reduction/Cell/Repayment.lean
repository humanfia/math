import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Assembly
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.Averaging
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalPrepared
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalClassical
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.IncomingLists
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.ListEntropy

/-!
# The isotropic prepared cut: finite packet repayment (paper, Proposition 11.4, `d = 2`)

One cut of the backward chain, on one finite sample space `Ω` carrying the current
endpoint law `p`. Every sample records its winning label `J` (a geometric localizer
`geo J` and the tags of a retained subclass), its site `ls` in the local packet system
`Sl (geo J)` of that localizer, its local isotropic aperture `al`, and the incoming labels
`P₀, W₀` of the previous cut.

The local systems share the precision, the duration `2h` and the Planck depth. In each
localizer the coarse cells, queries and candidates are those of `Cell/LocalPrepared`, the
retained classes are the literal fiber subdivisions (`FiberSubdivision.subclass`) of whole
classes with one common count level `b`, and the faithful labels are line cells
(`Cell/FaithfulAperture`).

The conclusion is the credit increment of the paper:

  `k_f + (4β - 2γ) h - 2Δ - err ≤ b log 2 / ℓ`,

with every error term explicit (`iso_cut_repayment`).
-/

open MeasureTheory Finset
open scoped BigOperators
open Submission.Lib.BR3PacketFinite.Information
open Submission.Lib.BR3PacketAssembly
open Submission.Lib.BR3Transport Submission.Lib.BR3PacketCredit

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open scoped Classical
open Submission.Obl.br3_critical_packet_forced_root_reduction.FiniteCut
open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
open Submission.Obl.br3_critical_packet_forced_root_reduction.PacketSystem
open Submission.Obl.br3_packet_preliminary_rate
open Submission.Lib.BR3PacketPreparation

/-- The box of a local time as an element of `Fin (2^n)`. -/
noncomputable def boxFin (N : ℕ) (hN : 0 < N) (k : ℤ) : Fin N := ⟨k.toNat % N, Nat.mod_lt _ hN⟩

theorem boxFin_val {N : ℕ} (hN : 0 < N) {k : ℤ} (hk0 : 0 ≤ k) (hkN : k < N) :
    (((boxFin N hN k : ℕ) : ℤ)) = k := by
  unfold boxFin
  simp only
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem box_nonneg (S : PacketSystem) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ S.box x := by
  unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.box
  apply le_min (Int.floor_nonneg.mpr (by positivity))
  have : (1 : ℤ) ≤ 2 ^ S.nt := one_le_pow₀ (by norm_num)
  omega

theorem box_lt (S : PacketSystem) (x : ℝ) : S.box x < 2 ^ S.nt := by
  unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.box
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

/-- The coarse cell width of a prepared cut (class radius `R'`). -/
noncomputable def cutWidth (R' : ℝ) (S : PacketSystem) : ℝ := 64 * ((2 * R' + 1) * S.ρt)

/-- The candidate radius of a prepared cut (tail cutoff `T₀`). -/
noncomputable def cutRc (R' T₀ : ℝ) (S : PacketSystem) : ℝ := (T₀ + 2 * R' + 1) * S.ρ0

/-- The retained subclass of a whole class (literal fiber subdivision). -/
noncomputable def cutClass (R' : ℝ) (S : PacketSystem) (U : E2 →ₗᵢ[ℝ] E2) (jj : Fin 16)
    (off : Fin 4 → ℝ) (offv : Fin 2 → ℝ) (F₀ : Finset (Fin S.n)) (a b : ℕ) :
    Finset (Fin S.n) :=
  FiberSubdivision.subclass 2 F₀ (atomCell S (cutWidth R' S) jj off) (cellBin S U offv) a b

/-- The candidates of a site in a class. -/
noncomputable def cutCand (R' T₀ : ℝ) (S : PacketSystem) (jj : Fin 16) (off : Fin 4 → ℝ)
    (F : Finset (Fin S.n)) (O : Fin S.m) : Finset (Fin S.n) :=
  candidates S (cutWidth R' S) jj off (cutRc R' T₀ S) F (query S (cutWidth R' S) jj off O)

/-- A site is buffered by the translated grid: its coarse cell is constant on a cube of
side `width/32` around it. -/
def Buffered (S : PacketSystem) (width : ℝ) (jj : Fin 16) (off : Fin 4 → ℝ) (O : Fin S.m) :
    Prop :=
  ∀ y : Fin 4 → ℝ,
    (∀ k, |y k - (coords4 (S.W O) (rootRef S O) k + off k)| ≤ width / 64) →
    ∀ k, ⌊(coords4 (S.W O) (rootRef S O) k + off k) / width - (jj : ℕ) / (16 : ℝ)⌋ =
      ⌊y k / width - (jj : ℕ) / (16 : ℝ)⌋


/-- Sums over `Fin M` of a function supported on the first `m` indices. -/
theorem sum_fin_dite_lt {m M : ℕ} (hm : m ≤ M) (F : Fin m → ℝ) :
    ∑ k : Fin M, (if h : (k : ℕ) < m then F ⟨k, h⟩ else 0) = ∑ O : Fin m, F O := by
  classical
  have hsub : (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro O _
    simp [O.isLt]
  · intro k _ hk
    rw [dif_neg]
    intro hlt
    apply hk
    exact Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, by ext; simp⟩


/-- The two-dimensional grid indices within `N` of the index of a point. -/
noncomputable def fineList (c : E2) (m : ℝ) (N : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset (fun q => Finset.Icc (⌊c q / m⌋ - N) (⌊c q / m⌋ + N))

theorem card_fineList (c : E2) (m : ℝ) (N : ℕ) : (fineList c m N).card = (2 * N + 1) ^ 2 := by
  unfold fineList
  rw [Fintype.card_piFinset, Fin.prod_univ_two, Int.card_Icc, Int.card_Icc, sq]
  congr 1 <;> omega

theorem floor_mem_fineList {m R : ℝ} (hm : 0 < m) {x c : E2} (hx : ∀ q, |x q - c q| ≤ R)
    (N : ℕ) (hN : R / m + 1 ≤ N) : (fun q => ⌊x q / m⌋) ∈ fineList c m N := by
  unfold fineList
  rw [Fintype.mem_piFinset]
  intro q
  exact floor_close hm (by rw [abs_sub_comm]; exact hx q) N hN

/-- A candidate atom lies in the coarse velocity cell of its site. -/
theorem abs_V_sub_W_le_of_candidate {S : PacketSystem} {width Rc : ℝ} (hw : 0 < width)
    (jj : Fin 16) (off : Fin 4 → ℝ) (F : Finset (Fin S.n)) (O : Fin S.m) (i : Fin S.n)
    (hi : i ∈ candidates S width jj off Rc F (query S width jj off O)) (q : Fin 2) :
    |S.V i q - S.W O q| ≤ width := by
  classical
  unfold candidates at hi
  obtain ⟨-, hcell, -⟩ := Finset.mem_filter.mp hi
  have hcellq := congrFun hcell (q.castLE (by norm_num))
  have h1 := abs_sub_gridCentre_le hw jj off (coords4 (S.V i) (S.X i)) (q.castLE (by norm_num))
  have h2 := abs_sub_gridCentre_le hw jj off (coords4 (S.W O) (rootRef S O))
    (q.castLE (by norm_num))
  have hlab : gridLabel width jj off (coords4 (S.V i) (S.X i)) (q.castLE (by norm_num)) =
      gridLabel width jj off (coords4 (S.W O) (rootRef S O)) (q.castLE (by norm_num)) := by
    simpa [atomCell, siteCell, query] using hcellq
  rw [hlab] at h1
  have hc1 : coords4 (S.V i) (S.X i) (q.castLE (by norm_num)) = S.V i q := by
    fin_cases q <;> rfl
  have hc2 : coords4 (S.W O) (rootRef S O) (q.castLE (by norm_num)) = S.W O q := by
    fin_cases q <;> rfl
  rw [hc1] at h1
  rw [hc2] at h2
  have h12 := abs_sub_le (S.V i q)
    (width * ((gridLabel width jj off (coords4 (S.W O) (rootRef S O))
      (q.castLE (by norm_num)) : ℝ) + (jj : ℕ) / 16 + 1 / 2) - off (q.castLE (by norm_num)))
    (S.W O q)
  rw [abs_sub_comm (width * _ - _) (S.W O q)] at h12
  linarith

set_option maxHeartbeats 4000000 in
/-- **Isotropic finite packet repayment (paper, Proposition 11.4, `d = 2`).** See the module
docstring. The constants `Cco` (coherence), `Htail` (transport tail) and `e0` (precision of
positive transport) are fixed before every system and law. -/
theorem iso_cut_repayment (hH : MovingCoherence) (htransport : PositiveTransport)
    (B : ClassBounds) (hB : B.Valid) (R' : ℝ) (hR' : B.R ≤ R') (hR'0 : 0 ≤ R') (ktail : ℕ)
    (γ κ K τ : ℝ) (hγ : 0 < γ) (hγ1 : γ < 1) (hκ : 0 < κ) (hτ : 0 < τ) (hτK : τ ≤ K) :
    ∃ Cco Htail e0 : ℝ, 1 ≤ Cco ∧ 0 ≤ Htail ∧ 0 < e0 ∧
    ∀ (G Jt Ω P W : Type) [Fintype G] [DecidableEq G] [Fintype Jt] [DecidableEq Jt]
      [MeasurableSpace Jt] [MeasurableSingletonClass Jt]
      [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
      [Fintype P] [DecidableEq P] [MeasurableSpace P] [MeasurableSingletonClass P]
      [Fintype W] [DecidableEq W] [MeasurableSpace W] [MeasurableSingletonClass W]
      (Sl : G → PacketSystem) (ε h : ℝ)
      (hSl : ∀ g, (Sl g).InClass B) (hlam : ∀ g, 2 ≤ (Sl g).lam)
      (h4 : ∀ g i v, (Sl g).η i v ≠ 0 → ‖v‖ ≤ 4)
      (hεg : ∀ g, (Sl g).ε = ε) (htg : ∀ g, (Sl g).t = 2 * h)
      (hHPg : ∀ g g', (Sl g).HP = (Sl g').HP) (hεsmall : ε < min e0 1)
      (hτg : ∀ g, τ ≤ ptDuration (Sl g))
      (hKg : ∀ g, endDepth (Sl g) - h + ptDuration (Sl g) ≤ K)
      (hug : ∀ g, 0 ≤ endDepth (Sl g) - h)
      -- grids, tail cutoff and frames
      (U : G → E2 →ₗᵢ[ℝ] E2) (jj : G → Fin 16) (off : G → Fin 4 → ℝ) (offv : G → Fin 2 → ℝ)
      (T₀ : ℝ) (hT₀ : 2 ≤ T₀) (hT₀ρ : ∀ g, T₀ * (Sl g).ρ0 ≤ (Sl g).ρt)
      (s : ℝ) (hs : 0 < s) (Cr : G → ℝ) (Vc Xc : G → E2)
      -- the classes
      (geo : Jt → G) (whole : ∀ j, Finset (Fin (Sl (geo j)).n)) (lev : Jt → ℕ) (b : ℕ)
      (mbin gcap : Jt → ℝ) (Hc δ : ℝ)
      (hmbin : ∀ j, 0 < mbin j)
      (hco : ∀ j, ∀ i ∈ whole j, ‖(Sl (geo j)).co i‖ ^ 2 ≤ mbin j)
      (hHc : 0 ≤ Hc) (hδ : 0 ≤ δ)
      (hhor : ∀ g, endDepth (Sl g) - h + ptDuration (Sl g) ≤ Hc + δ)
      (hcap : ∀ j (U' : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b' a' : ℝ), 0 ≤ b' → b' ≤ a' → a' ≤ Hc →
        ((capAtoms (Sl (geo j)).V (Sl (geo j)).X (whole j) U' z w (ε ^ b') (ε ^ a')).card : ℝ) ≤
          Real.exp ((gcap j - apWeight γ b' a') * Real.log (1 / ε)))
      -- the sample
      (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hsum : ∑ ω, p ω = 1)
      (J : Ω → Jt) (ls : ∀ ω, Fin (Sl (geo (J ω))).m) (L : G → ℕ)
      (Ap : ∀ g, Fin (L g) → Aperture) (al : ∀ ω, Fin (L (geo (J ω))))
      (M ML : ℕ) (hM : ∀ g, (Sl g).m ≤ M) (hML : ∀ g, L g ≤ ML)
      (hcompat : ∀ ω, 0 < p ω → (Sl (geo (J ω))).Compat (ls ω) (Ap _ (al ω)) ∧
        (Ap _ (al ω)).b = endDepth (Sl (geo (J ω))) ∧
        (Ap _ (al ω)).a = endDepth (Sl (geo (J ω))))
      (hbuf : ∀ ω, 0 < p ω →
        Buffered (Sl (geo (J ω))) (cutWidth R' (Sl (geo (J ω)))) (jj (geo (J ω)))
          (off (geo (J ω))) (ls ω))
      (mass : Jt × Fin M → ℝ) (Cw : ℝ) (hCw : 0 < Cw)
      (hmass : ∀ ω, 0 < p ω → 0 < mass (J ω, Fin.castLE (hM _) (ls ω)) ∧
        mass (J ω, Fin.castLE (hM _) (ls ω)) ≤ Cw *
          ‖(Sl (geo (J ω))).pairing (ls ω) ((Sl (geo (J ω))).superpos
            (cutClass R' (Sl (geo (J ω))) (U (geo (J ω))) (jj (geo (J ω))) (off (geo (J ω))) (offv (geo (J ω))) (whole (J ω)) (lev (J ω)) b)
            (Sl (geo (J ω))).co)‖ ^ 2)
      (hfloor : ∀ ω, 0 < p ω → 2 * (Htail * T₀ ^ (-((ktail : ℝ) + 1)) *
          Real.sqrt (∑ i, ‖(Sl (geo (J ω))).co i‖ ^ 2)) ≤
        ‖(Sl (geo (J ω))).pairing (ls ω) ((Sl (geo (J ω))).superpos
          (cutClass R' (Sl (geo (J ω))) (U (geo (J ω))) (jj (geo (J ω))) (off (geo (J ω))) (offv (geo (J ω))) (whole (J ω)) (lev (J ω)) b)
          (Sl (geo (J ω))).co)‖)
      -- the incoming labels
      (P₀ : Ω → P) (W₀ : Ω → W) (index : W → Fin 2 → ℤ) (hinj : Function.Injective index)
      (anchor : P → ℝ) (vc xc : P → E2) (cA : Ω → ℝ) (WA YA : Ω → E2)
      (hframe : ∀ ω, 0 < p ω →
        (Sl (geo (J ω))).c (ls ω) = frameTime s (Cr (geo (J ω))) (cA ω) ∧
        (Sl (geo (J ω))).W (ls ω) = WA ω - Vc (geo (J ω)) ∧
        (Sl (geo (J ω))).Y (ls ω) =
          s⁻¹ • (YA ω - Xc (geo (J ω)) - (cA ω - Cr (geo (J ω))) • Vc (geo (J ω))))
      (Ca Cv Cx : ℝ) (hCa : 0 ≤ Ca) (hCv : 0 ≤ Cv)
      (hgeom : ∀ ω, 0 < p ω → |anchor (P₀ ω) - cA ω| ≤ Ca * s / 2 ^ (Sl (geo (J ω))).nt ∧
        ‖WA ω - vc (P₀ ω)‖ ≤ Cv ∧ ‖YA ω + (anchor (P₀ ω) - cA ω) • WA ω - xc (P₀ ω)‖ ≤ Cx)
      (hbin : ∀ ω, 0 < p ω → ∀ q, index (W₀ ω) q = ⌊WA ω q / ε ^ endDepth (Sl (geo (J ω)))⌋)
      (kf α : ℝ)
      (hcredit : ∀ ω, 0 < p ω →
        Submission.Lib.BR3PacketFinite.Information.fiberMass p (fun v => (W₀ v, P₀ v))
            (W₀ ω, P₀ ω) ≤
          Real.exp (-((kf - α) * Real.log (1 / ε))) *
            Submission.Lib.BR3PacketFinite.Information.fiberMass p P₀ (P₀ ω))
      (Jlist : P → Finset Jt) (LJ : ℝ) (hJlist : ∀ ω, 0 < p ω → J ω ∈ Jlist (P₀ ω))
      (hLJ : ∀ P', ((Jlist P').card : ℝ) ≤ LJ)
      -- list radii
      (Nq Kb Nv Nx Nv' Nx' NX : ℕ)
      (hNq : ∀ g, (cutRc R' T₀ (Sl g) + (Sl g).ρ0) / (Sl g).ρ0 + 1 ≤ Nq)
      (hKb : Ca + 2 ≤ Kb)
      (hNv : ∀ g, (cutWidth R' (Sl g) + Cv) / meshV (Sl g) h + 1 ≤ Nv)
      (hNx : ∀ g, (cutRc R' T₀ (Sl g) + (Sl g).ρ0 +
        (Cx + (1 + Ca) * s / 2 ^ (Sl g).nt * Cv) / s) / meshX (Sl g) h + 1 ≤ Nx)
      (hNv' : ∀ g, (cutWidth R' (Sl g) + 2 * (Sl g).ρt) / meshV (Sl g) h + 1 ≤ Nv')
      (hNx' : ∀ g, (cutRc R' T₀ (Sl g) + (Sl g).ρ0 + 2 * (Sl g).σt) / meshX (Sl g) h + 1 ≤ Nx')
      (hNX : ∀ g, cutWidth R' (Sl g) / ε ^ endDepth (Sl g) + 1 ≤ NX)
      -- the saturation input
      (β Δ : ℝ)
      (hsat : ((entropy (tableMeasure p) J +
            ∑ ω, p ω * Real.log ((cutClass R' (Sl (geo (J ω))) (U (geo (J ω))) (jj (geo (J ω))) (off (geo (J ω))) (offv (geo (J ω)))
              (whole (J ω)) (lev (J ω)) b).card : ℝ) +
            (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mbin (J ω))) / Real.log (1 / ε) +
          (1 / 2 : ℝ) * ∑ ω, p ω * gcap (J ω) + 2 * β * h - Δ) * Real.log (1 / ε) ≤
        entropy (tableMeasure p) (fun ω => (J ω, Fin.castLE (hM _) (ls ω))) +
          (1 / 2 : ℝ) * conditional (tableMeasure p) (fun ω => (J ω, Fin.castLE (hM _) (ls ω)))
            (fun ω => (J ω, Fin.castLE (hML _) (al ω))) +
          (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (J ω, Fin.castLE (hM _) (ls ω))) +
          (Real.log (1 / ε) / 2) * ∑ ω, p ω * apWeight γ (Ap _ (al ω)).b (Ap _ (al ω)).a),
    kf + (4 * β - 2 * γ) * h - 2 * Δ -
        (2 * (((3 / 2 : ℝ) * Real.log (4 * Cw) + Real.log (((2 * Nq + 1) ^ 2 : ℕ) : ℝ) +
            (1 / 2 : ℝ) * Real.log ((B.J : ℝ) * 18 ^ 4) + Real.log Cco +
            (1 / 2 : ℝ) * Real.log (8 * Cco)) / Real.log (1 / ε)) +
          (2 * δ + (Real.log 16 + γ * Real.log 2) / Real.log (1 / ε) + κ) +
          (α + (Real.log (LJ * (((2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) : ℕ) : ℝ)) +
            Real.log 49 + Real.log (((2 * NX + 1) ^ 2 : ℕ) : ℝ) +
            Real.log ((((2 * Nv' + 1) ^ 2 * (2 * Nx' + 1) ^ 2 : ℕ) : ℝ))) / Real.log (1 / ε))) ≤
      (b : ℝ) * Real.log 2 / Real.log (1 / ε) := by
  classical
  obtain ⟨Cco, Htail, hCco, hHtail, hloc⟩ :=
    exists_local_prepared_bounds hH B hB R' hR' hR'0 ktail
  obtain ⟨e0, he0, hcl⟩ := exists_local_classical_bound.{0, 0} htransport γ κ K τ
    (max 1 (2 * B.R))
    hγ hγ1 hκ hτ hτK (le_max_left _ _)
  refine ⟨Cco, Htail, e0, hCco, hHtail, he0, ?_⟩
  intro G Jt Ω P W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sl ε h hSl hlam h4 hεg htg hHPg hεsmall
    hτg hKg hug U jj off offv T₀ hT₀ hT₀ρ s hs Cr Vc Xc geo whole lev b mbin gcap Hc δ hmbin
    hco hHc hδ hhor hcap p hp hsum J ls L Ap al M ML hM hML hcompat hbuf mass Cw hCw hmass
    hfloor P₀ W₀ index hinj anchor vc xc cA WA YA hframe Ca Cv Cx hCa hCv hgeom hbin kf α
    hcredit Jlist LJ hJlist hLJ Nq Kb Nv Nx Nv' Nx' NX hNq hKb hNv hNx hNv' hNx' hNX β Δ hsat
  -- a sample of positive probability
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < p ω := by
    by_contra hcon
    push_neg at hcon
    have : ∑ ω, p ω ≤ 0 := Finset.sum_nonpos (fun ω _ => hcon ω)
    linarith
  set g₀ := geo (J ω₀) with hg₀
  -- the scale
  have hε0 : 0 < ε := by rw [← hεg g₀]; exact (hSl g₀).1
  have hε1 : ε < 1 := by rw [← hεg g₀]; exact (hSl g₀).2.1
  set ℓ := Real.log (1 / ε) with hℓdef
  have hℓ : 0 < ℓ := by
    rw [hℓdef, one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hε0 hε1)
  have hℓg : ∀ g, (Sl g).ℓ = ℓ := fun g => by
    show Real.log (1 / (Sl g).ε) = _; rw [hεg g]
  -- the common time boxes
  set ntc : ℕ := ⌈(2 * h) * Real.logb 2 (1 / ε)⌉₊ with hntc
  have hntg : ∀ g, (Sl g).nt = ntc := fun g => by
    show ⌈(Sl g).t * Real.logb 2 (1 / (Sl g).ε)⌉₊ = _
    rw [htg g, hεg g]
  set N : ℕ := 2 ^ ntc with hNdef
  have hN : 0 < N := by positivity
  -- the retained classes and their candidates
  set clsL : ∀ j : Jt, Finset (Fin (Sl (geo j)).n) := fun j =>
    cutClass R' (Sl (geo j)) (U (geo j)) (jj (geo j)) (off (geo j)) (offv (geo j)) (whole j)
      (lev j) b with hclsL
  -- sample labels: site, aperture, time box
  set Os : Ω → Jt × Fin M := fun ω => (J ω, Fin.castLE (hM _) (ls ω)) with hOs
  set Ds : Ω → Jt × Fin ML := fun ω => (J ω, Fin.castLE (hML _) (al ω)) with hDs
  set Cs : Ω → Fin N := fun ω =>
    boxFin N hN ((Sl (geo (J ω))).box ((Sl (geo (J ω))).c (ls ω))) with hCs
  -- queries
  set rq' : Jt × Fin M → Jt × Query := fun o =>
    if hk : (o.2 : ℕ) < (Sl (geo o.1)).m then
      (o.1, query (Sl (geo o.1)) (cutWidth R' (Sl (geo o.1))) (jj (geo o.1)) (off (geo o.1))
        ⟨o.2, hk⟩)
    else (o.1, ((fun _ => 0), 0, (0, 0))) with hrq'
  let Q := Set.range rq'
  let rq : Jt × Fin M → Q := fun o => ⟨rq' o, o, rfl⟩
  let jq : Q → Jt := fun q => q.1.1
  have hjq : ∀ z, jq (rq z) = z.1 := by
    intro z
    show (rq' z).1 = z.1
    simp only [hrq']
    split_ifs <;> rfl
  -- atoms of all localizers
  let T := Σ g : G, Fin (Sl g).n
  let cand : Q → Finset T := fun q =>
    (candidates (Sl (geo q.1.1)) (cutWidth R' (Sl (geo q.1.1))) (jj (geo q.1.1))
      (off (geo q.1.1)) (cutRc R' T₀ (Sl (geo q.1.1))) (clsL q.1.1) q.1.2).map
        (Function.Embedding.sigmaMk (geo q.1.1))
  let clsT : Jt → Finset T := fun j => (clsL j).map (Function.Embedding.sigmaMk (geo j))
  -- candidate masses
  set candMass : ∀ j : Jt, Fin (Sl (geo j)).m → ℝ := fun j O =>
    ‖(Sl (geo j)).pairing O ((Sl (geo j)).superpos
      (cutCand R' T₀ (Sl (geo j)) (jj (geo j)) (off (geo j)) (clsL j) O) (Sl (geo j)).co)‖ ^ 2
    with hcandMass
  set mc : Jt → Jt × Fin M → ℝ := fun j o =>
    if hk : o.1 = j ∧ (o.2 : ℕ) < (Sl (geo o.1)).m then candMass o.1 ⟨o.2, hk.2⟩ else 0
    with hmcdef
  set mZ : Jt × Fin M → ℝ := fun z => mc z.1 z with hmZdef
  -- the sample's own query
  have hrqO : ∀ ω, rq' (Os ω) = (J ω, query (Sl (geo (J ω))) (cutWidth R' (Sl (geo (J ω))))
      (jj (geo (J ω))) (off (geo (J ω))) (ls ω)) := by
    intro ω
    simp only [hrq', hOs, Fin.coe_castLE, (ls ω).isLt, dif_pos]
  -- the prepared mass bounds in each localizer (Cell/LocalPrepared)
  have hprep : ∀ j : Jt,
      (∀ q, (∑ O ∈ Finset.univ.filter (fun O => query (Sl (geo j)) (cutWidth R' (Sl (geo j)))
          (jj (geo j)) (off (geo j)) O = q), candMass j O) ≤
        Cco * ((candidates (Sl (geo j)) (cutWidth R' (Sl (geo j))) (jj (geo j)) (off (geo j))
          (cutRc R' T₀ (Sl (geo j))) (clsL j) q).card : ℝ) * mbin j) ∧
      (∀ O, candMass j O ≤ 4 * Cco * (2 : ℝ) ^ (b + 1) * ((Sl (geo j)).ρ0 / (Sl (geo j)).ρt) ^ 2 *
        ((cutCand R' T₀ (Sl (geo j)) (jj (geo j)) (off (geo j)) (clsL j) O).card : ℝ) * mbin j) ∧
      (∀ O, Buffered (Sl (geo j)) (cutWidth R' (Sl (geo j))) (jj (geo j)) (off (geo j)) O →
        2 * (Htail * T₀ ^ (-((ktail : ℝ) + 1)) * Real.sqrt (∑ i, ‖(Sl (geo j)).co i‖ ^ 2)) ≤
          ‖(Sl (geo j)).pairing O ((Sl (geo j)).superpos (clsL j) (Sl (geo j)).co)‖ →
        ‖(Sl (geo j)).pairing O ((Sl (geo j)).superpos (clsL j) (Sl (geo j)).co)‖ ^ 2 ≤
          4 * candMass j O) := by
    intro j
    have hj := hloc (Sl (geo j)) (hSl _) (hlam _) (h4 _) (U (geo j)) (jj (geo j)) (off (geo j))
      (offv (geo j)) (whole j) (lev j) b T₀ (mbin j) (hmbin j).le hT₀ (hT₀ρ _) (hco j)
    exact hj
  -- the sample's candidate mass
  have hmcO : ∀ ω, mc (J ω) (Os ω) = candMass (J ω) (ls ω) := by
    intro ω
    simp only [hmcdef, hOs, Fin.coe_castLE, (ls ω).isLt, and_true, dif_pos]
  have hcandO : ∀ ω, cand (rq (Os ω)) = (cutCand R' T₀ (Sl (geo (J ω))) (jj (geo (J ω)))
      (off (geo (J ω))) (clsL (J ω)) (ls ω)).map (Function.Embedding.sigmaMk (geo (J ω))) := by
    intro ω
    have hq : rq (Os ω) = ⟨(J ω, query (Sl (geo (J ω))) (cutWidth R' (Sl (geo (J ω))))
        (jj (geo (J ω))) (off (geo (J ω))) (ls ω)), Os ω, hrqO ω⟩ := Subtype.ext (hrqO ω)
    rw [hq]
    rfl
  have hmassO : ∀ ω, 0 < p ω → 0 < mass (Os ω) ∧ mass (Os ω) ≤ (4 * Cw) * mc (J ω) (Os ω) := by
    intro ω hω
    obtain ⟨hm0, hm1⟩ := hmass ω hω
    refine ⟨hm0, ?_⟩
    rw [hmcO]
    have htr := (hprep (J ω)).2.2 (ls ω) (hbuf ω hω) (hfloor ω hω)
    calc mass (Os ω) ≤ Cw * ‖(Sl (geo (J ω))).pairing (ls ω)
          ((Sl (geo (J ω))).superpos (clsL (J ω)) (Sl (geo (J ω))).co)‖ ^ 2 := hm1
      _ ≤ Cw * (4 * candMass (J ω) (ls ω)) := mul_le_mul_of_nonneg_left htr hCw.le
      _ = 4 * Cw * candMass (J ω) (ls ω) := by ring
  have hne : ∀ ω, 0 < p ω → (cand (rq (Os ω))).Nonempty := by
    intro ω hω
    rw [hcandO, Finset.map_nonempty]
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : candMass (J ω) (ls ω) = 0 := by
      simp only [hcandMass, hemp]
      have : (Sl (geo (J ω))).superpos ∅ (Sl (geo (J ω))).co = fun _ => 0 := by
        funext v
        simp [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.superpos]
      rw [this]
      simp [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.pairing]
    have h1 := hmassO ω hω
    rw [hmcO, h0, mul_zero] at h1
    linarith [h1.1, h1.2]
  have hsub : ∀ ω, 0 < p ω → cand (rq (Os ω)) ⊆ clsT (J ω) := by
    intro ω _
    rw [hcandO]
    apply Finset.map_subset_map.mpr
    intro i hi
    unfold cutCand candidates at hi
    exact (Finset.mem_filter.mp hi).1
  have hmZnn : ∀ z, 0 ≤ mZ z := by
    intro z
    simp only [hmZdef, hmcdef]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  have hmcnn : ∀ j o, 0 ≤ mc j o := by
    intro j o
    simp only [hmcdef]
    split_ifs
    · exact sq_nonneg _
    · exact le_rfl
  -- the aggregate coherence bound
  have hagg : ∀ q : Q, ∑ z, (if rq z = q then mZ z else 0) ≤
      Cco * ((cand q).card : ℝ) * mbin (jq q) := by
    rintro ⟨⟨j, qq⟩, o₀, hq₀⟩
    have hcard : ((cand ⟨(j, qq), o₀, hq₀⟩).card : ℝ) =
        ((candidates (Sl (geo j)) (cutWidth R' (Sl (geo j))) (jj (geo j)) (off (geo j))
          (cutRc R' T₀ (Sl (geo j))) (clsL j) qq).card : ℝ) := by
      show (((candidates _ _ _ _ _ _ qq).map _).card : ℝ) = _
      rw [Finset.card_map]
    rw [hcard]
    refine le_trans (le_of_eq ?_) ((hprep j).1 qq)
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · rw [Finset.sum_filter]
      rw [← sum_fin_dite_lt (hM (geo j))
        (fun O => if query (Sl (geo j)) (cutWidth R' (Sl (geo j))) (jj (geo j)) (off (geo j)) O = qq
          then candMass j O else 0)]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : (k : ℕ) < (Sl (geo j)).m
      · rw [dif_pos hk]
        have hrqk : rq' (j, k) = (j, query (Sl (geo j)) (cutWidth R' (Sl (geo j))) (jj (geo j))
            (off (geo j)) ⟨k, hk⟩) := by
          simp only [hrq', dif_pos hk]
        have hiff : (rq (j, k) = ⟨(j, qq), o₀, hq₀⟩) ↔
            query (Sl (geo j)) (cutWidth R' (Sl (geo j))) (jj (geo j)) (off (geo j)) ⟨k, hk⟩ = qq := by
          rw [Subtype.ext_iff]
          show rq' (j, k) = (j, qq) ↔ _
          rw [hrqk, Prod.mk.injEq]
          simp
        have hmZk : mZ (j, k) = candMass j ⟨k, hk⟩ := by
          show (if hk' : j = j ∧ (k : ℕ) < (Sl (geo j)).m then candMass j ⟨k, hk'.2⟩ else 0) = _
          rw [dif_pos ⟨rfl, hk⟩]
        by_cases hqk : query (Sl (geo j)) (cutWidth R' (Sl (geo j))) (jj (geo j)) (off (geo j))
            ⟨k, hk⟩ = qq
        · rw [if_pos (hiff.mpr hqk), if_pos hqk, hmZk]
        · rw [if_neg (fun h => hqk (hiff.mp h)), if_neg hqk]
      · rw [dif_neg hk]
        have hmZk : mZ (j, k) = 0 := by
          show (if hk' : j = j ∧ (k : ℕ) < (Sl (geo j)).m then candMass j ⟨k, hk'.2⟩ else 0) = _
          rw [dif_neg (fun h => hk h.2)]
        rw [hmZk]
        simp
    · intro j' _ hj'
      apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      intro h
      have h1 := congrArg (fun q : Q => q.1.1) h
      have h2 : (rq' (j', k)).1 = j' := by simp only [hrq']; split_ifs <;> rfl
      exact hj' (h2.symm.trans h1)
    · intro h; exact absurd (Finset.mem_univ j) h
  -- the pointwise coherence bound
  have hratio : ∀ g, ((Sl g).ρ0 / (Sl g).ρt) ^ 2 = ε ^ (2 * h) := by
    intro g
    have hl := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.lam_pos (hSl g)
    unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ρ0
      Submission.Obl.br3_packet_preliminary_rate.PacketSystem.ρt
    rw [htg g, hεg g]
    have hl' : 0 < (Sl g).lam ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hl _
    rw [div_mul_eq_div_div, div_self hl'.ne', one_div, ← Real.rpow_neg hε0.le, neg_neg,
      ← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    congr 1
    push_cast
    ring
  set Cp : ℝ := 4 * Cco * (2 : ℝ) ^ (b + 1) * ε ^ (2 * h) with hCpdef
  have hCp : 0 < Cp := by positivity
  have hpt : ∀ ω, 0 < p ω → mZ (Os ω) ≤ Cp * ((cand (rq (Os ω))).card : ℝ) * mbin (J ω) := by
    intro ω _
    have h1 := (hprep (J ω)).2.1 (ls ω)
    rw [hratio] at h1
    have h2 : mZ (Os ω) = candMass (J ω) (ls ω) := hmcO ω
    rw [h2, hcandO, Finset.card_map]
    exact h1
  have hlogCp : Real.log Cp ≤ ((b : ℝ) * Real.log 2 / ℓ - 2 * h) * ℓ + Real.log (8 * Cco) := by
    have hC0 : 0 < Cco := by linarith
    rw [hCpdef, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hC0.ne',
      Real.log_pow, Real.log_rpow hε0, Real.log_mul (by norm_num) hC0.ne']
    have hlε : Real.log ε = -ℓ := by rw [hℓdef, one_div, Real.log_inv, neg_neg]
    rw [hlε, show (8 : ℝ) = 2 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    field_simp
    push_cast
    ring_nf
    exact le_refl _
  -- measurable structures on the auxiliary label types
  letI : MeasurableSpace Q := ⊤
  haveI : MeasurableSingletonClass Q := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  letI : MeasurableSpace T := ⊤
  haveI : MeasurableSingletonClass T := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  -- the candidate extension
  set q₁ := candidateTable p (fun ω => rq (Os ω)) cand with hq₁def
  have hspec := @Submission.Lib.BR3PacketCredit.uniformCandidateLaw_spec Ω T Q _ _
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) p
    (fun ω => rq (Os ω)) cand hp hsum hne
  have hq₁ : ∀ z, 0 ≤ q₁ z := fun z => hspec.1 z.1 z.2
  have hq₁sum : ∑ z, q₁ z = 1 := by
    simpa only [Fintype.sum_prod_type, q₁, candidateTable] using hspec.2.2.1
  have hsupp : ∀ z : Ω × T, 0 < q₁ z → 0 < p z.1 ∧
      ∃ i ∈ cutCand R' T₀ (Sl (geo (J z.1))) (jj (geo (J z.1))) (off (geo (J z.1)))
        (clsL (J z.1)) (ls z.1), z.2 = ⟨geo (J z.1), i⟩ := by
    intro z hz
    obtain ⟨hp1, hmem⟩ := candidateTable_pos p (fun ω => rq (Os ω)) cand hz
    refine ⟨hp1, ?_⟩
    have hmem' : z.2 ∈ cand (rq (Os z.1)) := hmem
    rw [hcandO] at hmem'
    obtain ⟨i, hi, he⟩ := Finset.mem_map.mp hmem'
    exact ⟨i, hi, he.symm⟩
  -- time boxes
  have hCsval : ∀ ω, (((Cs ω : ℕ) : ℤ)) = (Sl (geo (J ω))).box ((Sl (geo (J ω))).c (ls ω)) := by
    intro ω
    apply boxFin_val hN
    · exact box_nonneg _ ((hSl _).2.2.2.2.2.2.2.2.2.2.2.2.2 (ls ω)).1.1
    · have := box_lt (Sl (geo (J ω))) ((Sl (geo (J ω))).c (ls ω))
      rw [hntg] at this
      exact_mod_cast this
  -- line cells and faithful labels
  let fl' : T × Fin N → LineCell := fun x => lineCell (Sl x.1.1) h x.1.2 ((x.2 : ℕ) : ℤ)
  let F := Set.range fl'
  letI : MeasurableSpace F := ⊤
  haveI : MeasurableSingletonClass F := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let fl : T × Fin N × Jt → F := fun x => ⟨fl' (x.1, x.2.1), (x.1, x.2.1), rfl⟩
  let Fc : Ω × T → F := fun z => fl (z.2, Cs z.1, J z.1)
  obtain ⟨t₀, -⟩ := hne ω₀ hω₀
  let rep : F → Jt → T := fun f j =>
    if hex : ∃ t ∈ clsT j, fl' (t, boxFin N hN f.1.1) = f.1 then hex.choose else t₀
  let Yb : Ω × T → T × Fin N := fun z => (rep (Fc z) (J z.1), Cs z.1)
  -- (list) the query from the time box, a candidate and the label
  have hQ1 : conditional (tableMeasure q₁) (fun z => rq (Os z.1))
      (fun z => (Cs z.1, z.2, J z.1)) ≤ Real.log (((2 * Nq + 1) ^ 2 : ℕ) : ℝ) := by
    apply conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _
      (fun y : Fin N × T × Jt => (Finset.univ : Finset Q).filter (fun q => q.1.1 = y.2.2 ∧
        q.1.2 ∈ queryList (Sl y.2.1.1) (cutWidth R' (Sl y.2.1.1)) (jj y.2.1.1) (off y.2.1.1) Nq
          ((y.1 : ℕ) : ℤ) y.2.1.2))
    · rintro ⟨ω, t⟩ hz
      obtain ⟨hω, i, hi, hti⟩ := hsupp (ω, t) hz
      simp only at hti
      show rq (Os ω) ∈ (Finset.univ : Finset Q).filter (fun q => q.1.1 = J ω ∧
        q.1.2 ∈ queryList (Sl t.1) (cutWidth R' (Sl t.1)) (jj t.1) (off t.1) Nq
          ((Cs ω : ℕ) : ℤ) t.2)
      rw [hti]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      show (rq' (Os ω)).1 = J ω ∧ (rq' (Os ω)).2 ∈ _
      rw [hrqO]
      refine ⟨rfl, ?_⟩
      show query (Sl (geo (J ω))) (cutWidth R' (Sl (geo (J ω)))) (jj (geo (J ω)))
        (off (geo (J ω))) (ls ω) ∈ queryList (Sl (geo (J ω))) (cutWidth R' (Sl (geo (J ω))))
          (jj (geo (J ω))) (off (geo (J ω))) Nq (((Cs ω : ℕ) : ℤ)) i
      rw [hCsval]
      exact query_mem_queryList _ (Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos
        (hSl _)) _ _ _ _ i hi Nq (hNq _)
    · intro y
      have h1 : ((Finset.univ : Finset Q).filter (fun q => q.1.1 = y.2.2 ∧
          q.1.2 ∈ queryList (Sl y.2.1.1) (cutWidth R' (Sl y.2.1.1)) (jj y.2.1.1) (off y.2.1.1) Nq
            ((y.1 : ℕ) : ℤ) y.2.1.2)).card ≤ (queryList (Sl y.2.1.1) (cutWidth R' (Sl y.2.1.1))
              (jj y.2.1.1) (off y.2.1.1) Nq ((y.1 : ℕ) : ℤ) y.2.1.2).card := by
        apply Finset.card_le_card_of_injOn (fun q : Q => q.1.2)
        · intro q hq
          exact (Finset.mem_filter.mp hq).2.2
        · intro a ha c hc hac
          have ha' := (Finset.mem_filter.mp ha).2.1
          have hc' := (Finset.mem_filter.mp hc).2.1
          apply Subtype.ext
          exact Prod.ext (ha'.trans hc'.symm) hac
      have h2 := card_queryList_le (Sl y.2.1.1) (cutWidth R' (Sl y.2.1.1)) (jj y.2.1.1)
        (off y.2.1.1) Nq ((y.1 : ℕ) : ℤ) y.2.1.2
      exact_mod_cast h1.trans h2
  -- (list) the site from the aperture
  have hZ1 : conditional (tableMeasure q₁) (fun z => Os z.1)
      (fun z => (z.2, Ds z.1, J z.1)) ≤ Real.log ((B.J : ℝ) * 18 ^ 4) := by
    apply conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _
      (fun y : T × (Jt × Fin ML) × Jt =>
        if hy : (y.2.1.2 : ℕ) < L (geo y.2.1.1) then
          if hy2 : (Ap (geo y.2.1.1) ⟨y.2.1.2, hy⟩).b = endDepth (Sl (geo y.2.1.1)) ∧
              (Ap (geo y.2.1.1) ⟨y.2.1.2, hy⟩).a = endDepth (Sl (geo y.2.1.1)) then
            (Finset.univ.filter (fun O => (Sl (geo y.2.1.1)).Compat O
              (Ap (geo y.2.1.1) ⟨y.2.1.2, hy⟩))).image
                (fun O => (y.2.1.1, Fin.castLE (hM _) O))
          else ∅
        else ∅)
    · rintro ⟨ω, t⟩ hz
      obtain ⟨hω, -⟩ := hsupp (ω, t) hz
      obtain ⟨hcomp, hb, ha⟩ := hcompat ω hω
      show Os ω ∈ (if hy : _ then _ else ∅)
      split_ifs with hy hy2
      · exact Finset.mem_image.mpr ⟨ls ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcomp⟩, rfl⟩
      · exact absurd ⟨hb, ha⟩ hy2
      · exact absurd (al ω).isLt hy
    · intro y
      split_ifs with hy hy2
      · refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
        exact card_compatSites_le (hSl _) _ hy2.1 hy2.2
      · simp only [Finset.card_empty, Nat.cast_zero]
        positivity
      · simp only [Finset.card_empty, Nat.cast_zero]
        positivity
  -- the line cell of a candidate
  have hFcval : ∀ ω (i : Fin (Sl (geo (J ω))).n), (Fc (ω, ⟨geo (J ω), i⟩)).1 =
      lineCell (Sl (geo (J ω))) h i ((Sl (geo (J ω))).box ((Sl (geo (J ω))).c (ls ω))) := by
    intro ω i
    show lineCell (Sl (geo (J ω))) h i (((Cs ω : ℕ) : ℤ)) = _
    rw [hCsval]
  have hwidth : ∀ g, 0 < cutWidth R' (Sl g) := fun g => by
    unfold cutWidth
    have := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_pos (hSl g)
    positivity
  -- (list) the incoming coarse label lists the line cell and the label
  have hcoarse1 : conditional (tableMeasure q₁) (fun z => (Fc z, J z.1)) (fun z => P₀ z.1) ≤
      Real.log (LJ * (((2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) : ℕ) : ℝ)) := by
    apply conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _
      (fun P' : P => (Jlist P').biUnion (fun j => ((Finset.univ : Finset F).filter
        (fun f => f.1 ∈ incomingList (Sl (geo j)) h s (Cr (geo j)) (Vc (geo j)) (Xc (geo j))
          (anchor P') (vc P') (xc P') Kb Nv Nx)).image (fun f => (f, j))))
    · rintro ⟨ω, t⟩ hz
      obtain ⟨hω, i, hi, hti⟩ := hsupp (ω, t) hz
      simp only at hti
      show (Fc (ω, t), J ω) ∈ (Jlist (P₀ ω)).biUnion _
      rw [hti]
      refine Finset.mem_biUnion.mpr ⟨J ω, hJlist ω hω, Finset.mem_image.mpr
        ⟨Fc (ω, ⟨geo (J ω), i⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
      rw [hFcval]
      obtain ⟨hfc, hfW, hfY⟩ := hframe ω hω
      obtain ⟨ga, gv, gx⟩ := hgeom ω hω
      exact lineCell_mem_incomingList (hSl _) h (hwidth _) (jj _) (off _) (clsL (J ω)) (ls ω) i hi
        ((hSl _).2.2.2.2.2.2.2.2.2.2.2.2.2 (ls ω)).1 hs (Vc _) (Xc _) (cA ω) (WA ω) (YA ω)
        hfc hfW hfY (anchor (P₀ ω)) (vc (P₀ ω)) (xc (P₀ ω)) hCa hCv ga gv gx Kb Nv Nx hKb
        (hNv _) (hNx _)
    · intro P'
      have hK : ∀ j ∈ Jlist P', (((Finset.univ : Finset F).filter
          (fun f => f.1 ∈ incomingList (Sl (geo j)) h s (Cr (geo j)) (Vc (geo j)) (Xc (geo j))
            (anchor P') (vc P') (xc P') Kb Nv Nx)).image (fun f => (f, j))).card ≤
          (2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) := by
        intro j _
        refine Finset.card_image_le.trans ?_
        refine le_trans ?_ (card_incomingList_le (Sl (geo j)) h s (Cr (geo j)) (Vc (geo j))
          (Xc (geo j)) (anchor P') (vc P') (xc P') Kb Nv Nx)
        apply Finset.card_le_card_of_injOn (fun f : F => f.1)
        · intro f hf
          exact (Finset.mem_filter.mp hf).2
        · intro a _ c _ hac
          exact Subtype.ext hac
      have hsumle := (Finset.card_biUnion_le).trans (Finset.sum_le_sum hK)
      rw [Finset.sum_const, smul_eq_mul] at hsumle
      have hcast : (((Jlist P').biUnion (fun j => ((Finset.univ : Finset F).filter
          (fun f => f.1 ∈ incomingList (Sl (geo j)) h s (Cr (geo j)) (Vc (geo j)) (Xc (geo j))
            (anchor P') (vc P') (xc P') Kb Nv Nx)).image (fun f => (f, j)))).card : ℝ) ≤
          ((Jlist P').card : ℝ) * (((2 * Kb + 1) * ((2 * Nv + 1) ^ 2 * (2 * Nx + 1) ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast hsumle
      refine hcast.trans ?_
      exact mul_le_mul_of_nonneg_right (hLJ P') (by positivity)
  -- the incoming fine index of a sample
  have hindex : ∀ ω, 0 < p ω →
      index (W₀ ω) = fun q => ⌊WA ω q / ε ^ endDepth (Sl (geo (J ω)))⌋ := by
    intro ω hω
    funext q
    exact hbin ω hω q
  have hmesh : ∀ g, 0 < ε ^ endDepth (Sl g) := fun g => Real.rpow_pos_of_pos hε0 _
  -- (list) the fine incoming label from the aperture
  have hpredD1 : conditional (tableMeasure q₁) (fun z => W₀ z.1)
      (fun z => (Ds z.1, Fc z, J z.1)) ≤ Real.log 49 := by
    apply conditional_le_log_of_coded_lists q₁ hq₁ hq₁sum _ _ index hinj
      (fun y : (Jt × Fin ML) × F × Jt =>
        if hy : (y.1.2 : ℕ) < L (geo y.1.1) then
          fineList ((Ap (geo y.1.1) ⟨y.1.2, hy⟩).z + Vc (geo y.1.1))
            (ε ^ endDepth (Sl (geo y.1.1))) 3
        else ∅)
    · rintro ⟨ω, t⟩ hz
      obtain ⟨hω, -⟩ := hsupp (ω, t) hz
      show index (W₀ ω) ∈ (if hy : _ then _ else ∅)
      split_ifs with hy
      swap
      · exact absurd (al ω).isLt hy
      show index (W₀ ω) ∈ fineList ((Ap (geo (J ω)) (al ω)).z + Vc (geo (J ω)))
        (ε ^ endDepth (Sl (geo (J ω)))) 3
      rw [hindex ω hω]
      apply floor_mem_fineList (hmesh _) (R := 2 * ε ^ endDepth (Sl (geo (J ω))))
      · intro q
        obtain ⟨hcomp, hb, ha⟩ := hcompat ω hω
        have hW := hcomp.2.1
        rw [hb, ha, hεg] at hW
        have hn := norm_sub_le_of_inRect hW
        rw [(hframe ω hω).2.1] at hn
        have hq := (Submission.Obl.br3_packet_preliminary_rate.abs_coord_le_norm
          (WA ω - Vc (geo (J ω)) - (Ap _ (al ω)).z) q).trans hn
        have e : (WA ω - Vc (geo (J ω)) - (Ap _ (al ω)).z) q =
            WA ω q - ((Ap _ (al ω)).z + Vc (geo (J ω))) q := by
          simp only [PiLp.sub_apply, PiLp.add_apply]; ring
        rw [e] at hq
        exact hq
      · rw [mul_div_assoc, div_self (hmesh _).ne']
        norm_num
    · intro y
      split_ifs
      · rw [card_fineList]; norm_num
      · simp
  -- (list) the fine incoming label from a candidate
  have hpredX1 : conditional (tableMeasure q₁) (fun z => W₀ z.1)
      (fun z => (z.2, Fc z, J z.1)) ≤ Real.log (((2 * NX + 1) ^ 2 : ℕ) : ℝ) := by
    apply conditional_le_log_of_coded_lists q₁ hq₁ hq₁sum _ _ index hinj
      (fun y : T × F × Jt => fineList ((Sl y.1.1).V y.1.2 + Vc y.1.1)
        (ε ^ endDepth (Sl y.1.1)) NX)
    · rintro ⟨ω, t⟩ hz
      obtain ⟨hω, i, hi, hti⟩ := hsupp (ω, t) hz
      simp only at hti
      show index (W₀ ω) ∈ fineList ((Sl t.1).V t.2 + Vc t.1) (ε ^ endDepth (Sl t.1)) NX
      rw [hti, hindex ω hω]
      apply floor_mem_fineList (hmesh _) (R := cutWidth R' (Sl (geo (J ω))))
      · intro q
        have h1 := abs_V_sub_W_le_of_candidate (hwidth _) (jj _) (off _) (clsL (J ω)) (ls ω) i
          hi q
        rw [(hframe ω hω).2.1] at h1
        have e : ((Sl (geo (J ω))).V i + Vc (geo (J ω))) q = (Sl (geo (J ω))).V i q +
            Vc (geo (J ω)) q := by simp only [PiLp.add_apply]
        rw [e, abs_sub_comm]
        simp only [PiLp.sub_apply] at h1
        have e2 : (Sl (geo (J ω))).V i q - (WA ω q - Vc (geo (J ω)) q) =
            -(WA ω q - ((Sl (geo (J ω))).V i q + Vc (geo (J ω)) q)) := by ring
        rw [e2, abs_neg] at h1
        rw [abs_sub_comm]
        exact h1
      · exact hNX _
    · intro y
      rw [card_fineList]
  -- (list) the faithful label from the aperture
  have hY1 : conditional (tableMeasure q₁) Yb (fun z => (Ds z.1, Cs z.1, J z.1)) ≤
      Real.log ((((2 * Nv' + 1) ^ 2 * (2 * Nx' + 1) ^ 2 : ℕ) : ℝ)) := by
    apply conditional_le_log_of_lists q₁ hq₁ hq₁sum _ _
      (fun y : (Jt × Fin ML) × Fin N × Jt =>
        if hy : (y.1.2 : ℕ) < L (geo y.1.1) then
          ((Finset.univ : Finset F).filter (fun f => f.1 ∈ lineCellList (Sl (geo y.1.1)) h
            (Ap (geo y.1.1) ⟨y.1.2, hy⟩) Nv' Nx')).image (fun f => (rep f y.2.2, y.2.1))
        else ∅)
    · rintro ⟨ω, t⟩ hz
      obtain ⟨hω, i, hi, hti⟩ := hsupp (ω, t) hz
      simp only at hti
      split_ifs with hy
      swap
      · exact absurd (al ω).isLt hy
      obtain ⟨hcomp, hb, ha⟩ := hcompat ω hω
      have hmemF : (Fc (ω, t)).1 ∈ lineCellList (Sl (geo (J ω))) h (Ap _ (al ω)) Nv' Nx' := by
        rw [hti, hFcval]
        exact lineCell_mem_lineCellList (hSl _) h (hwidth _) (jj _) (off _) (clsL (J ω)) (ls ω)
          (Ap _ (al ω)) hcomp hb ha i hi Nv' Nx' (hNv' _) (hNx' _)
      exact Finset.mem_image.mpr ⟨Fc (ω, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmemF⟩,
        rfl⟩
    · intro y
      split_ifs with hy
      · refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
        have h1 : ((Finset.univ : Finset F).filter (fun f => f.1 ∈ lineCellList (Sl (geo y.1.1)) h
            (Ap (geo y.1.1) ⟨y.1.2, hy⟩) Nv' Nx')).card ≤
            (lineCellList (Sl (geo y.1.1)) h (Ap (geo y.1.1) ⟨y.1.2, hy⟩) Nv' Nx').card := by
          apply Finset.card_le_card_of_injOn (fun f : F => f.1)
          · intro f hf
            exact (Finset.mem_filter.mp hf).2
          · intro a _ c _ hac
            exact Subtype.ext hac
        have h2 := card_lineCellList_le (Sl (geo y.1.1)) h (Ap (geo y.1.1) ⟨y.1.2, hy⟩) Nv' Nx'
        exact_mod_cast h1.trans h2
      · simp only [Finset.card_empty, Nat.cast_zero]
        positivity
  -- the resampled faithful law
  set q₂ := resampledTable q₁ (fun z => (Fc z, J z.1)) Yb with hq₂def
  have hq₂ : ∀ y, 0 ≤ q₂ y := fun y => resampledTable_nonneg q₁ hq₁ _ _ y
  have hq₂sum : ∑ y, q₂ y = 1 := resampledTable_sum q₁ hq₁ hq₁sum _ _
  have hrs := @Submission.Lib.BR3PacketCredit.resampledLaw_spec (Ω × T) (F × Jt) (T × Fin N) _ _
    (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    q₁ (fun z => (Fc z, J z.1)) Yb hq₁
  have hCsFc : ∀ z : Ω × T, boxFin N hN (Fc z).1.1 = Cs z.1 := by
    intro z
    apply Fin.ext
    show ((Cs z.1 : ℕ) : ℤ).toNat % N = Cs z.1
    rw [Int.toNat_natCast, Nat.mod_eq_of_lt (Cs z.1).isLt]
  have hrow₂ : ∀ z : Ω × T, ∑ g, q₂ (z, g) = q₁ z := fun z => hrs.2.1 z
  have hsupp₂ : ∀ y : (Ω × T) × (T × Fin N), 0 < q₂ y →
      0 < q₁ y.1 ∧ y.2 = (rep (Fc y.1) (J y.1.1), Cs y.1.1) := by
    intro y hy
    refine ⟨?_, ?_⟩
    · have hle : q₂ (y.1, y.2) ≤ ∑ g, q₂ (y.1, g) :=
        Finset.single_le_sum (f := fun g => q₂ (y.1, g)) (fun g _ => hq₂ _) (Finset.mem_univ y.2)
      rw [hrow₂] at hle
      exact lt_of_lt_of_le hy hle
    · obtain ⟨z', hz', hco', hold'⟩ := hrs.2.2.2.2 y.1 y.2 hy
      have hF' : Fc z' = Fc y.1 := congrArg Prod.fst hco'
      have hJ' : J z'.1 = J y.1.1 := congrArg Prod.snd hco'
      rw [← hold']
      show (rep (Fc z') (J z'.1), Cs z'.1) = _
      rw [hF', hJ', ← hCsFc z', hF', hCsFc]
  -- the support of the faithful law, in terms of atoms of all localizers
  have hmemT : ∀ (j : Jt) (t : T), t ∈ clsT j ↔ ∃ i ∈ clsL j, t = ⟨geo j, i⟩ := by
    intro j t
    constructor
    · intro ht
      obtain ⟨i, hi, he⟩ := Finset.mem_map.mp ht
      exact ⟨i, hi, he.symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
  have hsuppT : ∀ y : (Ω × T) × (T × Fin N), 0 < q₂ y →
      y.1.2 ∈ clsT (J y.1.1) ∧ y.2.1 ∈ clsT (J y.1.1) ∧ y.2.2 = Cs y.1.1 ∧
        fl' (y.2.1, y.2.2) = fl' (y.1.2, y.2.2) := by
    rintro ⟨⟨ω, t⟩, r, c⟩ hy
    obtain ⟨hq1, hyY⟩ := hsupp₂ _ hy
    obtain ⟨hω, i, hi, hti⟩ := hsupp (ω, t) hq1
    simp only at hti hyY
    obtain ⟨hr, hc⟩ := Prod.mk.inj hyY
    have htcls : t ∈ clsT (J ω) := by
      rw [hti]
      refine Finset.mem_map.mpr ⟨i, ?_, rfl⟩
      unfold cutCand candidates at hi
      exact (Finset.mem_filter.mp hi).1
    have hex : ∃ t' ∈ clsT (J ω), fl' (t', boxFin N hN (Fc (ω, t)).1.1) = (Fc (ω, t)).1 :=
      ⟨t, htcls, by rw [hCsFc]⟩
    have hrep : rep (Fc (ω, t)) (J ω) = hex.choose := dif_pos hex
    have hspec' := hex.choose_spec
    rw [← hrep, hCsFc] at hspec'
    refine ⟨htcls, ?_, hc, ?_⟩
    · show r ∈ clsT (J ω)
      rw [hr]; exact hspec'.1
    · show fl' (r, c) = fl' (t, c)
      rw [hr, hc]
      exact hspec'.2
  -- the common endpoint depth and the faithful weight
  have hendg : ∀ g, endDepth (Sl g) = endDepth (Sl g₀) := by
    intro g; unfold endDepth; rw [hHPg g g₀, htg g, htg g₀]
  set u₀ := endDepth (Sl g₀) with hu₀
  set wG : T × Fin N → ℝ := fun _ => apertureWeight γ (u₀ - h) (u₀ - h) with hwG
  set eT : ℝ := 2 * δ + (Real.log 16 + γ * Real.log 2) / ℓ + κ with heT
  -- (classical) the faithful classical bound in each localizer
  have hper : ∀ j, 0 < Submission.Lib.BR3PacketFinite.Information.fiberMass q₂
      (fun y : (Ω × T) × (T × Fin N) => J y.1.1) j →
      (∑ y, condTable q₂ (fun y => J y.1.1) j y * wG y.2) +
        (conditional (tableMeasure (condTable q₂ (fun y => J y.1.1) j)) (fun y => y.1.2)
            (fun y => y.2) +
          2 * conditional (tableMeasure (condTable q₂ (fun y => J y.1.1) j)) (fun y => Cs y.1.1)
            (fun y => y.1.2)) / ℓ ≤ gcap j + (2 * γ * h + eT) := by
    intro j hj
    set qj := condTable q₂ (fun y : (Ω × T) × (T × Fin N) => J y.1.1) j with hqjdef
    have hqj : ∀ y, 0 ≤ qj y := condTable_nonneg q₂ hq₂ _ j
    have hqjsum : ∑ y, qj y = 1 := condTable_sum q₂ _ j hj
    have hsuppj : ∀ y, 0 < qj y → J y.1.1 = j ∧ 0 < q₂ y := by
      intro y hy
      simp only [hqjdef, condTable] at hy
      split_ifs at hy with hJ
      · exact ⟨hJ, (div_pos_iff_of_pos_right hj).mp hy⟩
      · exact absurd hy (lt_irrefl 0)
    obtain ⟨y₀, hy₀⟩ : ∃ y, 0 < qj y := by
      by_contra hcon
      push Not at hcon
      have : ∑ y, qj y ≤ 0 := Finset.sum_nonpos (fun y _ => hcon y)
      linarith
    obtain ⟨hJ₀, hq₀⟩ := hsuppj y₀ hy₀
    have hfact : ∀ y, 0 < qj y → ∃ i ∈ clsL j, ∃ i' ∈ clsL j, y.1.2 = ⟨geo j, i⟩ ∧
        y.2.1 = ⟨geo j, i'⟩ ∧ y.2.2 = Cs y.1.1 ∧
        lineCell (Sl (geo j)) h i' ((y.2.2 : ℕ) : ℤ) = lineCell (Sl (geo j)) h i ((y.2.2 : ℕ) : ℤ) := by
      intro y hy
      obtain ⟨hJ, hq⟩ := hsuppj y hy
      obtain ⟨ht, hr, hc, hfl⟩ := hsuppT y hq
      rw [hJ, hmemT] at ht hr
      obtain ⟨i, hi, hti⟩ := ht
      obtain ⟨i', hi', hri⟩ := hr
      refine ⟨i, hi, i', hi', hti, hri, hc, ?_⟩
      have hfl' := hfl
      rw [hti, hri] at hfl'
      exact hfl'
    have hpos : 0 < (Sl (geo j)).n := by
      obtain ⟨i, -, -⟩ := hfact y₀ hy₀
      exact Fin.pos i
    let loc : T → Fin (Sl (geo j)).n := fun t =>
      if ht : t.1 = geo j then Fin.cast (congrArg (fun g => (Sl g).n) ht) t.2 else ⟨0, hpos⟩
    have hloc : ∀ i : Fin (Sl (geo j)).n, loc ⟨geo j, i⟩ = i := by
      intro i
      show (if ht : geo j = geo j then Fin.cast (congrArg (fun g => (Sl g).n) ht) i
        else ⟨0, hpos⟩) = i
      rw [dif_pos rfl]
      rfl
    have hcap' : ∀ (U' : E2 →ₗᵢ[ℝ] E2) (z w : E2) (b' a' : ℝ), 0 ≤ b' → b' ≤ a' → a' ≤ Hc →
        ((capAtoms (Sl (geo j)).V (Sl (geo j)).X (clsL j) U' z w ((Sl (geo j)).ε ^ b')
          ((Sl (geo j)).ε ^ a')).card : ℝ) ≤
          Real.exp ((gcap j - apWeight γ b' a') * (Sl (geo j)).ℓ) := by
      intro U' z w b' a' hb' ha' hH'
      rw [hεg, hℓg]
      refine le_trans ?_ (hcap j U' z w b' a' hb' ha' hH')
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      unfold capAtoms
      apply Finset.filter_subset_filter
      intro i hi
      exact (Finset.mem_filter.mp hi).1
    have hb := hcl (Sl (geo j)) h (hSl _).1 (by rw [hεg]; exact hεsmall)
      ((hB.2.1.trans_le (hSl (geo j)).2.2.2.2.2.1).le) (hτg _) (hKg _) (hug _) qj hqj hqjsum
      (fun y => y.1.2) (fun y => y.2) loc (clsL j) Hc (gcap j) δ
      (fun y hy => by
        obtain ⟨i, -, i', -, hti, hri, -, hl⟩ := hfact y hy
        show lineCell (Sl (geo j)) h (loc y.1.2) ((y.2.2 : ℕ) : ℤ) =
          lineCell (Sl (geo j)) h (loc y.2.1) ((y.2.2 : ℕ) : ℤ)
        rw [hti, hri, hloc, hloc]
        exact hl.symm)
      (fun y _ => by
        have hc := (y.2.2).isLt
        have hnt : (Sl (geo j)).nt = ntc := hntg _
        unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.boxCenter
        rw [hnt]
        have hN' : (0 : ℝ) < 2 ^ ntc := by positivity
        have hc' : ((y.2.2 : ℕ) : ℝ) + 1 ≤ 2 ^ ntc := by
          have : (y.2.2 : ℕ) + 1 ≤ 2 ^ ntc := hc
          exact_mod_cast this
        constructor
        · positivity
        · rw [div_le_one hN']
          push_cast
          linarith)
      (fun y hy => by
        obtain ⟨i, hi, -, -, hti, -, -, -⟩ := hfact y hy
        show loc y.1.2 ∈ clsL j
        rw [hti, hloc]; exact hi)
      (fun y y' hy hy' heq => by
        obtain ⟨i, -, -, -, hti, -, -, -⟩ := hfact y hy
        obtain ⟨i₂, -, -, -, hti₂, -, -, -⟩ := hfact y' hy'
        show y.1.2 = y'.1.2
        have heq' : loc y.1.2 = loc y'.1.2 := heq
        rw [hti, hti₂, hloc, hloc] at heq'
        rw [hti, hti₂, heq'])
      (fun y hy => by
        obtain ⟨i, -, -, -, hti, -, -, -⟩ := hfact y hy
        show ‖(Sl (geo j)).V (loc y.1.2)‖ ≤ max 1 (2 * B.R) / 2 ∧
          ‖(Sl (geo j)).X (loc y.1.2)‖ ≤ max 1 (2 * B.R) / 2
        rw [hti, hloc]
        have hat := (hSl (geo j)).2.2.2.2.2.2.2.2.2.2.1 i
        have hm : B.R ≤ max 1 (2 * B.R) / 2 := by
          have := le_max_right 1 (2 * B.R)
          linarith
        exact ⟨hat.1.trans hm, hat.2.1.trans hm⟩)
      hHc hδ (hhor _) hcap'
    -- conversion to the common units
    have hcong : conditional (tableMeasure qj) (fun y => (y.2 : T × Fin N).2) (fun y => y.1.2) =
        conditional (tableMeasure qj) (fun y => Cs y.1.1) (fun y => y.1.2) :=
      conditional_congr_support qj hqj hqjsum _ _ _ _
        (fun y hy => by obtain ⟨-, -, -, -, -, -, hc, -⟩ := hfact y hy; exact hc)
        (fun y _ => rfl)
    have hlogε : Real.log (1 / (Sl (geo j)).ε) = ℓ := by rw [hεg]
    have hpt : ptDuration (Sl (geo j)) = 2 * h + Real.log 2 / ℓ := by
      unfold ptDuration; rw [htg, hℓg]
    rw [hlogε, hℓg, hpt, hendg] at hb
    rw [hcong] at hb
    have hw : ∀ y : (Ω × T) × (T × Fin N), wG y.2 = apertureWeight γ (u₀ - h) (u₀ - h) :=
      fun y => rfl
    simp only [hw]
    have e1 : gcap j + 2 * δ + Real.log 16 / ℓ + γ * (2 * h + Real.log 2 / ℓ) + κ =
        gcap j + (2 * γ * h + eT) := by
      rw [heT]; field_simp; ring
    linarith
  -- averaging the faithful bound
  have hmarg₂ : ∀ f : Ω → ℝ, ∑ y, q₂ y * f y.1.1 = ∑ ω, p ω * f ω := by
    intro f
    have h1 : ∑ y, q₂ y * f y.1.1 = ∑ z, q₁ z * f z.1 := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z _
      show ∑ g, q₂ (z, g) * f z.1 = q₁ z * f z.1
      rw [← Finset.sum_mul, hrow₂]
    rw [h1]
    have h2 := hspec.2.2.2.1 f
    simpa only [Fintype.sum_prod_type, q₁, candidateTable] using h2
  have hclassical : (∑ y, q₂ y * wG y.2) +
      (conditional (tableMeasure q₂) (fun y => y.1.2) (fun y => (y.2, J y.1.1)) +
        2 * conditional (tableMeasure q₂) (fun y => Cs y.1.1) (fun y => (y.1.2, J y.1.1))) / ℓ ≤
      (∑ ω, p ω * gcap (J ω)) + 2 * γ * h + eT := by
    have hcb := classical_bound_of_localizers q₂ hq₂ hq₂sum (fun y => y.1.2) (fun y => y.2)
      (fun y => Cs y.1.1) (fun y => J y.1.1) wG gcap (ℓ := ℓ) (κ := 2 * γ * h + eT) hper
    rw [hmarg₂ (fun ω => gcap (J ω))] at hcb
    linarith
  -- structural facts
  have hJD : conditional (tableMeasure p) J Ds ≤ 0 :=
    le_of_eq (conditional_eq_zero_of_function p hp hsum J Ds Prod.fst (fun ω _ => rfl))
  have hfiber : ∀ z : Jt × Fin M,
      ∑ o, @ite ℝ (o = z) (Classical.propDecidable (o = z)) (mc z.1 o) 0 ≤ mZ z := by
    intro z
    rw [Finset.sum_eq_single z]
    · rw [if_pos rfl]
    · intro o _ ho
      rw [if_neg ho]
    · intro hz
      exact absurd (Finset.mem_univ z) hz
  set wD : Jt × Fin ML → ℝ := fun d =>
    if hd : (d.2 : ℕ) < L (geo d.1) then
      apWeight γ (Ap (geo d.1) ⟨d.2, hd⟩).b (Ap (geo d.1) ⟨d.2, hd⟩).a
    else 0 with hwD
  have hwDO : ∀ ω, wD (Ds ω) = apWeight γ (Ap _ (al ω)).b (Ap _ (al ω)).a := by
    intro ω
    show (if hd : ((Fin.castLE (hML _) (al ω) : Fin ML) : ℕ) < L (geo (J ω)) then _ else 0) = _
    split_ifs with hd
    · rfl
    · exact absurd (al ω).isLt hd
  have hweight : ∀ ω t, 0 < p ω → t ∈ cand (rq (Os ω)) →
      wD (Ds ω) - wG (Yb (ω, t)) ≤ 2 * h + 0 := by
    intro ω t hω _
    rw [hwDO]
    obtain ⟨-, hb, ha⟩ := hcompat ω hω
    rw [hb, ha, hendg]
    show apWeight γ u₀ u₀ - apertureWeight γ (u₀ - h) (u₀ - h) ≤ 2 * h + 0
    unfold apWeight apertureWeight
    linarith
  set cD : Jt × Fin ML → Fin N := fun d =>
    if hd : (d.2 : ℕ) < L (geo d.1) then boxFin N hN (Ap (geo d.1) ⟨d.2, hd⟩).k else ⟨0, hN⟩
    with hcD
  have hCD : ∀ ω, 0 < p ω → Cs ω = cD (Ds ω) := by
    intro ω hω
    show _ = (if hd : ((Fin.castLE (hML _) (al ω) : Fin ML) : ℕ) < L (geo (J ω)) then _ else _)
    split_ifs with hd
    · obtain ⟨hcomp, -, -⟩ := hcompat ω hω
      show boxFin N hN ((Sl (geo (J ω))).box ((Sl (geo (J ω))).c (ls ω))) =
        boxFin N hN (Ap _ (al ω)).k
      rw [hcomp.1]
    · exact absurd (al ω).isLt hd
  have hCY : ∀ ω t, 0 < p ω → t ∈ cand (rq (Os ω)) → Cs ω = (Yb (ω, t)).2 :=
    fun _ _ _ _ => rfl
  have hCFJ : ∀ ω t, 0 < p ω → t ∈ cand (rq (Os ω)) →
      Cs ω = (fun x : F × Jt => boxFin N hN x.1.1.1) (Fc (ω, t), J ω) :=
    fun ω t _ _ => (hCsFc (ω, t)).symm
  have hF : ∀ ω t, 0 < p ω → t ∈ cand (rq (Os ω)) → Fc (ω, t) = fl (t, Cs ω, J ω) :=
    fun _ _ _ _ => rfl
  -- the saturation input in the assembly's form
  have hsat' : ((entropy (tableMeasure p) J + ∑ ω, p ω * Real.log ((clsT (J ω)).card : ℝ) +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mbin (J ω))) / ℓ +
      (1 / 2 : ℝ) * ∑ ω, p ω * gcap (J ω) + 2 * β * h - Δ) * ℓ ≤
      entropy (tableMeasure p) Os + (1 / 2 : ℝ) * conditional (tableMeasure p) Os Ds +
        (3 / 2 : ℝ) * ∑ ω, p ω * Real.log (mass (Os ω)) +
        (ℓ / 2) * ∑ ω, p ω * wD (Ds ω) := by
    have hc : ∀ ω, ((clsT (J ω)).card : ℝ) = ((clsL (J ω)).card : ℝ) := fun ω => by
      show (((clsL (J ω)).map (Function.Embedding.sigmaMk (β := fun g : G => Fin (Sl g).n)
        (geo (J ω)))).card : ℝ) = _
      rw [Finset.card_map]
    simp_rw [hc, hwDO]
    exact hsat
  have hagg' : ∀ q : Q, ∑ z, @ite ℝ (rq z = q) (Classical.propDecidable (rq z = q)) (mZ z) 0 ≤
      Cco * ((cand q).card : ℝ) * mbin (jq q) := by
    intro q
    refine le_trans (le_of_eq ?_) (hagg q)
    apply Finset.sum_congr rfl
    intro z _
    congr
  have hmain := iso_repayment_assembly_core p hp hsum Os Ds Cs J Os P₀ W₀ Prod.fst
    (fun (_ : Jt) (o : Jt × Fin M) => o) rq jq (fun _ => rfl) (fun _ => rfl) hjq cand clsT hne
    hsub (ℓ := ℓ) (β := β) (γ := γ) (h := h) (k := (b : ℝ) * Real.log 2 / ℓ) (kf := kf)
    (α := α) (Δ := Δ) (dd := 2) hℓ mass mc mZ mbin (Cm := 4 * Cw) (ηJ := 0) (by positivity)
    hmcnn hmassO hfiber hJD (Ca := Cco) (Cp := Cp) (e₃ := Real.log Cco)
    (e₄ := Real.log (8 * Cco)) (by linarith) hCp (fun ω _ => hmbin _) hagg' hmZnn hpt le_rfl
    hlogCp hQ1 hZ1 Fc Yb cD Prod.snd (fun x : F × Jt => boxFin N hN x.1.1.1) fl hCD hCY hCFJ
    hF hcredit hcoarse1 hpredD1 hpredX1 hY1 wD wG gcap (eT := eT) (eW := 0) hweight
    hclassical hsat'
  have hfinal := hmain
  simp only [mul_zero, zero_add, add_zero] at hfinal
  rw [heT] at hfinal
  linarith

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
