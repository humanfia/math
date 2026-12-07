import Submission.Obl.k4_profile_adapted_degree_reduction.NativeDiscoveryEvents
import Submission.Obl.k4_profile_adapted_degree_reduction.GroupedManyBroadSources

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas Submission.Lib.K4CubicTests
open ConicEngine

noncomputable section

private theorem iterate_directional_smul (dir : Fin 3 → ℝ) (c : ℝ)
    (P : MvPolynomial (Fin 3) ℝ) (n : ℕ) :
    ((polynomialDirectionalDerivative dir)^[n] (c • P)) =
      c • ((polynomialDirectionalDerivative dir)^[n] P) := by
  have hlinear (Q : MvPolynomial (Fin 3) ℝ) :
      polynomialDirectionalDerivative dir (c • Q) = c • polynomialDirectionalDerivative dir Q := by
    simp only [polynomialDirectionalDerivative,MvPolynomial.smul_eq_C_mul,pderiv_mul,pderiv_C,
      zero_mul,zero_add,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hlinear]

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

/-- All formal pure jets of the normalized potential are the actual
whole-line jets, divided by the same old physical thickness. -/
theorem AtlasData.Valid.native_formal_jet
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (n : ℕ) (hn : 3 ≤ n) (a : Fin d.C₂)
    (l : Ln) (hl : l ∈ d.A₂ a) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    let Fr := d.frameOf T j a
    let delta := δ Nk (r d.i)
    let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
    let dir := TrajectoryPlaneTemplates.nativeDirection Fr l
    |eval (TrajectoryPlaneTemplates.nativeBase Fr l τ)
      ((polynomialDirectionalDerivative dir)^[n] Pn)| ≤
        pureJetConstant q hq n*d.originalFitError Nk r T α e/delta := by
  intro Fr delta Pn dir
  have hd0 : 0 < delta := by
    have hN0 : 0 < Nk := zero_lt_one.trans_le hN
    dsimp [delta,δ]
    positivity
  have hh := hd.native_pure_jet hq n hn a l hl τ hτ
  rw [Submission.Obl.k4_physical_parent_potential_candidates.PotentialJets.iteratedFDeriv_eq_formal] at hh
  change |eval (TrajectoryPlaneTemplates.nativeBase Fr l τ)
    ((polynomialDirectionalDerivative dir)^[n] (delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)))| ≤ _
  rw [iterate_directional_smul,MvPolynomial.smul_eval,abs_mul,abs_of_pos (inv_pos.mpr hd0)]
  calc
    _ ≤ delta⁻¹*(pureJetConstant q hq n*d.originalFitError Nk r T α e) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

/-- The actual fine component's genuine many-event tuple has cleared
rows at its ONE common fine center, and formal pure jets of EVERY order
at the witnesses themselves. No common direction palette is assumed. -/
theorem AtlasData.Valid.native_discovery_witnesses
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂)
    (n : ℕ) (U : Set Ev) (hUF : U ⊆ d.F₂ a)
    (aL mesh stripWidth center error : ℝ)
    (hfit : ∀ p ∈ U, ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
      (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
      |eval (graphPoint p.1 t) (R (d.Χ a))-
        eval (fun i : Fin 3 => graphPoint p.1 t i.castSucc) (d.P₂ a)-center| ≤ error)
    (p : Ev) (hjets : d.ManyJetsAt n Nk α e r T j γ B aL mesh stripWidth q hq a U p) :
    let Fr := d.frameOf T j a
    let delta := δ Nk (r d.i)
    let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
    let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
    let gn := HiddenNative.base Fr delta (B (γ (d.Χ a))) (R (d.Χ a)) (d.P₂ a) center
    ∃ event : Fin (n+1) → Ev,
      (∀ i, event i ∈ U ∧
        d.nativeCell T j γ B aL mesh a (event i) = d.nativeCell T j γ B aL mesh a p ∧
        (d.nativeDirection T j a (event i)) 0 = 1 ∧
        ‖d.nativeDirection T j a (event i)‖ ≤ 1+4*Nk^α) ∧
      (∀ i i' i'' : Fin (n+1), i ≠ i' → i ≠ i'' → i' ≠ i'' →
        stripWidth^2 ≤ |Matrix.det (Matrix.of fun k k' : Fin 3 =>
          (![d.nativeDirection T j a (event i),d.nativeDirection T j a (event i'),
            d.nativeDirection T j a (event i'')] k) k')|) ∧
      ∀ i, let dir := fun k => d.nativeDirection T j a (event i) k
        let base := fun k => NativeBaseLines.base Fr (event i) k
        |eval base (clearedRow (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn dir)| ≤
          rowBound (HiddenNative.rowCm q) (Nk^α) (Nk^α) (error/delta) 0 ∧
        ∀ k : ℕ, 3 ≤ k → |eval base ((polynomialDirectionalDerivative dir)^[k] Pn)| ≤
          pureJetConstant q hq k*d.originalFitError Nk r T α e/delta := by
  intro Fr delta Qn Pn gn
  obtain ⟨event,hEvent,hDet⟩ := hjets
  refine ⟨event,fun i => ⟨(hEvent i).1,(hEvent i).2.1,(hEvent i).2.2.1,(hEvent i).2.2.2.1⟩,hDet,?_⟩
  intro i
  have hpF := hUF (hEvent i).1
  have hinc := (hd.2.2.2.2.2.2.2.2.1 a).2.1.2.2.2.2.2.2.2.2.2.2.1 (event i) hpF
  have ht := (hd.native_event_bounds hN (fun w => (hB w).le) hα hj a (event i) hpF).1
  have hqFr : Fr.q ≠ 0 := by dsimp [Fr,AtlasData.frameOf]; positivity
  have hbase : (fun k => NativeBaseLines.base Fr (event i) k) =
      TrajectoryPlaneTemplates.nativeBase Fr (event i).1 (d.nativeTime T j a (event i)) := by
    change PacketBaseDiameter.baseAt Fr (event i).1 (event i).2 = _
    exact (PacketBaseDiameter.nativeBase_eq_baseAt Fr hqFr (event i).1 (event i).2).symm
  dsimp only
  change |eval (fun k => NativeBaseLines.base Fr (event i) k)
      (clearedRow (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn
        (TrajectoryPlaneTemplates.nativeDirection Fr (event i).1))| ≤ _ ∧ _
  rw [hbase]
  constructor
  · exact (hd.native_cleared_rows_of_common_fit hq hN hB hj a (event i).1 hinc.2.1
      center error (hfit (event i) (hEvent i).1) _ ht).1
  · intro k hk
    exact hd.native_formal_jet hq hN k hk a (event i).1 hinc.2.1 _ ht

end
end Submission.Obl.k4_profile_adapted_degree_reduction
