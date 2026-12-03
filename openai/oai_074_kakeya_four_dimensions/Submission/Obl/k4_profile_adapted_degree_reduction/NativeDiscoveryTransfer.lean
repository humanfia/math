import Submission.Obl.k4_profile_adapted_degree_reduction.NativeDiscoveryWitnesses
import Submission.Obl.k4_profile_adapted_degree_reduction.FineCenterBound
import Submission.Obl.k4_profile_adapted_degree_reduction.DiscoveryBoxCells

namespace Submission.Obl.k4_profile_adapted_degree_reduction

open Set MeasureTheory MvPolynomial
open Submission.Lib.K4ChartLifting Submission.Lib.K4PotentialPlaneMenus
open Submission.Lib.K4PotentialStripAtlas Submission.Lib.K4CubicTests
open ConicEngine

noncomputable section

/-- Concrete native discovery tests at one artificial carrier point.
Every row uses the SAME fine center, while directions can vary by point. -/
def NativeDiscoveryPointWith (n : ℕ) (a : ℝ) (b g P : MvPolynomial (Fin 3) ℝ)
    (center κ stripWidth rowError cubicError fitError slopeCap : ℝ)
    (z : Fin 3 → ℝ) (DirGood : P3 → Prop)
    (StateGood : ℝ → Prop := fun _ => True) : Prop :=
  ∃ xi : ℝ, StateGood xi ∧ ∃ witness : Fin (n+1) → P3,
    (∀ i, DirGood (witness i)) ∧
    (∀ i, witness i 0 = 1 ∧ ‖witness i‖ ≤ 1+4*κ) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → stripWidth^2 ≤
      |Matrix.det (Matrix.of fun r t : Fin 3 => (![witness i,witness j,witness k] r) t)|) ∧
    (∀ i, |eval z (clearedRow a b (g-C center) (fun k => witness i k))| ≤ rowError) ∧
    (∀ i, |eval z (cubicJet (fun k => witness i k) P)| ≤ cubicError) ∧
    |a*xi^2+eval z b*xi+eval z g-center| ≤ fitError ∧
    κ⁻¹/2 ≤ |2*a*xi+eval z b| ∧ |2*a*xi+eval z b| ≤ slopeCap ∧
    |eval z P+center| ≤ κ+fitError

def NativeDiscoveryPoint (n : ℕ) (a : ℝ) (b g P : MvPolynomial (Fin 3) ℝ)
    (center κ stripWidth rowError cubicError fitError slopeCap : ℝ)
    (z : Fin 3 → ℝ) : Prop :=
  NativeDiscoveryPointWith n a b g P center κ stripWidth rowError cubicError fitError slopeCap z
    (fun _ => True)

variable {Nk L : ℝ} {W : ℕ} {ω : Fin W → ℝ} {ν : Fin W → Measure Ln}
    {E : Fin W → Set Ev} {B : Fin W → ℝ} {m : ℕ} {s r : ℕ → ℝ}
    {T : ℕ → ℕ} {nw : ℕ → ℝ} {gain κ : ℝ}
    {Mf Df q : ℕ} {α e : ℝ} {C : ℕ}
    {lev : Fin C → ℕ} {γ : Fin C → Fin W} {j : Fin C → ℕ}
    {R : Fin C → Po} {A : Fin C → Set Ln} {F : Fin C → Set Ev}
    {H : Fin W → Set Ev} {d : AtlasData W C}

set_option maxHeartbeats 1000000 in
/-- Choose the ORIGINAL mesh before selecting any fine source, center
or witness tuple. Every later actual fine component then transfers its
rows, cubic jets and regular equation to its entire BOX volume carrier. -/
theorem AtlasData.Valid.exists_native_discovery_transfer_mesh_with_direction_property
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ meshMax ≤ 1/4 ∧
      ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (n : ℕ) (Source U : Set Ev) (center aL stripWidth : ℝ),
        U ⊆ d.F₂ a → Source ⊆ U →
        (∀ p ∈ U, ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
          (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
          |eval (graphPoint p.1 t) (R (d.Χ a))-
            eval (fun i : Fin 3 => graphPoint p.1 t i.castSucc) (d.P₂ a)-center| ≤
              5*d.originalFitError Nk r T α e) →
        (∀ p ∈ Source, d.ManyJetsAt n Nk α e r T j γ B aL mesh stripWidth q hq a U p) →
        ∀ (DirGood : P3 → Prop),
          (∀ p ∈ U, DirGood (d.nativeDirection T j a p)) →
        ∀ (cells : Finset (Fin 3 → ℤ)) (representative : (Fin 3 → ℤ) → Ev),
          (∀ state ∈ cells, representative state ∈ Source ∧
            d.nativeCell T j γ B aL mesh a (representative state) = state) →
          let Fr := d.frameOf T j a
          let delta := δ Nk (r d.i)
          let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
          let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
          let gn := HiddenNative.quadC Qn-Pn
          ∀ z ∈ DiscoveryCells.carrier (4*Nk^α) mesh cells,
            NativeDiscoveryPointWith n (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn Pn
              (center/delta) (Nk^α) stripWidth
              (rowBound (HiddenNative.rowCm q) (Nk^α) (Nk^α)
                ((5*d.originalFitError Nk r T α e)/delta) 0+ε)
              (pureJetConstant q hq 3*d.originalFitError Nk r T α e/delta+ε)
              ((5*d.originalFitError Nk r T α e)/delta+ε) (Nk^α+ε)
              (DiscoveryCells.unbox (4*Nk^α) z) DirGood
              (fun xi => |xi| ≤ (B (γ (d.Χ a))/delta)*(2*Nk^Mf)) := by
  let Fr := d.frameOf T j a
  let delta := δ Nk (r d.i)
  let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
  let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
  let gn := HiddenNative.quadC Qn-Pn
  let Kbox := 4*Nk^α
  let error := 5*d.originalFitError Nk r T α e
  have hN0 : 0 < Nk := zero_lt_one.trans_le hN
  have hKappa : 0 < Nk^α := Real.rpow_pos_of_pos hN0 _
  have hK : 1 ≤ Kbox := by dsimp [Kbox]; linarith [Real.one_le_rpow hN hα]
  have hd0 : 0 < delta := by dsimp [delta,δ]; positivity
  have hBw : 0 < B (γ (d.Χ a)) := hB _
  have hError : 0 < error := by dsimp [error,AtlasData.originalFitError,δ]; positivity
  obtain ⟨centerBound,hCenterBound,hCenter⟩ := hd.exists_fine_center_bound hN
    (fun w => (hB w).le) hα hj a hError.le
  let ε0 := min ε ((Nk^α)⁻¹/2)
  have hε0 : 0 < ε0 := lt_min hε (by positivity)
  have hε01 : ε0 ≤ ε := min_le_left _ _
  have hε02 : ε0 ≤ (Nk^α)⁻¹/2 := min_le_right _ _
  obtain ⟨meshTests,hmTests,hTests⟩ := exists_discovery_test_mesh
    (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn Pn
    (2*Nk^α+1) (1+4*Nk^α) ((B (γ (d.Χ a))/delta)*(2*Nk^Mf)) (centerBound/delta) hε0
  refine ⟨min meshTests (1/4),lt_min hmTests (by norm_num),min_le_right _ _,?_⟩
  intro mesh hm hsmall n Source U center aL stripWidth hUF hSU hfit hJets DirGood hDirGood cells representative hRep
  dsimp only
  intro z hz
  have hm4 : mesh ≤ 1/4 := hsmall.trans (min_le_right _ _)
  obtain ⟨code,hcode,hzcell⟩ := by
    simpa only [DiscoveryCells.carrier,mem_iUnion,exists_prop] using hz
  let anchor := representative code
  have hAnchor : anchor ∈ Source := (hRep code hcode).1
  have hAnchorU : anchor ∈ U := hSU hAnchor
  have hAnchorF : anchor ∈ d.F₂ a := hUF hAnchorU
  have hNativeCode (p : Ev) : d.nativeCell T j γ B aL mesh a p =
      fun i => ⌊NativeBaseLines.base Fr p i/mesh⌋ := d.nativeCell_eq_baseLineCode _ _ _ _ _ _ _ _
  have hAnchorCode : (fun i => ⌊NativeBaseLines.base Fr anchor i/mesh⌋) = code := by
    simpa only [← hNativeCode] using (hRep code hcode).2
  have hzCode := DiscoveryCells.unbox_code_of_mem_cell hK hm hzcell
  have hbase (p : Ev) (hp : p ∈ U) : ∀ i, |NativeBaseLines.base Fr p i| ≤ 2*Nk^α := by
    have hb := (hd.native_event_bounds hN (fun w => (hB w).le) hα hj a p (hUF hp)).2.2.2
    have hqFr : Fr.q ≠ 0 := by dsimp [Fr,AtlasData.frameOf]; positivity
    change ∀ i, |TrajectoryPlaneTemplates.nativeBase Fr p.1 ((p.2-Fr.t₀)/Fr.q) i| ≤ 2*Nk^α at hb
    rw [PacketBaseDiameter.nativeBase_eq_baseAt Fr hqFr] at hb
    exact hb
  have hzBound : ∀ i, |DiscoveryCells.unbox Kbox z i| ≤ 2*Nk^α+1 := by
    intro i
    have hh := DiscoveryCells.unbox_near_representative hK hm hzcell hAnchorCode i
    have ht := abs_add_le (DiscoveryCells.unbox Kbox z i-NativeBaseLines.base Fr anchor i)
      (NativeBaseLines.base Fr anchor i)
    rw [sub_add_cancel] at ht
    linarith [hbase anchor hAnchorU i]
  have hPointFit (p : Ev) (hp : p ∈ U) :
      |eval (graphPoint p.1 p.2) (R (d.Χ a))-
        eval (fun i : Fin 3 => graphPoint p.1 p.2 i.castSucc) (d.P₂ a)-center| ≤ error := by
    have hinc := (hd.2.2.2.2.2.2.2.2.1 a).2.1.2.2.2.2.2.2.2.2.2.2.1 p (hUF hp)
    exact hfit p hp p.2 hinc.2.2.1
  have hcBound : |center/delta| ≤ centerBound/delta := by
    rw [abs_div,abs_of_pos hd0]
    exact div_le_div_of_nonneg_right (hCenter center anchor hAnchorF (hPointFit anchor hAnchorU)) hd0.le
  let xi := (B (γ (d.Χ a))/delta)*graphPoint anchor.1 anchor.2 3
  have hxiBound : |xi| ≤ (B (γ (d.Χ a))/delta)*(2*Nk^Mf) := by
    dsimp only [xi]
    rw [abs_mul,abs_of_pos (div_pos hBw hd0)]
    exact mul_le_mul_of_nonneg_left (hd.original_hidden_event_bound hj a anchor hAnchorF) (by positivity)
  obtain ⟨event,hEvent,hDet,hRows⟩ := hd.native_discovery_witnesses hq hN hB hα hj a n U hUF
    aL mesh stripWidth center error hfit anchor (hJets anchor hAnchor)
  let dir i := fun k => d.nativeDirection T j a (event i) k
  let base i := fun k => NativeBaseLines.base Fr (event i) k
  have hdirBound i : ∀ k, |dir i k| ≤ 1+4*Nk^α := by
    intro k
    have hh : |dir i k| ≤ ‖d.nativeDirection T j a (event i)‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (d.nativeDirection T j a (event i)) k)
    exact hh.trans (hEvent i).2.2.2
  have hcloseEvent i := hTests mesh hm (hsmall.trans (min_le_left _ _))
    (DiscoveryCells.unbox Kbox z) (base i) (dir i) xi (center/delta) hzBound
    (fun k => (hbase (event i) (hEvent i).1 k).trans (by linarith)) (hdirBound i) hxiBound hcBound
    (by
      have hi := (hEvent i).2.1.trans (hRep code hcode).2
      have hc : (fun k => ⌊base i k/mesh⌋) = code := by simpa only [hNativeCode] using hi
      exact hzCode.trans hc.symm)
  have hcloseAnchor := hTests mesh hm (hsmall.trans (min_le_left _ _))
    (DiscoveryCells.unbox Kbox z) (fun k => NativeBaseLines.base Fr anchor k) (dir 0) xi (center/delta)
    hzBound (fun k => (hbase anchor hAnchorU k).trans (by linarith)) (hdirBound 0) hxiBound hcBound
    (hzCode.trans hAnchorCode.symm)
  have hActual := hd.native_discovery_event_tests hN hB hj a anchor hAnchorF center error (hPointFit anchor hAnchorU)
  refine ⟨xi,hxiBound,fun i => d.nativeDirection T j a (event i),
    fun i => hDirGood (event i) (hEvent i).1,fun i => ⟨(hEvent i).2.2.1,(hEvent i).2.2.2⟩,hDet,?_,?_,?_,?_,?_,?_⟩
  · intro i
    have hr : |discoveryTests (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn Pn
        (base i,(dir i,xi,center/delta)) 0| ≤
          rowBound (HiddenNative.rowCm q) (Nk^α) (Nk^α) (error/delta) 0 := (hRows i).1
    exact (discovery_test_transfer (hcloseEvent i 0) hr).trans (add_le_add le_rfl hε01)
  · intro i
    have hj := (hRows i).2 3 (by norm_num)
    change |discoveryTests (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn Pn
      (base i,(dir i,xi,center/delta)) 1| ≤ pureJetConstant q hq 3*d.originalFitError Nk r T α e/delta at hj
    exact (discovery_test_transfer (hcloseEvent i 1) hj).trans (add_le_add le_rfl hε01)
  · exact (discovery_test_transfer (hcloseAnchor 2) hActual.2.2.2.1).trans (add_le_add le_rfl hε01)
  · exact discovery_floor_transfer (hcloseAnchor 3) hActual.2.1 hε02
  · exact (discovery_test_transfer (hcloseAnchor 3) hActual.2.2.1).trans (add_le_add le_rfl hε01)
  · have hh := (discovery_test_transfer (hcloseAnchor 4) hActual.2.2.2.2).trans (add_le_add le_rfl hε01)
    change |eval (DiscoveryCells.unbox Kbox z) Pn+center/delta| ≤ Nk^α+error/delta+ε at hh
    simpa only [error,add_assoc] using hh

/-- The original transfer interface, with no additional direction predicate. -/
theorem AtlasData.Valid.exists_native_discovery_transfer_mesh
    (hd : d.Valid Nk L W ω ν E B m s r T nw gain κ Mf Df q α e C lev γ j R A F H)
    (hq : 2 ≤ q) (hN : 1 ≤ Nk) (hB : ∀ w, 0 < B w) (hα : 0 ≤ α)
    (hj : ∀ b, j (d.Χ b) < 2^T d.i) (a : Fin d.C₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ meshMax : ℝ, 0 < meshMax ∧ meshMax ≤ 1/4 ∧
      ∀ mesh : ℝ, 0 < mesh → mesh ≤ meshMax →
      ∀ (n : ℕ) (Source U : Set Ev) (center aL stripWidth : ℝ),
        U ⊆ d.F₂ a → Source ⊆ U →
        (∀ p ∈ U, ∀ t ∈ Icc ((j (d.Χ a) : ℝ)/(2 : ℝ)^T d.i)
          (((j (d.Χ a) : ℝ)+1)/(2 : ℝ)^T d.i),
          |eval (graphPoint p.1 t) (R (d.Χ a))-
            eval (fun i : Fin 3 => graphPoint p.1 t i.castSucc) (d.P₂ a)-center| ≤
              5*d.originalFitError Nk r T α e) →
        (∀ p ∈ Source, d.ManyJetsAt n Nk α e r T j γ B aL mesh stripWidth q hq a U p) →
        ∀ (cells : Finset (Fin 3 → ℤ)) (representative : (Fin 3 → ℤ) → Ev),
          (∀ state ∈ cells, representative state ∈ Source ∧
            d.nativeCell T j γ B aL mesh a (representative state) = state) →
          let Fr := d.frameOf T j a
          let delta := δ Nk (r d.i)
          let Qn := HiddenNative.test Fr delta (B (γ (d.Χ a))) (R (d.Χ a))
          let Pn := delta⁻¹ • NormalizedPotentialTests.normPotential Fr (d.P₂ a)
          let gn := HiddenNative.quadC Qn-Pn
          ∀ z ∈ DiscoveryCells.carrier (4*Nk^α) mesh cells,
            NativeDiscoveryPoint n (HiddenNative.quadA Qn) (HiddenNative.quadB Qn) gn Pn
              (center/delta) (Nk^α) stripWidth
              (rowBound (HiddenNative.rowCm q) (Nk^α) (Nk^α)
                ((5*d.originalFitError Nk r T α e)/delta) 0+ε)
              (pureJetConstant q hq 3*d.originalFitError Nk r T α e/delta+ε)
              ((5*d.originalFitError Nk r T α e)/delta+ε) (Nk^α+ε)
              (DiscoveryCells.unbox (4*Nk^α) z) := by
  obtain ⟨meshMax,hmMax,hm4,hTransfer⟩ :=
    hd.exists_native_discovery_transfer_mesh_with_direction_property hq hN hB hα hj a hε
  refine ⟨meshMax,hmMax,hm4,?_⟩
  intro mesh hm hsmall n Source U center aL stripWidth hUF hSU hfit hJets cells representative hRep
  dsimp only
  intro z hz
  obtain ⟨xi,hxi,witness,hgood,hdir,hdet,hrow,hcubic,hfit,hfloor,hslope,hpot⟩ :=
    hTransfer mesh hm hsmall n Source U center aL stripWidth hUF hSU hfit hJets
      (fun _ => True) (fun _ _ => trivial) cells representative hRep z hz
  exact ⟨xi,trivial,witness,hgood,hdir,hdet,hrow,hcubic,hfit,hfloor,hslope,hpot⟩

end
end Submission.Obl.k4_profile_adapted_degree_reduction
