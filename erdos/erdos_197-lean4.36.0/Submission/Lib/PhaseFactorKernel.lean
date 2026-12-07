-- Adapted from: here:o012
import Submission.Lib.PhaseFibreGeometry


/-! Character descent from a full phase group to a retained factor. The hidden kernel
is connected and acts transitively modulo the connected kernel of any character
which varies on hidden phases. -/

namespace Submission.Lib.PhaseFactorKernel

open Submission.Lib.RankedDilation Submission.Lib.PhaseFlows Submission.Lib.PhaseFibreGeometry
open Set Function MeasureTheory
open scoped Pointwise

private abbrev Freq := ℕ →₀ ℤ
private abbrev Angle := AddCircle (1 : ℝ)

/-- A compact subgroup of the circle contained in the rational angles has a common exponent. -/
private theorem bounded_order_of_rational (G : AddSubgroup Phase) (hG : IsClosed (G : Set Phase))
    (γ : Freq) (hγ : ∀ z ∈ G, characterValue γ z ∈ range (fun q : ℚ ↦ ((q : ℝ) : Angle))) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ G, n • characterValue γ z = 0 := by
  let χ : Phase →+ Angle := AddMonoidHom.mk' (characterValue γ) (characterValue_add_phase γ)
  let K := G.map χ
  have hcompact : IsCompact (K : Set Angle) := hG.isCompact.image (continuous_characterValue γ)
  have hcount : (K : Set Angle).Countable := by
    apply (countable_range (fun q : ℚ ↦ ((q : ℝ) : Angle))).mono
    rintro _ ⟨z,hz,rfl⟩
    exact hγ z hz
  have hnot : ¬ Dense (K : Set Angle) := by
    intro hd
    have hfull : (K : Set Angle) = univ := hcompact.isClosed.closure_eq.symm.trans hd.closure_eq
    have hnull := hcount.measure_zero (volume : Measure Angle)
    rw [hfull] at hnull
    exact (isOpen_univ.measure_pos (volume : Measure Angle) univ_nonempty).ne' hnull
  rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples] at hnot
  push Not at hnot
  obtain ⟨a, ha, heq⟩ := hnot
  refine ⟨addOrderOf a, Nat.pos_of_ne_zero ha, fun z hz ↦ ?_⟩
  have hk : χ z ∈ AddSubgroup.zmultiples a := heq ▸ (show χ z ∈ K from ⟨z,hz,rfl⟩)
  obtain ⟨n,hn⟩ := hk
  change addOrderOf a • χ z = 0
  rw [← hn, smul_comm, addOrderOf_nsmul_eq_zero, smul_zero]

/-- Any character trivial on the identity component of a compact phase subgroup has
finite order on the whole group. -/
theorem torsion_of_trivial_on_connected (G : AddSubgroup Phase) (hG : IsClosed (G : Set Phase))
    (γ : Freq) (hγ : ∀ z ∈ connectedComponentIn (G : Set Phase) 0, characterValue γ z = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ z ∈ G, n • characterValue γ z = 0 := by
  obtain ⟨v, hv⟩ := exists_slopes_for_subgroup G
  let u := slopeFlow v
  have hsub : range u ⊆ G := by
    rintro _ ⟨t,rfl⟩
    apply mem_of_annihilator G hG
    intro η hη
    have hv0 := (hv η).mpr fun p hp ↦ ⟨0, by simp [hη p hp]⟩
    rw [characterValue_slopeFlow, hv0, mul_zero, AddCircle.coe_zero]
  have hconn := (isPreconnected_range (continuous_slopeFlow v)).subset_connectedComponentIn
    (show (0 : Phase) ∈ range u from ⟨0,u.map_zero⟩) hsub
  apply bounded_order_of_rational G hG γ ((hv γ).mp ?_)
  let r := γ.sum (fun i n ↦ n • v i)
  by_contra hne
  have h := hγ _ (hconn (mem_range_self ((1 / 2) / r)))
  rw [characterValue_slopeFlow, show (1/2/r) * γ.sum (fun i n ↦ n • v i) = 1/2 from
    div_mul_cancel₀ _ hne] at h
  have h₁ : (1/2 : ℝ) ∈ Ico (0 : ℝ) (0+1) := by constructor <;> norm_num
  have h₀ : (0 : ℝ) ∈ Ico (0 : ℝ) (0+1) := by constructor <;> norm_num
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico h₁ h₀).mp h
  norm_num at h'

def coordinateMap (i : ℕ → ℕ) : Phase →+ Phase := AddMonoidHom.mk' (project i) fun _ _ ↦ rfl

def factorKernel (m : Model) (i : ℕ → ℕ) : AddSubgroup Phase := m.group ⊓ (coordinateMap i).ker

theorem character_pullback (i : ℕ → ℕ) (γ : Freq) (z : Phase) :
    characterValue (γ.mapDomain i) z = characterValue γ (project i z) :=
  Finsupp.sum_mapDomain_index (h := fun j (n : ℤ) ↦ n • z j)
    (fun _ ↦ zero_zsmul _) (fun _ _ _ ↦ add_zsmul _ _ _)

theorem isClosed_factorKernel {d : Model} {e : Bool → ℕ → ℕ} (hd : d.Realizes e) (i : ℕ → ℕ) :
    IsClosed ((factorKernel d i : AddSubgroup Phase) : Set Phase) := by
  have hi : Continuous (coordinateMap i) := continuous_pi fun j ↦ continuous_apply (i j)
  exact hd.2.2.1.inter (isClosed_singleton.preimage hi)

/-- Continuous descent of any phase character along a compact quotient followed
by extension from the image to the ambient phase coordinates. -/
theorem character_through_image {G : AddSubgroup Phase} (hG : IsClosed (G : Set Phase))
    (π : Phase →+ Phase) (hπ : Continuous π) (γ : Freq)
    (hker : ∀ z ∈ G, π z = 0 → characterValue γ z = 0) :
    ∃ η : Freq, ∀ z ∈ G, characterValue γ z = characterValue η (π z) := by
  let : CompactSpace G := isCompact_iff_compactSpace.mp hG.isCompact
  let H := G.map π
  have hH : IsClosed (H : Set Phase) := (hG.isCompact.image hπ).isClosed
  let proj : G →+ H := (π.comp G.subtype).codRestrict H (fun p ↦ ⟨p.1,p.2,rfl⟩)
  have hproj : Continuous proj :=
    (hπ.comp (show Continuous ((↑) : G → Phase) from continuous_subtype_val)).subtype_mk _
  have hsurj : Surjective proj := by
    rintro ⟨_,z,hz,rfl⟩
    exact ⟨⟨z,hz⟩, rfl⟩
  let χ := (evalChar γ).comp G.subtype
  have hagree {p q : G} (h : proj p = proj q) : χ p = χ q := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hker _ (p-q).property (congrArg Subtype.val (show proj (p-q) = 0 by rw [map_sub,h,sub_self]))
  have hsection := hsurj
  choose σ hσ using hsection
  let τ : H →+ Angle := AddMonoidHom.mk' (fun p ↦ χ (σ p)) (by
    intro p q
    rw [← map_add]
    exact hagree (by rw [hσ, map_add, hσ, hσ]))
  have he (p : G) : τ (proj p) = χ p := hagree (hσ _)
  have hcont : Continuous τ := by
    apply (hproj.isClosedMap.isQuotientMap hproj hsurj).continuous_iff.mpr
    rw [show τ ∘ proj = χ from funext he]
    exact (continuous_evalChar _).comp continuous_subtype_val
  obtain ⟨η,hη⟩ := exists_character_extension H hH τ hcont
  exact ⟨η, fun z hz ↦ (he ⟨z,hz⟩).symm.trans (hη (proj ⟨z,hz⟩)).symm⟩

/-- A character which vanishes on the hidden kernel is an ambient finite character of
the retained group. The descended character is continuous by the compact quotient map. -/
theorem character_descends {d m : Model} {e : Bool → ℕ → ℕ}
    (hd : d.Realizes e) (_hm : m.Realizes e) {i : ℕ → ℕ} (_hf : IsFactor d m i)
    {γ : Freq} (hγ : ∀ p ∈ factorKernel d i, characterValue γ p = 0) :
    ∃ η : Freq, ∀ z ∈ d.group, characterValue γ z = characterValue η (project i z) := by
  exact character_through_image hd.2.2.1 (coordinateMap i) (continuous_pi fun j ↦ continuous_apply (i j))
    γ (fun z hz hk ↦ hγ z ⟨hz,hk⟩)

/-- A finite-order restriction to the hidden kernel vanishes. Divisibility in the
retained character group produces an old root, and the remaining torsion character of
the full group factors through its ordinary coordinates. -/
theorem finite_order_vanishes_on_factorKernel {d m : Model} {e : Bool → ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Full e) {i : ℕ → ℕ} (hf : IsFactor d m i)
    {γ : Freq} {n : ℕ} (hn : 0 < n)
    (ht : ∀ p ∈ factorKernel d i, n • characterValue γ p = 0) :
    ∀ p ∈ factorKernel d i, characterValue γ p = 0 := by
  have hsm (p : Phase) : characterValue (n • γ) p = n • characterValue γ p := by
    change evalChar (n • γ) p = _
    rw [map_nsmul, AddMonoidHom.nsmul_apply]
    rfl
  obtain ⟨η,hη⟩ := character_descends hd hm.1 hf (γ := n • γ) (fun p hp ↦ (hsm p).trans (ht p hp))
  obtain ⟨ξ,hξ⟩ := hm.2.2.2 η n hn
  let δ := γ - ξ.mapDomain i
  have hδ (p : Phase) : evalChar δ p = characterValue γ p - characterValue ξ (project i p) := by
    dsimp only [δ]
    rw [map_sub, AddMonoidHom.sub_apply]
    exact congrArg (fun a ↦ characterValue γ p - a) (character_pullback _ _ _)
  have htor (p : Phase) (hp : p ∈ d.group) : n • evalChar δ p = 0 := by
    have hp' : project i p ∈ (m.group : Set Phase) := by
      rw [← hf.1]
      exact mem_image_of_mem _ hp
    rw [hδ, smul_sub, hξ _ hp', ← hη p hp, hsm, sub_self]
  intro p hp
  have hproj : project i p = 0 := hp.2
  have hres : p ∈ ordinaryKernel d := by
    refine ⟨hp.1, funext fun j ↦ ?_⟩
    change p (d.ordinaryCoordinate j) = 0
    rw [hf.2.2 p hp.1, hproj]
    rfl
  have hzero := torsion_vanishes_on_ordinaryKernel hd δ hn htor ⟨p,hres⟩
  rw [hδ, hproj] at hzero
  simpa [characterValue, Finsupp.sum] using hzero

/-- The hidden kernel of a full retained factor is connected. -/
theorem factorKernel_connected {d m : Model} {e : Bool → ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Full e) {i : ℕ → ℕ} (hf : IsFactor d m i) :
    IsConnected ((factorKernel d i : AddSubgroup Phase) : Set Phase) := by
  let B := factorKernel d i
  have hB := isClosed_factorKernel hd i
  obtain ⟨u,hu,hcl⟩ := exists_dense_component_flow B hB
  have hone : closure (range u) = (B : Set Phase) := by
    apply subset_antisymm
    · rw [hcl]
      exact connectedComponentIn_subset _ _
    · intro p hp
      apply mem_of_annihilator u.range.topologicalClosure u.range.isClosed_topologicalClosure
      intro γ hγ
      have hcc : ∀ z ∈ connectedComponentIn (B : Set Phase) 0, characterValue γ z = 0 := hcl ▸ hγ
      obtain ⟨n,hn,hord⟩ := torsion_of_trivial_on_connected B hB γ hcc
      exact finite_order_vanishes_on_factorKernel hd hm hf hn hord p hp
  rw [← hone]
  exact (isConnected_range hu).closure

private theorem zero_of_torsion_on_connected (K : AddSubgroup Phase) (hconn : IsConnected (K : Set Phase))
    (γ : Freq) (k : ℤ) (hk : k ≠ 0) (h : ∀ z ∈ K, k • characterValue γ z = 0) :
    ∀ z ∈ K, characterValue γ z = 0 := by
  have hfin := AddCircle.finite_torsion_of_isSMulRegular_int (1 : ℝ) k
    (IsSMulRegular.of_right_eq_zero_of_smul (fun x hx ↦ by
      rw [zsmul_eq_mul, mul_eq_zero] at hx
      exact hx.resolve_left (Int.cast_ne_zero.mpr hk)))
  have himg : characterValue γ '' (K : Set Phase) ⊆ {x : Angle | k • x = 0} := by
    rintro _ ⟨z,hz,rfl⟩
    exact h z hz
  have huniq := hfin.countable.isTotallyDisconnected _ himg
    (hconn.isPreconnected.image _ (continuous_characterValue _).continuousOn)
  exact fun z hz ↦ huniq (mem_image_of_mem _ hz) ⟨0,K.zero_mem, by simp [characterValue, Finsupp.sum]⟩

/-- If a character is nonzero on a connected hidden group B, then B acts transitively
modulo the identity component of its kernel inside the ambient connected group K. -/
theorem transitive_mod_character_kernel (K B : AddSubgroup Phase)
    (hK : IsClosed (K : Set Phase)) (hB : IsClosed (B : Set Phase))
    (hKc : IsConnected (K : Set Phase)) (hBc : IsConnected (B : Set Phase)) (hBK : B ≤ K)
    (γ : Freq) (hne : ∃ b ∈ B, characterValue γ b ≠ 0) (p : Phase) (hp : p ∈ K) :
    ∃ b ∈ B, p - b ∈ connectedComponentIn ((K ⊓ (evalChar γ).ker : AddSubgroup Phase) : Set Phase) 0 := by
  let G := K ⊓ (evalChar γ).ker
  have hG : IsClosed (G : Set Phase) := hK.inter (isClosed_singleton.preimage (continuous_evalChar γ))
  obtain ⟨u, -, hu⟩ := exists_dense_component_flow G hG
  let L := u.range.topologicalClosure
  have hL : (L : Set Phase) = connectedComponentIn (G : Set Phase) 0 := hu
  have hsum : IsClosed ((B ⊔ L : AddSubgroup Phase) : Set Phase) := by
    have hset : ((B ⊔ L : AddSubgroup Phase) : Set Phase) = Set.image2 (·+·) (B : Set Phase) (L : Set Phase) :=
      Set.ext fun _ ↦ AddSubgroup.mem_sup
    rw [hset]
    exact (hB.isCompact.add u.range.isClosed_topologicalClosure.isCompact).isClosed
  have hp' : p ∈ B ⊔ L := by
    apply mem_of_annihilator _ hsum
    intro δ hδ
    have hzeroL : ∀ z ∈ connectedComponentIn (G : Set Phase) 0, characterValue δ z = 0 := by
      rw [← hL]
      exact fun z hz ↦ hδ z (AddSubgroup.mem_sup_right hz)
    obtain ⟨n,hn,hord⟩ := torsion_of_trivial_on_connected G hG δ hzeroL
    let π : Phase →+ Phase := AddMonoidHom.pi (fun _ : ℕ ↦ evalChar γ)
    have hπ : Continuous π := continuous_pi fun _ ↦ continuous_evalChar γ
    have heval (z : Phase) : characterValue (n • δ) z = n • characterValue δ z := by
      change evalChar (n • δ) z = _
      rw [map_nsmul, AddMonoidHom.nsmul_apply]
      rfl
    obtain ⟨η,hη⟩ := character_through_image hK π hπ (n • δ) (fun z hz hzπ ↦
      (heval z).trans (hord z ⟨hz, congrFun hzπ 0⟩))
    let k := η.sum fun _ a ↦ a
    have hmul (z : Phase) (hz : z ∈ K) : n • characterValue δ z = k • characterValue γ z := by
      rw [← heval, hη z hz]
      change (∑ j ∈ η.support, η j • characterValue γ z) = (∑ j ∈ η.support, η j) • characterValue γ z
      exact Finset.sum_smul.symm
    have hk : k = 0 := by
      by_contra hk
      obtain ⟨b,hb,hbne⟩ := hne
      refine hbne (zero_of_torsion_on_connected B hBc γ k hk (fun z hz ↦ ?_) b hb)
      rw [← hmul z (hBK hz), hδ z (AddSubgroup.mem_sup_left hz), smul_zero]
    apply zero_of_torsion_on_connected K hKc δ (n : ℤ) (by exact_mod_cast hn.ne') _ p hp
    intro z hz
    rw [natCast_zsmul, hmul z hz, hk, zero_smul]
  obtain ⟨b, hb, l, hl, rfl⟩ := AddSubgroup.mem_sup.mp hp'
  exact ⟨b,hb, by simpa only [add_sub_cancel_left] using (hL ▸ hl : l ∈ connectedComponentIn (G : Set Phase) 0)⟩

/-- On an ordinary fibre of the full model, the hidden kernel covers the entire
quotient by the connected kernel of any character which varies on hidden phases. -/
theorem factorKernel_transitive {d m : Model} {e : Bool → ℕ → ℕ}
    (hd : d.Realizes e) (hm : m.Full e) {i : ℕ → ℕ} (hf : IsFactor d m i) (γ : Freq)
    (hne : ∃ b ∈ factorKernel d i, characterValue γ b ≠ 0)
    {p : Phase} (hp : p ∈ ordinaryKernel d) :
    ∃ b ∈ factorKernel d i, p - b ∈ connectedComponentIn
      ((ordinaryKernel d ⊓ (evalChar γ).ker : AddSubgroup Phase) : Set Phase) 0 := by
  obtain ⟨u, hu, hdense⟩ := exists_dense_flow hd
  let : PreconnectedSpace (ordinaryKernel d) := hdense.preconnectedSpace hu
  have hc : IsConnected (ordinaryKernel d : Set Phase) := by
    refine ⟨⟨0, (ordinaryKernel d).zero_mem⟩, ?_⟩
    have h := isPreconnected_range (show Continuous ((↑) : ordinaryKernel d → Phase) from continuous_subtype_val)
    rw [show range ((↑) : ordinaryKernel d → Phase) = (ordinaryKernel d : Set Phase) from Subtype.range_coe] at h
    exact h
  apply transitive_mod_character_kernel (ordinaryKernel d) (factorKernel d i)
    (isClosed_ordinaryKernel hd) (isClosed_factorKernel hd i) hc (factorKernel_connected hd hm hf) _ γ hne p hp
  intro z hz
  refine ⟨hz.1, funext fun j ↦ ?_⟩
  change z (d.ordinaryCoordinate j) = 0
  rw [hf.2.2 z hz.1, (show project i z = 0 from hz.2)]
  rfl

end Submission.Lib.PhaseFactorKernel
