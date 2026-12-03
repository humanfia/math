import Submission.Obl.hs304_newman_cyclic_rigidity.CyclicDegree
import Submission.Obl.hs304_newman_cyclic_rigidity.DegreeOne
import Submission.Seed.HSPort.hs_newman.EmbeddedOrientation

/-! The seed `CyclicRigidity` argument in every dimension `k + 2`. -/

open Submission.Seed.HSPort.hs_newman

set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity

/-- The degree-one obstruction for an invariant map and a prime-period action. -/
theorem cyclic_rigidity (k : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin (k + 2)))) (hA : IsOpen A)
    (g : A ≃ₜ A) (p : ℕ) (hp : Nat.Prime p) (hperiod : (g : A → A)^[p] = id)
    (f : A → EuclideanSpace ℝ (Fin (k + 2))) (hf : Continuous f) (hfg : ∀ x, f (g x) = f x)
    (W : Set A) (hW : IsOpen W) (hWconn : IsConnected W)
    (hWc : IsCompact (closure W)) (hgW : g '' W = W)
    (B : Set (EuclideanSpace ℝ (Fin (k + 2)))) (hB : IsConnected B)
    (havoid : Disjoint B (f '' frontier W))
    (z : A) (hzW : z ∈ W) (hfzB : f z ∈ B)
    (hsingle : ∀ x ∈ W, f x = f z → x = z)
    (hlocal : ∃ U : Set A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = x.val) :
    ∀ y ∈ B, ∃ x ∈ W, g x = x ∧ f x = y := by
  letI : LocallyCompactSpace A := hA.locallyCompactSpace
  letI : LocallyCompactSpace W := hW.locallyCompactSpace
  letI : PreconnectedSpace W := Subtype.preconnectedSpace hWconn.isPreconnected
  have hmemW : ∀ x : A, x ∈ W ↔ g x ∈ W := fun x =>
    (Set.ext_iff.mp (Cyclic.preimage_eq_of_image_eq g hgW) x).symm
  let gW := g.subtype hmemW
  let iW : C(W, EuclideanSpace ℝ (Fin (k + 2))) :=
    ⟨fun x => x.val.val, continuous_subtype_val.comp continuous_subtype_val⟩
  have hiW : IsOpenEmbedding iW := hA.isOpenEmbedding_subtypeVal.comp hW.isOpenEmbedding_subtypeVal
  have hzfix : g z = z := Cyclic.fixed_of_singleton_fiber (g : A → A) hfg
    (fun x hx => (hmemW x).mp hx) hzW hsingle
  obtain ⟨U, hU, hzU, hUW, hid⟩ := hlocal
  obtain ⟨P, hP, hzP, hPU, hgP⟩ := Cyclic.identity_patch_of_invariant
    g.continuous Subtype.val_injective hfg hzfix hU hzU hid
  have hpresW : Cyclic.Relative.pushLocalFamily gW
      (fun x => (Relative.embeddedEuclideanCoordinate k iW hiW x).symm 1) =
      fun x => (Relative.embeddedEuclideanCoordinate k iW hiW x).symm 1 := by
    apply Cyclic.Relative.pushLocalFamily_eq_of_identity_patch
      (Relative.embeddedEuclideanCoordinate k iW hiW)
      (Relative.embeddedEuclideanCoordinate_locallyRepresented k iW hiW)
      gW ((Subtype.val : W → A) ⁻¹' P) (hP.preimage continuous_subtype_val)
    · exact ⟨⟨z, hzW⟩, hzP⟩
    · intro x hx
      exact Subtype.ext (hgP x.val hx)
  intro y hyB
  have hy : y ∉ f '' frontier W := fun hy' => Set.disjoint_left.mp havoid hyB hy'
  obtain ⟨D⟩ := nonempty_compactifiedLocalMap_ambient hA W hW hWc ⟨f, hf⟩ y hy
  have hdegree : D.degree (Relative.orientedEuclideanCoordinate k) = 1 :=
    compactified_degree_one k (Relative.orientedEuclideanCoordinate k)
      A hA f hf W hW hWc B hB havoid z hzW hfzB hsingle
      ⟨U, hU, hzU, hUW, hid⟩ y hyB D
  have hex : ∃ x ∈ W, f x = y := by
    by_contra h
    push_neg at h
    have hzero := D.degree_eq_zero (fun x hx =>
      h (ambientClosureLift W hWc x) ((ambientClosureLift_mem_iff W hWc x).mpr hx))
      (k + 1) (Relative.orientedEuclideanCoordinate k)
    omega
  by_contra hn
  have hfree : ∀ x ∈ W, f x = y → g x ≠ x := by
    intro x hx hfx hgx
    exact hn ⟨x, hx, hgx, hfx⟩
  obtain ⟨N, hN, hKN, hcNW, hcN, hgN, horbit⟩ :=
    Cyclic.free_neighborhood_of_fiber g hp hperiod hf hfg hW hWc hgW y hy hfree
  have hNW : N ⊆ W := subset_closure.trans hcNW
  letI : LocallyCompactSpace N := hN.locallyCompactSpace
  have hmemN : ∀ x : A, x ∈ N ↔ g x ∈ N := fun x =>
    (Set.ext_iff.mp (Cyclic.preimage_eq_of_image_eq g hgN) x).symm
  let gN := g.subtype hmemN
  let j : C(N, W) := ⟨Set.inclusion hNW, continuous_subtype_val.subtype_mk _⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp j hW.isOpenEmbedding_subtypeVal hN.isOpenEmbedding_subtypeVal
  let iN := iW.comp j
  have hiN : IsOpenEmbedding iN := hiW.comp hj
  let F : C(N, EuclideanSpace ℝ (Fin (k + 2))) := ⟨fun x => f x.val, hf.comp continuous_subtype_val⟩
  obtain ⟨w, hwW, hfw⟩ := hex
  letI : Nonempty N := ⟨⟨w, hKN ⟨hwW, hfw⟩⟩⟩
  have hNperiod : (gN : N → N)^[p] = id := by
    funext x
    apply Subtype.ext
    have hsc : Semiconj (Subtype.val : N → A) gN g := fun _ => rfl
    simpa only [hperiod, id_eq] using hsc.iterate_right p x
  have hNfree : ∀ x, gN x ≠ x := by
    intro x hx
    have hv : g x.val = x.val := congrArg Subtype.val hx
    have heq : (⟨1, hp.one_lt⟩ : Fin p) = ⟨0, hp.pos⟩ :=
      horbit x.val (subset_closure x.property) (by simpa using hv)
    exact Nat.one_ne_zero (congrArg Fin.val heq)
  have hNpres := Relative.embeddedEuclideanCoordinate_preserved k j hj iW hiW
    gN gW (fun _ => rfl) hpresW
  have hFcompact : IsCompact (F ⁻¹' {y}) := by
    have hK := Cyclic.isCompact_fiber hWc hf y hy
    have hpre : F ⁻¹' {y} = (Subtype.val : N → A) ⁻¹' (W ∩ f ⁻¹' {y}) := by
      ext x
      exact ⟨fun hx => ⟨hNW x.property, hx⟩, fun hx => hx.2⟩
    rw [hpre]
    exact Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
      (by simpa only [Subtype.range_coe] using hKN)
  have hD : MapsTo D.map (OnePoint.some '' (iN '' (F ⁻¹' {y})))ᶜ
      ({((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)}ᶜ) := by
    intro b hb hzero
    have hbzero : b ∈ D.map ⁻¹' {((0 : EuclideanSpace ℝ (Fin (k + 2))) : OnePoint _)} := hzero
    rw [D.zero_fiber] at hbzero
    obtain ⟨v, ⟨hv, hvW, hfv⟩, rfl⟩ := hbzero
    let x := ambientClosureLift W hWc ⟨v, hv⟩
    have hxW : x ∈ W := (ambientClosureLift_mem_iff W hWc ⟨v, hv⟩).mpr hvW
    have hfx : f x = y := hfv
    exact hb ⟨v, ⟨⟨x, hKN ⟨hxW, hfx⟩⟩, hfx, rfl⟩, rfl⟩
  have hmap : ∀ x, D.map (OnePoint.some (iN x)) = ballCollapse y D.radius (F x) := by
    intro x
    have hxW : iN x ∈ ambientSet W := ⟨x.val, hNW x.property, rfl⟩
    exact D.map_coe ⟨iN x, subset_closure hxW⟩
  have hdvd := cyclic_dvd_localDegree k D iN hiN gN hp hNperiod hNfree hNpres F
    (fun x => hfg x.val) hFcompact hD hmap
  rw [hdegree] at hdvd
  have hdvdNat : p ∣ 1 := by exact_mod_cast hdvd
  exact hp.not_dvd_one hdvdNat

end Submission.Obl.hs304_newman_cyclic_rigidity
