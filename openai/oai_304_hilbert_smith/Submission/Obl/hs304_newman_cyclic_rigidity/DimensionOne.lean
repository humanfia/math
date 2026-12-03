import Submission.Seed.HSPort.hs_newman.CyclicRigidity

/-!
Thickening a one-dimensional domain by a two-dimensional ball places the
data in three-space. The seed's cyclic rigidity theorem then gives the
required fixed preimages on the central slice.
-/

open Set Function Topology Metric

noncomputable section

namespace Submission.Obl.hs304_newman_cyclic_rigidity

theorem cyclic_rigidity_one
    (A : Set (EuclideanSpace ℝ (Fin 1))) (hA : IsOpen A)
    (g : A ≃ₜ A) (p : ℕ) (hp : Nat.Prime p) (hperiod : (g : A → A)^[p] = id)
    (f : A → EuclideanSpace ℝ (Fin 1)) (hf : Continuous f) (hfg : ∀ x, f (g x) = f x)
    (W : Set A) (hW : IsOpen W) (hWconn : IsConnected W)
    (hWc : IsCompact (closure W)) (hgW : g '' W = W)
    (B : Set (EuclideanSpace ℝ (Fin 1))) (hB : IsConnected B)
    (havoid : Disjoint B (f '' frontier W))
    (z : A) (hzW : z ∈ W) (hfzB : f z ∈ B)
    (hsingle : ∀ x ∈ W, f x = f z → x = z)
    (hlocal : ∃ U : Set A, IsOpen U ∧ z ∈ U ∧ U ⊆ W ∧ ∀ x ∈ U, f x = x.val) :
    ∀ y ∈ B, ∃ x ∈ W, g x = x ∧ f x = y := by
  let E := EuclideanSpace ℝ (Fin 1)
  let F := EuclideanSpace ℝ (Fin 2)
  let P := EuclideanSpace ℝ (Fin 3)
  let e : P ≃ₜ E × F :=
    (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 1) (m := 2)).toHomeomorph
  let A3 : Set P := e ⁻¹' (A ×ˢ univ)
  have hA3 : IsOpen A3 := (hA.prod isOpen_univ).preimage e.continuous
  let a : A3 ≃ₜ A × F :=
    (e.subtype (fun _ => Iff.rfl)).trans
      ((Homeomorph.Set.prod A univ).trans
        ((Homeomorph.refl A).prodCongr (Homeomorph.Set.univ F)))
  have ha (x : A3) : e x.val = ((a x).1.val, (a x).2) := rfl
  let g3 : A3 ≃ₜ A3 := (a.trans (g.prodCongr (Homeomorph.refl F))).trans a.symm
  have hg3 (x : A3) : a (g3 x) = (g (a x).1, (a x).2) := by simp [g3, Prod.map]
  have hperiod3 : (g3 : A3 → A3)^[p] = id := by
    funext x
    apply a.injective
    have hi (j : ℕ) : a ((g3 : A3 → A3)^[j] x) =
        ((g : A → A)^[j] (a x).1, (a x).2) := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply', hg3, ih, iterate_succ_apply']
    simpa [hperiod] using hi p
  let f3 : A3 → P := fun x => e.symm (f (a x).1, (a x).2)
  have hf3 : Continuous f3 :=
    e.symm.continuous.comp ((hf.comp (continuous_fst.comp a.continuous)).prodMk
      (continuous_snd.comp a.continuous))
  have hfg3 (x : A3) : f3 (g3 x) = f3 x := by simp [f3, hg3, hfg]
  let T : Set F := ball 0 1
  have hT : IsOpen T := isOpen_ball
  have h0T : (0 : F) ∈ T := mem_ball_self zero_lt_one
  let W3 : Set A3 := a ⁻¹' (W ×ˢ T)
  have hW3 : IsOpen W3 := (hW.prod hT).preimage a.continuous
  have hW3conn : IsConnected W3 :=
    a.isConnected_preimage.mpr (hWconn.prod (isConnected_ball zero_lt_one))
  have hTc : IsCompact (closure T) :=
    (isCompact_closedBall (0 : F) 1).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  have hW3c : IsCompact (closure W3) := by
    rw [show W3 = a ⁻¹' (W ×ˢ T) from rfl, ← a.preimage_closure, closure_prod_eq]
    exact a.isCompact_preimage.mpr (hWc.prod hTc)
  have hgW3 : g3 '' W3 = W3 := by
    apply Subset.antisymm
    · rintro x ⟨v, hv, rfl⟩
      change a (g3 v) ∈ W ×ˢ T
      rw [hg3]
      exact ⟨(hgW ▸ mem_image_of_mem g hv.1), hv.2⟩
    · intro x hx
      obtain ⟨v, hv, hgv⟩ := (show (a x).1 ∈ g '' W from hgW.symm ▸ hx.1)
      refine ⟨a.symm (v, (a x).2), ?_, ?_⟩
      · change a (a.symm (v, (a x).2)) ∈ W ×ˢ T
        simpa using And.intro hv hx.2
      · apply a.injective
        simp [hg3, hgv]
  let B3 : Set P := e ⁻¹' (B ×ˢ {(0 : F)})
  have hB3 : IsConnected B3 :=
    e.isConnected_preimage.mpr (hB.prod (isConnected_singleton))
  have havoid3 : Disjoint B3 (f3 '' frontier W3) := by
    apply disjoint_left.mpr
    rintro b hb ⟨x, hx, rfl⟩
    have hb' : f (a x).1 ∈ B ∧ (a x).2 = 0 := by
      simpa [B3, f3] using hb
    have hx' : a x ∈ frontier (W ×ˢ T) := by
      rwa [← a.preimage_frontier] at hx
    rw [frontier_prod_eq] at hx'
    rcases hx' with h | h
    · have hnot : (a x).2 ∉ interior T := h.2.2
      apply hnot
      rw [hT.interior_eq, hb'.2]
      exact h0T
    · exact disjoint_left.mp havoid hb'.1 ⟨(a x).1, h.1, rfl⟩
  let z3 : A3 := a.symm (z, 0)
  have hzW3 : z3 ∈ W3 := by
    change a (a.symm (z, 0)) ∈ W ×ˢ T
    simpa using And.intro hzW h0T
  have hfzB3 : f3 z3 ∈ B3 := by simp [f3, z3, B3, hfzB]
  have hsingle3 : ∀ x ∈ W3, f3 x = f3 z3 → x = z3 := by
    intro x hx heq
    have he : (f (a x).1, (a x).2) = (f z, (0 : F)) := by
      simpa [f3, z3] using congrArg e heq
    apply a.injective
    have hxz : (a x).1 = z := hsingle _ hx.1 (congrArg Prod.fst he)
    rw [show a z3 = (z, 0) from a.apply_symm_apply _]
    exact Prod.ext hxz (show (a x).2 = 0 from congrArg Prod.snd he)
  have hlocal3 : ∃ U : Set A3, IsOpen U ∧ z3 ∈ U ∧ U ⊆ W3 ∧
      ∀ x ∈ U, f3 x = x.val := by
    obtain ⟨U, hU, hzU, hUW, hid⟩ := hlocal
    refine ⟨a ⁻¹' (U ×ˢ T), (hU.prod hT).preimage a.continuous, ?_, ?_, ?_⟩
    · simp [z3, hzU, h0T]
    · intro x hx
      exact ⟨hUW hx.1, hx.2⟩
    · intro x hx
      apply e.injective
      simpa [f3, hid _ hx.1] using (ha x).symm
  intro y hyB
  let y3 : P := e.symm (y, 0)
  have hyB3 : y3 ∈ B3 := by simp [y3, B3, hyB]
  obtain ⟨x, hx, hgx, hfx⟩ := Submission.Seed.HSPort.hs_newman.cyclic_rigidity
    A3 hA3 g3 p hp hperiod3 f3 hf3 hfg3 W3 hW3 hW3conn hW3c hgW3
    B3 hB3 havoid3 z3 hzW3 hfzB3 hsingle3 hlocal3 y3 hyB3
  refine ⟨(a x).1, hx.1, ?_, ?_⟩
  · exact congrArg Prod.fst ((hg3 x).symm.trans (congrArg a hgx))
  · have he := congrArg (fun v => (e v).1) hfx
    simpa [f3, y3] using he

end Submission.Obl.hs304_newman_cyclic_rigidity
