import Submission.P2M.Context_2ea6af85ebfb4df8bb8bf06c883b8d1e
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic
                                         
                     

open Set Topology

theorem _root_.P2M_Sol_f15483c2de3941a9b7ce98d8d6305f02.solution {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    (R : M → M → Prop) (σ : W → W) (P : W → M)
    (hσ : Continuous σ) (hP : Continuous P)
    (e : W ≃ₜ {px : M × W // R px.1 (P px.2)})
    (he : ∀ x, (e x).val = (P x, σ x))
    (J : M ≃ₜ M) (hJ : Function.Involutive J)
    (hR : ∀ p q, R p q ↔ R (J q) (J p)) :
    let H := {xy : W × W // P xy.1 = J (P xy.2)}
    ∃ S : H ≃ₜ H,
      (∀ x, (S x).val.1 = σ x.val.1 ∧ σ (S x).val.2 = x.val.2) ∧
      (∀ x, σ (S.symm x).val.1 = x.val.1 ∧ (S.symm x).val.2 = σ x.val.2) ∧
      (∀ x, P (S x).val.2 = J (P (σ x.val.1))) ∧
      ∀ F : H → H,
        (∀ x, (F x).val.1 = σ x.val.1 ∧ σ (F x).val.2 = x.val.2) → F = S := by
  classical
  dsimp only
  let H := {xy : W × W // P xy.1 = J (P xy.2)}
  have hPe : ∀ z, P (e.symm z) = z.val.1 ∧ σ (e.symm z) = z.val.2 := by
    intro z
    have hh : (P (e.symm z), σ (e.symm z)) = z.val :=
      (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply z))
    exact ⟨congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  have hrel : ∀ x, R (P x) (P (σ x)) := by
    intro x
    have hh := (e x).property
    rw [he] at hh
    exact hh
  have hpair : ∀ x : H, P x.val.2 = J (P x.val.1) := by
    intro x
    rw [x.property, hJ]
  let a : H → {px : M × W // R px.1 (P px.2)} := fun x =>
    ⟨(J (P (σ x.val.1)), x.val.2), by
      rw [hpair x]
      exact (hR _ _).mp (hrel _)⟩
  let F : H → H := fun x => ⟨(σ x.val.1, e.symm (a x)), by
    change P (σ x.val.1) = J (P (e.symm (a x)))
    rw [(hPe (a x)).1]
    exact (hJ _).symm⟩
  have hF : ∀ x : H, (F x).val.1 = σ x.val.1 ∧ σ (F x).val.2 = x.val.2 := by
    intro x
    exact ⟨rfl, (hPe (a x)).2⟩
  have hFc : Continuous F := by
    have hac : Continuous a :=
      ((J.continuous.comp (hP.comp (hσ.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact ((hσ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (e.symm.continuous.comp hac)).subtype_mk _
  let K : H → H := fun x => ⟨(x.val.2, x.val.1), hpair x⟩
  have hKc : Continuous K :=
    ((continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_fst.comp continuous_subtype_val)).subtype_mk _
  let G : H → H := K ∘ F ∘ K
  have hG : ∀ x : H, σ (G x).val.1 = x.val.1 ∧ (G x).val.2 = σ x.val.2 := by
    intro x
    exact ⟨(hF (K x)).2, rfl⟩
  have hex : ∀ u v : W, P u = P v → σ u = σ v → u = v := by
    intro u v hp hs
    apply e.injective
    apply Subtype.ext
    rw [he, he, hp, hs]
  have hFG : Function.RightInverse G F := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · exact (hF (G x)).1.trans (hG x).1
    · apply hex
      · apply J.injective
        rw [← (F (G x)).property, ← x.property, (hF (G x)).1, (hG x).1]
      · exact (hF (G x)).2.trans (hG x).2
  have hGF : Function.LeftInverse G F := by
    intro x
    apply Subtype.ext
    apply Prod.ext
    · apply hex
      · rw [(G (F x)).property, x.property, (hG (F x)).2, (hF x).2]
      · exact (hG (F x)).1.trans (hF x).1
    · exact (hG (F x)).2.trans (hF x).2
  let S : H ≃ₜ H :=
    { toFun := F
      invFun := G
      left_inv := hGF
      right_inv := hFG
      continuous_toFun := hFc
      continuous_invFun := hKc.comp (hFc.comp hKc) }
  refine ⟨S, hF, hG, ?_, ?_⟩
  · intro x
    exact (hPe (a x)).1
  · intro L hL
    funext x
    apply Subtype.ext
    apply Prod.ext
    · exact (hL x).1.trans (hF x).1.symm
    · change (L x).val.2 = (F x).val.2
      apply hex
      · apply J.injective
        rw [← (L x).property, ← (F x).property, (hL x).1, (hF x).1]
      · exact (hL x).2.trans (hF x).2.symm

