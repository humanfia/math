import Submission.P2M.Context_117b1ae4265e4a528935699c61bc0ec6
import Submission.Theorems.Thm_Geometry_Equichordal_directLimit_open_embeddings
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Tactic
                                                                    
                                       
                     

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_4419cc18849b4ecba08ee020a1003113.solution (X : ℕ → Type*) [∀ n, TopologicalSpace (X n)]
    (f : ∀ i j, i ≤ j → C(X i, X j)) [DirectedSystem X (f · · ·)]
    (hf : ∀ i j h, IsOpenEmbedding (f i j h))
    (d : ∀ n, X (n + 1) → X n)
    (hpull : ∀ n (x : X n) (y : X (n + 2)),
      d (n + 1) y = f n (n + 1) (by omega) x →
      ∃ z : X (n + 1), d n z = x ∧ f (n + 1) (n + 2) (by omega) z = y)
    (σ : DirectLimit X f → DirectLimit X f)
    (hσ : ∀ n (x : X (n + 1)), σ ⟦⟨n + 1, x⟩⟧ = ⟦⟨n, d n x⟩⟧) :
    ∀ n (x : X n),
      ∃ e : {y : X (n + 1) // d n y = x} ≃ₜ
        {y : DirectLimit X f // σ y = ⟦⟨n, x⟩⟧},
        ∀ y, (e y).val = (⟦⟨n + 1, y.val⟩⟧ : DirectLimit X f) := by
  classical
  let q : ∀ n, X n → DirectLimit X f := fun n x => ⟦⟨n, x⟩⟧
  have hqo := directLimit_open_embeddings X f hf
  have hqi : ∀ n, Function.Injective (q n) := fun n => (hqo n).injective
  have hshift : ∀ n x, σ (q (n + 1) x) = q n (d n x) := hσ
  have hpullall : ∀ i j (h : i ≤ j) (x : X i) (y : X (j + 1)),
      d j y = f i j h x →
      ∃ z : X (i + 1), d i z = x ∧
        f (i + 1) (j + 1) (Nat.succ_le_succ h) z = y := by
    intro i j h x
    induction j, h using Nat.le_induction with
    | base =>
        intro y hy
        rw [DirectedSystem.map_self'] at hy
        exact ⟨y, hy, DirectedSystem.map_self' f y⟩
    | succ j h ih =>
        intro y hy
        rw [← DirectedSystem.map_map' f h (Nat.le_succ j)] at hy
        obtain ⟨v, hv, hvy⟩ := hpull j (f i j h x) y hy
        obtain ⟨z, hz, hzv⟩ := ih v hv
        refine ⟨z, hz, ?_⟩
        rw [← DirectedSystem.map_map' f (Nat.succ_le_succ h) (Nat.le_succ (j + 1))]
        rw [hzv, hvy]
  intro n x
  let v : {y : X (n + 1) // d n y = x} →
      {y : DirectLimit X f // σ y = q n x} := fun y =>
    ⟨q (n + 1) y.val, by rw [hσ, y.property]⟩
  have hemb : IsEmbedding v :=
    ((hqo (n + 1)).isEmbedding.comp IsEmbedding.subtypeVal).codRestrict
      {y | σ y = q n x} (fun y => by
        change σ (q (n + 1) y.val) = q n x
        rw [hshift, y.property])
  have hsurj : Function.Surjective v := by
    intro y
    obtain ⟨k, a, ha⟩ := DirectLimit.exists_eq_mk f y.val
    let a' := f k (k + 1) (Nat.le_succ k) a
    have ha' : q (k + 1) a' = y.val := (DirectLimit.mk_apply k (k + 1) a _).trans ha.symm
    have heq : q k (d k a') = q n x := by rw [← hshift, ha']; exact y.property
    obtain ⟨l, hkl, hnl, hl⟩ := Quotient.eq.mp heq
    let b := f (k + 1) (l + 1) (Nat.succ_le_succ hkl) a'
    have hb : q (l + 1) b = q (k + 1) a' := DirectLimit.mk_apply _ _ _ _
    have hdb : d l b = f n l hnl x := by
      apply hqi l
      rw [← hshift, hb, hshift]
      exact heq.trans (DirectLimit.mk_apply n l x hnl).symm
    obtain ⟨z, hz, hzb⟩ := hpullall n l hnl x b hdb
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    change q (n + 1) z = y.val
    calc
      q (n + 1) z = q (l + 1) (f (n + 1) (l + 1) (Nat.succ_le_succ hnl) z) :=
        (DirectLimit.mk_apply _ _ _ _).symm
      _ = q (l + 1) b := congrArg (q (l + 1)) hzb
      _ = y.val := hb.trans ha'
  let e := Equiv.ofBijective v ⟨hemb.injective, hsurj⟩
  exact ⟨e.toHomeomorphOfIsInducing hemb.isInducing, fun _ => rfl⟩

