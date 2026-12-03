import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Submission.Obl.hs304_simply_connected_cw_comparison

private def extendSequence (F : ℕ ⥤ TopCat.{0})
    (hext : ∀ (m : ℕ) (h : C(F.obj m, ℝ)), ∃ g : C(F.obj (m + 1), ℝ),
      g.comp (F.map (homOfLE (m.le_add_right 1))).hom = h)
    (n : ℕ) (h : C(F.obj n, ℝ)) : (m : ℕ) → C(F.obj m, ℝ)
  | 0 => h.comp (F.map (homOfLE (Nat.zero_le n))).hom
  | m + 1 => if hm : m + 1 ≤ n then h.comp (F.map (homOfLE hm)).hom
    else (hext m (extendSequence F hext n h m)).choose

private theorem extendSequence_before (F : ℕ ⥤ TopCat.{0})
    (hext : ∀ (m : ℕ) (h : C(F.obj m, ℝ)), ∃ g : C(F.obj (m + 1), ℝ),
      g.comp (F.map (homOfLE (m.le_add_right 1))).hom = h)
    (n : ℕ) (h : C(F.obj n, ℝ)) (m : ℕ) (hm : m ≤ n) :
    extendSequence F hext n h m = h.comp (F.map (homOfLE hm)).hom := by
  cases m with
  | zero => rfl
  | succ m => simp only [extendSequence, dite_eq_left hm]

private theorem extendSequence_at (F : ℕ ⥤ TopCat.{0})
    (hext : ∀ (m : ℕ) (h : C(F.obj m, ℝ)), ∃ g : C(F.obj (m + 1), ℝ),
      g.comp (F.map (homOfLE (m.le_add_right 1))).hom = h)
    (n : ℕ) (h : C(F.obj n, ℝ)) : extendSequence F hext n h n = h := by
  rw [extendSequence_before F hext n h n le_rfl]
  change h.comp (F.map (𝟙 n)).hom = h
  simp

private theorem extendSequence_comp (F : ℕ ⥤ TopCat.{0})
    (hext : ∀ (m : ℕ) (h : C(F.obj m, ℝ)), ∃ g : C(F.obj (m + 1), ℝ),
      g.comp (F.map (homOfLE (m.le_add_right 1))).hom = h)
    (n : ℕ) (h : C(F.obj n, ℝ)) (m : ℕ) :
    (extendSequence F hext n h (m + 1)).comp
      (F.map (homOfLE (m.le_add_right 1))).hom = extendSequence F hext n h m := by
  by_cases hm : m + 1 ≤ n
  · rw [extendSequence_before F hext n h (m + 1) hm,
      extendSequence_before F hext n h m (by omega)]
    ext x
    exact congrArg h (ConcreteCategory.congr_hom
      (F.map_comp (homOfLE (m.le_add_right 1)) (homOfLE hm)) x).symm
  · rw [extendSequence, dite_eq_right hm]
    exact (hext m (extendSequence F hext n h m)).choose_spec

/-- If real functions extend across every consecutive stage, they extend from
any chosen stage to the topological sequential colimit. -/
theorem sequentialCocone_extend_continuous (F : ℕ ⥤ TopCat.{0})
    (c : Cocone F) (hc : IsColimit c)
    (hext : ∀ (m : ℕ) (h : C(F.obj m, ℝ)), ∃ g : C(F.obj (m + 1), ℝ),
      g.comp (F.map (homOfLE (m.le_add_right 1))).hom = h)
    (n : ℕ) (h : C(F.obj n, ℝ)) :
    ∃ H : C(c.pt, ℝ), H.comp (c.ι.app n).hom = h := by
  let s : Cocone F :=
    { pt := TopCat.of ℝ
      ι := NatTrans.ofSequence (fun m ↦ TopCat.ofHom (extendSequence F hext n h m))
        (fun m ↦ by
          change F.map (homOfLE (m.le_add_right 1)) ≫
            TopCat.ofHom (extendSequence F hext n h (m + 1)) =
              TopCat.ofHom (extendSequence F hext n h m) ≫ 𝟙 _
          rw [Category.comp_id]
          exact congrArg TopCat.ofHom (extendSequence_comp F hext n h m)) }
  refine ⟨(hc.desc s).hom, ?_⟩
  have hfac := congrArg TopCat.Hom.hom (hc.fac s n)
  exact hfac.trans (extendSequence_at F hext n h)

/-- Point separation survives a sequential colimit when every real function on
a stage extends to the next one. -/
theorem sequentialCocone_separates_continuous_real (F : ℕ ⥤ TopCat.{0})
    (c : Cocone F) (hc : IsColimit c)
    (hext : ∀ (m : ℕ) (h : C(F.obj m, ℝ)), ∃ g : C(F.obj (m + 1), ℝ),
      g.comp (F.map (homOfLE (m.le_add_right 1))).hom = h)
    (hsep : ∀ n : ℕ, Set.SeparatesPoints {h : F.obj n → ℝ | Continuous h}) :
    Set.SeparatesPoints {h : c.pt → ℝ | Continuous h} := by
  intro x y hxy
  obtain ⟨n, a, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) hc) x
  obtain ⟨m, b, rfl⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) hc) y
  change c.ι.app n a ≠ c.ι.app m b at hxy
  let k := max n m
  let a' := F.map (homOfLE (le_max_left n m)) a
  let b' := F.map (homOfLE (le_max_right n m)) b
  have ha : c.ι.app k a' = c.ι.app n a :=
    ConcreteCategory.congr_hom (c.w (homOfLE (le_max_left n m))) a
  have hb : c.ι.app k b' = c.ι.app m b :=
    ConcreteCategory.congr_hom (c.w (homOfLE (le_max_right n m))) b
  have hab : a' ≠ b' := fun he ↦ hxy
    ((ha.symm.trans (congrArg (c.ι.app k) he)).trans hb)
  obtain ⟨h, hh, hne⟩ := hsep k hab
  obtain ⟨H, hH⟩ := sequentialCocone_extend_continuous F c hc hext k ⟨h, hh⟩
  refine ⟨H, H.continuous, ?_⟩
  intro he
  change H (c.ι.app n a) = H (c.ι.app m b) at he
  have hHa := ContinuousMap.congr_fun hH a'
  have hHb := ContinuousMap.congr_fun hH b'
  change H (c.ι.app k a') = h a' at hHa
  change H (c.ι.app k b') = h b' at hHb
  exact hne ((hHa.symm.trans (congrArg H ha)).trans
    (he.trans ((congrArg H hb.symm).trans hHb)))

end Submission.Obl.hs304_simply_connected_cw_comparison
