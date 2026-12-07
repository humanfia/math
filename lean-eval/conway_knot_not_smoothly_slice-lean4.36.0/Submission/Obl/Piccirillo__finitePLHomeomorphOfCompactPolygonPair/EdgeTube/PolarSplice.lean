-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/PolarSplice.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.TraceFormulas

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter LeanEval.KnotTheory
open scoped Topology

private noncomputable def polarClock (a : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  (2*a)⁻¹ • (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ a)

private theorem polarClock_apply (a t : ℝ) : polarClock a t = (t+a)/(2*a) := by
  change (2*a)⁻¹*(t+a) = _
  rw [div_eq_inv_mul]

private theorem polarClock_mem {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a) :
    polarClock a t ∈ Icc (0:ℝ) 1 := by
  rw [polarClock_apply]
  have j := abs_le.mp ht
  exact ⟨div_nonneg (by linarith [j.1]) (by positivity),(div_le_one (by positivity)).mpr (by linarith [j.2])⟩

/-- Replace the central interval of a parametrized axis by a crosscut with
the same ends. The axial clock on both polar connectors is kept exactly. -/
noncomputable def polarSplice (k f : ℝ → R3) (a t : ℝ) : R3 :=
  if |t| ≤ a then f (polarClock a t) else k t

private theorem splice_joint {k f : ℝ → R3} {a t : ℝ} (ha : 0 < a)
    (left : f 0 = k (-a)) (right : f 1 = k a) (edge : |t| = a) : f (polarClock a t) = k t := by
  rcases (abs_eq ha.le).mp edge with e | e <;> subst t
  · rw [polarClock_apply,show (a+a)/(2*a) = 1 by field_simp [ha.ne']; ring,right]
  · rw [polarClock_apply,neg_add_cancel,zero_div,left]

theorem polarSplice_eq_connector {k f : ℝ → R3} {a t : ℝ} (ha : 0 < a)
    (left : f 0 = k (-a)) (right : f 1 = k a) (outer : a ≤ |t|) : polarSplice k f a t = k t := by
  unfold polarSplice
  split_ifs with inside
  · exact splice_joint ha left right (inside.antisymm outer)
  · rfl

theorem continuous_polarSplice {k f : ℝ → R3} {a : ℝ} (ha : 0 < a)
    (ck : Continuous k) (cf : Continuous f) (left : f 0 = k (-a)) (right : f 1 = k a) :
    Continuous (polarSplice k f a) := by
  apply Continuous.if_le (cf.comp (polarClock a).continuous_of_finiteDimensional) ck continuous_abs continuous_const
  exact fun _ => splice_joint ha left right

theorem polarSplice_injOn {k f : ℝ → R3} {a b : ℝ} (ha : 0 < a)
    (ik : Function.Injective k) (ij : InjOn f (Icc 0 1))
    (split : Disjoint (f '' Icc 0 1) (k '' {t | |t| ∈ Ioc a b})) :
    InjOn (polarSplice k f a) (Icc (-b) b) := by
  have dis {t s : ℝ} (small : |t| ≤ a) (large : a < |s|) (bound : s ∈ Icc (-b) b) :
      f (polarClock a t) ≠ k s := fun eq => disjoint_left.mp split
    (mem_image_of_mem f (polarClock_mem ha small))
    ⟨s,⟨large,abs_le.mpr bound⟩,eq.symm⟩
  intro t ht s hs eq
  by_cases u : |t| ≤ a <;> by_cases v : |s| ≤ a <;> simp only [polarSplice,u,v,ite_true,ite_false] at eq
  · have clock := ij (polarClock_mem ha u) (polarClock_mem ha v) eq
    rw [polarClock_apply,polarClock_apply,div_left_inj₀ (by positivity : 2*a ≠ 0),add_left_inj] at clock
    exact clock
  · exact False.elim (dis u (lt_of_not_ge v) hs eq)
  · exact False.elim (dis v (lt_of_not_ge u) ht eq.symm)
  · exact ik eq

theorem polarSplice_formulas {k f : ℝ → R3} {a b : ℝ} (ha : 0 < a)
    (middle : TraceFormulasOn f (Icc 0 1))
    (ends : TraceFormulasOn k {t | |t| ∈ Icc a b}) :
    TraceFormulasOn (polarSplice k f a) (Icc (-b) b) := by
  classical
  obtain ⟨F,hF⟩ := middle
  obtain ⟨G,hG⟩ := ends
  refine ⟨F.image (fun L => L.comp (polarClock a)) ∪ G,fun t ht => ?_⟩
  by_cases hit : |t| ≤ a
  · obtain ⟨L,hL,eq⟩ := hF _ (polarClock_mem ha hit)
    exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hL),by simpa [polarSplice,hit] using eq⟩
  · obtain ⟨L,hL,eq⟩ := hG t ⟨(lt_of_not_ge hit).le,abs_le.mpr ht⟩
    exact ⟨L,Finset.mem_union_right _ hL,by simpa [polarSplice,hit] using eq⟩

/-- The splice occupies exactly the crosscut and its two closed connectors,
including both joins. -/
theorem polarSplice_image {k f : ℝ → R3} {a b : ℝ} (ha : 0 < a) (ab : a ≤ b)
    (left : f 0 = k (-a)) (right : f 1 = k a) :
    polarSplice k f a '' Icc (-b) b = f '' Icc 0 1 ∪ k '' {t | |t| ∈ Icc a b} := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    by_cases hit : |t| ≤ a
    · exact Or.inl ⟨_,polarClock_mem ha hit,(ite_eq_left hit).symm⟩
    · exact Or.inr ⟨t,⟨(lt_of_not_ge hit).le,abs_le.mpr ht⟩,(ite_eq_right hit).symm⟩
  · rintro _ (⟨u,hu,rfl⟩ | ⟨t,ht,rfl⟩)
    · let t := (2*a)*u-a
      have small : |t| ≤ a := abs_le.mpr ⟨by dsimp [t]; nlinarith [hu.1],
        by dsimp [t]; nlinarith [hu.2]⟩
      refine ⟨t,abs_le.mp (small.trans ab),?_⟩
      rw [polarSplice,ite_eq_left small,polarClock_apply]
      congr 1
      dsimp [t]
      field_simp [ha.ne']
      ring
    · exact ⟨t,abs_le.mp ht.2,polarSplice_eq_connector ha left right ht.1⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
