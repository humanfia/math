-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Connected/MarkedExcursion.lean, DifferentialGeometry/Topology/LoopSpace/PrimitiveCircleLift.lean, DifferentialGeometry/Topology/PiecewiseLinear/CircleLiftArc.lean, DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingExtrema.lean, DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingLiftExtrema.lean, DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianReturn.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Rolle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Submission.DG.Topology.PiecewiseLinear.PolygonCircleParametrization
import Submission.DG.Topology.LoopSpace.CircleLiftOrientation
import Submission.DG.Topology.PiecewiseLinear.CircleArcSplit
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.LocalExtr
import Submission.DG.Topology.PiecewiseLinear.BigonBoundaryCrossing
import Mathlib.Topology.Covering.AddCircle
import Submission.DG.External.CanonicalTopology.Topology.LoopSpace.Basic
import Mathlib.Topology.DiscreteSubset
import Submission.DG.Topology.FundamentalGroup.HomotopyEquiv
import Submission.DG.Topology.PiecewiseLinear.CircleParametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Connected/MarkedExcursion.lean ======
section


open Set Topology

namespace DifferentialGeometry.Topology

private theorem exists_marked_excursion_of_unmarked_max
    {Y : Type*} [ConditionallyCompleteLinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]
    {f : ℝ → Y} (hf : Continuous f) {P : Set Y} {a b x : ℝ}
    (hab : a < b) (heq : f a = f b) (haP : f a ∈ P)
    (hfinite : (P ∩ f '' Icc a b).Finite) (hx : x ∈ Ioo a b)
    (hmax : IsMaxOn f (Icc a b) x) (hxP : f x ∉ P) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ f c = f d ∧ f c ∈ P ∧
      ∀ t ∈ Ioo c d, f t ∉ P := by
  let W := P ∩ f '' Icc a b
  have haW : f a ∈ W := ⟨haP, a, ⟨le_rfl, hab.le⟩, rfl⟩
  have hvW : sSup W ∈ W := (show W.Nonempty from ⟨f a, haW⟩).csSup_mem hfinite
  have hav : f a ≤ sSup W := le_csSup hfinite.bddAbove haW
  have hvx : sSup W < f x := by
    obtain ⟨y, hy, hyf⟩ := hvW.2
    have hle : sSup W ≤ f x := hyf ▸ hmax hy
    exact lt_of_le_of_ne hle fun he => hxP (he ▸ hvW.1)
  let L := Icc a x ∩ f ⁻¹' {sSup W}
  let R := Icc x b ∩ f ⁻¹' {sSup W}
  have hL : IsCompact L := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hR : IsCompact R := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hLne : L.Nonempty := by
    obtain ⟨y, hy, hyf⟩ := intermediate_value_Icc hx.1.le hf.continuousOn ⟨hav, hvx.le⟩
    exact ⟨y, hy, hyf⟩
  have hRne : R.Nonempty := by
    have hbv : f b ≤ sSup W := heq ▸ hav
    obtain ⟨y, hy, hyf⟩ := intermediate_value_Icc' hx.2.le hf.continuousOn ⟨hbv, hvx.le⟩
    exact ⟨y, hy, hyf⟩
  obtain ⟨c, hc, hcle⟩ := hL.exists_isMaxOn hLne continuous_id.continuousOn
  obtain ⟨d, hd, hdle⟩ := hR.exists_isMinOn hRne continuous_id.continuousOn
  have hcf : f c = sSup W := hc.2
  have hdf : f d = sSup W := hd.2
  have hcx : c < x := by
    refine lt_of_le_of_ne hc.1.2 ?_
    intro he
    exact hvx.ne (hcf ▸ congrArg f he)
  have hxd : x < d := by
    refine lt_of_le_of_ne hd.1.1 ?_
    intro he
    exact hvx.ne (hdf ▸ congrArg f he).symm
  refine ⟨c, d, hc.1.1, hcx.trans hxd, hd.1.2, hcf.trans hdf.symm,
    hcf.symm ▸ hvW.1, ?_⟩
  intro t ht htP
  have htI : t ∈ Icc a b := ⟨hc.1.1.trans ht.1.le, ht.2.le.trans hd.1.2⟩
  have htv : f t ≤ sSup W := le_csSup hfinite.bddAbove ⟨htP, t, htI, rfl⟩
  by_cases htx : t ≤ x
  · obtain ⟨y, hy, hyf⟩ := intermediate_value_Icc htx hf.continuousOn ⟨htv, hvx.le⟩
    have hyL : y ∈ L := ⟨⟨htI.1.trans hy.1, hy.2⟩, hyf⟩
    have hyc : y ≤ c := hcle hyL
    linarith [ht.1, hy.1]
  · obtain ⟨y, hy, hyf⟩ :=
      intermediate_value_Icc' (le_of_not_ge htx) hf.continuousOn ⟨htv, hvx.le⟩
    have hyR : y ∈ R := ⟨⟨hy.1, hy.2.trans htI.2⟩, hyf⟩
    have hdy : d ≤ y := hdle hyR
    linarith [ht.2, hy.2]

theorem exists_marked_excursion_of_eq_endpoints
    {f : ℝ → ℝ} (hf : Continuous f) {P : Set ℝ} {a b : ℝ}
    (hab : a < b) (heq : f a = f b) (haP : f a ∈ P)
    (hfinite : (P ∩ f '' Icc a b).Finite)
    (hno : ∀ t ∈ Ioo a b, f t ∈ P → ¬ IsLocalMax f t ∧ ¬ IsLocalMin f t) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧ f c = f d ∧ f c ∈ P ∧
      ∀ t ∈ Ioo c d, f t ∉ P := by
  obtain ⟨x, hx, hextr⟩ := exists_Ioo_extr_on_Icc hab hf.continuousOn heq
  rcases hextr with hmin | hmax
  · have hxP : f x ∉ P := fun hp =>
      (hno x hx hp).2 (IsMinOn.isLocalMin hmin (Icc_mem_nhds hx.1 hx.2))
    exact exists_marked_excursion_of_unmarked_max (Y := ℝᵒᵈ)
      hf hab heq haP hfinite hx hmin hxP
  · have hxP : f x ∉ P := fun hp =>
      (hno x hx hp).1 (IsMaxOn.isLocalMax hmax (Icc_mem_nhds hx.1 hx.2))
    exact exists_marked_excursion_of_unmarked_max hf hab heq haP hfinite hx hmax hxP

theorem exists_repeated_level_of_unit_shift
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hba : b < a + 1) (hshift : f (a + 1) = f a + 1)
    (hmod : ∃ k : ℤ, f b - f a = (k : ℝ)) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ a + 1 ∧ d < c + 1 ∧ f c = f d ∧
      (f c = f a ∨ f c = f a + 1) := by
  obtain ⟨k, hk⟩ := hmod
  by_cases hk0 : k ≤ 0
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    have hfb : f b ≤ f a := by linarith
    obtain ⟨d, hd, hdf⟩ := intermediate_value_Icc hba.le hf.continuousOn
      (show f a ∈ Icc (f b) (f (a + 1)) from ⟨hfb, by linarith⟩)
    have hda : d < a + 1 := by
      refine lt_of_le_of_ne hd.2 ?_
      intro he
      rw [he, hshift] at hdf
      linarith
    exact ⟨a, d, le_rfl, hab.trans_le hd.1, hd.2, hda, hdf.symm, Or.inl rfl⟩
  · have hk1 : (1 : ℤ) ≤ k := by omega
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hfb : f a + 1 ≤ f b := by linarith
    obtain ⟨c, hc, hcf⟩ := intermediate_value_Icc hab.le hf.continuousOn
      (show f a + 1 ∈ Icc (f a) (f b) from ⟨by linarith, hfb⟩)
    have hac : a < c := by
      refine lt_of_le_of_ne hc.1 ?_
      intro he
      rw [← he] at hcf
      linarith
    exact ⟨c, a + 1, hc.1, hc.2.trans_lt hba, le_rfl, by linarith,
      hcf.trans hshift.symm, Or.inr hcf⟩

theorem exists_repeated_level_of_unit_shift_or_neg
    {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a < b) (hba : b < a + 1)
    (hshift : f (a + 1) = f a + 1 ∨ f (a + 1) = f a - 1)
    (hmod : ∃ k : ℤ, f b - f a = (k : ℝ)) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ a + 1 ∧ d < c + 1 ∧ f c = f d ∧
      (f c = f a ∨ f c = f a + 1 ∨ f c = f a - 1) := by
  rcases hshift with hplus | hminus
  · obtain ⟨c, d, hac, hcd, hda, hshort, heq, hlevel⟩ :=
      exists_repeated_level_of_unit_shift hf hab hba hplus hmod
    exact ⟨c, d, hac, hcd, hda, hshort, heq, hlevel.imp_right Or.inl⟩
  · have hgshift : -f (a + 1) = -f a + 1 := by linarith
    have hgmod : ∃ k : ℤ, -f b - -f a = (k : ℝ) := by
      obtain ⟨k, hk⟩ := hmod
      refine ⟨-k, ?_⟩
      push_cast
      linarith
    obtain ⟨c, d, hac, hcd, hda, hshort, heq, hlevel⟩ :=
      exists_repeated_level_of_unit_shift hf.neg hab hba hgshift hgmod
    simp only [Pi.neg_apply] at heq hlevel
    refine ⟨c, d, hac, hcd, hda, hshort, by linarith, ?_⟩
    rcases hlevel with hlevel | hlevel
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))

theorem exists_periodic_marked_excursion
    {f : ℝ → ℝ} (hf : Continuous f) {P : Set ℝ}
    (hperiod : (∀ t, f (t + 1) = f t + 1) ∨ (∀ t, f (t + 1) = f t - 1))
    (hP : ∀ y, y + 1 ∈ P ↔ y ∈ P)
    (hfinite : ∀ a b, (P ∩ f '' Icc a b).Finite)
    (hno : ∀ t, f t ∈ P → ¬ IsLocalMax f t ∧ ¬ IsLocalMin f t)
    {a b : ℝ} (hab : a < b) (hba : b < a + 1) (haP : f a ∈ P)
    (hmod : ∃ k : ℤ, f b - f a = (k : ℝ)) :
    ∃ c d, c < d ∧ d < c + 1 ∧ f c = f d ∧ f c ∈ P ∧
      ∀ t ∈ Ioo c d, f t ∉ P := by
  obtain ⟨u, v, -, huv, -, hshort, heq, hlevel⟩ :=
    exists_repeated_level_of_unit_shift_or_neg hf hab hba
      (hperiod.imp (fun h => h a) (fun h => h a)) hmod
  have huP : f u ∈ P := by
    rcases hlevel with hlevel | hlevel | hlevel
    · rwa [hlevel]
    · rw [hlevel]
      exact (hP (f a)).mpr haP
    · rw [hlevel]
      apply (hP (f a - 1)).mp
      convert haP using 1
      ring
  obtain ⟨c, d, huc, hcd, hdv, hfeq, hcP, hfree⟩ :=
    exists_marked_excursion_of_eq_endpoints hf huv heq huP (hfinite u v)
      (fun t _ => hno t)
  exact ⟨c, d, hcd, by linarith, hfeq, hcP, hfree⟩

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/Connected/MarkedExcursion.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/PrimitiveCircleLift.lean ======
section


open Set AddSubgroup

namespace DifferentialGeometry.Topology

theorem exists_real_lift_with_integer_shift (ρ : C(loopCircle, loopCircle)) :
    ∃ (F : C(ℝ, ℝ)) (n : ℤ),
      (∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle)) ∧
        ∀ t : ℝ, F (t + 1) = F t + (n : ℝ) := by
  have hcov := circleQuotientCovering.isCoveringMap
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (ρ 0)
  obtain ⟨F, ⟨-, hFlift⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    (ρ.comp ⟨fun t : ℝ => (t : loopCircle), AddCircle.continuous_mk' (1 : ℝ)⟩)
    0 c hc
  have hF (t : ℝ) : (F t : loopCircle) = ρ (t : loopCircle) := congrFun hFlift t
  have hz : ((F 1 - F 0 : ℝ) : loopCircle) = 0 := by
    rw [AddCircle.coe_sub, hF, hF, AddCircle.coe_period, AddCircle.coe_zero, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hz
  have hn' : F 1 = F 0 + (n : ℝ) := by
    have := hn
    simp only [zsmul_eq_mul, mul_one] at this
    linarith
  have hshift : (fun t : ℝ => F (t + 1)) = fun t => F t + (n : ℝ) := by
    refine hcov.eq_of_comp_eq
      (F.continuous.comp (continuous_id.add continuous_const))
      (F.continuous.add continuous_const) ?_ 0 ?_
    · funext t
      change (F (t + 1) : loopCircle) = ((F t + (n : ℝ) : ℝ) : loopCircle)
      rw [hF, AddCircle.coe_add_period, AddCircle.coe_add, hF]
      have hz' : ((n : ℝ) : loopCircle) = 0 := by
        apply (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr
        exact ⟨n, by simp⟩
      rw [hz', add_zero]
    · simpa only [zero_add] using hn'
  exact ⟨F, n, hF, congrFun hshift⟩

theorem integer_shift_eq_one_or_neg_one_of_surjective_fundamentalGroup
    (ρ : C(loopCircle, loopCircle)) (F : C(ℝ, ℝ)) (n : ℤ)
    (hlift : ∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle))
    (hshift : ∀ t : ℝ, F (t + 1) = F t + (n : ℝ))
    (honto : Function.Surjective (FundamentalGroup.map ρ 0)) : n = 1 ∨ n = -1 := by
  let a : ((↑) : ℝ → loopCircle) ⁻¹' {ρ 0} := ⟨F 0, hlift 0⟩
  let b : ((↑) : ℝ → loopCircle) ⁻¹' {ρ 0} :=
    ⟨F 1, by
      change (F 1 : loopCircle) = ρ 0
      simpa only [AddCircle.coe_period] using hlift 1⟩
  let s := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleGeneratorPath)
  let φ := circleQuotientCovering.fundamentalGroupToMulOpposite a
  let zn : zmultiples (1 : ℝ) := ⟨(n : ℝ), intCast_mem_zmultiples_one (R := ℝ) n⟩
  have hmon : circleQuotientCovering.isCoveringMap.monodromy
      (FundamentalGroup.map ρ 0 s).toPath a = b := by
    apply circleQuotientCovering.isCoveringMap.monodromy_eq_of_map_eq
      (Path.Homotopic.Quotient.mk (unitRealPath.map F.continuous))
    change Path.Homotopic.Quotient.mk _ =
      (Path.Homotopic.Quotient.mk (circleGeneratorPath.map ρ.continuous)).cast _ _
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk
      ((circleGeneratorPath.map ρ.continuous).cast a.property b.property)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    exact hlift (t : ℝ)
  have himage : φ (FundamentalGroup.map ρ 0 s) =
      MulOpposite.op (Multiplicative.ofAdd zn) := by
    apply circleQuotientCovering.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    rw [hmon]
    change (n : ℝ) + F 0 = F 1
    have h := hshift 0
    simpa only [zero_add, add_comm] using h.symm
  have hφonto := circleQuotientCovering.fundamentalGroupToMulOpposite_surjective a
  obtain ⟨v, hv⟩ := hφonto
    (MulOpposite.op (Multiplicative.ofAdd (⟨1, mem_zmultiples (1 : ℝ)⟩ : zmultiples (1 : ℝ))))
  obtain ⟨u, hu⟩ := honto v
  obtain ⟨k, hk⟩ := exists_zpow_fundamentalGroup_loopCircle u
  have hp : (MulOpposite.op (Multiplicative.ofAdd zn)) ^ k =
      MulOpposite.op (Multiplicative.ofAdd (⟨1, mem_zmultiples (1 : ℝ)⟩ : zmultiples (1 : ℝ))) := by
    rw [← himage, ← map_zpow, ← map_zpow, ← hk, hu, hv]
  have hr := congrArg
    (fun z : (Multiplicative (zmultiples (1 : ℝ)))ᵐᵒᵖ =>
      ((Multiplicative.toAdd z.unop : zmultiples (1 : ℝ)) : ℝ)) hp
  have hkn : k * n = 1 := by
    apply Int.cast_injective (α := ℝ)
    simpa only [MulOpposite.unop_zpow, MulOpposite.unop_op, toAdd_zpow,
      toAdd_ofAdd, AddSubgroup.coe_zsmul, zn, zsmul_eq_mul, Int.cast_mul, Int.cast_one] using hr
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hkn with ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr h

theorem exists_primitive_real_lift (ρ : C(loopCircle, loopCircle))
    (honto : Function.Surjective (FundamentalGroup.map ρ 0)) :
    ∃ F : C(ℝ, ℝ), (∀ t : ℝ, (F t : loopCircle) = ρ (t : loopCircle)) ∧
      ((∀ t : ℝ, F (t + 1) = F t + 1) ∨ (∀ t : ℝ, F (t + 1) = F t - 1)) := by
  obtain ⟨F, n, hlift, hshift⟩ := exists_real_lift_with_integer_shift ρ
  refine ⟨F, hlift, ?_⟩
  rcases integer_shift_eq_one_or_neg_one_of_surjective_fundamentalGroup
    ρ F n hlift hshift honto with hn | hn
  · exact Or.inl (fun t => by simpa [hn] using hshift t)
  · exact Or.inr (fun t => by simpa [hn, sub_eq_add_neg] using hshift t)

end DifferentialGeometry.Topology
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/PrimitiveCircleLift.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CircleLiftArc.lean ======
section


open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLSphere.exists_isPLHomeomorphOn_Icc_image_circleInterval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) (e : loopCircle ≃ₜ J)
    {a b : ℝ} (hab : a < b) (hba : b < a + 1) :
    ∃ γ : ℝ → E,
      IsPLHomeomorphOn γ (Icc 0 1) ((fun t : ℝ => (e (t : loopCircle) : E)) '' Icc a b) ∧
      γ 0 = e (a : loopCircle) ∧ γ 1 = e (b : loopCircle) := by
  let g : ℝ → E := fun t => e (t : loopCircle)
  have hg : Continuous g :=
    continuous_subtype_val.comp (e.continuous.comp (AddCircle.continuous_mk' 1))
  have hinj : InjOn g (Ico a (a + 1)) := by
    intro s hs t ht hst
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).mp
      (e.injective (Subtype.ext hst))
  have hperiod : g (a + 1) = g a := by
    change (e ((a + 1 : ℝ) : loopCircle) : E) = (e (a : loopCircle) : E)
    rw [AddCircle.coe_add_period]
  have hpq : g a ≠ g b := by
    intro h
    exact hab.ne (hinj ⟨le_rfl, by linarith⟩ ⟨hab.le, hba⟩ h)
  have hunion : g '' Icc a b ∪ g '' Icc b (a + 1) = J := by
    apply Subset.antisymm
    · rintro _ (⟨t, -, rfl⟩ | ⟨t, -, rfl⟩) <;> exact (e _).property
    · intro y hy
      have hmem : e.symm ⟨y, hy⟩ ∈
          ((↑) : ℝ → loopCircle) '' Ico a (a + 1) := by
        rw [AddCircle.coe_image_Ico_eq]
        exact mem_univ _
      obtain ⟨t, ht, he⟩ := hmem
      have hgt : g t = y := by
        change (e (t : loopCircle) : E) = y
        rw [he, e.apply_symm_apply]
      by_cases htb : t ≤ b
      · exact Or.inl ⟨t, ⟨ht.1, htb⟩, hgt⟩
      · exact Or.inr ⟨t, ⟨(not_le.mp htb).le, ht.2.le⟩, hgt⟩
  have hinter : g '' Icc a b ∩ g '' Icc b (a + 1) = {g a, g b} := by
    apply Subset.antisymm
    · rintro y ⟨⟨s, hs, rfl⟩, ⟨t, ht, hts⟩⟩
      by_cases hta : t = a + 1
      · rw [hta, hperiod] at hts
        exact mem_insert_iff.mpr (Or.inl hts.symm)
      · have hst : s = t := hinj ⟨hs.1, hs.2.trans_lt hba⟩
          ⟨hab.le.trans ht.1, lt_of_le_of_ne ht.2 hta⟩ hts.symm
        have hsb : s = b := le_antisymm hs.2 (by simpa only [hst] using ht.1)
        rw [hsb]
        exact mem_insert_of_mem _ rfl
    · intro y hy
      rcases mem_insert_iff.mp hy with hy | hy
      · subst y
        exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩,
          ⟨a + 1, ⟨hba.le, le_rfl⟩, hperiod⟩⟩
      · have hy' : y = g b := mem_singleton_iff.mp hy
        subst y
        exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hba.le⟩, rfl⟩⟩
  have hleft : (g '' Icc a b \ {g a, g b}).Nonempty := by
    let c := (a + b) / 2
    have hac : a < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    refine ⟨g c, ⟨⟨c, ⟨hac.le, hcb.le⟩, rfl⟩, ?_⟩⟩
    intro hc
    rcases mem_insert_iff.mp hc with hc | hc
    · exact hac.ne' (hinj ⟨hac.le, hcb.trans hba⟩ ⟨le_rfl, by linarith⟩ hc)
    · exact hcb.ne (hinj ⟨hac.le, hcb.trans hba⟩ ⟨hab.le, hba⟩
        (mem_singleton_iff.mp hc))
  have hright : (g '' Icc b (a + 1) \ {g a, g b}).Nonempty := by
    let c := (b + (a + 1)) / 2
    have hbc : b < c := by dsimp [c]; linarith
    have hca : c < a + 1 := by dsimp [c]; linarith
    have hac : a < c := hab.trans hbc
    refine ⟨g c, ⟨⟨c, ⟨hbc.le, hca.le⟩, rfl⟩, ?_⟩⟩
    intro hc
    rcases mem_insert_iff.mp hc with hc | hc
    · exact hac.ne' (hinj ⟨hac.le, hca⟩ ⟨le_rfl, by linarith⟩ hc)
    · exact hbc.ne' (hinj ⟨hac.le, hca⟩ ⟨hab.le, hba⟩
        (mem_singleton_iff.mp hc))
  exact hJ.exists_isPLHomeomorphOn_Icc_of_union_eq_of_inter_eq_pair
    (isCompact_Icc.image hg).isClosed (isCompact_Icc.image hg).isClosed
    hunion hpq hinter hleft hright

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CircleLiftArc.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingExtrema.lean ======
section


open Set Topology Metric

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCurveCrossingOnAt.isLocalMaxOn_surface_of_level
    {S A B U : Set E} {x : E} (hc : HasPLCurveCrossingOnAt S A B x)
    {f : E → ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContinuousOn f (S ∩ U))
    (hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B) (hmax : IsLocalMaxOn f A x) :
    IsLocalMaxOn f S x := by
  obtain ⟨W, V, φ, T, P, Q, hW, hV, hxW, hφ, hφx, hT, hP, hQ, hPT, hQT, hPQ,
    hlocal⟩ := hc
  have hsmall : ∀ᶠ y in 𝓝 x, y ∈ W ∧ y ∈ U ∧
      (y ∈ S ↔ φ y ∈ T) ∧ (y ∈ A ↔ φ y ∈ P) ∧ (y ∈ B ↔ φ y ∈ Q) ∧
      (y ∈ A → f y ≤ f x) := by
    filter_upwards [hW.mem_nhds hxW, hU.mem_nhds hxU, hlocal,
      eventually_nhdsWithin_iff.mp hmax] with y hyW hyU hy hle
    exact ⟨hyW, hyU, hy.1, hy.2.1, hy.2.2, hle⟩
  obtain ⟨O, hOO, hO, hxO⟩ := _root_.mem_nhds_iff.mp hsmall
  let ψ := Function.invFunOn φ W
  have h0V : (0 : E) ∈ V := hφx ▸ hφ.bijOn.mapsTo hxW
  have hψ0 : ψ 0 = x := by
    rw [← hφx]
    exact hφ.bijOn.invOn_invFunOn.1 hxW
  have hψc : ContinuousAt ψ 0 := hφ.isPiecewiseAffineOn_invFunOn.continuousOn.continuousAt
    (hV.mem_nhds h0V)
  have htarget : V ∩ ψ ⁻¹' O ∈ 𝓝 (0 : E) :=
    Filter.inter_mem (hV.mem_nhds h0V)
      (hψc.preimage_mem_nhds (hψ0.symm ▸ hO.mem_nhds hxO))
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp htarget
  have hcoords : ∀ z ∈ ball (0 : E) r, φ (ψ z) = z :=
    fun z hz => hφ.bijOn.invOn_invFunOn.2 (hrsub hz).1
  have hmaps : MapsTo ψ (ball (0 : E) r ∩ (T : Set E)) (S ∩ U) := by
    intro z hz
    have ho := hOO (hrsub hz.1).2
    refine ⟨ho.2.2.1.mpr ?_, ho.2.1⟩
    rw [hcoords z hz.1]
    exact hz.2
  let g : E → ℝ := fun z => f (ψ z)
  have hg : ContinuousOn g (ball (0 : E) r ∩ (T : Set E)) :=
    hf.comp (hφ.isPiecewiseAffineOn_invFunOn.continuousOn.mono
      (fun z hz => (hrsub hz.1).1)) hmaps
  have hzero : ∀ z ∈ ball (0 : E) r ∩ (T : Set E), g z = f x ↔ z ∈ Q := by
    intro z hz
    rw [show g z = f (ψ z) from rfl, hlevel _ (hmaps hz)]
    exact (hOO (hrsub hz.1).2).2.2.2.2.1.trans (by rw [hcoords z hz.1])
  have hPne : P ≠ ⊥ := by
    intro heq
    rw [heq, finrank_bot] at hP
    omega
  obtain ⟨v, hvP, hv0⟩ := P.ne_bot_iff.mp hPne
  have hvQ : v ∉ Q := by
    intro hvQ
    have hv : v ∈ (P ⊓ Q : Submodule ℝ E) := ⟨hvP, hvQ⟩
    rw [hPQ] at hv
    exact hv0 hv
  obtain ⟨ℓ, hℓv, hQℓ⟩ := Q.exists_le_ker_of_notMem hvQ
  have hQK : Q ≤ T ⊓ LinearMap.ker ℓ := le_inf hQT hQℓ
  have hKT : T ⊓ LinearMap.ker ℓ < T := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hv : v ∈ T ⊓ LinearMap.ker ℓ := heq.symm ▸ hPT hvP
    exact hℓv hv.2
  have hker : Q = T ⊓ LinearMap.ker ℓ := by
    apply Submodule.eq_of_le_of_finrank_eq hQK
    have hlo := Submodule.finrank_mono hQK
    have hhi := Submodule.finrank_lt_finrank_of_lt hKT
    omega
  let w := (ℓ v)⁻¹ • v
  have hwP : w ∈ P := P.smul_mem _ hvP
  have hℓw : ℓ w = 1 := by simp [w, hℓv]
  have hsc : Continuous (fun t : ℝ => t • w) := continuous_id.smul continuous_const
  have hn : ∀ᶠ t in 𝓝 (0 : ℝ), t • w ∈ ball (0 : E) r :=
    hsc.continuousAt.preimage_mem_nhds (by simpa using ball_mem_nhds (0 : E) hr)
  obtain ⟨a, ha, haB⟩ := Metric.mem_nhds_iff.mp hn
  have hapos : a / 2 ∈ ball (0 : ℝ) a := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos ha)]
    linarith
  have haneg : -(a / 2) ∈ ball (0 : ℝ) a := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos ha)]
    linarith
  have hside : ∀ R : Set E, Convex ℝ R → R ⊆ ball (0 : E) r ∩ (T : Set E) →
      (∀ z ∈ R, ℓ z ≠ 0) → (∃ z ∈ R, z ∈ P) → ∀ z ∈ R, g z < f x := by
    intro R hR hRsub hRne hRP
    have hconn := hR.isPreconnected.image g (hg.mono hRsub)
    have hcover : g '' R ⊆ Iio (f x) ∪ Ioi (f x) := by
      rintro _ ⟨z, hz, rfl⟩
      have hne : g z ≠ f x := by
        intro hgz
        have hzQ := (hzero z (hRsub hz)).mp hgz
        exact hRne z hz (hQℓ hzQ)
      exact hne.lt_or_gt
    have hdis : Disjoint (Iio (f x)) (Ioi (f x)) :=
      Set.disjoint_left.mpr fun z hz hz' => lt_asymm (show z < f x from hz) hz'
    rcases hconn.subset_or_subset isOpen_Iio isOpen_Ioi hdis hcover with hlt | hgt
    · exact fun z hz => hlt ⟨z, hz, rfl⟩
    · obtain ⟨z, hzR, hzP⟩ := hRP
      have hzball := (hRsub hzR).1
      have ho := hOO (hrsub hzball).2
      have hzA : ψ z ∈ A := ho.2.2.2.1.mpr (by rw [hcoords z hzball]; exact hzP)
      exact ((ho.2.2.2.2.2 hzA).not_gt (hgt ⟨z, hzR, rfl⟩)).elim
  have hle : ∀ z ∈ ball (0 : E) r ∩ (T : Set E), g z ≤ f x := by
    intro z hz
    by_cases hzQ : z ∈ Q
    · exact ((hzero z hz).mpr hzQ).le
    have hℓz : ℓ z ≠ 0 := fun heq => hzQ (hker.symm ▸ ⟨hz.2, heq⟩)
    rcases hℓz.lt_or_gt with hneg | hpos
    · apply le_of_lt (hside (ball (0 : E) r ∩ (T : Set E) ∩ {y | ℓ y < 0})
        (((convex_ball (0 : E) r).inter T.convex).inter
          (convex_halfSpace_lt ℓ.isLinear 0)) inter_subset_left
        (fun y hy => hy.2.ne) ?_ z ⟨hz, hneg⟩)
      refine ⟨-(a / 2) • w, ⟨⟨haB haneg, hPT (P.smul_mem _ hwP)⟩, ?_⟩,
        P.smul_mem _ hwP⟩
      change ℓ (-(a / 2) • w) < 0
      simpa only [map_smul, smul_eq_mul, hℓw, mul_one] using neg_lt_zero.mpr (half_pos ha)
    · apply le_of_lt (hside (ball (0 : E) r ∩ (T : Set E) ∩ {y | 0 < ℓ y})
        (((convex_ball (0 : E) r).inter T.convex).inter
          (convex_halfSpace_gt ℓ.isLinear 0)) inter_subset_left
        (fun y hy => hy.2.ne') ?_ z ⟨hz, hpos⟩)
      refine ⟨(a / 2) • w, ⟨⟨haB hapos, hPT (P.smul_mem _ hwP)⟩, ?_⟩,
        P.smul_mem _ hwP⟩
      change 0 < ℓ ((a / 2) • w)
      simpa only [map_smul, smul_eq_mul, hℓw, mul_one] using half_pos ha
  apply eventually_nhdsWithin_iff.mpr
  have hφc : ContinuousAt φ x := hφ.isPiecewiseAffineOn.continuousOn.continuousAt
    (hW.mem_nhds hxW)
  have hnb : φ ⁻¹' ball (0 : E) r ∈ 𝓝 x :=
    hφc.preimage_mem_nhds (hφx.symm ▸ ball_mem_nhds (0 : E) hr)
  filter_upwards [hO.mem_nhds hxO, hnb] with y hyO hyball hyS
  have ho := hOO hyO
  have heq : ψ (φ y) = y := hφ.bijOn.invOn_invFunOn.1 ho.1
  simpa only [g, heq] using hle (φ y) ⟨hyball, ho.2.2.1.mp hyS⟩

theorem HasPLCurveCrossingOnAt.not_isLocalExtrOn_of_level
    {S A B U : Set E} {x : E} (hc : HasPLCurveCrossingOnAt S A B x)
    {f : E → ℝ} (hU : IsOpen U) (hxU : x ∈ U) (hf : ContinuousOn f (S ∩ U))
    (hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B)
    (hopen : 𝓝 (f x) ≤ Filter.map f (𝓝[S] x)) : ¬ IsLocalExtrOn f A x := by
  rintro (hmin | hmax)
  · have hneg := hc.isLocalMaxOn_surface_of_level hU hxU hf.neg
      (fun y hy => by simpa only [Pi.neg_apply, neg_inj] using hlevel y hy) hmin.neg
    have hminS : IsLocalMinOn f S x := by
      simpa only [Pi.neg_apply, neg_neg] using hneg.neg
    exact hminS.not_nhds_le_map hopen
  · exact (hc.isLocalMaxOn_surface_of_level hU hxU hf hlevel hmax).not_nhds_le_map hopen

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingExtrema.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingLiftExtrema.lean ======
section


open Set Topology Filter

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem HasPLCurveCrossingOnAt.not_isLocalExtr_lift
    {S A B : Set E} {Y : Type*} [TopologicalSpace Y] {p : ℝ → A} {t : ℝ}
    (hc : HasPLCurveCrossingOnAt S A B (p t)) (hAS : A ⊆ S)
    (ρ : S → Y) (hρ : Continuous ρ) (hρopen : IsOpenMap ρ)
    (hp : IsLocalHomeomorph p) (q : ℝ → Y) (hq : IsLocalHomeomorph q)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hlift : ∀ u, ρ ⟨p u, hAS (p u).property⟩ = q (F u))
    (hB : ∀ y : S, ρ y = q (F t) ↔ (y : E) ∈ B) : ¬ IsLocalExtr F t := by
  classical
  let L := hq.localInverseAt (F t)
  let x : S := ⟨p t, hAS (p t).property⟩
  let f : E → ℝ := Function.extend Subtype.val (fun y : S => L (ρ y)) (fun _ => 0)
  have hfeq (y : S) : f y = L (ρ y) :=
    Subtype.val_injective.extend_apply _ _ y
  have hxρ : ρ x = q (F t) := hlift t
  have hxL : ρ x ∈ L.source := by
    rw [hxρ]
    exact hq.apply_self_mem_localInverseAt_source
  have hxval : f x = F t := by
    rw [hfeq, hxρ]
    exact hq.localInverseAt_apply_self
  have hO : IsOpen (ρ ⁻¹' L.source) := L.open_source.preimage hρ
  obtain ⟨U, hU, hUeq⟩ := isOpen_induced_iff.mp hO
  have hUS : ∀ y : S, (y : E) ∈ U ↔ ρ y ∈ L.source := by
    intro y
    exact Set.ext_iff.mp hUeq y
  have hxU : (x : E) ∈ U := (hUS x).mpr hxL
  have hf : ContinuousOn f (S ∩ U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hi : Continuous (fun y : (S ∩ U : Set E) => (⟨y, y.property.1⟩ : S)) :=
      continuous_subtype_val.subtype_mk _
    have hρi := hρ.comp hi
    have hLi := L.continuousOn.comp_continuous hρi
      (fun y => (hUS ⟨y, y.property.1⟩).mp y.property.2)
    convert hLi using 1
    ext y
    exact hfeq ⟨y, y.property.1⟩
  have hlevel : ∀ y ∈ S ∩ U, f y = f x ↔ y ∈ B := by
    intro y hy
    rw [hfeq ⟨y, hy.1⟩, hxval]
    have hyL := (hUS ⟨y, hy.1⟩).mp hy.2
    constructor
    · intro heq
      apply (hB ⟨y, hy.1⟩).mp
      have hqeq := congrArg q heq
      rw [hq.apply_localInverseAt_of_mem hyL] at hqeq
      exact hqeq
    · intro hyB
      rw [(hB ⟨y, hy.1⟩).mpr hyB]
      exact hq.localInverseAt_apply_self
  have hmap : Filter.map f (𝓝[S] (x : E)) = 𝓝 (f x) := by
    rw [← map_nhds_subtype_val x, Filter.map_map]
    have hcomp : f ∘ Subtype.val = L ∘ ρ := funext hfeq
    rw [hcomp, ← Filter.map_map, hρopen.map_nhds_eq hρ.continuousAt,
      L.map_nhds_eq hxL, hfeq]
  have hnot : ¬ IsLocalExtrOn f A (x : E) :=
    hc.not_isLocalExtrOn_of_level hU hxU hf hlevel hmap.ge
  intro hext
  have hagree : (fun u => f (p u)) =ᶠ[𝓝 t] F := by
    have htarget : L.target ∈ 𝓝 (F t) :=
      L.open_target.mem_nhds hq.self_mem_localInverseAt_target
    filter_upwards [hF.continuousAt.preimage_mem_nhds htarget] with u hu
    rw [hfeq ⟨p u, hAS (p u).property⟩, hlift]
    have hright := L.right_inv hu
    simpa only [L, hq.localInverseAt_symm] using hright
  have hext' : IsLocalExtr (fun u => f (p u)) t :=
    hext.congr hagree.symm
  have hparam : Filter.map (fun u : ℝ => (p u : E)) (𝓝 t) = 𝓝[A] (x : E) := by
    rw [← map_nhds_subtype_val (p t), ← hp.map_nhds_eq t, Filter.map_map]
    rfl
  apply hnot
  rw [IsLocalExtrOn, ← hparam]
  exact hext'

theorem HasPLCurveCrossingOnAt.not_isLocalExtr_longitude_lift
    {M Q X J : Set E} (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X)
    (eJ : loopCircle ≃ₜ J) (eQ : loopCircle ≃ₜ Q)
    (F : ℝ → ℝ) (hF : Continuous F)
    (hlift : ∀ u : ℝ, eQ (F u : loopCircle) =
      (φ.symm ⟨eJ (u : loopCircle), hJX (eJ (u : loopCircle)).property⟩).2)
    {t : ℝ} {q : Q} (ht : eQ (F t : loopCircle) = q)
    (hc : HasPLCurveCrossingOnAt X J
      (Set.range (fun m : M => (φ (m, q) : E))) (eJ (t : loopCircle))) :
    ¬ IsLocalExtr F t := by
  let ρ : X → Q := fun y => (φ.symm y).2
  apply hc.not_isLocalExtr_lift hJX ρ (continuous_snd.comp φ.symm.continuous)
    (isOpenMap_snd.comp φ.symm.isOpenMap)
    (eJ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
    (fun u : ℝ => eQ (u : loopCircle))
    (eQ.isLocalHomeomorph.comp (AddCircle.isLocalHomeomorph_coe (1 : ℝ)))
    F hF (fun u => (hlift u).symm)
  intro y
  rw [ht]
  constructor
  · intro hy
    refine ⟨(φ.symm y).1, ?_⟩
    have heq : φ ((φ.symm y).1, q) = y := by
      rw [← hy]
      exact φ.apply_symm_apply y
    exact congrArg Subtype.val heq
  · rintro ⟨m, hm⟩
    have heq : φ (m, q) = y := Subtype.ext hm
    have hcoord := congrArg (fun z : X => (φ.symm z).2) heq
    simpa only [φ.symm_apply_apply] using hcoord.symm

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/CurveCrossingLiftExtrema.lean ======

-- ====== begin DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianReturn.lean ======
section


open Set Topology
open scoped ContinuousMap

namespace DifferentialGeometry.Topology.PiecewiseLinear

private theorem finite_circle_lift_inter_compact
    {K : Set loopCircle} (hK : K.Finite) {C : Set ℝ} (hC : IsCompact C) :
    (((↑) : ℝ → loopCircle) ⁻¹' K ∩ C).Finite := by
  have hd : IsDiscrete (((↑) : ℝ → loopCircle) ⁻¹' K) :=
    hK.isDiscrete.preimage' (AddCircle.continuous_mk' 1).continuousOn fun z =>
      ⟨(AddCircle.isCoveringMap_coe (1 : ℝ) z).discreteTopology_fiber⟩
  exact (hC.inter_left (hK.isClosed.preimage (AddCircle.continuous_mk' 1))).finite
    (hd.mono inter_subset_left)

private theorem surjective_fundamentalGroup_map_homeomorph
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z) (y : Y) :
    Function.Surjective (FundamentalGroup.map (e : C(Y, Z)) y) := by
  have h := (fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv y (e y) rfl).2
  change Function.Surjective (FundamentalGroup.mapOfEq (e : C(Y, Z))
    (rfl : e y = e y)) at h
  have heq : FundamentalGroup.mapOfEq (e : C(Y, Z)) (rfl : e y = e y) =
      FundamentalGroup.map (e : C(Y, Z)) y := by
    ext u
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [heq] at h

private theorem product_fiber_mem_iff
    {E : Type*} [TopologicalSpace E] {M Q X : Set E}
    (φ : (M × Q) ≃ₜ X) (q : Q) (x : X) :
    (x : E) ∈ range (fun m : M => (φ (m, q) : E)) ↔ (φ.symm x).2 = q := by
  constructor
  · rintro ⟨m, hm⟩
    have hmx : φ (m, q) = x := Subtype.ext hm
    rw [← hmx, φ.symm_apply_apply]
  · intro hx
    refine ⟨(φ.symm x).1, ?_⟩
    have heq : ((φ.symm x).1, q) = φ.symm x := Prod.ext rfl hx.symm
    change (φ ((φ.symm x).1, q) : E) = (x : E)
    rw [heq, φ.apply_symm_apply]

private theorem surjective_fundamentalGroup_circle_conjugate
    {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (eY : loopCircle ≃ₜ Y) (eZ : loopCircle ≃ₜ Z) (f : C(Y, Z))
    (hf : ∀ y, Function.Surjective (FundamentalGroup.map f y)) :
    Function.Surjective (FundamentalGroup.map
      ((eZ.symm : C(Z, loopCircle)).comp (f.comp (eY : C(loopCircle, Y)))) 0) := by
  intro u
  obtain ⟨v, hv⟩ := surjective_fundamentalGroup_map_homeomorph eZ.symm (f (eY 0)) u
  obtain ⟨w, hw⟩ := hf (eY 0) v
  obtain ⟨z, hz⟩ := surjective_fundamentalGroup_map_homeomorph eY 0 w
  refine ⟨z, ?_⟩
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.map z.toPath
    ((eZ.symm : C(Z, loopCircle)).comp (f.comp (eY : C(loopCircle, Y))))) = u
  rw [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]
  change FundamentalGroup.map (eZ.symm : C(Z, loopCircle)) (f (eY 0))
    (FundamentalGroup.map f (eY 0) (FundamentalGroup.map (eY : C(loopCircle, Y)) 0 z)) = u
  rw [hz, hw, hv]

private theorem exists_ordered_lifts_of_same_mark
    (ρ : C(loopCircle, loopCircle)) {K : Set loopCircle}
    (hmore : ∃ x y : loopCircle, x ≠ y ∧ ρ x = ρ y ∧ ρ x ∈ K) :
    ∃ a b : ℝ, a < b ∧ b < a + 1 ∧ ρ (a : loopCircle) = ρ (b : loopCircle) ∧
      ρ (a : loopCircle) ∈ K := by
  obtain ⟨x, y, hxy, hρ, hxK⟩ := hmore
  obtain ⟨a, ha, hax⟩ := exists_lift_mem_Ico x
  obtain ⟨b, hb, hby⟩ := exists_lift_mem_Ico y
  have hab : a ≠ b := fun h =>
    hxy (hax.symm.trans ((congrArg (fun t : ℝ => (t : loopCircle)) h).trans hby))
  rcases lt_or_gt_of_ne hab with hab | hba
  · refine ⟨a, b, hab, by linarith [ha.1, hb.2], ?_, ?_⟩
    · simpa only [hax, hby] using hρ
    · simpa only [hax] using hxK
  · refine ⟨b, a, hba, by linarith [hb.1, ha.2], ?_, ?_⟩
    · simpa only [hax, hby] using hρ.symm
    · simpa only [hby, ← hρ] using hxK

private theorem exists_returning_arc_of_circle_interval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} {J M Q X : Set E} (hJ : IsPLSphere 1 J)
    (e : loopCircle ≃ₜ J) (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X) (q : ι → Q)
    {a b : ℝ} (hab : a < b) (hba : b < a + 1) (i : ι)
    (ha : (φ.symm ⟨e (a : loopCircle), hJX (e (a : loopCircle)).property⟩).2 = q i)
    (hb : (φ.symm ⟨e (b : loopCircle), hJX (e (b : loopCircle)).property⟩).2 = q i)
    (havoid : ∀ t ∈ Ioo a b, ∀ k,
      (φ.symm ⟨e (t : loopCircle), hJX (e (t : loopCircle)).property⟩).2 ≠ q k) :
    ∃ (B : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ J ∧
      ({γ 0, γ 1} : Set E) ⊆ range (fun m : M => (φ (m, q i) : E)) ∧
      B ∩ (⋃ k, range (fun m : M => (φ (m, q k) : E))) = {γ 0, γ 1} := by
  let g : ℝ → E := fun t => e (t : loopCircle)
  obtain ⟨γ, hγ, hγ0, hγ1⟩ :=
    hJ.exists_isPLHomeomorphOn_Icc_image_circleInterval e hab hba
  have hga : g a ∈ range (fun m : M => (φ (m, q i) : E)) :=
    (product_fiber_mem_iff φ (q i) _).mpr ha
  have hgb : g b ∈ range (fun m : M => (φ (m, q i) : E)) :=
    (product_fiber_mem_iff φ (q i) _).mpr hb
  refine ⟨g '' Icc a b, γ, hγ, ?_, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    exact (e _).property
  · intro y hy
    simp only [hγ0, hγ1, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hga
    · exact hgb
  · rw [hγ0, hγ1]
    apply Subset.antisymm
    · rintro _ ⟨⟨t, ht, rfl⟩, htf⟩
      by_cases hta : t = a
      · rw [hta]
        exact mem_insert _ _
      by_cases htb : t = b
      · rw [htb]
        exact mem_insert_of_mem _ rfl
      obtain ⟨k, hk⟩ := mem_iUnion.mp htf
      exact (havoid t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), lt_of_le_of_ne ht.2 htb⟩ k
        ((product_fiber_mem_iff φ (q k) _).mp hk)).elim
    · intro y hy
      rcases mem_insert_iff.mp hy with hy | hy
      · subst y
        exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, mem_iUnion.mpr ⟨i, hga⟩⟩
      · have hy' := mem_singleton_iff.mp hy
        subst y
        exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, mem_iUnion.mpr ⟨i, hgb⟩⟩

theorem exists_returning_arc_of_primitive_longitude
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Finite ι] {J M Q X : Set E}
    (hJ : IsPLSphere 1 J) (hQ : IsPLSphere 1 Q)
    (φ : (M × Q) ≃ₜ X) (hJX : J ⊆ X) (q : ι → Q)
    (hcross : ∀ i x, x ∈ J ∩ range (fun m : M => (φ (m, q i) : E)) →
      HasPLCurveCrossingOnAt X J (range (fun m : M => (φ (m, q i) : E))) x)
    (honto : ∀ x : J, Function.Surjective (FundamentalGroup.map
      (ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
        (⟨inclusion hJX, continuous_inclusion hJX⟩ : C(J, X)))) x))
    (hmore : ∃ i, (J ∩ range (fun m : M => (φ (m, q i) : E))).Nontrivial) :
    ∃ (i : ι) (B : Set E) (γ : ℝ → E), IsPLHomeomorphOn γ (Icc 0 1) B ∧ B ⊆ J ∧
      ({γ 0, γ 1} : Set E) ⊆ range (fun m : M => (φ (m, q i) : E)) ∧
      B ∩ (⋃ k, range (fun m : M => (φ (m, q k) : E))) = {γ 0, γ 1} := by
  classical
  obtain ⟨eJ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  obtain ⟨eQ⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hQ
  let π : C(J, Q) := ContinuousMap.snd.comp ((φ.symm : C(X, M × Q)).comp
    ⟨inclusion hJX, continuous_inclusion hJX⟩)
  let ρ : C(loopCircle, loopCircle) :=
    (eQ.symm : C(Q, loopCircle)).comp (π.comp (eJ : C(loopCircle, J)))
  have hρonto : Function.Surjective (FundamentalGroup.map ρ 0) :=
    surjective_fundamentalGroup_circle_conjugate eJ eQ π honto
  obtain ⟨F, hlift, hperiod⟩ := exists_primitive_real_lift ρ hρonto
  let K : Set loopCircle := eQ ⁻¹' range q
  let P : Set ℝ := ((↑) : ℝ → loopCircle) ⁻¹' K
  have hK : K.Finite := (finite_range q).preimage eQ.injective.injOn
  have hP : ∀ y : ℝ, y + 1 ∈ P ↔ y ∈ P := by
    intro y
    change eQ ((y + 1 : ℝ) : loopCircle) ∈ range q ↔ eQ (y : loopCircle) ∈ range q
    rw [AddCircle.coe_add_period]
  have hfinite : ∀ a b : ℝ, (P ∩ F '' Icc a b).Finite := fun a b =>
    finite_circle_lift_inter_compact hK (isCompact_Icc.image F.continuous)
  have hFproj (t : ℝ) : eQ (F t : loopCircle) = π (eJ (t : loopCircle)) := by
    rw [hlift]
    exact eQ.apply_symm_apply _
  have hno : ∀ t : ℝ, F t ∈ P → ¬ IsLocalMax F t ∧ ¬ IsLocalMin F t := by
    intro t ht
    change eQ (F t : loopCircle) ∈ range q at ht
    obtain ⟨i, hi⟩ := ht
    have hcoord : π (eJ (t : loopCircle)) = q i := (hFproj t).symm.trans hi.symm
    have hfiber : (eJ (t : loopCircle) : E) ∈
        range (fun m : M => (φ (m, q i) : E)) :=
      (product_fiber_mem_iff φ (q i) _).mpr hcoord
    have hc := hcross i _ ⟨(eJ (t : loopCircle)).property, hfiber⟩
    have hn := HasPLCurveCrossingOnAt.not_isLocalExtr_longitude_lift φ hJX eJ eQ
      F F.continuous hFproj hi.symm hc
    exact ⟨fun h => hn (Or.inr h), fun h => hn (Or.inl h)⟩
  have hmoreρ : ∃ x y : loopCircle, x ≠ y ∧ ρ x = ρ y ∧ ρ x ∈ K := by
    obtain ⟨i, p, hp, s, hs, hps⟩ := hmore
    let u : J := ⟨p, hp.1⟩
    let v : J := ⟨s, hs.1⟩
    have hu : π u = q i := (product_fiber_mem_iff φ (q i) _).mp hp.2
    have hv : π v = q i := (product_fiber_mem_iff φ (q i) _).mp hs.2
    refine ⟨eJ.symm u, eJ.symm v, ?_, ?_, ?_⟩
    · intro huv
      exact hps (congrArg Subtype.val (eJ.symm.injective huv))
    · change eQ.symm (π (eJ (eJ.symm u))) = eQ.symm (π (eJ (eJ.symm v)))
      rw [eJ.apply_symm_apply, eJ.apply_symm_apply, hu, hv]
    · change eQ (eQ.symm (π (eJ (eJ.symm u)))) ∈ range q
      rw [eJ.apply_symm_apply, eQ.apply_symm_apply, hu]
      exact mem_range_self i
  obtain ⟨a, b, hab, hba, habρ, haK⟩ := exists_ordered_lifts_of_same_mark ρ hmoreρ
  have haP : F a ∈ P := by
    change (F a : loopCircle) ∈ K
    rwa [hlift]
  have hmod : ∃ k : ℤ, F b - F a = (k : ℝ) :=
    (loopCircle_coe_eq_coe_iff _ _).mp (by rw [hlift, hlift, habρ])
  obtain ⟨c, d, hcd, hdc, heq, hcP, havoid⟩ :=
    exists_periodic_marked_excursion F.continuous hperiod hP hfinite hno hab hba haP hmod
  change eQ (F c : loopCircle) ∈ range q at hcP
  obtain ⟨i, hi⟩ := hcP
  have hc : π (eJ (c : loopCircle)) = q i := (hFproj c).symm.trans hi.symm
  have hd : π (eJ (d : loopCircle)) = q i := by
    rw [← hFproj d, ← heq]
    exact hi.symm
  have hav : ∀ t ∈ Ioo c d, ∀ k, π (eJ (t : loopCircle)) ≠ q k := by
    intro t ht k he
    apply havoid t ht
    change eQ (F t : loopCircle) ∈ range q
    exact ⟨k, ((hFproj t).trans he).symm⟩
  obtain ⟨B, γ, hγ, hBJ, hend, hinter⟩ :=
    exists_returning_arc_of_circle_interval hJ eJ φ hJX q hcd hdc i hc hd hav
  exact ⟨i, B, γ, hγ, hBJ, hend, hinter⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end
-- ====== end DifferentialGeometry/Topology/PiecewiseLinear/TorusMeridianReturn.lean ======
