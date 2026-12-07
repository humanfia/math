import Submission.Lib.KirbyPants
import Submission.Lib.PantsBlock

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Function Set Filter Metric LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.KirbyPants
open scoped Topology

noncomputable section

private abbrev Formula := Plane →ᵃ[ℝ] R3

/-- A continuous selection of distinct noncoincident formulas on a connected set
uses a single formula there. -/
private theorem single_formula {T : Set Plane} (hT : IsPreconnected T)
    {f : Plane → R3} (hc : ContinuousOn f T) (S : Finset Formula) (hne : S.Nonempty)
    (sel : ∀ x ∈ T, ∃ A ∈ S, f x = A x)
    (sep : ∀ x ∈ T, ∀ A ∈ S, ∀ B ∈ S, A x = B x → A = B) :
    ∃ A ∈ S, EqOn f A T := by
  classical
  let : Nonempty (S : Set Formula) := hne.to_subtype
  choose J hJ using fun x : T => (show ∃ A : (S : Set Formula), f x = A.val x from by
    obtain ⟨A,hA,ha⟩ := sel x x.2
    exact ⟨⟨A,hA⟩,ha⟩)
  have loc : IsLocallyConstant J := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have e : ∀ᶠ y in 𝓝 x, ∀ B : (S : Set Formula), f y.val = B.val y.val → f x.val = B.val x.val := by
      apply eventually_all.mpr
      intro B
      by_cases h : f x.val = B.val x.val
      · exact .of_forall fun _ _ => h
      exact ((hc.domRestrict.continuousAt.ne_iff_eventually_ne
        (B.val.continuous_of_finiteDimensional.comp continuous_subtype_val).continuousAt).mp h).mono
        fun _ hh he => (hh he).elim
    filter_upwards [e] with y hy
    exact Subtype.ext (sep x x.2 _ (J y).2 _ (J x).2 ((hy _ (hJ y)).symm.trans (hJ x)))
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp hT
  obtain ⟨A,hA⟩ := loc.exists_eq_const
  refine ⟨A.val,A.2,fun x hx => ?_⟩
  simpa only [hA,Function.const_apply] using hJ ⟨x,hx⟩

private theorem diff_apply (A B : Formula) (p q : Plane) (he : A p = B p) :
    (A.linear - B.linear) (q-p) = A q - B q := by
  change A.linear (q -ᵥ p) - B.linear (q -ᵥ p) = _
  rw [A.linear_apply_vsub,B.linear_apply_vsub]
  simp [he]

private theorem agreement_line {p q : Plane} (hne : q ≠ p) (A B : Formula)
    (hp : A p = B p) (hq : A q = B q) (hab : A ≠ B) :
    (A.linear - B.linear).ker = ℝ ∙ (q-p) := by
  let D := A.linear - B.linear
  have inKer (r : Plane) : r-p ∈ D.ker ↔ A r = B r := by
    rw [LinearMap.mem_ker,diff_apply A B p r hp,sub_eq_zero]
  have proper : D.ker ≠ ⊤ := fun e => hab <| AffineMap.ext fun x => (inKer x).mp (e ▸ Submodule.mem_top)
  have lower := (Submodule.span_singleton_le_iff_mem _ _).mpr ((inKer q).mpr hq)
  have rk := Submodule.finrank_lt proper
  rw [show Module.finrank ℝ Plane = 2 by simp [Plane,Module.finrank_prod]] at rk
  exact (Submodule.eq_of_le_of_finrank_le lower (by rw [finrank_span_singleton (sub_ne_zero.mpr hne)]; exact Nat.le_of_lt_succ rk)).symm

/-- Away from finitely many points a continuous finite affine selection on an open
subset of the plane has one affine formula on each closed side of a single line. -/
theorem finite_folds {D : Set Plane} {f : Plane → R3} (hc : ContinuousOn f D)
    (F : Finset Formula) (hF : ∀ p ∈ D, ∃ A ∈ F, f p = A p) :
    ∃ V : Finset Plane, ∀ p ∈ interior D, p ∉ V →
      ∃ (L : Plane →ₗ[ℝ] ℝ) (A B : Formula) (r : ℝ), L ≠ 0 ∧ 0 < r ∧
        ∀ x ∈ ball p r, (L (x-p) ≤ 0 → f x = A x) ∧ (0 ≤ L (x-p) → f x = B x) := by
  classical
  let common (S : Finset Formula) : Set Plane := {q | ∀ A ∈ S, ∀ B ∈ S, A q = B q}
  let vertices (S : Finset Formula) := if (common S).Subsingleton then common S else ∅
  have hfin (S) : (vertices S).Finite := by
    dsimp [vertices]
    split <;> rename_i h
    · exact h.finite
    · exact finite_empty
  let V := F.powerset.biUnion fun S => (hfin S).toFinset
  refine ⟨V,?_⟩
  intro p hp hoff
  let S := F.filter fun A => f p = A p
  have pD := interior_subset hp
  have hS {A : Formula} : A ∈ S ↔ A ∈ F ∧ f p = A p := Finset.mem_filter
  have pn : p ∈ common S := fun A ha B hb => (hS.mp ha).2.symm.trans (hS.mp hb).2
  have many : ¬ (common S).Subsingleton := by
    intro h
    apply hoff (Finset.mem_biUnion.mpr ⟨S,Finset.mem_powerset.mpr (Finset.filter_subset ..),
      (hfin S).mem_toFinset.mpr (by simpa [vertices,h] using pn)⟩)
  obtain ⟨q,hq,hqp⟩ := (Set.not_subsingleton_iff.mp many).exists_ne p
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane,Module.finrank_prod]
  have proper : ℝ ∙ (q-p) < (⊤ : Submodule ℝ Plane) := lt_top_iff_ne_top.mpr fun he => by
    have eq : Module.finrank ℝ (ℝ ∙ (q-p)) = 1 := finrank_span_singleton (sub_ne_zero.mpr hqp)
    rw [he,finrank_top,hdim] at eq
    contradiction
  obtain ⟨L,hL,hker⟩ := (ℝ ∙ (q-p)).exists_le_ker_of_lt_top proper
  have kerL : L.ker = ℝ ∙ (q-p) := by
    have rk := Submodule.finrank_lt (LinearMap.ker_eq_top.not.mpr hL)
    rw [hdim] at rk
    exact (Submodule.eq_of_le_of_finrank_le hker (by rw [finrank_span_singleton (sub_ne_zero.mpr hqp)]; omega)).symm
  have tie (x : Plane) {A B : Formula} (ha : A ∈ S) (hb : B ∈ S) (hne : A ≠ B) :
      L (x-p) = 0 ↔ A x = B x := by
    change x-p ∈ L.ker ↔ _
    rw [kerL, ← agreement_line hqp A B (pn _ ha _ hb) (hq _ ha _ hb) hne,LinearMap.mem_ker,
      diff_apply A B p x (pn _ ha _ hb),sub_eq_zero]
  have near : ∀ᶠ y in 𝓝 p, ∀ A ∈ F, f y = A y → f p = A p := by
    apply (eventually_all_finset F).mpr
    intro A _
    by_cases he : f p = A p
    · exact .of_forall fun _ _ => he
    exact (((hc.continuousAt (mem_interior_iff_mem_nhds.mp hp)).ne_iff_eventually_ne
      A.continuous_of_finiteDimensional.continuousAt).mp he).mono fun _ h h' => (h h').elim
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (near.and (mem_interior_iff_mem_nhds.mp hp))
  have sel {x} (hx : x ∈ ball p r) : ∃ A ∈ S, f x = A x := by
    obtain ⟨A,hA,he⟩ := hF _ (hball hx).2
    exact ⟨A,hS.mpr ⟨hA,(hball hx).1 _ hA he⟩,he⟩
  have sne : S.Nonempty := (sel (mem_ball_self hr)).imp fun _ h => h.1
  let l : Plane →ᵃ[ℝ] ℝ := L.toAffineMap - AffineMap.const ℝ Plane (L p)
  have lval (x : Plane) : l x = L (x-p) := (map_sub L x p).symm
  have side {H : Set ℝ} (hH : Convex ℝ H) (hz : 0 ∉ H) :
      ∃ A ∈ S, EqOn f A (ball p r ∩ l ⁻¹' H) := by
    refine single_formula ((convex_ball p r).inter (hH.affine_preimage l)).isPreconnected
      (hc.mono (fun _ hx => (hball hx.1).2)) S sne (fun _ hx => sel hx.1) ?_
    intro x hx A ha B hb eq
    by_contra ne
    exact hz (by simpa only [mem_preimage,lval,(tie x ha hb ne).mpr eq] using hx.2)
  obtain ⟨A,hA,left⟩ := side (convex_Iio (0 : ℝ)) (by simp)
  obtain ⟨B,hB,right⟩ := side (convex_Ioi (0 : ℝ)) (by simp)
  refine ⟨L,A,B,r,hL,hr,?_⟩
  intro x hx
  have same {M : Formula} (hM : M ∈ S) (eq : L (x-p) = 0) : f x = M x := by
    obtain ⟨N,hN,hn⟩ := sel hx
    by_cases e : N = M
    · simpa [← e] using hn
    · exact hn.trans ((tie x hN hM e).mp eq)
  constructor
  · intro h
    exact h.lt_or_eq.elim (fun hh => left ⟨hx,(lval x).trans_lt hh⟩) (same hA)
  · intro h
    exact h.lt_or_eq.elim (fun hh => right ⟨hx,hh.trans_eq (lval x).symm⟩) (fun e => same hB e.symm)

theorem folds_of_pants {dot a b c : Set R3} (P : EmbeddedPants dot a b c) :
    ∃ V : Finset Plane, ∀ p ∈ interior realPants, p ∉ V →
      ∃ (L : Plane →ₗ[ℝ] ℝ) (A B : Formula) (r : ℝ), L ≠ 0 ∧ 0 < r ∧
        ∀ x ∈ ball p r, (L (x-p) ≤ 0 → P.f x = A x) ∧ (0 ≤ L (x-p) → P.f x = B x) := by
  classical
  let A (t) : Formula := if h : t ∈ P.faces then (P.affine t h).choose else 0
  apply finite_folds (continuousOn_iff_continuous_domRestrict.mpr P.embedding.continuous)
    (P.faces.toFinset.image A)
  intro x hx
  obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp (P.cover.symm ▸ hx)
  exact ⟨A t,Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ht),by
    simpa only [A,dite_eq_left ht] using (P.affine t ht).choose_spec hxt⟩


private theorem crossing_secant {f : Plane → R3} {p x y : Plane} {r : ℝ}
    {L : Plane →ₗ[ℝ] ℝ} {A B : Formula}
    (h : ∀ u ∈ ball p r, (L (u-p) ≤ 0 → f u = A u) ∧ (0 ≤ L (u-p) → f u = B u))
    (hx : x ∈ ball p r) (hy : y ∈ ball p r) (h₀ : L (x-p) ≤ 0) (h₁ : 0 ≤ L (y-p)) :
    f y - f x ∈ segment ℝ (A.linear (y-x)) (B.linear (y-x)) := by
  let l (t : ℝ) := L (AffineMap.lineMap x y t - p)
  have c : Continuous l := L.continuous_of_finiteDimensional.comp
    ((AffineMap.lineMap (k := ℝ) x y).continuous_of_finiteDimensional.sub continuous_const)
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show 0 ∈ Icc (l 0) (l 1) by simpa [l] using And.intro h₀ h₁)
  let z := AffineMap.lineMap x y t
  have hzb := (convex_ball p r).segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have e₁ : z-x = t • (y-x) := by simp [z,AffineMap.lineMap_apply_module']
  have e₂ : y-z = (1-t) • (y-x) := by rw [show z = _ from AffineMap.lineMap_apply_module' x y t]; module
  have ap : A.linear (z-x) = f z - f x := by
    rw [(h _ hzb).1 (le_of_eq hz), (h _ hx).1 h₀]
    exact A.linear_apply_vsub z x
  have bp : B.linear (y-z) = f y - f z := by
    rw [(h _ hzb).2 (ge_of_eq hz), (h _ hy).2 h₁]
    exact B.linear_apply_vsub y z
  rw [e₁,map_smul] at ap
  rw [e₂,map_smul] at bp
  exact ⟨t,1-t,ht.1,sub_nonneg.mpr ht.2,by ring,by rw [ap,bp]; abel⟩

private theorem fold_secant {f : Plane → R3} {p x y : Plane} {r : ℝ}
    {L : Plane →ₗ[ℝ] ℝ} {A B : Formula}
    (h : ∀ u ∈ ball p r, (L (u-p) ≤ 0 → f u = A u) ∧ (0 ≤ L (u-p) → f u = B u))
    (hx : x ∈ ball p r) (hy : y ∈ ball p r) :
    f y - f x ∈ segment ℝ (A.linear (y-x)) (B.linear (y-x)) := by
  rcases le_total (L (x-p)) 0 with hx' | hx' <;> rcases le_total (L (y-p)) 0 with hy' | hy'
  · rw [(h _ hy).1 hy',(h _ hx).1 hx',← show A.linear (y-x) = A y-A x from A.linear_apply_vsub ..]
    exact left_mem_segment ..
  · exact crossing_secant h hx hy hx' hy'
  · rw [segment_symm]
    exact crossing_secant (L := -L) (A := B) (B := A) (fun u hu =>
      ⟨fun hl => (h _ hu).2 (neg_nonpos.mp hl), fun hl => (h _ hu).1 (neg_nonneg.mp hl)⟩)
      hx hy (neg_nonpos.mpr hx') (neg_nonneg.mpr hy')
  · rw [(h _ hy).2 hy',(h _ hx).2 hx',← show B.linear (y-x) = B y-B x from B.linear_apply_vsub ..]
    exact right_mem_segment ..

private theorem fold_injections {f : Plane → R3} {p : Plane} {r : ℝ} (hr : 0 < r)
    {L : Plane →ₗ[ℝ] ℝ} {A B : Formula}
    (h : ∀ u ∈ ball p r, (L (u-p) ≤ 0 → f u = A u) ∧ (0 ≤ L (u-p) → f u = B u))
    (hi : InjOn f (ball p r)) :
    ∀ T ∈ segment ℝ A.linear.toContinuousLinearMap B.linear.toContinuousLinearMap, Injective T := by
  have hp := h p (mem_ball_self hr)
  simp only [sub_self,map_zero,le_refl,true_implies] at hp
  have cross (u v : Plane) (hu : L u ≤ 0) (hv : 0 ≤ L v) (e : A.linear u = B.linear v) :
      u = v := by
    have small (w : Plane) : ∀ᶠ t : ℝ in 𝓝 0, t • w + p ∈ ball p r := by
      have c : Continuous (fun t : ℝ => t • w + p) := by fun_prop
      exact c.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hr))
    obtain ⟨t,⟨htu,htv⟩,ht⟩ := (((small u).and (small v)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)).exists
    have le₁ : L (t • u + p - p) ≤ 0 := by simpa using mul_nonpos_of_nonneg_of_nonpos ht.le hu
    have le₂ : 0 ≤ L (t • v + p - p) := by simpa using mul_nonneg ht.le hv
    have e' : A (t • u + p) = B (t • v + p) := by
      change A (t • u +ᵥ p) = B (t • v +ᵥ p)
      rw [A.map_vadd,B.map_vadd,map_smul,map_smul,e,← hp.1,← hp.2]
    have he := hi htu htv (((h _ htu).1 le₁).trans (e'.trans ((h _ htv).2 le₂).symm))
    exact smul_right_injective _ ht.ne' (add_right_cancel he)
  rintro T ⟨a,b,ha,hb,hab,rfl⟩
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w he
  change a • A.linear w + b • B.linear w = 0 at he
  rcases le_total (L w) 0 with hw | hw
  · have e := cross (a • w) ((-b) • w) (by simpa using mul_nonpos_of_nonneg_of_nonpos ha hw)
      (by simpa only [map_smul,smul_eq_mul] using mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hb) hw)
      (by simpa [map_smul] using eq_neg_of_add_eq_zero_left he)
    calc
      w = (a+b) • w := by rw [hab,one_smul]
      _ = 0 := by rw [add_smul,e,neg_smul,neg_add_cancel]
  · have e := cross ((-a) • w) (b • w)
      (by simpa only [map_smul,smul_eq_mul] using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hw)
      (by simpa using mul_nonneg hb hw)
      (by simpa using neg_eq_of_add_eq_zero_right he)
    calc
      w = (a+b) • w := by rw [hab,one_smul]
      _ = 0 := by rw [add_smul,← e,neg_smul,add_neg_cancel]

/-- All the secants in a sufficiently small ball are controlled by the segment of
linear maps between the two face derivatives. Every map on this segment has full rank. -/
theorem regular_secants_of_pants {dot a b c : Set R3} (P : EmbeddedPants dot a b c) :
    ∃ V : Finset Plane, ∀ p ∈ interior realPants, p ∉ V →
      ∃ (r : ℝ) (A B : Plane →L[ℝ] R3), 0 < r ∧ ball p r ⊆ interior realPants ∧
        (∀ T ∈ segment ℝ A B, Injective T) ∧ ∀ x ∈ ball p r, ∀ y ∈ ball p r,
          P.f y - P.f x ∈ segment ℝ (A (y-x)) (B (y-x)) := by
  obtain ⟨V,hV⟩ := folds_of_pants P
  refine ⟨V,fun p hp hnot => ?_⟩
  obtain ⟨L,A,B,r,_,hr,h⟩ := hV p hp hnot
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  let s := min d r
  have sb : ball p s ⊆ ball p r := ball_subset_ball (min_le_right ..)
  have sd := (ball_subset_ball (min_le_left d r)).trans hD
  have si : InjOn P.f (ball p s) := by
    intro x hx y hy he
    exact congrArg Subtype.val (P.embedding.injective (a₁ := ⟨x,interior_subset (sd hx)⟩)
      (a₂ := ⟨y,interior_subset (sd hy)⟩) he)
  exact ⟨s,A.linear.toContinuousLinearMap,B.linear.toContinuousLinearMap,lt_min hd hr,sd,
    fold_injections (lt_min hd hr) (fun u hu => h u (sb hu)) si,
    fun _ hx _ hy => fold_secant h (sb hx) (sb hy)⟩

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
